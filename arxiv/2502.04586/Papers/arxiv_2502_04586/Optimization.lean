module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Garner, Amir Mirzendehdel, "Automatic
   Ply Partitioning for Laminar Composite Process Planning", arXiv:2502.04586 (v1),
   https://arxiv.org/abs/2502.04586v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04586.SeamGeometry
public import Papers.arxiv_2502_04586.TripleOverlap
public import Papers.arxiv_2502_04586.Constraints

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Multi-Ply Seam Optimization, Polyhedral LP Decomposition, and Search Termination

This module formalizes the multi-ply seam partitioning optimization problem, geometric feasibility
guarantees, compactness, finite-union convex polyhedral LP decomposition, global attainment,
sequential seam insertion termination, beam-search vs. exhaustive tree equivalence, and a concrete
four-ply multi-orientation reflex/convex joint non-vacuity witness for Garner and Mirzendehdel
(`arXiv:2502.04586v1`), proved under standard Lean axioms.

## Main declarations

* `stripCoverageObjective`, `endpointCoverageObjective`,
  `stripCoverageObjective_eq_neg_sum_last_sub_zero`,
  `stripCoverageObjective_eq_endpointCoverageObjective`, `continuous_endpointCoverageObjective`.
* `IsFeasibleSeamDesign`, `parallelSeamSep_eq_abs_sub_of_same_origin`,
  `IsFeasibleSeamDesign.disjoint_openOverlapStrip_of_parallel`,
  `IsFeasibleSeamDesign.openOverlapStrip_triple_inter_eq_empty`,
  `IsFeasibleSeamDesign.openOverlapStrip_any_triple_eq_empty`,
  `IsFeasibleSeamDesign.disjoint_seamLineParametric_stayOut`, `IsFeasibleSeamDesign.coord_bounds`,
  `IsFeasibleSeamDesign.coord_le_numSeams_mul`.
* `IsPolyhedralStayOutFeasible`, `polyhedralFeasibleSet`, `SeamBranchChoice`, `branchSubdomain`,
  `iUnion_branchSubdomain_eq_polyhedralFeasibleSet`, `isClosed_branchSubdomain`,
  `convex_branchSubdomain`, `isClosed_polyhedralFeasibleSet`, `isCompact_polyhedralFeasibleSet`,
  `isCompact_branchSubdomain`, `exists_isLeast_endpointCoverageObjective_on_branch`,
  `exists_branch_isLeast_endpointCoverageObjective`.
* `alg1_termination_bound_ply`, `IsFeasibleSeamDesign.numSeams_le`, `exhaustiveFrontier`,
  `beamFrontier`, `beamLe`, `beamLe_trans`, `beamLe_antisymm`, `beamLe_total`, `beamPrune`,
  `beamPrune_subset`, `beamPrune_card_le`, `beamPrune_eq_self_of_card_le`,
  `cost_le_of_mem_beamPrune_of_notMem`, `exists_min_cost_mem_beamPrune`,
  `beamFrontier_eq_exhaustiveFrontier`, `beamFrontier_beamPrune_eq_exhaustiveFrontier`,
  `beamFrontier_beamPrune_tenThousand_eq_exhaustiveFrontier`.
* `witnessNormal`, `witnessFiberDir`, `witnessOrigin`, `witnessPlyPoly`, `witnessStayOutPoly`,
  `witnessSeamOffsets`, `witness_frame_and_orientations`, `witness_polyMinOffset_eq_zero`,
  `witness_dart_small_and_flimsy_nonempty`, `witness_stayOut_straddled_and_poly_covered`,
  `isFeasibleSeamDesign_fourPlyDartWitness`, `isPolyhedralStayOutFeasible_fourPlyDartWitness`,
  `fourPlyDartWitness_global_attainment`.

## Source correspondence

* `method.tex` (`arXiv:2502.04586v1`):
  - Lines 12, 158–166 (Eq. (12)): `stripCoverageObjective`,
    `endpointCoverageObjective`, boundary reference `x j 0 = 0`, and telescoping equivalence.
  - Lines 168–185 (Eq. (13)): `IsFeasibleSeamDesign` over placed seams
    `x j i.succ`, orientation-invariant parallel separation (`lineDet = 0`), geometric guarantees
    (`openOverlapStrip_any_triple_eq_empty`), `IsPolyhedralStayOutFeasible`, `SeamBranchChoice`,
    `branchSubdomain`, compactness, convex polyhedral LP decomposition, and global attainment.
  - Lines 183–184, 203–222 (Alg. 1): `alg1_termination_bound_ply`,
    `exhaustiveFrontier`, `beamFrontier`, `beamPrune`, and exact frontier coincidence.
* `results.tex` (`arXiv:2502.04586v1`, lines 40–42):
  `beamFrontier_beamPrune_tenThousand_eq_exhaustiveFrontier` for beam width `10000`.

## Formalization Notes

* **Triple-overlap inequality direction (`method.tex:174`, Eq. (13) in `arXiv:2502.04586v1`)**:
  Eq. (13) prints `d_{(ij)k} <= d_{(ij)k}^{min}` instead of `repairedTripleMinDist <=
  tripleSeamDist`; `IsFeasibleSeamDesign` uses the repaired inequality from `TripleOverlap`.
* **Spool-width notation (`method.tex:172`, Eq. (13) in `arXiv:2502.04586v1`)**: Eq. (13) prints
  `w_t - w_l` where Eq. (1) uses spool width `w_s`; formalized via `subPlyWidth ... wl ≤ ws`.
-/

public section

namespace Papers.arxiv_2502_04586

open MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Section 1: Strip-Coverage Telescoping Objective -/

/-- Sum of negated sub-ply widths across all plies and sub-plies in a multi-ply seam layout. -/
def stripCoverageObjective {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : ℝ :=
  -∑ j : Fin m, ∑ i : Fin (numSeams j), (x j i.succ - x j i.castSucc)

theorem stripCoverageObjective_def {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : stripCoverageObjective x =
      -∑ j : Fin m, ∑ i : Fin (numSeams j), (x j i.succ - x j i.castSucc) := by rfl
@[simp, grind =] theorem stripCoverageObjective_apply {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : stripCoverageObjective x =
      -∑ j : Fin m, ∑ i : Fin (numSeams j), (x j i.succ - x j i.castSucc) := by rfl

/-- Reduced endpoint coverage objective `-∑ j, x j (Fin.last (numSeams j))`. -/
def endpointCoverageObjective {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : ℝ := -∑ j : Fin m, x j (Fin.last (numSeams j))

theorem endpointCoverageObjective_def {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    endpointCoverageObjective x = -∑ j : Fin m, x j (Fin.last (numSeams j)) := by rfl
@[simp, grind =] theorem endpointCoverageObjective_apply {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    endpointCoverageObjective x = -∑ j : Fin m, x j (Fin.last (numSeams j)) := by rfl

private lemma sum_fin_succ_sub_castSucc : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
      rw [sum_fin_succ_sub_castSucc n (fun k ↦ f k.castSucc), Fin.castSucc_zero,
        show (Fin.last n).succ = Fin.last (n + 1) from rfl]; ring

/-- Telescoping identity for `stripCoverageObjective` in terms of endpoint offsets on each ply. -/
theorem stripCoverageObjective_eq_neg_sum_last_sub_zero {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    stripCoverageObjective x = -∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0) := by
  rw [stripCoverageObjective_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ sum_fin_succ_sub_castSucc (numSeams j) (x j)

/-- When `∀ j, x j 0 = 0`, `stripCoverageObjective x` equals `endpointCoverageObjective x`. -/
theorem stripCoverageObjective_eq_endpointCoverageObjective {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} (h0 : ∀ j : Fin m, x j 0 = 0) :
    stripCoverageObjective x = endpointCoverageObjective x := by
  rw [stripCoverageObjective_eq_neg_sum_last_sub_zero, endpointCoverageObjective_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h0 j, sub_zero]

/-- `endpointCoverageObjective` is continuous in the product topology on seam offsets. -/
theorem continuous_endpointCoverageObjective (m : ℕ) (numSeams : Fin m → ℕ) :
    Continuous (endpointCoverageObjective (m := m) (numSeams := numSeams)) := by
  change Continuous fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦
    -∑ j : Fin m, x j (Fin.last (numSeams j)); fun_prop

/-! ### Section 2: Complete Seam-Design Feasibility and Geometric Guarantees -/

/-- Complete feasibility predicate for a multi-ply seam layout `x` with respect to ply origins `O`,
transverse normals `n`, ply polygons `plyPoly`, planar stay-out zones `stayOut`, and manufacturing
bounds `(ws, wl, wMin, xFlimMin, xSmallMin)`. Here `x j 0 = 0` anchors the left boundary at `O j`,
while `x j i.succ` (`i : Fin (numSeams j)`) are the placed cut seams on ply `j`. -/
def IsFeasibleSeamDesign {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))) (ws wl wMin xFlimMin xSmallMin : ℝ)
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : Prop :=
  (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
    subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
  (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
    |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
      seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
  (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
    lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
    repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
      (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
      (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
      (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
  (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉ stayOutProj (O j) (n j) (stayOut r)) ∧
  (∀ j (i : Fin (numSeams j)),
    SatisfiesPlyQuality (O j) (n j) (plyPoly j) xFlimMin xSmallMin (x j i.succ)) ∧
  (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0)

theorem isFeasibleSeamDesign_def {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))) (ws wl wMin xFlimMin xSmallMin : ℝ)
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x ↔
      (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
        subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
      (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
        |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
      (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
        lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
        repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
          (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
          (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
          (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
      (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉ stayOutProj (O j) (n j) (stayOut r)) ∧
      (∀ j (i : Fin (numSeams j)), SatisfiesPlyQuality (O j) (n j) (plyPoly j)
        xFlimMin xSmallMin (x j i.succ)) ∧
      (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0) := by rfl

@[grind =] theorem isFeasibleSeamDesign_iff {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} :
    IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x ↔
      (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
        subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
      (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
        |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
      (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
        lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
        repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
          (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
          (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
          (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
      (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉ stayOutProj (O j) (n j) (stayOut r)) ∧
      (∀ j (i : Fin (numSeams j)), SatisfiesPlyQuality (O j) (n j) (plyPoly j)
        xFlimMin xSmallMin (x j i.succ)) ∧
      (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0) := isFeasibleSeamDesign_def _ _ _ _ _ _ _ _ _ _

/-- When `O₁ = O₂` and `n₁ = n₂` with `‖n₁‖ = 1`, orientation-invariant parallel separation reduces
to `wl ≤ |x₂ - x₁|`. -/
theorem parallelSeamSep_eq_abs_sub_of_same_origin {O₁ O₂ n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hO : O₁ = O₂) (hn : n₁ = n₂) (hunit : ‖n₁‖ = 1) (x₁ x₂ wl : ℝ) :
    (wl ≤ |⟪n₁, n₂⟫_ℝ * seamLineConst O₂ n₂ x₂ - seamLineConst O₁ n₁ x₁|) ↔ wl ≤ |x₂ - x₁| := by
  subst hO; subst hn
  rw [real_inner_self_eq_norm_sq, hunit, one_pow, one_mul, seamLineConst_sub_seamLineConst, abs_neg]

private lemma openOverlapStrip_eq_of_lineDet_eq_zero {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hpar : lineDet n₁ n₂ = 0) (c₂ wl : ℝ) :
    openOverlapStrip n₂ c₂ wl = openOverlapStrip n₁ (⟪n₁, n₂⟫_ℝ * c₂) wl := by
  have hsq : ⟪n₁, n₂⟫_ℝ ^ 2 = 1 := by
    have h := lineDet_sq_add_inner_sq n₁ n₂; rw [hpar, hn₁, hn₂] at h; linarith
  have hsub : ‖n₂ - ⟪n₁, n₂⟫_ℝ • n₁‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm n₁ n₂]; linear_combination -hsq
  have hn₂_eq : n₂ = ⟪n₁, n₂⟫_ℝ • n₁ :=
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsub))
  have habs1 : |⟪n₁, n₂⟫_ℝ| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hsq, one_pow])
  ext p; rw [mem_openOverlapStrip_iff, mem_openOverlapStrip_iff,
    show |⟪n₂, p⟫_ℝ + c₂| = |⟪n₁, n₂⟫_ℝ * (⟪n₂, p⟫_ℝ + c₂)| by rw [abs_mul, habs1, one_mul],
    show ⟪n₁, n₂⟫_ℝ * (⟪n₂, p⟫_ℝ + c₂) = ⟪n₁, p⟫_ℝ + ⟪n₁, n₂⟫_ℝ * c₂ by
      nth_rw 2 [hn₂_eq]; rw [real_inner_smul_left]; linear_combination ⟪n₁, p⟫_ℝ * hsq]

/-- Distinct parallel or antiparallel placed seams (`lineDet (n s₁.1) (n s₂.1) = 0`) with unit
transverse normals have disjoint open overlap strips. -/
theorem IsFeasibleSeamDesign.disjoint_openOverlapStrip_of_parallel {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    {s₁ s₂ : Σ j : Fin m, Fin (numSeams j)} (hne : s₁ ≠ s₂) (hpar : lineDet (n s₁.1) (n s₂.1) = 0)
    (hunit₁ : ‖n s₁.1‖ = 1) (hunit₂ : ‖n s₂.1‖ = 1) :
    Disjoint (openOverlapStrip (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) wl)
      (openOverlapStrip (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) wl) := by
  rw [openOverlapStrip_eq_of_lineDet_eq_zero hunit₁ hunit₂ hpar]
  exact (disjoint_openOverlapStrip_iff hunit₁ _ _ wl).mpr (hfeas.2.1 s₁ s₂ hne hpar)

/-- Pairwise non-parallel placed seam triples in a feasible design with `0 < wl` have empty triple
open-overlap intersection. -/
theorem IsFeasibleSeamDesign.openOverlapStrip_triple_inter_eq_empty {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    (hwl : 0 < wl) {s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j)}
    (h12 : lineDet (n s₁.1) (n s₂.1) ≠ 0) (h23 : lineDet (n s₂.1) (n s₃.1) ≠ 0)
    (h31 : lineDet (n s₃.1) (n s₁.1) ≠ 0) :
    openOverlapStrip (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) wl ∩
      openOverlapStrip (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) wl ∩
      openOverlapStrip (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ)) wl = ∅ :=
  (openOverlapStrip_triple_inter_eq_empty_iff h12 h23 h31 _ _ _ hwl).mpr
    (hfeas.2.2.1 s₁ s₂ s₃ h12 h23 h31)

/-- Unified bundle triple-overlap soundness: in any feasible seam design with unit transverse
normals and `0 < wl`, every triple of pairwise distinct placed seams — whether parallel,
antiparallel, or non-parallel — has empty triple open-overlap intersection. -/
theorem IsFeasibleSeamDesign.openOverlapStrip_any_triple_eq_empty {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    (hunit : ∀ j : Fin m, ‖n j‖ = 1) (hwl : 0 < wl)
    {s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j)} (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h31 : s₃ ≠ s₁) :
    openOverlapStrip (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) wl ∩
      openOverlapStrip (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) wl ∩
      openOverlapStrip (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ)) wl = ∅ := by
  by_cases hd12 : lineDet (n s₁.1) (n s₂.1) = 0
  · rw [(hfeas.disjoint_openOverlapStrip_of_parallel h12 hd12 (hunit _) (hunit _)).inter_eq,
      empty_inter]
  · by_cases hd23 : lineDet (n s₂.1) (n s₃.1) = 0
    · rw [inter_assoc,
        (hfeas.disjoint_openOverlapStrip_of_parallel h23 hd23 (hunit _) (hunit _)).inter_eq,
        inter_empty]
    · by_cases hd31 : lineDet (n s₃.1) (n s₁.1) = 0
      · rw [inter_right_comm, inter_comm (openOverlapStrip (n s₁.1) _ wl),
          (hfeas.disjoint_openOverlapStrip_of_parallel h31 hd31 (hunit _) (hunit _)).inter_eq,
          empty_inter]
      · exact hfeas.openOverlapStrip_triple_inter_eq_empty hwl hd12 hd23 hd31

/-- Every placed seam centerline on a ply with orthonormal frame `(d_j, n_j)` avoids every
`stayOut r`. -/
theorem IsFeasibleSeamDesign.disjoint_seamLineParametric_stayOut {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {O d n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    {j : Fin m} (hd : ‖d j‖ = 1) (hdPerp : ‖n j‖ = 1) (horth : ⟪d j, n j⟫_ℝ = 0)
    (i : Fin (numSeams j)) (r : Fin sCount) :
    Disjoint (seamLineParametric (O j) (d j) (n j) (x j i.succ)) (stayOut r) := by
  rw [seamLineParametric_def]
  exact (disjoint_seamLine_iff_notMem_stayOutProj hd hdPerp horth (stayOut r) (x j i.succ)).mpr
    (hfeas.2.2.2.1 j i r)

private lemma ply_coord_lower_bound_aux {N : ℕ} (y : Fin (N + 1) → ℝ) (wMin : ℝ) (hy0 : y 0 = 0)
    (hgap : ∀ i : Fin N, wMin ≤ y i.succ - y i.castSucc) :
    ∀ k : ℕ, (hk : k < N + 1) → (k : ℝ) * wMin ≤ y ⟨k, hk⟩
  | 0, hk => by rw [show (⟨0, hk⟩ : Fin (N + 1)) = 0 from rfl, hy0, Nat.cast_zero, zero_mul]
  | k + 1, hk => by
      have ih := ply_coord_lower_bound_aux y wMin hy0 hgap k (by omega)
      have hg : wMin ≤ y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ := hgap ⟨k, by omega⟩; push_cast; linarith

private lemma ply_coord_upper_bound_aux {N : ℕ} (y : Fin (N + 1) → ℝ) (ws wl : ℝ) (hy0 : y 0 = 0)
    (hgap : ∀ i : Fin N, subPlyWidth (y i.castSucc) (y i.succ) wl ≤ ws) :
    ∀ k : ℕ, (hk : k < N + 1) → y ⟨k, hk⟩ ≤ (k : ℝ) * (ws - wl)
  | 0, hk => by rw [show (⟨0, hk⟩ : Fin (N + 1)) = 0 from rfl, hy0, Nat.cast_zero, zero_mul]
  | k + 1, hk => by
      have ih := ply_coord_upper_bound_aux y ws wl hy0 hgap k (by omega)
      have hg : y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ws - wl :=
        (subPlyWidth_le_iff _ _ wl ws).mp (hgap ⟨k, by omega⟩); push_cast; linarith

/-- Every feasible seam offset `x j i` satisfies `(i : ℝ) * wMin ≤ x j i`, `0 ≤ x j i`, and
`x j i ≤ (i : ℝ) * (ws - wl)`. -/
theorem IsFeasibleSeamDesign.coord_bounds {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    (j : Fin m) (i : Fin (numSeams j + 1)) :
    (i : ℝ) * wMin ≤ x j i ∧ 0 ≤ x j i ∧ x j i ≤ (i : ℝ) * (ws - wl) :=
  ⟨ply_coord_lower_bound_aux (x j) wMin (hfeas.2.2.2.2.2.2 j) (fun k ↦ (hfeas.1 j k).1)
      i.val i.isLt, hfeas.2.2.2.2.2.1 j i,
    ply_coord_upper_bound_aux (x j) ws wl (hfeas.2.2.2.2.2.2 j) (fun k ↦ (hfeas.1 j k).2)
      i.val i.isLt⟩

/-- When `wl ≤ ws`, every feasible seam offset `x j i` is bounded on ply `j` by
`(numSeams j : ℝ) * (ws - wl)`. -/
theorem IsFeasibleSeamDesign.coord_le_numSeams_mul {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    (hw : wl ≤ ws) (j : Fin m) (i : Fin (numSeams j + 1)) :
    x j i ≤ (numSeams j : ℝ) * (ws - wl) :=
  (hfeas.coord_bounds j i).2.2.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (sub_nonneg.mpr hw))

/-! ### Section 3: Polyhedral Stay-Out Feasibility, Compactness, and LP Decomposition -/

/-- Closed polyhedral relaxation of `IsFeasibleSeamDesign` for polygonal stay-out zones
`stayOutPoly`, excluding the open stay-out offset interior on every placed cut seam `x j i.succ`. -/
def IsPolyhedralStayOutFeasible {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : Prop :=
  (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
    subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
  (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
    |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
      seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
  (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
    lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
    repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
      (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
      (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
      (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
  (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉
    Set.Ioo (polyMinOffset (O j) (n j) (stayOutPoly r))
      (polyMaxOffset (O j) (n j) (stayOutPoly r))) ∧
  (∀ j (i : Fin (numSeams j)), SatisfiesPlyQuality (O j) (n j) (plyPoly j)
    xFlimMin xSmallMin (x j i.succ)) ∧
  (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0)

theorem isPolyhedralStayOutFeasible_def {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x ↔
      (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
        subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
      (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
        |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
      (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
        lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
        repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
          (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
          (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
          (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
      (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉
        Set.Ioo (polyMinOffset (O j) (n j) (stayOutPoly r))
          (polyMaxOffset (O j) (n j) (stayOutPoly r))) ∧
      (∀ j (i : Fin (numSeams j)), SatisfiesPlyQuality (O j) (n j) (plyPoly j)
        xFlimMin xSmallMin (x j i.succ)) ∧
      (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0) := by rfl

@[grind =] theorem isPolyhedralStayOutFeasible_iff {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} :
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x ↔
      (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
        subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) ∧
      (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 → wl ≤
        |⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)|) ∧
      (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
        lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
        repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl ≤ tripleSeamDist (n s₁.1)
          (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
          (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
          (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))) ∧
      (∀ j (i : Fin (numSeams j)) r, x j i.succ ∉
        Set.Ioo (polyMinOffset (O j) (n j) (stayOutPoly r))
          (polyMaxOffset (O j) (n j) (stayOutPoly r))) ∧
      (∀ j (i : Fin (numSeams j)), SatisfiesPlyQuality (O j) (n j) (plyPoly j)
        xFlimMin xSmallMin (x j i.succ)) ∧
      (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0) := isPolyhedralStayOutFeasible_def _ _ _ _ _ _ _ _ _ _

/-- Every feasible design avoiding `(stayOutPoly r).hull ℝ` satisfies `IsPolyhedralStayOutFeasible`.
-/
theorem IsFeasibleSeamDesign.isPolyhedralStayOutFeasible {m sCount : ℕ}
    {vCount numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly (fun r ↦ (stayOutPoly r).hull ℝ)
      ws wl wMin xFlimMin xSmallMin x) :
    IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x := by
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun j i r hmem ↦ ?_, hfeas.2.2.2.2⟩
  have hnot := hfeas.2.2.2.1 j i r; rw [stayOutProj_hull_eq_Icc] at hnot
  exact hnot (Set.Ioo_subset_Icc_self hmem)

/-- Feasible design set for `IsPolyhedralStayOutFeasible`. -/
def polyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) : Set (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :=
  {x | IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x}

theorem polyhedralFeasibleSet_def {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin =
      {x | IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin x} := by rfl

@[simp, grind =] theorem mem_polyhedralFeasibleSet_iff {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} :
    x ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin ↔
      IsPolyhedralStayOutFeasible O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin x := by rfl

/-- Every point `x ∈ polyhedralFeasibleSet` satisfies `(i : ℝ) * wMin ≤ x j i`, `0 ≤ x j i`, and
`x j i ≤ (i : ℝ) * (ws - wl)`. -/
theorem polyhedralFeasibleSet_coord_bounds {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hx : x ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin)
    (j : Fin m) (i : Fin (numSeams j + 1)) :
    (i : ℝ) * wMin ≤ x j i ∧ 0 ≤ x j i ∧ x j i ≤ (i : ℝ) * (ws - wl) := by
  rw [mem_polyhedralFeasibleSet_iff] at hx
  exact ⟨ply_coord_lower_bound_aux (x j) wMin (hx.2.2.2.2.2.2 j) (fun k ↦ (hx.1 j k).1)
      i.val i.isLt, hx.2.2.2.2.2.1 j i,
    ply_coord_upper_bound_aux (x j) ws wl (hx.2.2.2.2.2.2 j) (fun k ↦ (hx.1 j k).2)
      i.val i.isLt⟩

/-- Finite boolean sign-choice configuration selecting one linear half-space branch for every
disjunctive placed-seam constraint. -/
@[ext] structure SeamBranchChoice (m sCount : ℕ) (vCount numSeams : Fin m → ℕ) where
  /-- Sign choice for parallel/antiparallel placed-seam separation constraints. -/
  parSign : (Σ j : Fin m, Fin (numSeams j)) → (Σ j : Fin m, Fin (numSeams j)) → Bool
  /-- Sign choice for non-parallel placed-seam triple-overlap constraints. -/
  tripleSign : (Σ j : Fin m, Fin (numSeams j)) → (Σ j : Fin m, Fin (numSeams j)) →
    (Σ j : Fin m, Fin (numSeams j)) → Bool
  /-- Side choice (`true` = below `polyMinOffset`, `false` = above `polyMaxOffset`) for stay-outs.
  -/
  stayOutSide : ∀ j : Fin m, Fin (numSeams j) → Fin sCount → Bool
  /-- Sign choice for flimsy-vertex clearance constraints on placed seams. -/
  flimsySide : ∀ j : Fin m, Fin (numSeams j) → Fin (vCount j) → Bool
  /-- Sign choice for small-vertex clearance constraints on placed seams. -/
  smallSide : ∀ j : Fin m, Fin (numSeams j) → Fin (vCount j) → Bool

/-- There are only finitely many disjunctive sign-choice branches `SeamBranchChoice`. -/
instance instFiniteSeamBranchChoice (m sCount : ℕ) (vCount numSeams : Fin m → ℕ) :
    Finite (SeamBranchChoice m sCount vCount numSeams) := by
  refine Finite.of_injective (fun σ ↦ (σ.parSign, σ.tripleSign, σ.stayOutSide, σ.flimsySide,
    σ.smallSide)) fun a b h ↦ ?_
  simp only [Prod.mk.injEq] at h; exact SeamBranchChoice.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Linear polyhedral subdomain associated to a disjunctive sign-choice `σ`. -/
def branchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    Set (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :=
  {x | (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
      x j i.succ - x j i.castSucc ≤ ws - wl) ∧
    (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 →
      let u := ⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
        seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)
      if σ.parSign s₁ s₂ then wl ≤ u else wl ≤ -u) ∧
    (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
      lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
      let u := signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
        (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
        (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))
      let dmin := repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl
      if σ.tripleSign s₁ s₂ s₃ then dmin ≤ u else dmin ≤ -u) ∧
    (∀ j (i : Fin (numSeams j)) r, if σ.stayOutSide j i r then
      x j i.succ ≤ polyMinOffset (O j) (n j) (stayOutPoly r)
      else polyMaxOffset (O j) (n j) (stayOutPoly r) ≤ x j i.succ) ∧
    (∀ j (i : Fin (numSeams j)), ∀ k ∈ flimsySubPlyVertices (plyPoly j) (n j),
      if σ.flimsySide j i k then xFlimMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
      else xFlimMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
    (∀ j (i : Fin (numSeams j)), ∀ k ∈ smallSubPlyVertices (plyPoly j) (n j),
      if σ.smallSide j i k then xSmallMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
      else xSmallMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
    (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0)}

theorem branchSubdomain_def {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ =
      {x | (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
          x j i.succ - x j i.castSucc ≤ ws - wl) ∧
        (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 →
          let u := ⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
            seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)
          if σ.parSign s₁ s₂ then wl ≤ u else wl ≤ -u) ∧
        (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
          lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
          let u := signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
            (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
            (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))
          let dmin := repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl
          if σ.tripleSign s₁ s₂ s₃ then dmin ≤ u else dmin ≤ -u) ∧
        (∀ j (i : Fin (numSeams j)) r, if σ.stayOutSide j i r then
            x j i.succ ≤ polyMinOffset (O j) (n j) (stayOutPoly r)
          else polyMaxOffset (O j) (n j) (stayOutPoly r) ≤ x j i.succ) ∧
        (∀ j (i : Fin (numSeams j)), ∀ k ∈ flimsySubPlyVertices (plyPoly j) (n j),
          if σ.flimsySide j i k then xFlimMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
          else xFlimMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
        (∀ j (i : Fin (numSeams j)), ∀ k ∈ smallSubPlyVertices (plyPoly j) (n j),
          if σ.smallSide j i k then xSmallMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
          else xSmallMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
        (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0)} := by rfl

@[simp, grind =] theorem mem_branchSubdomain_iff {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {ws wl wMin xFlimMin xSmallMin : ℝ} {σ : SeamBranchChoice m sCount vCount numSeams}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} :
    x ∈ branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ ↔
      (∀ j (i : Fin (numSeams j)), wMin ≤ x j i.succ - x j i.castSucc ∧
        x j i.succ - x j i.castSucc ≤ ws - wl) ∧
      (∀ s₁ s₂ : Σ j : Fin m, Fin (numSeams j), s₁ ≠ s₂ → lineDet (n s₁.1) (n s₂.1) = 0 →
        let u := ⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)
        if σ.parSign s₁ s₂ then wl ≤ u else wl ≤ -u) ∧
      (∀ s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j), lineDet (n s₁.1) (n s₂.1) ≠ 0 →
        lineDet (n s₂.1) (n s₃.1) ≠ 0 → lineDet (n s₃.1) (n s₁.1) ≠ 0 →
        let u := signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
          (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
          (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ))
        let dmin := repairedTripleMinDist (n s₁.1) (n s₂.1) (n s₃.1) wl
        if σ.tripleSign s₁ s₂ s₃ then dmin ≤ u else dmin ≤ -u) ∧
      (∀ j (i : Fin (numSeams j)) r, if σ.stayOutSide j i r then
        x j i.succ ≤ polyMinOffset (O j) (n j) (stayOutPoly r)
        else polyMaxOffset (O j) (n j) (stayOutPoly r) ≤ x j i.succ) ∧
      (∀ j (i : Fin (numSeams j)), ∀ k ∈ flimsySubPlyVertices (plyPoly j) (n j),
        if σ.flimsySide j i k then xFlimMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
        else xFlimMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
      (∀ j (i : Fin (numSeams j)), ∀ k ∈ smallSubPlyVertices (plyPoly j) (n j),
        if σ.smallSide j i k then xSmallMin ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ
        else xSmallMin ≤ -(x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)) ∧
      (∀ j i, 0 ≤ x j i) ∧ (∀ j, x j 0 = 0) := by rfl

private lemma abs_ge_of_signed_branch {c u : ℝ} {b : Bool} (h : if b then c ≤ u else c ≤ -u) :
    c ≤ |u| := by cases b <;> [exact le_abs.mpr (Or.inr h); exact le_abs.mpr (Or.inl h)]

/-- Every branch subdomain `branchSubdomain ... σ` is contained in `polyhedralFeasibleSet`. -/
theorem branchSubdomain_subset_polyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ ⊆
      polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin := by
  intro x hx; rw [mem_branchSubdomain_iff] at hx
  rcases hx with ⟨hwidth, hpar, htrip, hstay, hflim, hsmall, hnonneg, hzero⟩
  rw [mem_polyhedralFeasibleSet_iff, isPolyhedralStayOutFeasible_iff]
  refine ⟨fun j i ↦ ⟨(hwidth j i).1, (subPlyWidth_le_iff _ _ wl ws).mpr (hwidth j i).2⟩,
    fun s₁ s₂ hne hp ↦ abs_ge_of_signed_branch (hpar s₁ s₂ hne hp),
    fun s₁ s₂ s₃ h12 h23 h31 ↦ ?_, fun j i r ↦ ?_, fun j i ↦ ?_, hnonneg, hzero⟩
  · rw [tripleSeamDist_def]; exact abs_ge_of_signed_branch (htrip s₁ s₂ s₃ h12 h23 h31)
  · rw [notMem_Ioo_polyOffset_iff]; have hs := hstay j i r
    cases hside : σ.stayOutSide j i r <;> simp only [hside, ↓reduceIte, Bool.false_eq_true] at hs
      <;> [exact Or.inr hs; exact Or.inl hs]
  · rw [satisfiesPlyQuality_iff]
    exact ⟨fun k hk ↦ abs_ge_of_signed_branch (hflim j i k hk),
      fun k hk ↦ abs_ge_of_signed_branch (hsmall j i k hk)⟩

private lemma signed_branch_of_abs {c u : ℝ} (h : c ≤ |u|) :
    if decide (0 ≤ u) then c ≤ u else c ≤ -u := by
  split_ifs with hp <;> simp only [decide_eq_true_eq] at hp <;>
    [rwa [← abs_of_nonneg hp]; rwa [← abs_of_nonpos (le_of_not_ge hp)]]

/-- Exact union identity: `polyhedralFeasibleSet` equals the union of `branchSubdomain ... σ`
over the finite branch type `SeamBranchChoice`. -/
theorem iUnion_branchSubdomain_eq_polyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    (⋃ σ : SeamBranchChoice m sCount vCount numSeams,
      branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ) =
      polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin := by
  classical
  refine Subset.antisymm (iUnion_subset fun σ ↦ branchSubdomain_subset_polyhedralFeasibleSet
    numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ) fun x hx ↦ ?_
  rw [mem_polyhedralFeasibleSet_iff, isPolyhedralStayOutFeasible_iff] at hx
  rcases hx with ⟨hwidth, hpar, htrip, hstay, hqual, hnonneg, hzero⟩
  let σ : SeamBranchChoice m sCount vCount numSeams :=
    { parSign := fun s₁ s₂ ↦ decide (0 ≤
        ⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
          seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
      tripleSign := fun s₁ s₂ s₃ ↦ decide (0 ≤ signedTripleEval (n s₁.1)
        (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) (n s₂.1)
        (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ)) (n s₃.1)
        (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ)))
      stayOutSide := fun j i r ↦ decide (x j i.succ ≤ polyMinOffset (O j) (n j) (stayOutPoly r))
      flimsySide := fun j i k ↦ decide (0 ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ)
      smallSide := fun j i k ↦ decide (0 ≤ x j i.succ - ⟪plyPoly j k - O j, n j⟫_ℝ) }
  refine mem_iUnion.mpr ⟨σ, ?_⟩; rw [mem_branchSubdomain_iff]
  refine ⟨fun j i ↦ ⟨(hwidth j i).1, (subPlyWidth_le_iff _ _ wl ws).mp (hwidth j i).2⟩,
    fun s₁ s₂ hne hp ↦ signed_branch_of_abs (hpar s₁ s₂ hne hp),
    fun s₁ s₂ s₃ h12 h23 h31 ↦
      signed_branch_of_abs (by simpa [tripleSeamDist_def] using htrip s₁ s₂ s₃ h12 h23 h31),
    fun j i r ↦ ?_,
    fun j i k hk ↦ signed_branch_of_abs ((satisfiesPlyQuality_iff.mp (hqual j i)).1 k hk),
    fun j i k hk ↦ signed_branch_of_abs ((satisfiesPlyQuality_iff.mp (hqual j i)).2 k hk),
    hnonneg, hzero⟩
  have hso := (notMem_Ioo_polyOffset_iff _ _ _ _).mp (hstay j i r); dsimp only [σ]
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> [exact h; exact hso.resolve_left h]

private lemma isClosed_and {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (h1 : IsClosed {x : X | P x}) (h2 : IsClosed {x : X | Q x}) :
    IsClosed {x : X | P x ∧ Q x} := h1.inter h2
private lemma convex_and {X : Type*} [AddCommGroup X] [Module ℝ X] {P Q : X → Prop}
    (h1 : Convex ℝ {x : X | P x}) (h2 : Convex ℝ {x : X | Q x}) :
    Convex ℝ {x : X | P x ∧ Q x} := h1.inter h2
private lemma isClosed_forall {X ι : Type*} [TopologicalSpace X] {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x : X | P i x}) : IsClosed {x : X | ∀ i, P i x} := by
  rw [show {x : X | ∀ i, P i x} = ⋂ i, {x : X | P i x} by ext; simp]; exact isClosed_iInter h
private lemma convex_forall {X ι : Type*} [AddCommGroup X] [Module ℝ X] {P : ι → X → Prop}
    (h : ∀ i, Convex ℝ {x : X | P i x}) : Convex ℝ {x : X | ∀ i, P i x} := by
  rw [show {x : X | ∀ i, P i x} = ⋂ i, {x : X | P i x} by ext; simp]; exact convex_iInter h
private lemma isClosed_imp {X : Type*} [TopologicalSpace X] {Q : Prop} {P : X → Prop}
    (h : Q → IsClosed {x : X | P x}) : IsClosed {x : X | Q → P x} := by
  by_cases hq : Q <;> [convert h hq using 1; convert isClosed_univ using 1] <;> ext <;> simp [hq]
private lemma convex_imp {X : Type*} [AddCommGroup X] [Module ℝ X] {Q : Prop} {P : X → Prop}
    (h : Q → Convex ℝ {x : X | P x}) : Convex ℝ {x : X | Q → P x} := by
  by_cases hq : Q <;> [convert h hq using 1; convert convex_univ using 1] <;> ext <;> simp [hq]
private lemma isClosed_signedHalfSpace {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (c : ℝ) (b : Bool) : IsClosed {x : X | if b then c ≤ f x else c ≤ -f x} :=
  by cases b <;> [exact isClosed_le continuous_const hf.neg; exact isClosed_le continuous_const hf]
private lemma isClosed_intervalHalfSpace {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (a b : ℝ) (side : Bool) :
    IsClosed {x : X | if side then f x ≤ a else b ≤ f x} := by
  cases side <;> [exact isClosed_le continuous_const hf; exact isClosed_le hf continuous_const]

private lemma convex_signedHalfSpace {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}
    (haff : ∀ (a b : ℝ) (x y : X), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    (c : ℝ) (sign : Bool) : Convex ℝ {x : X | if sign then c ≤ f x else c ≤ -f x} := by
  intro x hx y hy a b ha hb hab
  change if sign then c ≤ f (a • x + b • y) else c ≤ -f (a • x + b • y)
  change (if sign then c ≤ f x else c ≤ -f x) at hx
  change (if sign then c ≤ f y else c ≤ -f y) at hy; rw [haff a b x y hab]
  cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] at hx hy ⊢ <;>
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      show a * c + b * c = c by linear_combination c * hab]

private lemma convex_intervalHalfSpace {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}
    (haff : ∀ (r s : ℝ) (x y : X), r + s = 1 → f (r • x + s • y) = r * f x + s * f y)
    (a b : ℝ) (side : Bool) : Convex ℝ {x : X | if side then f x ≤ a else b ≤ f x} := by
  intro x hx y hy r s hr hs hrs
  change if side then f (r • x + s • y) ≤ a else b ≤ f (r • x + s • y)
  change (if side then f x ≤ a else b ≤ f x) at hx
  change (if side then f y ≤ a else b ≤ f y) at hy; rw [haff r s x y hrs]
  cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hx hy ⊢ <;>
    linarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy hs,
      show r * b + s * b = b by linear_combination b * hrs,
      show r * a + s * a = a by linear_combination a * hrs]

private lemma convex_setOf_le_const {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → ℝ)
    (haff : ∀ (a b : ℝ) (x y : X), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    (c : ℝ) : Convex ℝ {x : X | c ≤ f x} := by simpa using convex_signedHalfSpace haff c true
private lemma convex_setOf_ge_const {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → ℝ)
    (haff : ∀ (a b : ℝ) (x y : X), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    (c : ℝ) : Convex ℝ {x : X | f x ≤ c} := by simpa using convex_intervalHalfSpace haff c 0 true
private lemma convex_setOf_eq_const {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → ℝ)
    (haff : ∀ (a b : ℝ) (x y : X), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    (c : ℝ) : Convex ℝ {x : X | f x = c} := by
  intro x hx y hy a b _ _ hab; change f (a • x + b • y) = c; change f x = c at hx
  change f y = c at hy; rw [haff a b x y hab, hx, hy]; linear_combination c * hab
private lemma continuous_evalCoord {m : ℕ} {numSeams : Fin m → ℕ} (j : Fin m)
    (i : Fin (numSeams j + 1)) : Continuous (fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦ x j i)
  := (continuous_apply i).comp (continuous_apply j)
private lemma continuous_parSeamDiff {m : ℕ} {numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : Σ j : Fin m, Fin (numSeams j)) :
    Continuous fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦
      ⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
        seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ) := by
  simp only [seamLineConst_def]
  exact (continuous_const.mul (continuous_const.sub (continuous_evalCoord s₂.1 s₂.2.succ))).sub
    (continuous_const.sub (continuous_evalCoord s₁.1 s₁.2.succ))
private lemma affine_parSeamDiff {m : ℕ} {numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : Σ j : Fin m, Fin (numSeams j))
    (a b : ℝ) (x y : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (hab : a + b = 1) :
    (⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) ((a • x + b • y) s₂.1 s₂.2.succ) -
        seamLineConst (O s₁.1) (n s₁.1) ((a • x + b • y) s₁.1 s₁.2.succ)) =
      a * (⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ) -
        seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ)) +
      b * (⟪n s₁.1, n s₂.1⟫_ℝ * seamLineConst (O s₂.1) (n s₂.1) (y s₂.1 s₂.2.succ) -
        seamLineConst (O s₁.1) (n s₁.1) (y s₁.1 s₁.2.succ)) := by
  simp only [seamLineConst_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (⟪n s₁.1, O s₁.1⟫_ℝ - ⟪n s₁.1, n s₂.1⟫_ℝ * ⟪n s₂.1, O s₂.1⟫_ℝ) * hab.symm
private lemma continuous_tripleSeamEval {m : ℕ} {numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j)) :
    Continuous fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦
      signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
        (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ))
        (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ)) := by
  simp only [signedTripleEval_eq_linear_comb, seamLineConst_def]
  exact ((continuous_const.mul (continuous_const.sub (continuous_evalCoord s₁.1 s₁.2.succ))).add
    (continuous_const.mul (continuous_const.sub (continuous_evalCoord s₂.1 s₂.2.succ)))).add
    (continuous_const.sub (continuous_evalCoord s₃.1 s₃.2.succ))
private lemma affine_tripleSeamEval {m : ℕ} {numSeams : Fin m → ℕ}
    (O n : Fin m → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ s₃ : Σ j : Fin m, Fin (numSeams j))
    (a b : ℝ) (x y : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (hab : a + b = 1) :
    signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) ((a • x + b • y) s₁.1 s₁.2.succ))
        (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) ((a • x + b • y) s₂.1 s₂.2.succ))
        (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) ((a • x + b • y) s₃.1 s₃.2.succ)) =
      a * signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (x s₁.1 s₁.2.succ))
        (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (x s₂.1 s₂.2.succ))
        (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) (x s₃.1 s₃.2.succ)) +
      b * signedTripleEval (n s₁.1) (seamLineConst (O s₁.1) (n s₁.1) (y s₁.1 s₁.2.succ))
        (n s₂.1) (seamLineConst (O s₂.1) (n s₂.1) (y s₂.1 s₂.2.succ))
        (n s₃.1) (seamLineConst (O s₃.1) (n s₃.1) (y s₃.1 s₃.2.succ)) := by
  simp only [signedTripleEval_eq_linear_comb, seamLineConst_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (-(lineDet (n s₂.1) (n s₃.1) / lineDet (n s₁.1) (n s₂.1)) *
    ⟪n s₁.1, O s₁.1⟫_ℝ - (lineDet (n s₃.1) (n s₁.1) / lineDet (n s₁.1) (n s₂.1)) *
    ⟪n s₂.1, O s₂.1⟫_ℝ - ⟪n s₃.1, O s₃.1⟫_ℝ) * hab.symm

/-- Every linear branch subdomain `branchSubdomain ... σ` is topologically closed. -/
theorem isClosed_branchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsClosed (branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ) :=
  by rw [branchSubdomain_def]
     refine isClosed_and (isClosed_forall fun j ↦ isClosed_forall fun (i : Fin (numSeams j)) ↦
       isClosed_and (isClosed_le continuous_const ((continuous_evalCoord j i.succ).sub
         (continuous_evalCoord j i.castSucc))) (isClosed_le ((continuous_evalCoord j i.succ).sub
         (continuous_evalCoord j i.castSucc)) continuous_const)) (isClosed_and ?_ (isClosed_and ?_
       (isClosed_and ?_ (isClosed_and ?_ (isClosed_and ?_ (isClosed_and ?_ ?_))))))
     · exact isClosed_forall fun s₁ ↦ isClosed_forall fun s₂ ↦ isClosed_imp fun _ ↦ isClosed_imp
         fun _ ↦ isClosed_signedHalfSpace (continuous_parSeamDiff O n s₁ s₂) wl (σ.parSign s₁ s₂)
     · exact isClosed_forall fun s₁ ↦ isClosed_forall fun s₂ ↦ isClosed_forall fun s₃ ↦
         isClosed_imp fun _ ↦ isClosed_imp fun _ ↦ isClosed_imp fun _ ↦ isClosed_signedHalfSpace
           (continuous_tripleSeamEval O n s₁ s₂ s₃) _ (σ.tripleSign s₁ s₂ s₃)
     · exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_forall fun r ↦
         isClosed_intervalHalfSpace (continuous_evalCoord j i.succ) _ _ (σ.stayOutSide j i r)
     · exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_forall fun k ↦ isClosed_imp
         fun _ ↦ isClosed_signedHalfSpace ((continuous_evalCoord j i.succ).sub continuous_const)
           xFlimMin (σ.flimsySide j i k)
     · exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_forall fun k ↦ isClosed_imp
         fun _ ↦ isClosed_signedHalfSpace ((continuous_evalCoord j i.succ).sub continuous_const)
           xSmallMin (σ.smallSide j i k)
     · exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_le continuous_const
         (continuous_evalCoord j i)
     · exact isClosed_forall fun j ↦ isClosed_eq (continuous_evalCoord j 0) continuous_const

/-- Every linear branch subdomain `branchSubdomain ... σ` is convex over `ℝ`. -/
theorem convex_branchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    Convex ℝ (branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ) :=
  by rw [branchSubdomain_def]
     have hsubAff (j : Fin m) (i : Fin (numSeams j)) (a b : ℝ) (x y : ∀ j : Fin m,
         Fin (numSeams j + 1) → ℝ) (_ : a + b = 1) : ((a • x + b • y) j i.succ -
           (a • x + b • y) j i.castSucc) = a * (x j i.succ - x j i.castSucc) +
           b * (y j i.succ - y j i.castSucc) := by
       simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
     have hcoordAff (j : Fin m) (i : Fin (numSeams j + 1)) (a b : ℝ) (x y : ∀ j : Fin m,
         Fin (numSeams j + 1) → ℝ) (_ : a + b = 1) :
         (a • x + b • y) j i = a * x j i + b * y j i := by
       simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
     have hvtxAff (j : Fin m) (i : Fin (numSeams j + 1)) (c a b : ℝ) (x y : ∀ j : Fin m,
         Fin (numSeams j + 1) → ℝ) (hab : a + b = 1) :
         ((a • x + b • y) j i - c) = a * (x j i - c) + b * (y j i - c) := by
       simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -c * hab.symm
     refine convex_and (convex_forall fun j ↦ convex_forall fun (i : Fin (numSeams j)) ↦
       convex_and (convex_setOf_le_const (fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦
           x j i.succ - x j i.castSucc) (hsubAff j i) wMin)
         (convex_setOf_ge_const (fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦
           x j i.succ - x j i.castSucc) (hsubAff j i) (ws - wl))) (convex_and ?_ (convex_and ?_
       (convex_and ?_ (convex_and ?_ (convex_and ?_ (convex_and ?_ ?_))))))
     · exact convex_forall fun s₁ ↦ convex_forall fun s₂ ↦ convex_imp fun _ ↦ convex_imp fun _ ↦
         convex_signedHalfSpace (affine_parSeamDiff O n s₁ s₂) wl (σ.parSign s₁ s₂)
     · exact convex_forall fun s₁ ↦ convex_forall fun s₂ ↦ convex_forall fun s₃ ↦
         convex_imp fun _ ↦ convex_imp fun _ ↦ convex_imp fun _ ↦
           convex_signedHalfSpace (affine_tripleSeamEval O n s₁ s₂ s₃) _ (σ.tripleSign s₁ s₂ s₃)
     · exact convex_forall fun j ↦ convex_forall fun i ↦ convex_forall fun r ↦
         convex_intervalHalfSpace (hcoordAff j i.succ) _ _ (σ.stayOutSide j i r)
     · exact convex_forall fun j ↦ convex_forall fun i ↦ convex_forall fun k ↦ convex_imp fun _ ↦
         convex_signedHalfSpace (hvtxAff j i.succ _) xFlimMin (σ.flimsySide j i k)
     · exact convex_forall fun j ↦ convex_forall fun i ↦ convex_forall fun k ↦ convex_imp fun _ ↦
         convex_signedHalfSpace (hvtxAff j i.succ _) xSmallMin (σ.smallSide j i k)
     · exact convex_forall fun j ↦ convex_forall fun i ↦ convex_setOf_le_const
         (fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦ x j i) (hcoordAff j i) 0
     · exact convex_forall fun j ↦ convex_setOf_eq_const
         (fun x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ ↦ x j 0) (hcoordAff j 0) 0

/-- `polyhedralFeasibleSet` is topologically closed as a finite union of closed linear subdomains.
-/
theorem isClosed_polyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    IsClosed (polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin) := by
  rw [← iUnion_branchSubdomain_eq_polyhedralFeasibleSet]
  exact isClosed_iUnion_of_finite (isClosed_branchSubdomain numSeams O n plyPoly stayOutPoly ws wl
    wMin xFlimMin xSmallMin)

/-- `polyhedralFeasibleSet` is compact in the product topology on seam offsets. -/
theorem isCompact_polyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) :
    IsCompact (polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin) := by
  have hbox : IsCompact (Set.univ.pi fun j : Fin m ↦ Set.univ.pi fun i : Fin (numSeams j + 1) ↦
      Set.Icc (0 : ℝ) ((i : ℝ) * (ws - wl))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly
    ws wl wMin xFlimMin xSmallMin) fun x hx j _ i _ ↦
    ⟨(polyhedralFeasibleSet_coord_bounds hx j i).2.1,
      (polyhedralFeasibleSet_coord_bounds hx j i).2.2⟩

/-- Every linear branch subdomain `branchSubdomain ... σ` is compact. -/
theorem isCompact_branchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsCompact (branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ) :=
  (isCompact_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
    xFlimMin xSmallMin).of_isClosed_subset
    (isClosed_branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ)
    (branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin σ)

/-- Every nonempty convex polyhedral branch subdomain attains its minimum of
`endpointCoverageObjective`. -/
theorem exists_isLeast_endpointCoverageObjective_on_branch {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (σ : SeamBranchChoice m sCount vCount numSeams)
    (hne : (branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin
      xFlimMin xSmallMin σ).Nonempty) :
    ∃ xBranch ∈ branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin xFlimMin xSmallMin σ,
      IsLeast (endpointCoverageObjective '' branchSubdomain numSeams O n plyPoly stayOutPoly
        ws wl wMin xFlimMin xSmallMin σ) (endpointCoverageObjective xBranch) := by
  obtain ⟨_, ⟨xBranch, hx, rfl⟩, hy⟩ := ((isCompact_branchSubdomain numSeams O n plyPoly stayOutPoly
    ws wl wMin xFlimMin xSmallMin σ).image (continuous_endpointCoverageObjective m
      numSeams)).exists_isLeast (hne.image _)
  exact ⟨xBranch, hx, ⟨mem_image_of_mem _ hx, hy⟩⟩

/-- Global attainment and polyhedral LP decomposition: if `polyhedralFeasibleSet` is nonempty,
there exist a branch `σ*` and a design `x* ∈ branchSubdomain ... σ*` minimizing
`endpointCoverageObjective` simultaneously over `polyhedralFeasibleSet` and over the convex
polyhedral linear program `branchSubdomain ... σ*`. -/
theorem exists_branch_isLeast_endpointCoverageObjective {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (ws wl wMin xFlimMin xSmallMin : ℝ) (hne : (polyhedralFeasibleSet numSeams O n plyPoly
      stayOutPoly ws wl wMin xFlimMin xSmallMin).Nonempty) :
    ∃ σStar : SeamBranchChoice m sCount vCount numSeams,
      ∃ xStar ∈ branchSubdomain numSeams O n plyPoly stayOutPoly ws wl wMin
          xFlimMin xSmallMin σStar,
        IsLeast (endpointCoverageObjective '' polyhedralFeasibleSet numSeams O n plyPoly
          stayOutPoly ws wl wMin xFlimMin xSmallMin) (endpointCoverageObjective xStar) ∧
        IsLeast (endpointCoverageObjective '' branchSubdomain numSeams O n plyPoly stayOutPoly
          ws wl wMin xFlimMin xSmallMin σStar) (endpointCoverageObjective xStar) := by
  obtain ⟨_, ⟨xStar, hx_mem, rfl⟩, hy_le⟩ := ((isCompact_polyhedralFeasibleSet numSeams O n plyPoly
    stayOutPoly ws wl wMin xFlimMin xSmallMin).image (continuous_endpointCoverageObjective m
      numSeams)).exists_isLeast (hne.image _)
  obtain ⟨σStar, hx_branch⟩ := mem_iUnion.mp (show xStar ∈ ⋃ σ, branchSubdomain numSeams O n plyPoly
    stayOutPoly ws wl wMin xFlimMin xSmallMin σ by
    rwa [iUnion_branchSubdomain_eq_polyhedralFeasibleSet])
  refine ⟨σStar, xStar, hx_branch, ⟨mem_image_of_mem _ hx_mem, hy_le⟩,
    ⟨mem_image_of_mem _ hx_branch, fun z ⟨w, hw_branch, hzw⟩ ↦ hzw ▸ hy_le (mem_image_of_mem _
      (branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly ws wl wMin
        xFlimMin xSmallMin σStar hw_branch))⟩⟩

/-! ### Section 4: Sequential Seam Insertion Termination and Beam Search Exactness -/

/-- Finite termination bound for sequential seam insertion on a single ply. -/
theorem alg1_termination_bound_ply {vCount numSeams : ℕ} [NeZero vCount]
    (O dPerp : EuclideanSpace ℝ (Fin 2)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) vCount)
    {wMin : ℝ} (hwMin : 0 < wMin) {y : Fin (numSeams + 1) → ℝ} (hy0 : y 0 = 0)
    (hgap : ∀ i : Fin numSeams, wMin ≤ y i.succ - y i.castSucc)
    (hinside : ∀ i : Fin numSeams, y i.castSucc ≤ polyMaxOffset O dPerp poly)
    (hmax : 0 ≤ polyMaxOffset O dPerp poly) :
    numSeams ≤ ⌊polyMaxOffset O dPerp poly / wMin⌋₊ + 1 := by
  cases numSeams with
  | zero => exact Nat.zero_le _
  | succ k =>
      have hlow := ply_coord_lower_bound_aux y wMin hy0 hgap k (by omega)
      have hlast_in : y ⟨k, by omega⟩ ≤ polyMaxOffset O dPerp poly := hinside (Fin.last k)
      have hfloor := (Nat.le_floor_iff (div_nonneg hmax hwMin.le)).mpr
        ((le_div_iff₀ hwMin).mpr (hlow.trans hlast_in))
      omega

/-- Corollary for any ply `j` of a feasible seam design: `numSeams j ≤
⌊polyMaxOffset (O j) (n j) (plyPoly j) / wMin⌋₊ + 1`. -/
theorem IsFeasibleSeamDesign.numSeams_le {m sCount : ℕ} {vCount numSeams : Fin m → ℕ}
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j : Fin m, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOut : Fin sCount → Set (EuclideanSpace ℝ (Fin 2))} {ws wl wMin xFlimMin xSmallMin : ℝ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hfeas : IsFeasibleSeamDesign O n plyPoly stayOut ws wl wMin xFlimMin xSmallMin x)
    (j : Fin m) [NeZero (vCount j)] (hwMin : 0 < wMin)
    (hinside : ∀ i : Fin (numSeams j), x j i.castSucc ≤ polyMaxOffset (O j) (n j) (plyPoly j))
    (hmax : 0 ≤ polyMaxOffset (O j) (n j) (plyPoly j)) :
    numSeams j ≤ ⌊polyMaxOffset (O j) (n j) (plyPoly j) / wMin⌋₊ + 1 :=
  alg1_termination_bound_ply (O j) (n j) (plyPoly j) hwMin (hfeas.2.2.2.2.2.2 j)
    (fun i ↦ (hfeas.1 j i).1) hinside hmax

/-- Exhaustive breadth-first frontier at generation `k` from root `s₀` under `children`. -/
def exhaustiveFrontier {α : Type*} [DecidableEq α] (children : α → Finset α)
    (s₀ : α) : ℕ → Finset α
  | 0 => {s₀}
  | k + 1 => (exhaustiveFrontier children s₀ k).biUnion children

@[simp, grind =] theorem exhaustiveFrontier_zero {α : Type*} [DecidableEq α]
    (children : α → Finset α) (s₀ : α) : exhaustiveFrontier children s₀ 0 = {s₀} := by rfl
@[simp, grind =] theorem exhaustiveFrontier_succ {α : Type*} [DecidableEq α]
    (children : α → Finset α) (s₀ : α) (k : ℕ) :
    exhaustiveFrontier children s₀ (k + 1) = (exhaustiveFrontier children s₀ k).biUnion children :=
  by rfl

/-- Beam-search frontier at generation `k` from root `s₀` applying `selectTop` at each step. -/
def beamFrontier {α : Type*} [DecidableEq α] (children : α → Finset α)
    (selectTop : Finset α → Finset α) (s₀ : α) : ℕ → Finset α
  | 0 => {s₀}
  | k + 1 => selectTop ((beamFrontier children selectTop s₀ k).biUnion children)

@[simp, grind =] theorem beamFrontier_zero {α : Type*} [DecidableEq α]
    (children : α → Finset α) (selectTop : Finset α → Finset α) (s₀ : α) :
    beamFrontier children selectTop s₀ 0 = {s₀} := by rfl
@[simp, grind =] theorem beamFrontier_succ {α : Type*} [DecidableEq α]
    (children : α → Finset α) (selectTop : Finset α → Finset α) (s₀ : α) (k : ℕ) :
    beamFrontier children selectTop s₀ (k + 1) =
      selectTop ((beamFrontier children selectTop s₀ k).biUnion children) := by rfl

/-- Cost-first total linear order with deterministic tie-breaking on `[LinearOrder α]`. -/
def beamLe {α : Type*} [LinearOrder α] (cost : α → ℝ) (a b : α) : Prop :=
  cost a < cost b ∨ (cost a = cost b ∧ a ≤ b)

theorem beamLe_def {α : Type*} [LinearOrder α] (cost : α → ℝ) (a b : α) :
    beamLe cost a b ↔ cost a < cost b ∨ (cost a = cost b ∧ a ≤ b) := by rfl
@[grind =] theorem beamLe_iff {α : Type*} [LinearOrder α] (cost : α → ℝ) (a b : α) :
    beamLe cost a b ↔ cost a < cost b ∨ (cost a = cost b ∧ a ≤ b) := by rfl

/-- Transitivity of `beamLe cost`. -/
theorem beamLe_trans {α : Type*} [LinearOrder α] (cost : α → ℝ) : IsTrans α (beamLe cost) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩⟩

/-- Antisymmetry of `beamLe cost`. -/
theorem beamLe_antisymm {α : Type*} [LinearOrder α] (cost : α → ℝ) : Std.Antisymm (beamLe cost) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩ <;>
      [exact (lt_asymm h1 h2).elim; exact (h1.ne e2.symm).elim; exact (h2.ne e1.symm).elim;
        exact le_antisymm l1 l2]⟩

/-- Totality of `beamLe cost`. -/
theorem beamLe_total {α : Type*} [LinearOrder α] (cost : α → ℝ) : Std.Total (beamLe cost) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (cost a) (cost b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba <;>
        [exact Or.inl (Or.inr ⟨heq, hab⟩); exact Or.inr (Or.inr ⟨heq.symm, hba⟩)]
    · exact Or.inr (Or.inl hgt)⟩

private noncomputable def beamSortedList {α : Type*} [LinearOrder α] (cost : α → ℝ)
    (S : Finset α) : List α :=
  @Finset.sort _ S (beamLe cost) (Classical.decRel _) (beamLe_trans cost)
    (beamLe_antisymm cost) (beamLe_total cost)
private lemma mem_beamSortedList_iff {α : Type*} [LinearOrder α] (cost : α → ℝ)
    {S : Finset α} {x : α} : x ∈ beamSortedList cost S ↔ x ∈ S :=
  @Finset.mem_sort _ S (beamLe cost) (Classical.decRel _) (beamLe_trans cost)
    (beamLe_antisymm cost) (beamLe_total cost) x
private lemma beamSortedList_pairwise {α : Type*} [LinearOrder α] (cost : α → ℝ) (S : Finset α) :
    (beamSortedList cost S).Pairwise (beamLe cost) :=
  @Finset.pairwise_sort _ S (beamLe cost) (Classical.decRel _) (beamLe_trans cost)
    (beamLe_antisymm cost) (beamLe_total cost)

/-- Canonical beam-pruning operator retaining up to `B` lowest-cost nodes from `S`. -/
noncomputable def beamPrune {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ)
    (S : Finset α) : Finset α := ((beamSortedList cost S).take B).toFinset

theorem beamPrune_def {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ) (S : Finset α) :
    beamPrune cost B S = ((@Finset.sort _ S (beamLe cost) (Classical.decRel _)
      (beamLe_trans cost) (beamLe_antisymm cost) (beamLe_total cost)).take B).toFinset := by rfl

/-- `beamPrune cost B S` is always a subset of `S`. -/
theorem beamPrune_subset {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ) (S : Finset α) :
    beamPrune cost B S ⊆ S := fun _ hx ↦ (mem_beamSortedList_iff cost).mp
  (List.mem_of_mem_take (by rw [beamPrune_def, List.mem_toFinset] at hx; exact hx))

/-- `beamPrune cost B S` has cardinality at most `B`. -/
theorem beamPrune_card_le {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ) (S : Finset α) :
    (beamPrune cost B S).card ≤ B := (List.toFinset_card_le _).trans (List.length_take_le B _)

/-- When `S.card ≤ B`, `beamPrune cost B S` preserves `S` identically. -/
theorem beamPrune_eq_self_of_card_le {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ)
    {S : Finset α} (hcard : S.card ≤ B) : beamPrune cost B S = S := by
  classical
  change ((beamSortedList cost S).take B).toFinset = S
  rw [List.take_of_length_le (by rw [beamSortedList, Finset.length_sort]; exact hcard),
    beamSortedList, Finset.sort_toFinset]

/-- Every node retained in `beamPrune cost B S` has cost at most every node of `S` pruned out. -/
theorem cost_le_of_mem_beamPrune_of_notMem {α : Type*} [LinearOrder α] (cost : α → ℝ) (B : ℕ)
    {S : Finset α} {x y : α} (hx : x ∈ beamPrune cost B S) (hy : y ∈ S)
    (hnot : y ∉ beamPrune cost B S) : cost x ≤ cost y := by
  have hxL : x ∈ (beamSortedList cost S).take B := by
    change x ∈ ((beamSortedList cost S).take B).toFinset at hx; rwa [List.mem_toFinset] at hx
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hxL
  have hiB : i < B := lt_of_lt_of_le hi_len (List.length_take_le B _)
  have hiL : i < (beamSortedList cost S).length := lt_of_lt_of_le hi_len (List.length_take_le' B _)
  obtain ⟨j, hjL, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_beamSortedList_iff cost).mpr hy)
  have hBj : B ≤ j := by
    by_contra hj_lt; push Not at hj_lt
    exact hnot (by
      change y ∈ ((beamSortedList cost S).take B).toFinset; rw [List.mem_toFinset]
      exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; exact lt_min hj_lt hjL,
        by rw [List.getElem_take, hj_eq]⟩)
  have hpair := List.pairwise_iff_getElem.mp (beamSortedList_pairwise cost S) i j hiL hjL
    (lt_of_lt_of_le hiB hBj)
  rw [show (beamSortedList cost S)[i] = x by rw [← hi_eq, List.getElem_take], hj_eq] at hpair
  rcases hpair with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-- When `1 ≤ B` and `S` is nonempty, `beamPrune cost B S` contains a minimum-cost node of `S`. -/
theorem exists_min_cost_mem_beamPrune {α : Type*} [LinearOrder α] (cost : α → ℝ) {B : ℕ}
    (hB : 1 ≤ B) {S : Finset α} (hS : S.Nonempty) :
    ∃ x ∈ beamPrune cost B S, ∀ y ∈ S, cost x ≤ cost y := by
  have hL_len : 0 < (beamSortedList cost S).length := by
    rw [beamSortedList, Finset.length_sort]; exact Finset.card_pos.mpr hS
  refine ⟨(beamSortedList cost S)[0], ?_, fun y hy ↦ ?_⟩
  · change (beamSortedList cost S)[0] ∈ ((beamSortedList cost S).take B).toFinset
    rw [List.mem_toFinset]; exact List.mem_iff_getElem.mpr
      ⟨0, by rw [List.length_take]; exact lt_min hB hL_len, by rw [List.getElem_take]⟩
  · obtain ⟨j, hjL, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_beamSortedList_iff cost).mpr hy)
    cases j with
    | zero => rw [← hj_eq]
    | succ j =>
        have hpair := List.pairwise_iff_getElem.mp (beamSortedList_pairwise cost S) 0 (j + 1)
          hL_len hjL (Nat.succ_pos j)
        rw [hj_eq] at hpair; rcases hpair with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-- General frontier coincidence: if `selectTop` preserves sets of cardinality at most `B`, and
every generation `≤ d` of `exhaustiveFrontier` has cardinality at most `B`, then the beam-search
frontier equals the exhaustive frontier up to depth `d`. -/
theorem beamFrontier_eq_exhaustiveFrontier {α : Type*} [DecidableEq α]
    (children : α → Finset α) (selectTop : Finset α → Finset α) (s₀ : α) (B d : ℕ)
    (hkeep : ∀ S : Finset α, S.card ≤ B → selectTop S = S)
    (hcap : ∀ k ≤ d, (exhaustiveFrontier children s₀ k).card ≤ B) :
    ∀ k ≤ d, beamFrontier children selectTop s₀ k = exhaustiveFrontier children s₀ k := by
  intro k; induction k with
  | zero => intro _; rw [beamFrontier_zero, exhaustiveFrontier_zero]
  | succ k ih =>
      intro hk; rw [beamFrontier_succ, exhaustiveFrontier_succ, ih (Nat.le_of_succ_le hk)]
      exact hkeep _ (hcap (k + 1) hk)

/-- Concrete beam-search exactness for `beamPrune cost B`. -/
theorem beamFrontier_beamPrune_eq_exhaustiveFrontier {α : Type*} [LinearOrder α]
    (children : α → Finset α) (cost : α → ℝ) (s₀ : α) (B d : ℕ)
    (hcap : ∀ k ≤ d, (exhaustiveFrontier children s₀ k).card ≤ B) :
    ∀ k ≤ d, beamFrontier children (beamPrune cost B) s₀ k = exhaustiveFrontier children s₀ k :=
  beamFrontier_eq_exhaustiveFrontier children (beamPrune cost B) s₀ B d
    (fun _ hc ↦ beamPrune_eq_self_of_card_le cost B hc) hcap

/-- Beam width `10000` specialization: whenever every generation `≤ d` has at most `10000` nodes,
beam search with `beamPrune cost 10000` coincides with exhaustive search for all `k ≤ d`. -/
theorem beamFrontier_beamPrune_tenThousand_eq_exhaustiveFrontier {α : Type*} [LinearOrder α]
    (children : α → Finset α) (cost : α → ℝ) (s₀ : α) (d : ℕ)
    (hcap : ∀ k ≤ d, (exhaustiveFrontier children s₀ k).card ≤ 10000) : ∀ k ≤ d,
      beamFrontier children (beamPrune cost 10000) s₀ k = exhaustiveFrontier children s₀ k :=
  beamFrontier_beamPrune_eq_exhaustiveFrontier children cost s₀ 10000 d hcap

/-! ### Section 5: Concrete Four-Ply Multi-Orientation Dart Layup Witness -/

/-- Four-ply unit transverse normals `(3/5, 4/5)`, `(-3/5, 4/5)`, `(7/25, 24/25)`, `(3/5, 4/5)`,
pairing parallel plies `0` and `3` with two distinct non-parallel plies `1` and `2`. -/
noncomputable def witnessNormal : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(3 : ℝ) / 5, 4 / 5], !₂[-(3 : ℝ) / 5, 4 / 5], !₂[(7 : ℝ) / 25, 24 / 25],
    !₂[(3 : ℝ) / 5, 4 / 5]]
theorem witnessNormal_def : witnessNormal = ![!₂[(3 : ℝ) / 5, 4 / 5], !₂[-(3 : ℝ) / 5, 4 / 5],
    !₂[(7 : ℝ) / 25, 24 / 25], !₂[(3 : ℝ) / 5, 4 / 5]] := by rfl
@[simp, grind =] theorem witnessNormal_zero : witnessNormal 0 = !₂[(3 : ℝ) / 5, 4 / 5] := by rfl
@[simp, grind =] theorem witnessNormal_one : witnessNormal 1 = !₂[-(3 : ℝ) / 5, 4 / 5] := by rfl
@[simp, grind =] theorem witnessNormal_two : witnessNormal 2 = !₂[(7 : ℝ) / 25, 24 / 25] := by rfl
@[simp, grind =] theorem witnessNormal_three : witnessNormal 3 = !₂[(3 : ℝ) / 5, 4 / 5] := by rfl

/-- Unit fiber directions `-perpVec (witnessNormal j)` orthogonal to `witnessNormal j`. -/
noncomputable def witnessFiberDir (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  -perpVec (witnessNormal j)
theorem witnessFiberDir_def (j : Fin 4) : witnessFiberDir j = -perpVec (witnessNormal j) := by rfl
@[simp, grind =] theorem witnessFiberDir_apply (j : Fin 4) :
    witnessFiberDir j = -perpVec (witnessNormal j) := by rfl

/-- Four-ply layup consisting of `Polygon.dartPolygon` on ply `0` and `Polygon.unitSquarePolygon`
on plies `1`, `2`, and `3`. -/
noncomputable def witnessPlyPoly : Fin 4 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ![Polygon.dartPolygon, Polygon.unitSquarePolygon, Polygon.unitSquarePolygon,
    Polygon.unitSquarePolygon]
theorem witnessPlyPoly_def : witnessPlyPoly = ![Polygon.dartPolygon, Polygon.unitSquarePolygon,
    Polygon.unitSquarePolygon, Polygon.unitSquarePolygon] := by rfl
@[simp, grind =] theorem witnessPlyPoly_zero : witnessPlyPoly 0 = Polygon.dartPolygon := by rfl
@[simp, grind =] theorem witnessPlyPoly_one : witnessPlyPoly 1 = Polygon.unitSquarePolygon := by rfl
@[simp, grind =] theorem witnessPlyPoly_two : witnessPlyPoly 2 = Polygon.unitSquarePolygon := by rfl
@[simp, grind =] theorem witnessPlyPoly_three : witnessPlyPoly 3 = Polygon.unitSquarePolygon :=
  by rfl

/-- Support-aligned ply origins `polyMinOffset 0 (witnessNormal j) (witnessPlyPoly j) •
witnessNormal j` placing `polyMinOffset = 0` at `x j 0 = 0` on every ply `j : Fin 4`. -/
noncomputable def witnessOrigin (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  polyMinOffset 0 (witnessNormal j) (witnessPlyPoly j) • witnessNormal j
theorem witnessOrigin_def (j : Fin 4) :
    witnessOrigin j = polyMinOffset 0 (witnessNormal j) (witnessPlyPoly j) • witnessNormal j :=
  by rfl

/-- Interior stay-out square `[1/10, 1/5] × [4/5, 9/10]` inside both `Polygon.dartPolygon` and
`Polygon.unitSquarePolygon`. -/
noncomputable def witnessStayOutPoly : Fin 1 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ![⟨![!₂[(1 : ℝ) / 10, 4 / 5], !₂[(1 : ℝ) / 5, 4 / 5], !₂[(1 : ℝ) / 5, 9 / 10],
    !₂[(1 : ℝ) / 10, 9 / 10]]⟩]
theorem witnessStayOutPoly_def : witnessStayOutPoly =
    ![⟨![!₂[(1 : ℝ) / 10, 4 / 5], !₂[(1 : ℝ) / 5, 4 / 5], !₂[(1 : ℝ) / 5, 9 / 10],
      !₂[(1 : ℝ) / 10, 9 / 10]]⟩] := by rfl
@[simp, grind =] theorem witnessStayOutPoly_zero_zero :
    witnessStayOutPoly 0 0 = !₂[(1 : ℝ) / 10, 4 / 5] := by rfl
@[simp, grind =] theorem witnessStayOutPoly_zero_one :
    witnessStayOutPoly 0 1 = !₂[(1 : ℝ) / 5, 4 / 5] := by rfl
@[simp, grind =] theorem witnessStayOutPoly_zero_two :
    witnessStayOutPoly 0 2 = !₂[(1 : ℝ) / 5, 9 / 10] := by rfl
@[simp, grind =] theorem witnessStayOutPoly_zero_three :
    witnessStayOutPoly 0 3 = !₂[(1 : ℝ) / 10, 9 / 10] := by rfl

/-- Four-ply seam offsets `(0, 1/2, 9/5)`, `(0, 1, 17/10)`, `(0, 3/5, 17/10)`, `(0, 2/5, 8/5)`. -/
noncomputable def witnessSeamOffsets : Fin 4 → Fin 3 → ℝ :=
  ![![0, (1 : ℝ) / 2, 9 / 5], ![0, 1, 17 / 10], ![0, 3 / 5, 17 / 10], ![0, 2 / 5, 8 / 5]]
theorem witnessSeamOffsets_def : witnessSeamOffsets =
    ![![0, (1 : ℝ) / 2, 9 / 5], ![0, 1, 17 / 10], ![0, 3 / 5, 17 / 10],
      ![0, 2 / 5, 8 / 5]] := by rfl
@[simp, grind =] theorem witnessSeamOffsets_zero :
    witnessSeamOffsets 0 = ![0, (1 : ℝ) / 2, 9 / 5] := by rfl
@[simp, grind =] theorem witnessSeamOffsets_one : witnessSeamOffsets 1 = ![0, 1, 17 / 10] := by rfl
@[simp, grind =] theorem witnessSeamOffsets_two : witnessSeamOffsets 2 = ![0, 3 / 5, 17 / 10] :=
  by rfl
@[simp, grind =] theorem witnessSeamOffsets_three : witnessSeamOffsets 3 = ![0, 2 / 5, 8 / 5] :=
  by rfl

private lemma witness_inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma witness_norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma witnessNormal_norm_eq_one (j : Fin 4) : ‖witnessNormal j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [witness_norm_sq_fin_two]; fin_cases j <;> simp <;> norm_num
private lemma witnessNormal_inner_self (j : Fin 4) : ⟪witnessNormal j, witnessNormal j⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, witnessNormal_norm_eq_one j, one_pow]

/-- Orthonormal ply frames, parallel pairing `witnessNormal 0 = witnessNormal 3`, and pairwise
non-parallel orientations `(0, 1, 2)` and `(3, 1, 2)`. -/
theorem witness_frame_and_orientations :
    (∀ j : Fin 4, ‖witnessFiberDir j‖ = 1 ∧ ‖witnessNormal j‖ = 1 ∧
      ⟪witnessFiberDir j, witnessNormal j⟫_ℝ = 0) ∧ witnessNormal 0 = witnessNormal 3 ∧
    lineDet (witnessNormal 0) (witnessNormal 1) ≠ 0 ∧
    lineDet (witnessNormal 1) (witnessNormal 2) ≠ 0 ∧
    lineDet (witnessNormal 2) (witnessNormal 0) ≠ 0 :=
  ⟨fun j ↦ ⟨by rw [witnessFiberDir_def, norm_neg, norm_perpVec, witnessNormal_norm_eq_one j],
      witnessNormal_norm_eq_one j,
      by rw [witnessFiberDir_def, inner_neg_left, inner_perpVec_self, neg_zero]⟩, rfl,
    by simp [lineDet_apply]; norm_num, by simp [lineDet_apply]; norm_num,
    by simp [lineDet_apply]; norm_num⟩

private lemma witness_polyMinOffset_zero_eval (j : Fin 4) :
    polyMinOffset 0 (witnessNormal j) (witnessPlyPoly j) = if j = 1 then -3 / 5 else 0 := by
  refine le_antisymm ?_ (le_polyMinOffset_iff.mpr fun k ↦ by
    rw [sub_zero, witness_inner_fin_two]; fin_cases j <;> fin_cases k <;> simp <;> norm_num)
  fin_cases j <;> [exact (polyMinOffset_le_vertex 0 _ _ 0).trans (by
      rw [sub_zero, witness_inner_fin_two]; simp);
    exact (polyMinOffset_le_vertex 0 _ _ 1).trans (by rw [sub_zero, witness_inner_fin_two]; simp);
    exact (polyMinOffset_le_vertex 0 _ _ 0).trans (by rw [sub_zero, witness_inner_fin_two]; simp);
    exact (polyMinOffset_le_vertex 0 _ _ 0).trans (by rw [sub_zero, witness_inner_fin_two]; simp)]

/-- Support alignment `polyMinOffset = 0` on all four plies and shared origin `witnessOrigin 0 =
witnessOrigin 3 = 0` on the parallel plies `0` and `3`. -/
theorem witness_polyMinOffset_eq_zero :
    (∀ j : Fin 4, polyMinOffset (witnessOrigin j) (witnessNormal j) (witnessPlyPoly j) = 0) ∧
      witnessOrigin 0 = 0 ∧ witnessOrigin 3 = 0 ∧ witnessOrigin 0 = witnessOrigin 3 := by
  refine ⟨fun j ↦ le_antisymm ?_ (le_polyMinOffset_iff.mpr fun k ↦ ?_),
    by rw [witnessOrigin_def, witness_polyMinOffset_zero_eval]; simp,
    by rw [witnessOrigin_def, witness_polyMinOffset_zero_eval]; simp,
    by rw [witnessOrigin_def, witnessOrigin_def, witness_polyMinOffset_zero_eval,
      witness_polyMinOffset_zero_eval]; simp⟩
  · obtain ⟨k₀, hk₀⟩ := exists_vertex_eq_polyMinOffset 0 (witnessNormal j) (witnessPlyPoly j)
    refine (polyMinOffset_le_vertex _ _ _ k₀).trans_eq ?_
    rw [witnessOrigin_def, inner_sub_left, real_inner_smul_left, witnessNormal_inner_self, mul_one]
    rw [sub_zero] at hk₀; linarith
  · have hle := polyMinOffset_le_vertex 0 (witnessNormal j) (witnessPlyPoly j) k
    rw [witnessOrigin_def, inner_sub_left, real_inner_smul_left, witnessNormal_inner_self, mul_one]
    rw [sub_zero] at hle; linarith

/-- On ply `0` (`Polygon.dartPolygon`) of the witness, both `smallSubPlyVertices` and
`flimsySubPlyVertices` are simultaneously nonempty (`{0, 1, 3}` and `{2}`). -/
theorem witness_dart_small_and_flimsy_nonempty :
    (smallSubPlyVertices (witnessPlyPoly 0) (witnessNormal 0)).Nonempty ∧
      (flimsySubPlyVertices (witnessPlyPoly 0) (witnessNormal 0)).Nonempty := by
  rw [witnessPlyPoly_zero, witnessNormal_zero, smallSubPlyVertices_dartPolygon,
    flimsySubPlyVertices_dartPolygon]; exact ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩

private lemma witness_offset_eval (p : EuclideanSpace ℝ (Fin 2)) (j : Fin 4) :
    ⟪p - witnessOrigin j, witnessNormal j⟫_ℝ =
      ⟪p, witnessNormal j⟫_ℝ + if j = 1 then 3 / 5 else 0 := by
  rw [witnessOrigin_def, inner_sub_left, real_inner_smul_left, witnessNormal_inner_self, mul_one,
    witness_polyMinOffset_zero_eval]; split_ifs <;> ring
private lemma witness_seamLineConst_eval (j : Fin 4) (k : Fin 3) :
    seamLineConst (witnessOrigin j) (witnessNormal j) (witnessSeamOffsets j k) =
      (if j = 1 then 3 / 5 else 0) - witnessSeamOffsets j k := by
  rw [seamLineConst_def, witnessOrigin_def, real_inner_smul_right, witnessNormal_inner_self,
    mul_one, witness_polyMinOffset_zero_eval]; split_ifs <;> ring

private lemma symm_triple_swap12 (u v w : EuclideanSpace ℝ (Fin 2)) (cu cv cw wl : ℝ) :
    (wl / 2 * (|lineDet u w| + |lineDet w v| + |lineDet v u|) ≤
      |lineDet u w * cv + lineDet w v * cu + lineDet v u * cw|) ↔
    (wl / 2 * (|lineDet v w| + |lineDet w u| + |lineDet u v|) ≤
      |lineDet v w * cu + lineDet w u * cv + lineDet u v * cw|) := by
  rw [lineDet_swap w u, lineDet_swap v w, lineDet_swap u v, abs_neg, abs_neg, abs_neg,
    show |lineDet w u| + |lineDet v w| + |lineDet u v| =
      |lineDet v w| + |lineDet w u| + |lineDet u v| by ring,
    show -lineDet w u * cv + -lineDet v w * cu + -lineDet u v * cw =
      -(lineDet v w * cu + lineDet w u * cv + lineDet u v * cw) by ring, abs_neg]
private lemma symm_triple_cyc (u v w : EuclideanSpace ℝ (Fin 2)) (cu cv cw wl : ℝ) :
    (wl / 2 * (|lineDet w u| + |lineDet u v| + |lineDet v w|) ≤
      |lineDet w u * cv + lineDet u v * cw + lineDet v w * cu|) ↔
    (wl / 2 * (|lineDet v w| + |lineDet w u| + |lineDet u v|) ≤
      |lineDet v w * cu + lineDet w u * cv + lineDet u v * cw|) := by
  rw [show |lineDet w u| + |lineDet u v| + |lineDet v w| =
      |lineDet v w| + |lineDet w u| + |lineDet u v| by ring,
    show lineDet w u * cv + lineDet u v * cw + lineDet v w * cu =
      lineDet v w * cu + lineDet w u * cv + lineDet u v * cw by ring]

private lemma witness_triple_03_1_2 {ja : Fin 4} (hja : ja = 0 ∨ ja = 3) (ia ib ic : Fin 2) :
    (1 : ℝ) / 50 / 2 * (|lineDet (witnessNormal 1) (witnessNormal 2)| +
        |lineDet (witnessNormal 2) (witnessNormal ja)| +
        |lineDet (witnessNormal ja) (witnessNormal 1)|) ≤
      |lineDet (witnessNormal 1) (witnessNormal 2) *
          seamLineConst (witnessOrigin ja) (witnessNormal ja) (witnessSeamOffsets ja ia.succ) +
        lineDet (witnessNormal 2) (witnessNormal ja) *
          seamLineConst (witnessOrigin 1) (witnessNormal 1) (witnessSeamOffsets 1 ib.succ) +
        lineDet (witnessNormal ja) (witnessNormal 1) *
          seamLineConst (witnessOrigin 2) (witnessNormal 2) (witnessSeamOffsets 2 ic.succ)| := by
  rw [witness_seamLineConst_eval, witness_seamLineConst_eval, witness_seamLineConst_eval]
  rcases hja with rfl | rfl <;> fin_cases ia <;> fin_cases ib <;> fin_cases ic <;>
    simp [lineDet_apply] <;> norm_num

private lemma witness_orient_ne {j₁ j₂ : Fin 4}
    (h : lineDet (witnessNormal j₁) (witnessNormal j₂) ≠ 0) :
    (![0, 1, 2, 0] : Fin 4 → Fin 3) j₁ ≠ (![0, 1, 2, 0] : Fin 4 → Fin 3) j₂ := by
  intro heq; apply h; fin_cases j₁ <;> fin_cases j₂
  all_goals first | exact absurd heq (by decide) | (simp [lineDet_apply]; norm_num)

private lemma witness_triple_perm_cases : ∀ j₁ j₂ j₃ : Fin 4,
    (![0, 1, 2, 0] : Fin 4 → Fin 3) j₁ ≠ (![0, 1, 2, 0] : Fin 4 → Fin 3) j₂ →
    (![0, 1, 2, 0] : Fin 4 → Fin 3) j₂ ≠ (![0, 1, 2, 0] : Fin 4 → Fin 3) j₃ →
    (![0, 1, 2, 0] : Fin 4 → Fin 3) j₃ ≠ (![0, 1, 2, 0] : Fin 4 → Fin 3) j₁ →
    ∃ ja : Fin 4, (ja = 0 ∨ ja = 3) ∧
      ((j₁ = ja ∧ j₂ = 1 ∧ j₃ = 2) ∨ (j₁ = 1 ∧ j₂ = 2 ∧ j₃ = ja) ∨
       (j₁ = 2 ∧ j₂ = ja ∧ j₃ = 1) ∨ (j₁ = 1 ∧ j₂ = ja ∧ j₃ = 2) ∨
       (j₁ = 2 ∧ j₂ = 1 ∧ j₃ = ja) ∨ (j₁ = ja ∧ j₂ = 2 ∧ j₃ = 1)) := by decide

private lemma witness_triple_sep_all (s₁ s₂ s₃ : Σ _ : Fin 4, Fin 2)
    (h12 : lineDet (witnessNormal s₁.1) (witnessNormal s₂.1) ≠ 0)
    (h23 : lineDet (witnessNormal s₂.1) (witnessNormal s₃.1) ≠ 0)
    (h31 : lineDet (witnessNormal s₃.1) (witnessNormal s₁.1) ≠ 0) :
    repairedTripleMinDist (witnessNormal s₁.1) (witnessNormal s₂.1) (witnessNormal s₃.1)
        ((1 : ℝ) / 50) ≤ tripleSeamDist (witnessNormal s₁.1)
          (seamLineConst (witnessOrigin s₁.1) (witnessNormal s₁.1)
            (witnessSeamOffsets s₁.1 s₁.2.succ)) (witnessNormal s₂.1)
          (seamLineConst (witnessOrigin s₂.1) (witnessNormal s₂.1)
            (witnessSeamOffsets s₂.1 s₂.2.succ)) (witnessNormal s₃.1)
          (seamLineConst (witnessOrigin s₃.1) (witnessNormal s₃.1)
            (witnessSeamOffsets s₃.1 s₃.2.succ)) := by
  rw [repairedTripleMinDist_le_tripleSeamDist_iff_symm h12]
  rcases s₁ with ⟨j₁, i₁⟩; rcases s₂ with ⟨j₂, i₂⟩; rcases s₃ with ⟨j₃, i₃⟩; dsimp only
  obtain ⟨ja, hja, hperm⟩ := witness_triple_perm_cases j₁ j₂ j₃
    (witness_orient_ne h12) (witness_orient_ne h23) (witness_orient_ne h31)
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact witness_triple_03_1_2 hja i₁ i₂ i₃
  · rw [symm_triple_cyc]; exact witness_triple_03_1_2 hja i₃ i₁ i₂
  · rw [symm_triple_cyc, symm_triple_cyc]; exact witness_triple_03_1_2 hja i₂ i₃ i₁
  · rw [symm_triple_swap12]; exact witness_triple_03_1_2 hja i₂ i₁ i₃
  · rw [symm_triple_swap12, symm_triple_cyc]; exact witness_triple_03_1_2 hja i₃ i₂ i₁
  · rw [symm_triple_swap12, symm_triple_cyc, symm_triple_cyc]
    exact witness_triple_03_1_2 hja i₁ i₃ i₂

private lemma witness_stayOut_vertex_sep (j k : Fin 4) :
    witnessSeamOffsets j 1 + 1 / 10 ≤ ⟪witnessStayOutPoly 0 k - witnessOrigin j,
        witnessNormal j⟫_ℝ ∧ ⟪witnessStayOutPoly 0 k - witnessOrigin j, witnessNormal j⟫_ℝ +
        1 / 10 ≤ witnessSeamOffsets j 2 := by
  rw [witness_offset_eval, witness_inner_fin_two]; fin_cases j <;> fin_cases k <;> simp <;> norm_num

/-- On every ply `j : Fin 4`, `witnessStayOutPoly 0` projects strictly between seams `1` and `2`,
seam `2` bounds `polyMaxOffset`, and the two sub-ply slabs cover `(witnessPlyPoly j).hull ℝ`. -/
theorem witness_stayOut_straddled_and_poly_covered :
    (∀ j : Fin 4, witnessSeamOffsets j 1 <
        polyMinOffset (witnessOrigin j) (witnessNormal j) (witnessStayOutPoly 0) ∧
      polyMaxOffset (witnessOrigin j) (witnessNormal j) (witnessStayOutPoly 0) <
        witnessSeamOffsets j 2) ∧
    (∀ j : Fin 4, polyMaxOffset (witnessOrigin j) (witnessNormal j) (witnessPlyPoly j) ≤
      witnessSeamOffsets j 2) ∧
    (∀ j : Fin 4, (witnessPlyPoly j).hull ℝ ⊆ subPlySlab (witnessOrigin j) (witnessNormal j)
        (witnessSeamOffsets j 0) (witnessSeamOffsets j 1) (1 / 50) ∪
      subPlySlab (witnessOrigin j) (witnessNormal j)
        (witnessSeamOffsets j 1) (witnessSeamOffsets j 2) (1 / 50)) := by
  have hcov : ∀ j : Fin 4, polyMaxOffset (witnessOrigin j) (witnessNormal j) (witnessPlyPoly j) ≤
      witnessSeamOffsets j 2 := fun j ↦ polyMaxOffset_le_iff.mpr fun k ↦ by
    rw [witness_offset_eval, witness_inner_fin_two]
    fin_cases j <;> fin_cases k <;> simp <;> norm_num
  refine ⟨fun j ↦ ?_, hcov, fun j p hp ↦ ?_⟩
  · have hmin := le_polyMinOffset_iff.mpr fun k ↦ (witness_stayOut_vertex_sep j k).1
    have hmax := polyMaxOffset_le_iff.mpr fun k ↦ (by
      linarith [(witness_stayOut_vertex_sep j k).2] :
        ⟪witnessStayOutPoly 0 k - witnessOrigin j, witnessNormal j⟫_ℝ ≤
          witnessSeamOffsets j 2 - 1 / 10)
    exact ⟨by linarith, by linarith⟩
  · have h01 : witnessSeamOffsets j 0 ≤ witnessSeamOffsets j 1 := by
      fin_cases j <;> simp <;> norm_num
    have h12 : witnessSeamOffsets j 1 ≤ witnessSeamOffsets j 2 := by
      fin_cases j <;> simp <;> norm_num
    rw [subPlySlab_union_adjacent _ _ h01 h12 (by norm_num), mem_subPlySlab_iff,
      transverseCoord_def]
    have hpIcc := offset_mem_stayOutProj (O := witnessOrigin j) (dPerp := witnessNormal j) hp
    rw [stayOutProj_hull_eq_Icc, witness_polyMinOffset_eq_zero.1 j, Set.mem_Icc] at hpIcc
    have hx0 : witnessSeamOffsets j 0 = 0 := by fin_cases j <;> rfl
    exact ⟨by linarith [hpIcc.1], by linarith [hpIcc.2, hcov j]⟩

private lemma witness_plyQuality_all (j : Fin 4) (i : Fin 2) (k : Fin 4) :
    (1 : ℝ) / 10 ≤ |witnessSeamOffsets j i.succ -
      ⟪witnessPlyPoly j k - witnessOrigin j, witnessNormal j⟫_ℝ| := by
  rw [witness_offset_eval, witness_inner_fin_two]
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp <;> norm_num

private lemma witness_parallel_cases {j₁ j₂ : Fin 4}
    (hpar : lineDet (witnessNormal j₁) (witnessNormal j₂) = 0) :
    j₁ = j₂ ∨ (j₁ = 0 ∧ j₂ = 3) ∨ (j₁ = 3 ∧ j₂ = 0) := by
  fin_cases j₁ <;> fin_cases j₂
  all_goals first | decide | (exfalso; simp [lineDet_apply] at hpar; norm_num at hpar)

/-- Joint non-vacuity witness: the four-ply reflex/convex layup satisfies `IsFeasibleSeamDesign`
with strictly positive parameters `ws = 2`, `wl = 1/50`, `wMin = 2/5`, `xFlimMin = 1/10`,
`xSmallMin = 1/10` (`wMin < ws - wl`), exercising cross-ply parallel staggering on shared origin,
non-parallel triples, reflex/convex ply quality, stay-out straddling, and support alignment. -/
theorem isFeasibleSeamDesign_fourPlyDartWitness :
    IsFeasibleSeamDesign (m := 4) (sCount := 1) (vCount := fun _ ↦ 4) (numSeams := fun _ ↦ 2)
      witnessOrigin witnessNormal witnessPlyPoly (fun r ↦ (witnessStayOutPoly r).hull ℝ)
      2 (1 / 50) (2 / 5) (1 / 10) (1 / 10) witnessSeamOffsets := by
  rw [isFeasibleSeamDesign_iff]
  refine ⟨fun j i ↦ ?_, fun s₁ s₂ hne hpar ↦ ?_, witness_triple_sep_all, fun j i r ↦ ?_,
    fun j i ↦ ?_, fun j i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;> simp <;> norm_num
  · have hsame := witness_parallel_cases hpar
    have hOn : witnessOrigin s₁.1 = witnessOrigin s₂.1 ∧ witnessNormal s₁.1 = witnessNormal s₂.1 :=
      by rcases hsame with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
         · exact ⟨congrArg _ h, congrArg _ h⟩
         · rw [h1, h2]; exact ⟨witness_polyMinOffset_eq_zero.2.2.2, rfl⟩
         · rw [h1, h2]; exact ⟨witness_polyMinOffset_eq_zero.2.2.2.symm, rfl⟩
    rw [parallelSeamSep_eq_abs_sub_of_same_origin hOn.1 hOn.2 (witnessNormal_norm_eq_one s₁.1)]
    rcases s₁ with ⟨j₁, i₁⟩; rcases s₂ with ⟨j₂, i₂⟩
    rcases hsame with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi_ne : i₁ ≠ i₂ := fun hi ↦ hne (by subst hi; rfl)
      fin_cases j₁ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all <;> norm_num
    · fin_cases i₁ <;> fin_cases i₂ <;> simp <;> norm_num
    · fin_cases i₁ <;> fin_cases i₂ <;> simp <;> norm_num
  · fin_cases r; simp only [Fin.zero_eta]
    rw [stayOutProj_hull_eq_Icc, Set.mem_Icc, not_and_or, not_le, not_le]
    have hstr := witness_stayOut_straddled_and_poly_covered.1 j
    fin_cases i <;> [exact Or.inl hstr.1; exact Or.inr hstr.2]
  · rw [satisfiesPlyQuality_iff]
    exact ⟨fun k _ ↦ witness_plyQuality_all j i k, fun k _ ↦ witness_plyQuality_all j i k⟩
  · fin_cases j <;> fin_cases i <;> simp <;> norm_num
  · fin_cases j <;> simp

/-- The concrete four-ply reflex/convex witness also satisfies `IsPolyhedralStayOutFeasible`. -/
theorem isPolyhedralStayOutFeasible_fourPlyDartWitness :
    IsPolyhedralStayOutFeasible (m := 4) (sCount := 1) (vCount := fun _ ↦ 4)
      (numSeams := fun _ ↦ 2) (soVerts := fun _ ↦ 4) witnessOrigin witnessNormal witnessPlyPoly
      witnessStayOutPoly 2 (1 / 50) (2 / 5) (1 / 10) (1 / 10) witnessSeamOffsets :=
  isFeasibleSeamDesign_fourPlyDartWitness.isPolyhedralStayOutFeasible

/-- Joint global attainment on the concrete four-ply reflex/convex witness. -/
theorem fourPlyDartWitness_global_attainment :
    ∃ σStar : SeamBranchChoice 4 1 (fun _ ↦ 4) (fun _ ↦ 2),
      ∃ xStar ∈ branchSubdomain (fun _ ↦ 2) witnessOrigin witnessNormal witnessPlyPoly
          witnessStayOutPoly 2 (1 / 50) (2 / 5) (1 / 10) (1 / 10) σStar,
        IsLeast (endpointCoverageObjective '' polyhedralFeasibleSet (fun _ ↦ 2) witnessOrigin
          witnessNormal witnessPlyPoly witnessStayOutPoly 2 (1 / 50) (2 / 5) (1 / 10) (1 / 10))
          (endpointCoverageObjective xStar) ∧
        IsLeast (endpointCoverageObjective '' branchSubdomain (fun _ ↦ 2) witnessOrigin
          witnessNormal witnessPlyPoly witnessStayOutPoly 2 (1 / 50) (2 / 5) (1 / 10) (1 / 10)
          σStar) (endpointCoverageObjective xStar) :=
  exists_branch_isLeast_endpointCoverageObjective (fun _ ↦ 2) witnessOrigin witnessNormal
    witnessPlyPoly witnessStayOutPoly 2 (1 / 50) (2 / 5) (1 / 10) (1 / 10)
    ⟨witnessSeamOffsets, isPolyhedralStayOutFeasible_fourPlyDartWitness⟩

end Papers.arxiv_2502_04586
