module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "A Radius of
   Robust Feasibility Approach to Directional Sensors in Uncertain Terrain", arXiv:2510.19407 (v2),
   https://arxiv.org/abs/2510.19407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Optimization.LinearProgramming.RobustFeasibility
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 2: Preliminaries — Reference Cones, RRF, Voronoi Diagrams, and Directional Sensing

This module formalizes Section 2 (Preliminaries) of Vanshika Datta and C. Nahak,
*A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain*
(`arXiv:2510.19407v2`), under standard Lean axioms:

1. **Reference cones and semi-infinite linear feasibility**: `referenceCone` as the closed convex
   conic hull of `{(0, 1)} ∪ {(a i, b i) | i : ι}`, membership lemmas, the dual feasibility
   characterization `consistent_iff_neg_unit_notMem_referenceCone`, and `IsContinuousLinearFamily`.
2. **Uncertain linear systems, Minkowski gauges, and Chuong–Jeyakumar RRF**:
   `euclideanBallUncertainty`, sublinearity, continuity, closure sublevel characterization, and
   norm equivalence of `gauge ω` (`minkowskiGauge_sublinear`, `minkowskiGauge_continuous`,
   `mem_closure_iff_minkowskiGauge_le_one`, `minkowskiGauge_isNorm_of_bounded_symmetric` via
   `Convex.IsCenteredSymmetricConvexBody`), `chuongJeyakumar_exact_rrf`, and
   `chuongJeyakumar_exact_rrf_euclideanBall`.
3. **Planar Voronoi diagrams**: `voronoiCellOf`, equivalence with `Metric.voronoiCell`, interior
   separation for injective site configurations, space covering for `[NeZero m]`, convexity,
   closedness, measurability, and the perpendicular-bisector half-space representation
   `voronoiCellOf_eq_halfSpaces`.
4. **Directional sensing model**: `DirectionalSensor`, `sensingSector`,
   `DirectionalSensor.coveredSet`, topological and measure properties, and the angular
   characterization `mem_sensingSector_iff_angle`.

## Main declarations

- `Papers.arxiv_2510_19407.referenceCone`, `Papers.arxiv_2510_19407.referenceCone_def`,
  `Papers.arxiv_2510_19407.mem_referenceCone_of_mem`,
  `Papers.arxiv_2510_19407.zero_unit_mem_referenceCone`,
  `Papers.arxiv_2510_19407.zero_mem_referenceCone`,
  `Papers.arxiv_2510_19407.consistent_iff_neg_unit_notMem_referenceCone`,
  `Papers.arxiv_2510_19407.IsContinuousLinearFamily`.
- `Papers.arxiv_2510_19407.euclideanBallUncertainty`,
  `Papers.arxiv_2510_19407.minkowskiGauge_sublinear`,
  `Papers.arxiv_2510_19407.minkowskiGauge_continuous`,
  `Papers.arxiv_2510_19407.mem_closure_iff_minkowskiGauge_le_one`,
  `Papers.arxiv_2510_19407.minkowskiGauge_isNorm_of_bounded_symmetric`,
  `Papers.arxiv_2510_19407.chuongJeyakumar_exact_rrf`,
  `Papers.arxiv_2510_19407.chuongJeyakumar_exact_rrf_euclideanBall`.
- `Papers.arxiv_2510_19407.voronoiCellOf`,
  `Papers.arxiv_2510_19407.voronoiCellOf_eq_metricVoronoiCell`,
  `Papers.arxiv_2510_19407.self_mem_voronoiCellOf`,
  `Papers.arxiv_2510_19407.self_mem_interior_voronoiCellOf`,
  `Papers.arxiv_2510_19407.iUnion_voronoiCellOf_eq_univ`,
  `Papers.arxiv_2510_19407.voronoiCellOf_eq_halfSpaces`.
- `Papers.arxiv_2510_19407.DirectionalSensor`, `Papers.arxiv_2510_19407.sensingSector`,
  `Papers.arxiv_2510_19407.DirectionalSensor.coveredSet`,
  `Papers.arxiv_2510_19407.mem_sensingSector_iff_angle`.

## Source correspondence

`main.tex` (Section 2, Preliminaries):
- Definition 2.1 (`main.tex:119-125`) and surrounding semi-infinite linear system text:
  `referenceCone`, `referenceCone_def`, `mem_referenceCone_of_mem`,
  `zero_unit_mem_referenceCone`, `zero_mem_referenceCone`,
  `consistent_iff_neg_unit_notMem_referenceCone`, `IsContinuousLinearFamily`.
- Section 2.1: `voronoiCellOf`, `voronoiCellOf_def`,
  `mem_voronoiCellOf_iff`, `voronoiCellOf_eq_metricVoronoiCell`, `self_mem_voronoiCellOf`,
  `self_mem_interior_voronoiCellOf`, `iUnion_voronoiCellOf_eq_univ`, `convex_voronoiCellOf`,
  `isClosed_voronoiCellOf`, `measurableSet_voronoiCellOf`, `voronoiCellOf_eq_halfSpaces`.
- Section 2.2 (Radius of Robust Feasibility): `euclideanBallUncertainty`,
  `minkowskiGauge_sublinear`, `minkowskiGauge_continuous`, `mem_closure_iff_minkowskiGauge_le_one`,
  `minkowskiGauge_isNorm_of_bounded_symmetric`, `chuongJeyakumar_exact_rrf`,
  `chuongJeyakumar_exact_rrf_euclideanBall` (reusing
  `LinearProgramming.robustCounterpartFeasible`, `LinearProgramming.radiusRobustFeas`,
  `LinearProgramming.hypographSet`, and `LinearProgramming.radiusRobustFeas_eq_sInf_gauge`).
- Section 2.3 (Sensing Model in Directional Sensor Networks): `DirectionalSensor`,
  `sensingSector`, `sensingSector_def`, `mem_sensingSector_iff`, `isClosed_sensingSector`,
  `measurableSet_sensingSector`, `isCompact_sensingSector`, `DirectionalSensor.coveredSet`,
  `mem_sensingSector_iff_angle`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Real Topology

namespace Papers.arxiv_2510_19407

/-! ### 1. Reference Cone and Semi-Infinite Linear Feasibility -/

section ReferenceCone

/-- Reference cone `cl cone { (0, 1) } ∪ { (a i, b i) | i : ι }` in `E × ℝ` associated with a
linear inequality system `⟪a i, x⟫_ℝ ≤ b i` (`i : ι`). -/
@[expose] noncomputable def referenceCone {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (a : ι → E) (b : ι → ℝ) : Set (E × ℝ) :=
  closure (ConvexCone.hull ℝ (insert ((0 : E), (1 : ℝ)) (Set.range fun i ↦ (a i, b i))) :
    Set (E × ℝ))

/-- Definitional unfolding of `referenceCone`. -/
theorem referenceCone_def {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (a : ι → E) (b : ι → ℝ) :
    referenceCone a b =
      closure (ConvexCone.hull ℝ (insert ((0 : E), (1 : ℝ)) (Set.range fun i ↦ (a i, b i))) :
        Set (E × ℝ)) :=
  rfl

/-- Any element of the generated conic hull belongs to `referenceCone a b`. -/
theorem mem_referenceCone_of_mem {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {a : ι → E} {b : ι → ℝ} {p : E × ℝ}
    (hp : p ∈ ConvexCone.hull ℝ (insert ((0 : E), (1 : ℝ)) (Set.range fun i ↦ (a i, b i)))) :
    p ∈ referenceCone a b :=
  subset_closure hp

/-- Every constraint pair `(a i, b i)` belongs to `referenceCone a b`. -/
theorem pair_mem_referenceCone {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (a : ι → E) (b : ι → ℝ) (i : ι) :
    (a i, b i) ∈ referenceCone a b :=
  mem_referenceCone_of_mem (ConvexCone.subset_hull (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- The vertical unit vector `((0 : E), (1 : ℝ))` belongs to `referenceCone a b`. -/
theorem zero_unit_mem_referenceCone {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (a : ι → E) (b : ι → ℝ) :
    ((0 : E), (1 : ℝ)) ∈ referenceCone a b :=
  mem_referenceCone_of_mem (ConvexCone.subset_hull (Set.mem_insert _ _))

/-- The origin `(0 : E × ℝ)` belongs to `referenceCone a b`. -/
theorem zero_mem_referenceCone {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (a : ι → E) (b : ι → ℝ) :
    (0 : E × ℝ) ∈ referenceCone a b := by
  rw [referenceCone_def]
  let S : Set (E × ℝ) := insert ((0 : E), (1 : ℝ)) (Set.range fun i ↦ (a i, b i))
  have htend : Tendsto (fun n : ℕ ↦ ((0 : E), (1 : ℝ) / ((n : ℝ) + 1))) atTop
      (𝓝 ((0 : E), (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  refine isClosed_closure.mem_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦ ?_)
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hmem : ((1 : ℝ) / ((n : ℝ) + 1)) • ((0 : E), (1 : ℝ)) ∈ ConvexCone.hull ℝ S :=
    (ConvexCone.hull ℝ S).smul_mem hpos (ConvexCone.subset_hull (Set.mem_insert _ _))
  simpa [S, Prod.smul_mk] using subset_closure hmem

/-- **Farkas-type consistency characterization**: a linear inequality system `⟪a i, x⟫_ℝ ≤ b i`
(`i : ι`) in a Hilbert space `E` is consistent if and only if `((0 : E), (-1 : ℝ))` does not
belong to `referenceCone a b`. -/
theorem consistent_iff_neg_unit_notMem_referenceCone {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : ι → E) (b : ι → ℝ) :
    (∃ x : E, ∀ i : ι, ⟪a i, x⟫_ℝ ≤ b i) ↔ ((0 : E), (-1 : ℝ)) ∉ referenceCone a b := by
  let S : Set (E × ℝ) := insert ((0 : E), (1 : ℝ)) (Set.range fun i ↦ (a i, b i))
  constructor
  · rintro ⟨x, hx⟩ hmem
    let φ : E × ℝ →L[ℝ] ℝ :=
      (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E ℝ) - ContinuousLinearMap.snd ℝ E ℝ
    have hφ_apply : ∀ p : E × ℝ, φ p = ⟪p.1, x⟫_ℝ - p.2 := fun p ↦ by
      simp [φ, real_inner_comm]
    let H : Set (E × ℝ) := {p : E × ℝ | φ p ≤ 0}
    have hH_closed : IsClosed H := isClosed_Iic.preimage φ.continuous
    let C : ConvexCone ℝ (E × ℝ) :=
      { carrier := H
        smul_mem' := fun c hc p hp ↦ by
          simp only [H, Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hp ⊢
          exact mul_nonpos_of_nonneg_of_nonpos hc.le hp
        add_mem' := fun p hp q hq ↦ by
          simp only [H, Set.mem_ofPred_eq, map_add] at hp hq ⊢
          exact add_nonpos hp hq }
    have hC_sub : (ConvexCone.hull ℝ S : Set (E × ℝ)) ⊆ H := by
      refine ConvexCone.hull_min (C := C) ?_
      rintro p (rfl | ⟨i, rfl⟩)
      · change φ ((0 : E), (1 : ℝ)) ≤ 0
        rw [hφ_apply]
        norm_num
      · change φ (a i, b i) ≤ 0
        rw [hφ_apply]
        linarith [hx i]
    have hle : φ ((0 : E), (-1 : ℝ)) ≤ 0 := closure_minimal hC_sub hH_closed hmem
    rw [hφ_apply] at hle
    norm_num at hle
  · intro hnot
    have hconv : Convex ℝ (referenceCone a b) := (ConvexCone.hull ℝ S).convex.closure
    obtain ⟨L, u, hLu, hu_neg⟩ :=
      geometric_hahn_banach_closed_point hconv isClosed_closure hnot
    let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let ξ : E := (InnerProductSpace.toDual ℝ E).symm L₁
    let c : ℝ := L (0, 1)
    have hL_eq : ∀ p : E × ℝ, L p = ⟪ξ, p.1⟫_ℝ + c * p.2 := by
      intro p
      have hp : p = (p.1, 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, smul_eq_mul]
      have hL1 : L (p.1, 0) = L₁ p.1 := rfl
      have hξ : L₁ p.1 = ⟪ξ, p.1⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      rw [hL1, hξ, mul_comm p.2 c]
    have hu_pos : 0 < u := by simpa using hLu 0 (zero_mem_referenceCone a b)
    have hc_neg : c < 0 := by
      have hLneg : L ((0 : E), (-1 : ℝ)) = -c := by simp [hL_eq]
      linarith
    have hLq : ∀ q ∈ (ConvexCone.hull ℝ S : Set (E × ℝ)), L q ≤ 0 := by
      intro q hq
      by_contra hpos
      push Not at hpos
      have ht : 0 < u / L q := div_pos hu_pos hpos
      have hlt : L ((u / L q) • q) < u :=
        hLu _ (mem_referenceCone_of_mem ((ConvexCone.hull ℝ S).smul_mem ht hq))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
      exact lt_irrefl u hlt
    have hcinv_pos : 0 < (-c)⁻¹ := inv_pos.mpr (neg_pos.mpr hc_neg)
    refine ⟨(-c)⁻¹ • ξ, fun i ↦ ?_⟩
    have hle : L (a i, b i) ≤ 0 :=
      hLq _ (ConvexCone.subset_hull (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    rw [hL_eq] at hle
    change ⟪ξ, a i⟫_ℝ + c * b i ≤ 0 at hle
    rw [real_inner_smul_right, real_inner_comm ξ (a i)]
    have h1 : ⟪ξ, a i⟫_ℝ ≤ (-c) * b i := by linarith
    have h2 : (-c)⁻¹ * ⟪ξ, a i⟫_ℝ ≤ (-c)⁻¹ * ((-c) * b i) :=
      mul_le_mul_of_nonneg_left h1 hcinv_pos.le
    rwa [← mul_assoc, inv_mul_cancel₀ (neg_pos.mpr hc_neg).ne', one_mul] at h2

/-- A linear inequality family `⟪a i, x⟫ ≤ b i` indexed by `i : ι` is continuous when the index
space `ι` is compact and both `a : ι → E` and `b : ι → ℝ` are continuous. -/
@[expose] def IsContinuousLinearFamily {ι E : Type*} [TopologicalSpace ι] [TopologicalSpace E]
    (a : ι → E) (b : ι → ℝ) : Prop :=
  CompactSpace ι ∧ Continuous a ∧ Continuous b

/-- Definitional unfolding of `IsContinuousLinearFamily`. -/
theorem isContinuousLinearFamily_def {ι E : Type*} [TopologicalSpace ι] [TopologicalSpace E]
    (a : ι → E) (b : ι → ℝ) :
    IsContinuousLinearFamily a b = (CompactSpace ι ∧ Continuous a ∧ Continuous b) :=
  rfl

/-- Unfolding equivalence for `IsContinuousLinearFamily`. -/
@[simp, grind =]
theorem isContinuousLinearFamily_iff {ι E : Type*} [TopologicalSpace ι] [TopologicalSpace E]
    {a : ι → E} {b : ι → ℝ} :
    IsContinuousLinearFamily a b ↔ CompactSpace ι ∧ Continuous a ∧ Continuous b :=
  Iff.rfl

end ReferenceCone

/-! ### 2. Uncertain Linear Systems, Minkowski Gauge, and Chuong–Jeyakumar RRF -/

section RRFAndGauge

/-- Unit product closed ball `closedBall 0 1 ×ˢ closedBall 0 1` in `EuclideanSpace ℝ (Fin n) × ℝ`.
-/
@[expose] noncomputable def euclideanBallUncertainty (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

/-- Definitional unfolding of `euclideanBallUncertainty`. -/
theorem euclideanBallUncertainty_def (n : ℕ) :
    euclideanBallUncertainty n = Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 :=
  rfl

/-- Membership characterization for `euclideanBallUncertainty`. -/
@[simp, grind =]
theorem mem_euclideanBallUncertainty_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ euclideanBallUncertainty n ↔ ‖z.1‖ ≤ 1 ∧ |z.2| ≤ 1 := by
  rw [euclideanBallUncertainty_def, Set.mem_prod, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_zero_right, dist_zero_right, Real.norm_eq_abs]

/-- `euclideanBallUncertainty n` is convex. -/
theorem convex_euclideanBallUncertainty (n : ℕ) : Convex ℝ (euclideanBallUncertainty n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).prod (convex_closedBall (0 : ℝ) 1)

/-- `euclideanBallUncertainty n` is compact. -/
theorem isCompact_euclideanBallUncertainty (n : ℕ) : IsCompact (euclideanBallUncertainty n) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).prod (isCompact_closedBall (0 : ℝ) 1)

/-- The origin `(0, 0)` lies in the interior of `euclideanBallUncertainty n`. -/
theorem zero_mem_interior_euclideanBallUncertainty (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ interior (euclideanBallUncertainty n) := by
  rw [euclideanBallUncertainty_def, interior_prod_eq]
  exact ⟨interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one),
    interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)⟩

/-- `euclideanBallUncertainty n` is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_euclideanBallUncertainty (n : ℕ) :
    Convex.IsCenteredSymmetricConvexBody (euclideanBallUncertainty n) := by
  refine ⟨convex_euclideanBallUncertainty n, (isCompact_euclideanBallUncertainty n).isClosed,
    (isCompact_euclideanBallUncertainty n).isBounded,
    zero_mem_interior_euclideanBallUncertainty n, fun z hz ↦ ?_⟩
  simpa using hz

/-- Sublinearity of the Minkowski gauge `gauge ω` for any convex set `ω` with `0 ∈ interior ω`. -/
theorem minkowskiGauge_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω) :
    (∀ x y : E, gauge ω (x + y) ≤ gauge ω x + gauge ω y) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ x : E, gauge ω (c • x) = c * gauge ω x) := by
  have habs : Absorbent ℝ ω := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hω0)
  exact ⟨gauge_add_le hωc habs, fun c hc x ↦ gauge_smul_of_nonneg hc x⟩

/-- Continuity of the Minkowski gauge `gauge ω` for any convex set `ω` with `0 ∈ interior ω`. -/
theorem minkowskiGauge_continuous {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω) :
    Continuous (gauge ω) :=
  continuous_gauge hωc (mem_interior_iff_mem_nhds.mp hω0)

/-- Sublevel characterization `closure ω = {x | gauge ω x ≤ 1}` for convex `ω` with
`0 ∈ interior ω`. -/
theorem mem_closure_iff_minkowskiGauge_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω) :
    ∀ x : E, x ∈ closure ω ↔ gauge ω x ≤ 1 :=
  fun _ ↦ (gauge_le_one_iff_mem_closure hωc (mem_interior_iff_mem_nhds.mp hω0)).symm

/-- The closure of a bounded centrally symmetric convex set with `0 ∈ interior ω` is a
`Convex.IsCenteredSymmetricConvexBody`. -/
theorem isCenteredSymmetricConvexBody_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω)
    (hωb : Bornology.IsBounded ω) (hωs : ∀ x ∈ ω, -x ∈ ω) :
    Convex.IsCenteredSymmetricConvexBody (closure ω) :=
  ⟨hωc.closure, isClosed_closure, hωb.closure, interior_mono subset_closure hω0,
    Set.MapsTo.closure hωs continuous_neg⟩

/-- Taking the closure preserves the Minkowski gauge of a convex set with `0 ∈ interior ω`. -/
theorem gauge_closure_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω) :
    gauge (closure ω) = gauge ω := by
  ext x
  have hω_nhds : ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hω0
  have hcl_nhds : closure ω ∈ 𝓝 (0 : E) :=
    mem_interior_iff_mem_nhds.mp (interior_mono subset_closure hω0)
  refine le_antisymm (gauge_mono (absorbent_nhds_zero hω_nhds) subset_closure x) ?_
  refine le_csInf (absorbent_nhds_zero hcl_nhds).gauge_set_nonempty ?_
  rintro r ⟨hr, y, hy, rfl⟩
  rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
  exact mul_le_of_le_one_right hr.le ((mem_closure_iff_minkowskiGauge_le_one hωc hω0 y).mp hy)

/-- When `ω` is convex, bounded, centrally symmetric, and contains `0` in its interior, `gauge ω`
satisfies the three norm axioms (via `Convex.IsCenteredSymmetricConvexBody (closure ω)`). -/
theorem minkowskiGauge_isNorm_of_bounded_symmetric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : Set E} (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω)
    (hωb : Bornology.IsBounded ω) (hωs : ∀ x ∈ ω, -x ∈ ω) :
    (∀ x : E, gauge ω x = 0 ↔ x = 0) ∧
      (∀ c : ℝ, ∀ x : E, gauge ω (c • x) = |c| * gauge ω x) ∧
      (∀ x y : E, gauge ω (x + y) ≤ gauge ω x + gauge ω y) := by
  have hK : Convex.IsCenteredSymmetricConvexBody (closure ω) :=
    isCenteredSymmetricConvexBody_closure hωc hω0 hωb hωs
  have hgauge : gauge (closure ω) = gauge ω := gauge_closure_eq hωc hω0
  refine ⟨fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · simpa [hgauge] using hK.gauge_eq_zero_iff (x := x)
  · simpa [hgauge] using hK.gauge_smul c x
  · simpa [hgauge] using hK.gauge_add_le x y

/-- **Chuong–Jeyakumar exact RRF formula** for finite uncertain linear inequality systems in
`EuclideanSpace ℝ (Fin n)`. -/
theorem chuongJeyakumar_exact_rrf {p n : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n)} {b : Fin p → ℝ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hZc : Convex ℝ Z) (hZk : IsCompact Z)
    (hZ0 : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ interior Z)
    (hnom : (LinearProgramming.robustCounterpartFeasible a b Z 0).Nonempty) :
    LinearProgramming.radiusRobustFeas a b Z =
      sInf (gauge Z '' LinearProgramming.hypographSet a b) :=
  LinearProgramming.radiusRobustFeas_eq_sInf_gauge hZc hZk hZ0 hnom

/-- **Chuong–Jeyakumar exact RRF formula** specialized to the Euclidean unit ball
`LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))` in `ℝⁿ × ℝ`. -/
theorem chuongJeyakumar_exact_rrf_euclideanBall {p n : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n)} {b : Fin p → ℝ}
    (hnom : (LinearProgramming.robustCounterpartFeasible a b
      (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))) 0).Nonempty) :
    LinearProgramming.radiusRobustFeas a b
        (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))) =
      sInf (gauge (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))) ''
        LinearProgramming.hypographSet a b) :=
  chuongJeyakumar_exact_rrf
    (LinearProgramming.convex_eucProdClosedBall (EuclideanSpace ℝ (Fin n)))
    (LinearProgramming.isCompact_eucProdClosedBall (EuclideanSpace ℝ (Fin n)))
    (LinearProgramming.zero_mem_interior_eucProdClosedBall (EuclideanSpace ℝ (Fin n))) hnom

end RRFAndGauge

/-! ### 3. Voronoi Cells in `ℝ²` -/

section VoronoiCells

/-- Closed Voronoi cell of site `i : Fin m` for a planar sensor configuration
`s : Fin m → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def voronoiCellOf {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ j : Fin m, j ≠ i → dist p (s i) ≤ dist p (s j)}

/-- Definitional unfolding of `voronoiCellOf`. -/
theorem voronoiCellOf_def {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    voronoiCellOf s i = {p | ∀ j : Fin m, j ≠ i → dist p (s i) ≤ dist p (s j)} :=
  rfl

/-- Membership characterization for `voronoiCellOf`. -/
@[simp, grind =]
theorem mem_voronoiCellOf_iff {m : ℕ} {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ voronoiCellOf s i ↔ ∀ j : Fin m, j ≠ i → dist p (s i) ≤ dist p (s j) :=
  Iff.rfl

/-- Equivalence between indexed `voronoiCellOf s i` and `Metric.voronoiCell (Set.range s) (s i)`.
-/
theorem voronoiCellOf_eq_metricVoronoiCell {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2))
    (i : Fin m) :
    voronoiCellOf s i = Metric.voronoiCell (Set.range s) (s i) := by
  ext p
  simp only [mem_voronoiCellOf_iff, Metric.mem_voronoiCell_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h j
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact h j hji
  · intro h j _
    exact h j

/-- Every sensor site `s i` belongs to its own closed Voronoi cell `voronoiCellOf s i`. -/
theorem self_mem_voronoiCellOf {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    s i ∈ voronoiCellOf s i := by
  rw [voronoiCellOf_eq_metricVoronoiCell]
  exact Metric.self_mem_voronoiCell (Set.range s) (s i)

/-- For pairwise distinct sensor locations (`Function.Injective s`), each site `s i` lies in the
topological interior of its own Voronoi cell and does not belong to any other site's closed Voronoi
cell. -/
theorem self_mem_interior_voronoiCellOf {m : ℕ} {s : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hs : Function.Injective s) (i : Fin m) :
    s i ∈ interior (voronoiCellOf s i) ∧ ∀ j : Fin m, j ≠ i → s i ∉ voronoiCellOf s j := by
  refine ⟨?_, fun j hji hmem ↦ ?_⟩
  · rw [voronoiCellOf_eq_metricVoronoiCell]
    exact interior_maximal (Metric.openVoronoiCell_subset_voronoiCell (Set.range s) (s i))
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range s) (s i))
      (Metric.self_mem_openVoronoiCell (Set.range s) (s i))
  · have hle : dist (s i) (s j) ≤ dist (s i) (s i) := hmem i hji.symm
    rw [dist_self] at hle
    exact hji (hs (dist_eq_zero.mp (le_antisymm hle dist_nonneg))).symm

/-- For any nonempty finite sensor array (`[NeZero m]`), the closed Voronoi cells cover `ℝ²`. -/
theorem iUnion_voronoiCellOf_eq_univ {m : ℕ} [NeZero m]
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (⋃ i : Fin m, voronoiCellOf s i) = Set.univ := by
  have hne : (Set.range s).Nonempty := ⟨s 0, ⟨0, rfl⟩⟩
  have huniv := Metric.iUnion_voronoiCell_of_finite (Set.finite_range s) hne
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hp : p ∈ ⋃ x ∈ Set.range s, Metric.voronoiCell (Set.range s) x := huniv ▸ Set.mem_univ p
  simp only [Set.mem_iUnion, Set.mem_range] at hp
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp
  exact ⟨i, (voronoiCellOf_eq_metricVoronoiCell s i).symm ▸ hi⟩

/-- Every `voronoiCellOf s i` is convex in `ℝ²`. -/
theorem convex_voronoiCellOf {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    Convex ℝ (voronoiCellOf s i) := by
  rw [voronoiCellOf_eq_metricVoronoiCell]
  exact Metric.convex_voronoiCell (Set.range s) (s i)

/-- Every `voronoiCellOf s i` is closed in `ℝ²`. -/
theorem isClosed_voronoiCellOf {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    IsClosed (voronoiCellOf s i) := by
  rw [voronoiCellOf_eq_metricVoronoiCell]
  exact Metric.isClosed_voronoiCell (Set.range s) (s i)

/-- Every `voronoiCellOf s i` is Borel measurable in `ℝ²`. -/
theorem measurableSet_voronoiCellOf {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    MeasurableSet (voronoiCellOf s i) :=
  (isClosed_voronoiCellOf s i).measurableSet

/-- Half-space representation of `voronoiCellOf s i`:
`voronoiCellOf s i = {p | ∀ j ≠ i, ⟪(2 : ℝ) • (s j - s i), p⟫_ℝ ≤ ‖s j‖ ^ 2 - ‖s i‖ ^ 2}`. -/
theorem voronoiCellOf_eq_halfSpaces {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    voronoiCellOf s i =
      {p | ∀ j : Fin m, j ≠ i → ⟪(2 : ℝ) • (s j - s i), p⟫_ℝ ≤ ‖s j‖ ^ 2 - ‖s i‖ ^ 2} := by
  ext p
  simp only [mem_voronoiCellOf_iff, Metric.dist_le_dist_iff_mem_bisectorHalfSpace,
    Metric.mem_bisectorHalfSpace_iff, Set.mem_ofPred_eq, real_inner_smul_left]
  refine forall₂_congr fun j _ ↦ ?_
  rw [real_inner_comm (s j - s i) p]

end VoronoiCells

/-! ### 4. Directional Sensing Model -/

section DirectionalSensing

/-- A planar directional sensor parameterized by its 2D location `loc`, sensing range `range`,
orientation angle `orientation` (in radians relative to the positive x-axis), and angular field
of view `fov` (in radians). -/
@[ext]
structure DirectionalSensor where
  /-- Two-dimensional sensor location in `ℝ²`. -/
  loc : EuclideanSpace ℝ (Fin 2)
  /-- Maximum Euclidean sensing range `r_s`. -/
  range : ℝ
  /-- Orientation angle `o` in radians relative to the positive x-axis. -/
  orientation : ℝ
  /-- Angular field of view `θ_s` in radians. -/
  fov : ℝ

/-- Closed planar sensing sector centered at `s` with radius `r`, boresight orientation `o`, and
field-of-view angle `θ`. -/
@[expose] def sensingSector (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.annularSector s 0 r o θ

/-- Definitional unfolding of `sensingSector`. -/
theorem sensingSector_def (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    sensingSector s r o θ = EuclideanGeometry.annularSector s 0 r o θ :=
  rfl

/-- Membership characterization for `sensingSector`. -/
@[simp, grind =]
theorem mem_sensingSector_iff {s p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ sensingSector s r o θ ↔
      dist p s ≤ r ∧ ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪EuclideanGeometry.unitDir o, p - s⟫_ℝ := by
  rw [sensingSector_def, EuclideanGeometry.mem_annularSector_iff]
  exact and_iff_right_of_imp fun _ ↦ dist_nonneg

/-- Every `sensingSector` is closed in `ℝ²`. -/
theorem isClosed_sensingSector (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsClosed (sensingSector s r o θ) :=
  EuclideanGeometry.isClosed_annularSector s 0 r o θ

/-- Every `sensingSector` is Borel measurable in `ℝ²`. -/
theorem measurableSet_sensingSector (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    MeasurableSet (sensingSector s r o θ) :=
  EuclideanGeometry.measurableSet_annularSector s 0 r o θ

/-- Every `sensingSector` is compact in `ℝ²`. -/
theorem isCompact_sensingSector (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    IsCompact (sensingSector s r o θ) :=
  EuclideanGeometry.isCompact_annularSector s 0 r o θ

/-- Planar region covered by a `DirectionalSensor`. -/
@[expose] def DirectionalSensor.coveredSet (sensor : DirectionalSensor) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  sensingSector sensor.loc sensor.range sensor.orientation sensor.fov

/-- Definitional unfolding of `DirectionalSensor.coveredSet`. -/
theorem DirectionalSensor.coveredSet_def (sensor : DirectionalSensor) :
    sensor.coveredSet =
      sensingSector sensor.loc sensor.range sensor.orientation sensor.fov :=
  rfl

/-- Angle characterization of `sensingSector` for `p ≠ s` and `0 ≤ θ ≤ 2 * π`:
`p ∈ sensingSector s r o θ` if and only if `dist p s ≤ r` and the unoriented angle between `p - s`
and `EuclideanGeometry.unitDir o` is at most `θ / 2`. -/
theorem mem_sensingSector_iff_angle {s p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hps : p ≠ s) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    p ∈ sensingSector s r o θ ↔
      dist p s ≤ r ∧
        InnerProductGeometry.angle (p - s) (EuclideanGeometry.unitDir o) ≤ θ / 2 := by
  rw [mem_sensingSector_iff]
  refine and_congr_right fun _ ↦ ?_
  have hnorm_pos : 0 < ‖p - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hps)
  have hcos : ⟪EuclideanGeometry.unitDir o, p - s⟫_ℝ =
      ‖p - s‖ * Real.cos (InnerProductGeometry.angle (p - s) (EuclideanGeometry.unitDir o)) := by
    rw [InnerProductGeometry.cos_angle, EuclideanGeometry.norm_unitDir, mul_one,
      mul_div_cancel₀ _ hnorm_pos.ne', real_inner_comm]
  rw [hcos, mul_le_mul_iff_right₀ hnorm_pos]
  have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hang : InnerProductGeometry.angle (p - s) (EuclideanGeometry.unitDir o) ∈
      Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  exact Real.strictAntiOn_cos.le_iff_ge hhalf hang

end DirectionalSensing

/-! ### 5. Benchmark Instantiations and Sanity Checks -/

section Benchmarks

/-- Concrete benchmark directional sensor at `(1, 2)` with range `100`, orientation `π / 4`, and
field of view `π / 3`. -/
noncomputable def benchmarkDirectionalSensor : DirectionalSensor where
  loc := !₂[1, 2]
  range := 100
  orientation := Real.pi / 4
  fov := Real.pi / 3

/-- The planar Lebesgue area of `benchmarkDirectionalSensor.coveredSet` equals `5000 * π / 3`. -/
theorem measureReal_benchmarkDirectionalSensor_coveredSet :
    volume.real benchmarkDirectionalSensor.coveredSet = 5000 * Real.pi / 3 := by
  rw [DirectionalSensor.coveredSet_def, sensingSector_def]
  dsimp [benchmarkDirectionalSensor]
  rw [EuclideanGeometry.measureReal_annularSector_zero _ (by norm_num) (by positivity)
    (by linarith [Real.pi_pos])]
  ring

/-- Concrete non-collinear 3-site planar Voronoi configuration `{(0, 0), (2, 0), (0, 2)}`. -/
noncomputable def benchmarkVoronoiSites : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[2, 0], !₂[0, 2]]

/-- The three sites of `benchmarkVoronoiSites` are pairwise distinct. -/
theorem benchmarkVoronoiSites_injective : Function.Injective benchmarkVoronoiSites := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [benchmarkVoronoiSites] at hij ⊢

/-- Each site of `benchmarkVoronoiSites` lies in the interior of its Voronoi cell and outside the
other two Voronoi cells. -/
theorem benchmarkVoronoiSites_zero_mem_interior :
    benchmarkVoronoiSites 0 ∈ interior (voronoiCellOf benchmarkVoronoiSites 0) ∧
      benchmarkVoronoiSites 0 ∉ voronoiCellOf benchmarkVoronoiSites 1 :=
  ⟨(self_mem_interior_voronoiCellOf benchmarkVoronoiSites_injective 0).1,
    (self_mem_interior_voronoiCellOf benchmarkVoronoiSites_injective 0).2 1 (by decide)⟩

/-- Consistency witness via `consistent_iff_neg_unit_notMem_referenceCone` for the planar system
`x₀ ≤ 1, x₁ ≤ 1`. -/
theorem benchmarkConsistentSystem_notMem_referenceCone :
    ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) ∉
      referenceCone (![!₂[(1 : ℝ), 0], !₂[0, 1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ![1, 1] := by
  rw [← consistent_iff_neg_unit_notMem_referenceCone]
  refine ⟨0, fun i ↦ ?_⟩
  fin_cases i <;> simp

end Benchmarks

end Papers.arxiv_2510_19407

end
