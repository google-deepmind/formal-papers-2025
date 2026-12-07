module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "A Radius of
   Robust Feasibility Approach to Directional Sensors in Uncertain Terrain", arXiv:2510.19407
   (v2), https://arxiv.org/abs/2510.19407. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19407.RobustVoronoiRRF
public import Papers.arxiv_2510_19407.SensingGeometry

/-!
# Sections 4.2 & 5.2–6: Collaborative Orientation Optimization (LV-ROO and IV-ROO)

This module formalizes Sections 4.2, 5.2, 5.3, 5.4, and 6 of Vanshika Datta and C. Nahak,
*A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain*
(`arXiv:2510.19407v2`), under standard Lean axioms:

1. **RRF clamping, incremental coverage gain, and boundary avoidance filtering**: `clampRRF`
   with interval containment and idempotence (`clampRRF_mem_Icc`, `clampRRF_eq_self`),
   `incrementalCoverageGain` (`incrementalCoverageGain_lt_iff`), `filterBoundaryVertices`, and
   rectangular domain boundary distance `rectBoundaryDist` with `le_rectBoundaryDist_iff`.
2. **Localized Voronoi-based robust orientation optimization (LV-ROO)**: `vertexAngle`,
   `candidateCoverage`, finite candidate maximizer `lvrooSelectVertex` (`lvrooSelectVertex_mem`,
   `le_score_lvrooSelectVertex`), and `lvrooOptimalOrientation`.
3. **Collaborative directional adjustment and IV-ROO termination**: inter-sensor sector
   disjointness (`disjoint_sensingSector_of_dist_gt`, `disjoint_sensingSector_of_nominal_dist_gt`),
   the 20 m overlap buffer witness `example_overlapping_sensors_buffer`, and the deterministic
   finite-state IV-ROO transition system (`selectedVertex`, `RankProfileInBounds`, `IVROOState`,
   `initialIVROOState`, `minOverlapRank`, `IsActivePairConflict`, `HasResolvableConflict`,
   `ivrooPairs`, `ivrooPairStep`, `ivrooStep`, `remainingBudget`, `rankProfileInBounds_ivrooStep`,
   `mono_ivrooStep`, `remainingBudget_ivrooStep_lt`, `ivrooRun`,
   `ivrooRun_terminates_without_resolvableConflict`).
4. **Oracle performance ratio and `[0, 1000] × [0, 1000]` deployment witnesses**:
   `oraclePerformanceRatio`, `oraclePerformanceRatio_bounds`, `intendedFourSensorSites`,
   `intendedFourSensorSites_injective`, `voronoiCellOf_intendedFourSensorSites_zero`,
   `centerVertex_mem_voronoiCellOf_intendedFourSensorSites`, `rectBoundaryDist_centerVertex_ge`,
   `dsnRRF_intendedFourSensorSites_pos`, `hundred_lt_dsnRRF_intendedFourSensorSites`,
   `ivrooRun_intendedConflict_resolves`, and `ivrooRun_exhaustion_fallback_resolves`.

## Main declarations

- `Papers.arxiv_2510_19407.clampRRF`, `Papers.arxiv_2510_19407.clampRRF_def`,
  `Papers.arxiv_2510_19407.clampRRF_mem_Icc`, `Papers.arxiv_2510_19407.clampRRF_eq_self`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain_def`,
  `Papers.arxiv_2510_19407.incrementalCoverageGain_lt_iff`,
  `Papers.arxiv_2510_19407.filterBoundaryVertices`,
  `Papers.arxiv_2510_19407.mem_filterBoundaryVertices_iff`,
  `Papers.arxiv_2510_19407.rectBoundaryDist`,
  `Papers.arxiv_2510_19407.le_rectBoundaryDist_iff`.
- `Papers.arxiv_2510_19407.vertexAngle`, `Papers.arxiv_2510_19407.candidateCoverage`,
  `Papers.arxiv_2510_19407.lvrooSelectVertex`, `Papers.arxiv_2510_19407.lvrooSelectVertex_mem`,
  `Papers.arxiv_2510_19407.le_score_lvrooSelectVertex`,
  `Papers.arxiv_2510_19407.lvrooOptimalOrientation`.
- `Papers.arxiv_2510_19407.disjoint_sensingSector_of_dist_gt`,
  `Papers.arxiv_2510_19407.disjoint_sensingSector_of_nominal_dist_gt`,
  `Papers.arxiv_2510_19407.example_overlapping_sensors_buffer`,
  `Papers.arxiv_2510_19407.selectedVertex`, `Papers.arxiv_2510_19407.RankProfileInBounds`,
  `Papers.arxiv_2510_19407.IVROOState`, `Papers.arxiv_2510_19407.initialIVROOState`,
  `Papers.arxiv_2510_19407.minOverlapRank`, `Papers.arxiv_2510_19407.minOverlapRank_lt`,
  `Papers.arxiv_2510_19407.overlap_minOverlapRank_le`,
  `Papers.arxiv_2510_19407.IsActivePairConflict`, `Papers.arxiv_2510_19407.HasResolvableConflict`,
  `Papers.arxiv_2510_19407.ivrooPairs`, `Papers.arxiv_2510_19407.ivrooPairStep`,
  `Papers.arxiv_2510_19407.ivrooStep`, `Papers.arxiv_2510_19407.remainingBudget`,
  `Papers.arxiv_2510_19407.rankProfileInBounds_ivrooStep`, `Papers.arxiv_2510_19407.mono_ivrooStep`,
  `Papers.arxiv_2510_19407.remainingBudget_ivrooStep_lt`, `Papers.arxiv_2510_19407.ivrooRun`,
  `Papers.arxiv_2510_19407.ivrooRun_terminates_without_resolvableConflict`.
- `Papers.arxiv_2510_19407.oraclePerformanceRatio`,
  `Papers.arxiv_2510_19407.oraclePerformanceRatio_bounds`,
  `Papers.arxiv_2510_19407.intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.intendedFourSensorSites_injective`,
  `Papers.arxiv_2510_19407.voronoiCellOf_intendedFourSensorSites_zero`,
  `Papers.arxiv_2510_19407.centerVertex_mem_voronoiCellOf_intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.rectBoundaryDist_centerVertex_ge`,
  `Papers.arxiv_2510_19407.dsnRRF_intendedFourSensorSites_pos`,
  `Papers.arxiv_2510_19407.hundred_lt_dsnRRF_intendedFourSensorSites`,
  `Papers.arxiv_2510_19407.ivrooRun_intendedConflict_resolves`,
  `Papers.arxiv_2510_19407.ivrooRun_exhaustion_fallback_resolves`.

## Source correspondence

`main.tex` (Sections 4.2 & 5.2–6):
- Section 4.2(3) & Section 5.3 (RRF bounds `[r_min, r_max]` and incremental coverage stopping
  criterion): `clampRRF`, `clampRRF_def`, `clampRRF_mem_Icc`, `clampRRF_eq_self`,
  `incrementalCoverageGain`, `incrementalCoverageGain_def`, `incrementalCoverageGain_lt_iff`.
- Section 4.2(3), Section 5.2.2 & Section 5.4 (Algorithm 2 Step 1):
  `filterBoundaryVertices`, `mem_filterBoundaryVertices_iff`, `rectBoundaryDist`,
  `le_rectBoundaryDist_iff`.
- Section 4.2(1) & Section 5.1 (Algorithm 1, LV-ROO): `vertexAngle`, `candidateCoverage`,
  `lvrooSelectVertex`, `lvrooSelectVertex_mem`, `le_score_lvrooSelectVertex`,
  `lvrooOptimalOrientation`.
- Section 4.2(2), Example 4.2, Section 5.2.1 & Section 5.4 (Algorithm 2 Step 3, IV-ROO):
  `disjoint_sensingSector_of_dist_gt`, `disjoint_sensingSector_of_nominal_dist_gt`,
  `example_overlapping_sensors_buffer`, `selectedVertex`, `RankProfileInBounds`, `IVROOState`,
  `initialIVROOState`, `minOverlapRank`, `IsActivePairConflict`, `HasResolvableConflict`,
  `ivrooPairs`, `ivrooPairStep`, `ivrooStep`, `remainingBudget`, `rankProfileInBounds_ivrooStep`,
  `mono_ivrooStep`, `remainingBudget_ivrooStep_lt`, `ivrooRun`,
  `ivrooRun_terminates_without_resolvableConflict`.
- Section 6.2 & Section 6.3 (Performance metric and `[0, 1000] × [0, 1000]` deployment):
  `oraclePerformanceRatio`, `oraclePerformanceRatio_bounds`, `intendedFourSensorSites`,
  `intendedFourSensorSites_injective`, `voronoiCellOf_intendedFourSensorSites_zero`,
  `centerVertex_mem_voronoiCellOf_intendedFourSensorSites`, `rectBoundaryDist_centerVertex_ge`,
  `dsnRRF_intendedFourSensorSites_pos`, `hundred_lt_dsnRRF_intendedFourSensorSites`,
  `ivrooRun_intendedConflict_resolves`, `ivrooRun_exhaustion_fallback_resolves`.
-/

public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2510_19407

private lemma dist_planar_eq (x₀ y₀ x₁ y₁ : ℝ) :
    dist (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) !₂[x₁, y₁] =
      Real.sqrt ((x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

/-! ### 1. RRF Clamping and Boundary Avoidance Filtering -/

section ClampingAndBoundary

/-- Clamps a computed radius of robust feasibility `ρ` to the admissible interval
`[rMin, rMax]` via `min rMax (max rMin ρ)`. -/
@[expose] noncomputable def clampRRF (rMin rMax ρ : ℝ) : ℝ :=
  min rMax (max rMin ρ)

/-- Definitional unfolding of `clampRRF`. -/
theorem clampRRF_def (rMin rMax ρ : ℝ) :
    clampRRF rMin rMax ρ = min rMax (max rMin ρ) :=
  rfl

/-- Whenever `rMin ≤ rMax`, the clamped value `clampRRF rMin rMax ρ` belongs to
`Set.Icc rMin rMax`. -/
theorem clampRRF_mem_Icc {rMin rMax ρ : ℝ} (h : rMin ≤ rMax) :
    clampRRF rMin rMax ρ ∈ Set.Icc rMin rMax := by
  rw [clampRRF_def, Set.mem_Icc]
  exact ⟨le_min h (le_max_left rMin ρ), min_le_left rMax _⟩

/-- When `ρ` already lies in `Set.Icc rMin rMax`, clamping leaves `ρ` unchanged. -/
theorem clampRRF_eq_self {rMin rMax ρ : ℝ} (h : ρ ∈ Set.Icc rMin rMax) :
    clampRRF rMin rMax ρ = ρ := by
  rw [clampRRF_def, max_eq_right h.1, min_eq_right h.2]

/-- Incremental coverage area gain `A₂ - A₁` obtained by adding a sensor (Section 5.3). -/
@[expose] def incrementalCoverageGain (A₁ A₂ : ℝ) : ℝ :=
  A₂ - A₁

/-- Definitional unfolding of `incrementalCoverageGain`. -/
theorem incrementalCoverageGain_def (A₁ A₂ : ℝ) :
    incrementalCoverageGain A₁ A₂ = A₂ - A₁ :=
  rfl

/-- Incremental coverage stopping condition `incrementalCoverageGain A₁ A₂ < δ ↔ A₂ - A₁ < δ`. -/
@[simp, grind =]
theorem incrementalCoverageGain_lt_iff {A₁ A₂ δ : ℝ} :
    incrementalCoverageGain A₁ A₂ < δ ↔ A₂ - A₁ < δ :=
  Iff.rfl

/-- Filters a finite set of candidate Voronoi vertices to retain only those at boundary distance
at least `ε`. -/
@[expose] noncomputable def filterBoundaryVertices (vertices : Finset (EuclideanSpace ℝ (Fin 2)))
    (bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  vertices.filter (fun v ↦ ε ≤ bdryDist v)

/-- Definitional unfolding of `filterBoundaryVertices`. -/
theorem filterBoundaryVertices_def (vertices : Finset (EuclideanSpace ℝ (Fin 2)))
    (bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) :
    filterBoundaryVertices vertices bdryDist ε = vertices.filter (fun v ↦ ε ≤ bdryDist v) :=
  rfl

/-- Membership characterization for `filterBoundaryVertices`. -/
@[grind =]
theorem mem_filterBoundaryVertices_iff {vertices : Finset (EuclideanSpace ℝ (Fin 2))}
    {bdryDist : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ filterBoundaryVertices vertices bdryDist ε ↔ v ∈ vertices ∧ ε ≤ bdryDist v := by
  rw [filterBoundaryVertices_def, Finset.mem_filter]

/-- Signed distance from a planar point `p` to the boundary of the axis-aligned rectangle
`[0, L] × [0, W]`. -/
@[expose] noncomputable def rectBoundaryDist (L W : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (min (p 0) (L - p 0)) (min (p 1) (W - p 1))

/-- Definitional unfolding of `rectBoundaryDist`. -/
theorem rectBoundaryDist_def (L W : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rectBoundaryDist L W p = min (min (p 0) (L - p 0)) (min (p 1) (W - p 1)) :=
  rfl

/-- Equivalence between `ε ≤ rectBoundaryDist L W p` and membership of `(p 0, p 1)` in the
inset rectangle `Set.Icc ε (L - ε) ×ˢ Set.Icc ε (W - ε)`. -/
theorem le_rectBoundaryDist_iff {L W ε : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    ε ≤ rectBoundaryDist L W p ↔ p 0 ∈ Set.Icc ε (L - ε) ∧ p 1 ∈ Set.Icc ε (W - ε) := by
  rw [rectBoundaryDist_def, le_min_iff, le_min_iff, le_min_iff, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩

end ClampingAndBoundary

/-! ### 2. Localized Voronoi-Based Robust Orientation Optimization (LV-ROO) -/

section LocalizedOrientationOptimization

/-- Boresight angle `Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0)` in `(-π, π]` from nominal sensor
position `s₀` toward candidate vertex `v`. -/
@[expose] noncomputable def vertexAngle (s₀ v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0)

/-- Definitional unfolding of `vertexAngle`. -/
theorem vertexAngle_def (s₀ v : EuclideanSpace ℝ (Fin 2)) :
    vertexAngle s₀ v = Real.arctan2 (v 1 - s₀ 1) (v 0 - s₀ 0) :=
  rfl

/-- `vertexAngle s₀ v` always lies in `Set.Ioc (-π) π`. -/
theorem vertexAngle_mem_Ioc (s₀ v : EuclideanSpace ℝ (Fin 2)) :
    vertexAngle s₀ v ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc _ _

/-- Worst-case cell coverage area of a sensor nominally at `s₀` with robustness radius `ρ`,
sensing range `r`, and field of view `θ` when oriented toward vertex `v` inside cell `VC`. -/
@[expose] noncomputable def candidateCoverage (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ r θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sectorCellArea (robustSensorPosToward s₀ v ρ) r (vertexAngle s₀ v) θ VC

/-- Definitional unfolding of `candidateCoverage`. -/
theorem candidateCoverage_def (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ r θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    candidateCoverage s₀ ρ r θ VC v =
      sectorCellArea (robustSensorPosToward s₀ v ρ) r (vertexAngle s₀ v) θ VC :=
  rfl

/-- Selects a candidate vertex from a nonempty finite candidate set `candidates` maximizing
`score`. -/
@[expose] noncomputable def lvrooSelectVertex (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Finset.exists_max_image candidates score hcand)

/-- Definitional unfolding of `lvrooSelectVertex`. -/
theorem lvrooSelectVertex_def (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooSelectVertex candidates hcand score =
      Classical.choose (Finset.exists_max_image candidates score hcand) :=
  rfl

/-- The vertex chosen by `lvrooSelectVertex` belongs to `candidates`. -/
theorem lvrooSelectVertex_mem (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooSelectVertex candidates hcand score ∈ candidates :=
  (Classical.choose_spec (Finset.exists_max_image candidates score hcand)).1

/-- Every vertex in `candidates` has score at most that of `lvrooSelectVertex`. -/
theorem le_score_lvrooSelectVertex (candidates : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcand : candidates.Nonempty) (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ v ∈ candidates, score v ≤ score (lvrooSelectVertex candidates hcand score) :=
  (Classical.choose_spec (Finset.exists_max_image candidates score hcand)).2

/-- Optimal localized orientation angle from nominal sensor position `s₀` toward the highest-scoring
candidate vertex in `candidates`. -/
@[expose] noncomputable def lvrooOptimalOrientation (s₀ : EuclideanSpace ℝ (Fin 2))
    (candidates : Finset (EuclideanSpace ℝ (Fin 2))) (hcand : candidates.Nonempty)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  vertexAngle s₀ (lvrooSelectVertex candidates hcand score)

/-- Definitional unfolding of `lvrooOptimalOrientation`. -/
theorem lvrooOptimalOrientation_def (s₀ : EuclideanSpace ℝ (Fin 2))
    (candidates : Finset (EuclideanSpace ℝ (Fin 2))) (hcand : candidates.Nonempty)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lvrooOptimalOrientation s₀ candidates hcand score =
      vertexAngle s₀ (lvrooSelectVertex candidates hcand score) :=
  rfl

end LocalizedOrientationOptimization

/-! ### 3. Collaborative Directional Adjustment and Overlap Separation (IV-ROO) -/

section CollaborativeAdjustment

/-- Two directional sensing sectors are disjoint whenever the Euclidean distance between their
centers strictly exceeds the sum of their sensing radii. -/
theorem disjoint_sensingSector_of_dist_gt {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ o₁ o₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hdist : r₁ + r₂ < dist s₁ s₂) :
    Disjoint (sensingSector s₁ r₁ o₁ θ₁) (sensingSector s₂ r₂ o₂ θ₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_sensingSector_iff] at hp₁ hp₂
  have htri : dist s₁ s₂ ≤ dist s₁ p + dist p s₂ := dist_triangle s₁ p s₂
  rw [dist_comm s₁ p] at htri
  have hsum_nn : 0 ≤ r₁ + r₂ := add_nonneg hr₁ hr₂
  have hsq_lt : (r₁ + r₂) ^ 2 < dist s₁ s₂ ^ 2 := (sq_lt_sq₀ hsum_nn dist_nonneg).mpr hdist
  have hsq_le : dist s₁ s₂ ^ 2 ≤ (r₁ + r₂) ^ 2 :=
    (sq_le_sq₀ dist_nonneg hsum_nn).mpr (by linarith [hp₁.1, hp₂.1])
  exact lt_irrefl _ (lt_of_lt_of_le hsq_lt hsq_le)

/-- Two directional sensing sectors remain disjoint under bounded positional perturbations
`dist s₁ s₀₁ ≤ ρ₁` and `dist s₂ s₀₂ ≤ ρ₂` whenever `ρ₁ + ρ₂ + r₁ + r₂ < dist s₀₁ s₀₂`. -/
theorem disjoint_sensingSector_of_nominal_dist_gt {s₁ s₂ s₀₁ s₀₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ ρ₁ ρ₂ o₁ o₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hs₁ : dist s₁ s₀₁ ≤ ρ₁) (hs₂ : dist s₂ s₀₂ ≤ ρ₂)
    (hdist : ρ₁ + ρ₂ + r₁ + r₂ < dist s₀₁ s₀₂) :
    Disjoint (sensingSector s₁ r₁ o₁ θ₁) (sensingSector s₂ r₂ o₂ θ₂) := by
  refine disjoint_sensingSector_of_dist_gt hr₁ hr₂ ?_
  have htri1 : dist s₀₁ s₀₂ ≤ dist s₀₁ s₁ + dist s₁ s₀₂ := dist_triangle s₀₁ s₁ s₀₂
  have htri2 : dist s₁ s₀₂ ≤ dist s₁ s₂ + dist s₂ s₀₂ := dist_triangle s₁ s₂ s₀₂
  rw [dist_comm s₀₁ s₁] at htri1
  linarith

/-- Concrete overlap-buffer witness: sensors at `(0, 0)` and `(150, 0)` with ranges `80` and
`90` have a `20` m range overlap containing `(75, 0)`, while shifting the second sensor to
`(171, 0)` makes their sectors disjoint. -/
theorem example_overlapping_sensors_buffer :
    let s₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let s₂ : EuclideanSpace ℝ (Fin 2) := !₂[150, 0]
    let r₁ : ℝ := 80
    let r₂ : ℝ := 90
    r₁ + r₂ - dist s₁ s₂ = 20 ∧
      !₂[75, 0] ∈ sensingSector s₁ r₁ 0 (Real.pi / 3) ∩
        sensingSector s₂ r₂ Real.pi (Real.pi / 3) ∧
      Disjoint (sensingSector s₁ r₁ 0 (Real.pi / 3))
        (sensingSector !₂[171, 0] r₂ Real.pi (Real.pi / 3)) := by
  intro s₁ s₂ r₁ r₂
  have hdist12 : dist s₁ s₂ = 150 := by
    rw [dist_planar_eq]
    rw [show ((0 : ℝ) - 150) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 150 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hp1 : (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) ∈ sensingSector s₁ r₁ 0 (Real.pi / 3) := by
    rw [mem_sensingSector_iff]
    have hdp : dist (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) s₁ = 75 := by
      rw [dist_planar_eq]
      rw [show ((75 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 75 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hin : ⟪EuclideanGeometry.unitDir 0,
        (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) - s₁⟫_ℝ = 75 := by
      rw [EuclideanGeometry.unitDir_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [s₁]
    refine ⟨by rw [hdp]; norm_num [r₁], ?_⟩
    rw [← dist_eq_norm, hdp, hin]
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / 3 / 2))
      (by norm_num : (0 : ℝ) ≤ 75)
    linarith
  have hp2 : (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      sensingSector s₂ r₂ Real.pi (Real.pi / 3) := by
    rw [mem_sensingSector_iff]
    have hdp : dist (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) s₂ = 75 := by
      rw [dist_planar_eq]
      rw [show ((75 : ℝ) - 150) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 75 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hin : ⟪EuclideanGeometry.unitDir Real.pi,
        (!₂[75, 0] : EuclideanSpace ℝ (Fin 2)) - s₂⟫_ℝ = 75 := by
      rw [EuclideanGeometry.unitDir_pi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [s₂]
      norm_num
    refine ⟨by rw [hdp]; norm_num [r₂], ?_⟩
    rw [← dist_eq_norm, hdp, hin]
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / 3 / 2))
      (by norm_num : (0 : ℝ) ≤ 75)
    linarith
  have hdisj : Disjoint (sensingSector s₁ r₁ 0 (Real.pi / 3))
      (sensingSector !₂[171, 0] r₂ Real.pi (Real.pi / 3)) := by
    refine disjoint_sensingSector_of_dist_gt (by norm_num [r₁]) (by norm_num [r₂]) ?_
    have hdist13 : dist s₁ (!₂[171, 0] : EuclideanSpace ℝ (Fin 2)) = 171 := by
      rw [dist_planar_eq]
      rw [show ((0 : ℝ) - 171) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 171 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hdist13]
    norm_num [r₁, r₂]
  exact ⟨by rw [hdist12]; norm_num [r₁, r₂], ⟨hp1, hp2⟩, hdisj⟩

/-- Currently selected candidate vertex for sensor `i` under rank profile `ranks` (defaulting to
`0` when `ranks i` is out of bounds). -/
@[expose] def selectedVertex {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (cands i).getD (ranks i) 0

/-- Definitional unfolding of `selectedVertex`. -/
theorem selectedVertex_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) (i : Fin m) :
    selectedVertex cands ranks i = (cands i).getD (ranks i) 0 :=
  rfl

/-- Predicate asserting that every sensor's candidate rank `ranks i` is strictly within the
length of its candidate list `cands i`. -/
@[expose] def RankProfileInBounds {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, ranks i < (cands i).length

/-- Definitional unfolding of `RankProfileInBounds`. -/
theorem rankProfileInBounds_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (ranks : Fin m → ℕ) :
    RankProfileInBounds cands ranks = (∀ i : Fin m, ranks i < (cands i).length) :=
  rfl

/-- Unfolding equivalence for `RankProfileInBounds`. -/
@[grind =]
theorem rankProfileInBounds_iff {m : ℕ}
    {cands : Fin m → List (EuclideanSpace ℝ (Fin 2))} {ranks : Fin m → ℕ} :
    RankProfileInBounds cands ranks ↔ ∀ i : Fin m, ranks i < (cands i).length :=
  Iff.rfl

/-- State of Algorithm 2 (IV-ROO) Step 3 across `m` sensors: `ranks i` is sensor `i`'s current
candidate index in `cands i`, and `exhausted i` records whether sensor `i` has exhausted all
alternative candidate vertices and adopted its fallback orientation. -/
@[ext]
structure IVROOState (m : ℕ) where
  /-- Current candidate list index for each sensor. -/
  ranks : Fin m → ℕ
  /-- Whether each sensor has exhausted all candidate vertices and invoked its fallback. -/
  exhausted : Fin m → Bool

/-- Initial IV-ROO state with every sensor at its top-ranked candidate (`0`) and unexhausted
(`false`). -/
@[expose] def initialIVROOState (m : ℕ) : IVROOState m where
  ranks := fun _ ↦ 0
  exhausted := fun _ ↦ false

/-- Definitional unfolding of `initialIVROOState`. -/
theorem initialIVROOState_def (m : ℕ) :
    initialIVROOState m = ⟨fun _ ↦ 0, fun _ ↦ false⟩ :=
  rfl

private noncomputable def minOverlapAux (overlap : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℕ → ℕ → ℝ → List (EuclideanSpace ℝ (Fin 2)) → ℕ
  | _, bestIdx, _, [] => bestIdx
  | idx, bestIdx, bestVal, v :: vs =>
    if overlap v < bestVal then
      minOverlapAux overlap (idx + 1) idx (overlap v) vs
    else
      minOverlapAux overlap (idx + 1) bestIdx bestVal vs

/-- Candidate index in `cands` minimizing `overlap`, breaking ties in favor of the earliest
index (`0`, the initially preferred vertex, when `0` achieves minimal overlap). -/
noncomputable def minOverlapRank (cands : List (EuclideanSpace ℝ (Fin 2)))
    (overlap : EuclideanSpace ℝ (Fin 2) → ℝ) : ℕ :=
  match cands with
  | [] => 0
  | v₀ :: vs => minOverlapAux overlap 1 0 (overlap v₀) vs

private lemma minOverlapAux_spec (full : List (EuclideanSpace ℝ (Fin 2)))
    (overlap : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin 2))) (idx bestIdx : ℕ) (bestVal : ℝ),
      idx + vs.length = full.length →
      bestIdx < idx →
      overlap (full.getD bestIdx 0) = bestVal →
      (∀ k < idx, bestVal ≤ overlap (full.getD k 0)) →
      (∀ j < vs.length, full.getD (idx + j) 0 = vs.getD j 0) →
      minOverlapAux overlap idx bestIdx bestVal vs < full.length ∧
        ∀ k < full.length,
          overlap (full.getD (minOverlapAux overlap idx bestIdx bestVal vs) 0) ≤
            overlap (full.getD k 0)
  | [], idx, bestIdx, bestVal, hlen, hbest, heq, hmin, _ => by
    rw [List.length_nil, add_zero] at hlen; subst hlen
    refine ⟨hbest, fun k hk ↦ ?_⟩
    rw [minOverlapAux, heq]; exact hmin k hk
  | v :: vs, idx, bestIdx, bestVal, hlen, hbest, heq, hmin, hidx => by
    have hv_eq : full.getD idx 0 = v := by simpa using hidx 0 (by simp)
    have hvs_eq : ∀ j < vs.length, full.getD ((idx + 1) + j) 0 = vs.getD j 0 := by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hidx (j + 1) (by simp; omega)
    have hlen' : (idx + 1) + vs.length = full.length := by
      simp only [List.length_cons] at hlen; omega
    rw [minOverlapAux]; split_ifs with hlt
    · refine minOverlapAux_spec full overlap vs (idx + 1) idx (overlap v)
        hlen' (Nat.lt_succ_self idx) (by rw [hv_eq]) ?_ hvs_eq
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · exact le_trans hlt.le (hmin k hk_lt)
      · rw [hv_eq]
    · refine minOverlapAux_spec full overlap vs (idx + 1) bestIdx bestVal
        hlen' (Nat.lt_trans hbest (Nat.lt_succ_self idx)) heq ?_ hvs_eq
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · exact hmin k hk_lt
      · rw [hv_eq]; exact not_lt.mp hlt

/-- For any nonempty candidate list `cands`, `minOverlapRank cands overlap < cands.length`. -/
theorem minOverlapRank_lt {cands : List (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < cands.length)
    (overlap : EuclideanSpace ℝ (Fin 2) → ℝ) :
    minOverlapRank cands overlap < cands.length := by
  cases cands with
  | nil => simp at hpos
  | cons v₀ vs =>
    refine (minOverlapAux_spec (v₀ :: vs) overlap vs 1 0 (overlap v₀)
      (by simp [Nat.add_comm]) Nat.zero_lt_one (by simp) ?_ ?_).1
    · intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp
    · intro j _; simp [List.getD_eq_getElem?_getD, Nat.add_comm]

/-- The candidate selected by `minOverlapRank cands overlap` achieves minimal `overlap` among
all candidates in `cands`. -/
theorem overlap_minOverlapRank_le {cands : List (EuclideanSpace ℝ (Fin 2))}
    {overlap : EuclideanSpace ℝ (Fin 2) → ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ cands) :
    overlap (cands.getD (minOverlapRank cands overlap) 0) ≤ overlap v := by
  cases cands with
  | nil => simp at hv
  | cons v₀ vs =>
    have hspec := (minOverlapAux_spec (v₀ :: vs) overlap vs 1 0 (overlap v₀)
      (by simp [Nat.add_comm]) Nat.zero_lt_one (by simp)
      (fun k hk ↦ by have hk0 : k = 0 := (by omega); subst hk0; simp)
      (fun j _ ↦ by simp [List.getD_eq_getElem?_getD, Nat.add_comm])).2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    simpa [minOverlapRank, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hspec k hk

private lemma minOverlapAux_eq_bestIdx_of_le (overlap : EuclideanSpace ℝ (Fin 2) → ℝ)
    (bestIdx : ℕ) (bestVal : ℝ) :
    ∀ (vs : List (EuclideanSpace ℝ (Fin 2))) (idx : ℕ),
      (∀ v ∈ vs, bestVal ≤ overlap v) →
      minOverlapAux overlap idx bestIdx bestVal vs = bestIdx
  | [], _, _ => rfl
  | v :: vs, idx, hmin => by
    rw [minOverlapAux]; simp only [not_lt.mpr (hmin v (by simp)), ↓reduceIte]
    exact minOverlapAux_eq_bestIdx_of_le overlap bestIdx bestVal vs (idx + 1)
      fun u hu ↦ hmin u (by simp [hu])

/-- When the initial candidate `v₀` already achieves minimal `overlap`, `minOverlapRank` returns
`0` (the initially preferred vertex). -/
theorem minOverlapRank_eq_zero_of_head_min {v₀ : EuclideanSpace ℝ (Fin 2)}
    {vs : List (EuclideanSpace ℝ (Fin 2))} {overlap : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hmin : ∀ v ∈ v₀ :: vs, overlap v₀ ≤ overlap v) :
    minOverlapRank (v₀ :: vs) overlap = 0 :=
  minOverlapAux_eq_bestIdx_of_le overlap 0 (overlap v₀) vs 1
    fun v hv ↦ hmin v (by simp [hv])

/-- Predicate asserting that sensor `i` (not yet exhausted) has an active overlap conflict with
sensor `j` (`i ≠ j`): both select the same vertex, `dist (s₀ i) (s₀ j) < ρ i + ρ j + r i + r j`
(Algorithm 2 line 650), and `i` has strictly smaller coverage score than `j`. -/
@[expose] def IsActivePairConflict {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (state : IVROOState m)
    (i j : Fin m) : Prop :=
  i ≠ j ∧
    ¬ state.exhausted i ∧
    selectedVertex cands state.ranks i = selectedVertex cands state.ranks j ∧
    dist (s₀ i) (s₀ j) < ρ i + ρ j + r i + r j ∧
    score i (selectedVertex cands state.ranks i) < score j (selectedVertex cands state.ranks j)

/-- Definitional unfolding of `IsActivePairConflict`. -/
theorem isActivePairConflict_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (state : IVROOState m)
    (i j : Fin m) :
    IsActivePairConflict cands s₀ ρ r score state i j =
      (i ≠ j ∧
        ¬ state.exhausted i ∧
        selectedVertex cands state.ranks i = selectedVertex cands state.ranks j ∧
        dist (s₀ i) (s₀ j) < ρ i + ρ j + r i + r j ∧
        score i (selectedVertex cands state.ranks i) <
          score j (selectedVertex cands state.ranks j)) :=
  rfl

/-- Predicate asserting that some pair of sensors `(i, j)` has an active overlap conflict under
`state`. -/
@[expose] def HasResolvableConflict {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (state : IVROOState m) : Prop :=
  ∃ i j : Fin m, IsActivePairConflict cands s₀ ρ r score state i j

/-- Definitional unfolding of `HasResolvableConflict`. -/
theorem hasResolvableConflict_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (state : IVROOState m) :
    HasResolvableConflict cands s₀ ρ r score state =
      ∃ i j : Fin m, IsActivePairConflict cands s₀ ρ r score state i j :=
  rfl

/-- Unfolding equivalence for `HasResolvableConflict`. -/
@[grind =]
theorem hasResolvableConflict_iff {m : ℕ}
    {cands : Fin m → List (EuclideanSpace ℝ (Fin 2))}
    {s₀ : Fin m → EuclideanSpace ℝ (Fin 2)} {ρ r : Fin m → ℝ}
    {score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ} {state : IVROOState m} :
    HasResolvableConflict cands s₀ ρ r score state ↔
      ∃ i j : Fin m, IsActivePairConflict cands s₀ ρ r score state i j :=
  Iff.rfl

/-- Fixed deterministic lexicographical enumeration of all sensor index pairs `(i, j)`. -/
def ivrooPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange m).map fun j ↦ (i, j)

private lemma mem_ivrooPairs {m : ℕ} (p : Fin m × Fin m) : p ∈ ivrooPairs m := by
  rcases p with ⟨i, j⟩
  simp [ivrooPairs]

/-- Single-pair collaborative conflict-resolution check and update in Algorithm 2 Step 3: if
`pair = (i, j)` is an active conflict, advances `i` to `state.ranks i + 1` when another
candidate exists, or marks `i` exhausted and assigns `minOverlapRank` otherwise. -/
noncomputable def ivrooPairStep {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) (pair : Fin m × Fin m) : IVROOState m := by
  classical
  let i := pair.1
  let j := pair.2
  exact if IsActivePairConflict cands s₀ ρ r score state i j then
    if state.ranks i + 1 < (cands i).length then
      ⟨fun k ↦ if k = i then state.ranks i + 1 else state.ranks k, state.exhausted⟩
    else
      let fb := minOverlapRank (cands i) (overlap i (selectedVertex cands state.ranks))
      ⟨fun k ↦ if k = i then fb else state.ranks k,
        fun k ↦ if k = i then true else state.exhausted k⟩
  else
    state

/-- Single outer pass (`Repeat ... Until` body) of Algorithm 2 Step 3, scanning every sensor pair
`(i, j)` in the fixed deterministic lexicographical order `ivrooPairs m`. -/
@[expose] noncomputable def ivrooStep {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) : IVROOState m :=
  (ivrooPairs m).foldl (ivrooPairStep cands s₀ ρ r score overlap) state

/-- Definitional unfolding of `ivrooStep`. -/
theorem ivrooStep_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) :
    ivrooStep cands s₀ ρ r score overlap state =
      (ivrooPairs m).foldl (ivrooPairStep cands s₀ ρ r score overlap) state :=
  rfl

/-- Remaining candidate-exploration and exhaustion budget across all sensors in `state`. -/
@[expose] def remainingBudget {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (state : IVROOState m) : ℕ :=
  ∑ i : Fin m, if state.exhausted i then 0 else (cands i).length - state.ranks i

/-- Definitional unfolding of `remainingBudget`. -/
theorem remainingBudget_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (state : IVROOState m) :
    remainingBudget cands state =
      ∑ i : Fin m, if state.exhausted i then 0 else (cands i).length - state.ranks i :=
  rfl

private lemma ivrooPairStep_eq_self_of_not_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) {pair : Fin m × Fin m}
    (hnot : ¬ IsActivePairConflict cands s₀ ρ r score state pair.1 pair.2) :
    ivrooPairStep cands s₀ ρ r score overlap state pair = state := by
  rw [ivrooPairStep]; simp only [hnot, ↓reduceIte]

private lemma ivrooPairStep_props {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks)
    (pair : Fin m × Fin m) :
    RankProfileInBounds cands (ivrooPairStep cands s₀ ρ r score overlap state pair).ranks ∧
      (∀ k : Fin m, state.exhausted k = true →
        (ivrooPairStep cands s₀ ρ r score overlap state pair).exhausted k = true ∧
          (ivrooPairStep cands s₀ ρ r score overlap state pair).ranks k = state.ranks k) ∧
      (∀ k : Fin m, (ivrooPairStep cands s₀ ρ r score overlap state pair).exhausted k = false →
        state.ranks k ≤ (ivrooPairStep cands s₀ ρ r score overlap state pair).ranks k) ∧
      remainingBudget cands (ivrooPairStep cands s₀ ρ r score overlap state pair) ≤
        remainingBudget cands state := by
  rw [ivrooPairStep, remainingBudget_def, remainingBudget_def]
  split_ifs with hconf hlt
  · refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
    · dsimp only; by_cases hk : k = pair.1 <;> simp [hk, hlt, hvalid k]
    · have hki : k ≠ pair.1 := by rintro rfl; exact hconf.2.1 hk
      simp [hk, hki]
    · dsimp only; by_cases hk : k = pair.1 <;> simp [hk]
    · dsimp only; by_cases hki : k = pair.1
      · subst hki; cases state.exhausted pair.1 <;> simp; omega
      · simp [hki]
  · refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
    · dsimp only; by_cases hk : k = pair.1
      · subst hk; simp only [↓reduceIte]
        exact minOverlapRank_lt (Nat.zero_lt_of_lt (hvalid pair.1)) _
      · simp [hk, hvalid k]
    · have hki : k ≠ pair.1 := by rintro rfl; exact hconf.2.1 hk
      simp [hk, hki]
    · dsimp only at hk ⊢; by_cases hki : k = pair.1 <;> simp [hki] at hk ⊢
    · dsimp only; by_cases hki : k = pair.1
      · subst hki; simp
      · simp [hki]
  · exact ⟨hvalid, fun _ hk ↦ ⟨hk, rfl⟩, fun _ _ ↦ le_rfl, le_rfl⟩

private lemma remainingBudget_ivrooPairStep_lt {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks)
    {pair : Fin m × Fin m}
    (hconf : IsActivePairConflict cands s₀ ρ r score state pair.1 pair.2) :
    remainingBudget cands (ivrooPairStep cands s₀ ρ r score overlap state pair) <
      remainingBudget cands state := by
  rw [remainingBudget_def, remainingBudget_def, ivrooPairStep]; simp only [hconf, ↓reduceIte]
  have hi_not : state.exhausted pair.1 = false := by
    cases h : state.exhausted pair.1
    · rfl
    · exact absurd h hconf.2.1
  have hi_valid : state.ranks pair.1 < (cands pair.1).length := hvalid pair.1
  split_ifs with hlt
  · refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨pair.1, Finset.mem_univ pair.1, ?_⟩
    · dsimp only; by_cases hki : k = pair.1
      · subst hki; simp [hi_not]; omega
      · simp [hki]
    · dsimp only; simp only [hi_not, ↓reduceIte, Bool.false_eq_true]; omega
  · refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨pair.1, Finset.mem_univ pair.1, ?_⟩
    · dsimp only; by_cases hki : k = pair.1
      · subst hki; simp
      · simp [hki]
    · dsimp only; simp only [↓reduceIte, hi_not, Bool.false_eq_true]; omega

private lemma foldl_ivrooPairStep_inBounds_mono_budget {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ (l : List (Fin m × Fin m)) (state : IVROOState m),
      RankProfileInBounds cands state.ranks →
      RankProfileInBounds cands (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state).ranks ∧
        (∀ k : Fin m, state.exhausted k = true →
          (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state).exhausted k = true ∧
            (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state).ranks k =
              state.ranks k) ∧
        (∀ k : Fin m,
          (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state).exhausted k = false →
          state.ranks k ≤
            (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state).ranks k) ∧
        remainingBudget cands (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state) ≤
          remainingBudget cands state
  | [], state, hvalid => ⟨hvalid, fun _ hk ↦ ⟨hk, rfl⟩, fun _ _ ↦ le_rfl, le_rfl⟩
  | pair :: rest, state, hvalid => by
    rw [List.foldl_cons]
    let state' := ivrooPairStep cands s₀ ρ r score overlap state pair
    obtain ⟨hvalid', hm1, hm2, hbud'⟩ :=
      ivrooPairStep_props cands s₀ ρ r score overlap hvalid pair
    obtain ⟨hv_rest, hex_rest, hle_rest, hbud_rest⟩ :=
      foldl_ivrooPairStep_inBounds_mono_budget cands s₀ ρ r score overlap rest state' hvalid'
    refine ⟨hv_rest, ?_, ?_, hbud_rest.trans hbud'⟩
    · intro k hk
      obtain ⟨hk1, hr1⟩ := hm1 k hk
      obtain ⟨hk2, hr2⟩ := hex_rest k hk1
      exact ⟨hk2, hr2.trans hr1⟩
    · intro k hk
      have hk' : state'.exhausted k = false := by
        cases h : state'.exhausted k
        · rfl
        · exact absurd (hk.symm.trans (hex_rest k h).1) (by decide)
      exact le_trans (hm2 k hk') (hle_rest k hk)

private lemma foldl_ivrooPairStep_budget_lt {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ (l : List (Fin m × Fin m)) (state : IVROOState m),
      RankProfileInBounds cands state.ranks →
      (∃ pair ∈ l, IsActivePairConflict cands s₀ ρ r score state pair.1 pair.2) →
      remainingBudget cands (l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state) <
        remainingBudget cands state
  | [], _, _, ⟨_, hmem, _⟩ => by simp at hmem
  | pair :: rest, state, hvalid, ⟨q, hq, hconf_q⟩ => by
    rw [List.foldl_cons]
    by_cases hp : IsActivePairConflict cands s₀ ρ r score state pair.1 pair.2
    · have hvalid' := (ivrooPairStep_props cands s₀ ρ r score overlap hvalid pair).1
      have hle := (foldl_ivrooPairStep_inBounds_mono_budget cands s₀ ρ r score overlap
        rest (ivrooPairStep cands s₀ ρ r score overlap state pair) hvalid').2.2.2
      exact lt_of_le_of_lt hle
        (remainingBudget_ivrooPairStep_lt cands s₀ ρ r score overlap hvalid hp)
    · rw [ivrooPairStep_eq_self_of_not_conflict cands s₀ ρ r score overlap state hp]
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact absurd hconf_q hp
      · exact foldl_ivrooPairStep_budget_lt cands s₀ ρ r score overlap rest state hvalid
          ⟨q, hq_rest, hconf_q⟩

private lemma foldl_ivrooPairStep_eq_self {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ (l : List (Fin m × Fin m)) (state : IVROOState m),
      (∀ pair ∈ l, ¬ IsActivePairConflict cands s₀ ρ r score state pair.1 pair.2) →
      l.foldl (ivrooPairStep cands s₀ ρ r score overlap) state = state
  | [], _, _ => rfl
  | pair :: rest, state, hnot => by
    rw [List.foldl_cons,
      ivrooPairStep_eq_self_of_not_conflict cands s₀ ρ r score overlap state (hnot pair (by simp))]
    exact foldl_ivrooPairStep_eq_self cands s₀ ρ r score overlap rest state
      fun q hq ↦ hnot q (by simp [hq])

private lemma ivrooStep_of_not_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) (h : ¬ HasResolvableConflict cands s₀ ρ r score state) :
    ivrooStep cands s₀ ρ r score overlap state = state := by
  rw [ivrooStep_def]
  exact foldl_ivrooPairStep_eq_self cands s₀ ρ r score overlap (ivrooPairs m) state
    fun pair _ hpair ↦ h ⟨pair.1, pair.2, hpair⟩

/-- `ivrooStep` preserves `RankProfileInBounds`. -/
theorem rankProfileInBounds_ivrooStep {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks) :
    RankProfileInBounds cands (ivrooStep cands s₀ ρ r score overlap state).ranks :=
  (foldl_ivrooPairStep_inBounds_mono_budget cands s₀ ρ r score overlap (ivrooPairs m) state
    hvalid).1

/-- Monotonicity invariant of `ivrooStep`: exhausted sensors remain fixed at their fallback
candidates, while unexhausted sensors have nondecreasing candidate ranks. -/
theorem mono_ivrooStep {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks) :
    (∀ k : Fin m, state.exhausted k = true →
      (ivrooStep cands s₀ ρ r score overlap state).exhausted k = true ∧
        (ivrooStep cands s₀ ρ r score overlap state).ranks k = state.ranks k) ∧
      (∀ k : Fin m, (ivrooStep cands s₀ ρ r score overlap state).exhausted k = false →
        state.ranks k ≤ (ivrooStep cands s₀ ρ r score overlap state).ranks k) := by
  have h := foldl_ivrooPairStep_inBounds_mono_budget cands s₀ ρ r score overlap (ivrooPairs m)
    state hvalid
  exact ⟨h.2.1, h.2.2.1⟩

/-- Whenever `state.ranks` is valid and `state` has an active resolvable conflict, one pass of
`ivrooStep` strictly decreases `remainingBudget`. -/
theorem remainingBudget_ivrooStep_lt {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks)
    (hconf : HasResolvableConflict cands s₀ ρ r score state) :
    remainingBudget cands (ivrooStep cands s₀ ρ r score overlap state) <
      remainingBudget cands state := by
  obtain ⟨i, j, hij⟩ := hconf
  rw [ivrooStep_def]
  exact foldl_ivrooPairStep_budget_lt cands s₀ ρ r score overlap (ivrooPairs m) state hvalid
    ⟨(i, j), mem_ivrooPairs (i, j), hij⟩

/-- Executes `ivrooStep` iteratively for `remainingBudget cands state` passes starting from
`state`. -/
@[expose] noncomputable def ivrooRun {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) : IVROOState m :=
  Nat.iterate (ivrooStep cands s₀ ρ r score overlap) (remainingBudget cands state) state

/-- Definitional unfolding of `ivrooRun`. -/
theorem ivrooRun_def {m : ℕ} (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m) :
    ivrooRun cands s₀ ρ r score overlap state =
      Nat.iterate (ivrooStep cands s₀ ρ r score overlap) (remainingBudget cands state) state :=
  rfl

private lemma iterate_ivrooStep_valid_and_mono {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ n : ℕ, ∀ state : IVROOState m, RankProfileInBounds cands state.ranks →
      RankProfileInBounds cands
          (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state).ranks ∧
        (∀ k : Fin m, state.exhausted k = true →
          (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state).exhausted k = true ∧
            (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state).ranks k =
              state.ranks k) ∧
        (∀ k : Fin m,
          (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state).exhausted k = false →
          state.ranks k ≤
            (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state).ranks k)
  | 0, state, hvalid => ⟨hvalid, fun _ hk ↦ ⟨hk, rfl⟩, fun _ _ ↦ le_rfl⟩
  | n + 1, state, hvalid => by
    rw [Function.iterate_succ_apply]
    let state' := ivrooStep cands s₀ ρ r score overlap state
    have hvalid' := rankProfileInBounds_ivrooStep cands s₀ ρ r score overlap hvalid
    obtain ⟨hm1, hm2⟩ := mono_ivrooStep cands s₀ ρ r score overlap hvalid
    obtain ⟨hv', hex', hle'⟩ :=
      iterate_ivrooStep_valid_and_mono cands s₀ ρ r score overlap n state' hvalid'
    refine ⟨hv', ?_, ?_⟩
    · intro k hk
      obtain ⟨hk1, hr1⟩ := hm1 k hk
      obtain ⟨hk2, hr2⟩ := hex' k hk1
      exact ⟨hk2, hr2.trans hr1⟩
    · intro k hk
      have hk' : state'.exhausted k = false := by
        cases h : state'.exhausted k
        · rfl
        · exact absurd (hk.symm.trans (hex' k h).1) (by decide)
      exact le_trans (hm2 k hk') (hle' k hk)

private lemma iterate_ivrooStep_fixed {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (state : IVROOState m)
    (hfix : ivrooStep cands s₀ ρ r score overlap state = state) :
    ∀ n : ℕ, Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state = state
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply, hfix,
      iterate_ivrooStep_fixed cands s₀ ρ r score overlap state hfix n]

private lemma iterate_ivrooStep_no_conflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∀ n : ℕ, ∀ state : IVROOState m, RankProfileInBounds cands state.ranks →
      remainingBudget cands state ≤ n →
      ¬ HasResolvableConflict cands s₀ ρ r score
        (Nat.iterate (ivrooStep cands s₀ ρ r score overlap) n state)
  | 0, state, hvalid, hbud => by
    intro hconf
    have hlt := remainingBudget_ivrooStep_lt cands s₀ ρ r score overlap hvalid hconf
    omega
  | n + 1, state, hvalid, hbud => by
    by_cases hconf : HasResolvableConflict cands s₀ ρ r score state
    · rw [Function.iterate_succ_apply]
      have hvalid' := rankProfileInBounds_ivrooStep cands s₀ ρ r score overlap hvalid
      have hlt := remainingBudget_ivrooStep_lt cands s₀ ρ r score overlap hvalid hconf
      exact iterate_ivrooStep_no_conflict cands s₀ ρ r score overlap n
        (ivrooStep cands s₀ ρ r score overlap state) hvalid' (by omega)
    · have hfix := ivrooStep_of_not_conflict cands s₀ ρ r score overlap state hconf
      rwa [iterate_ivrooStep_fixed cands s₀ ρ r score overlap state hfix (n + 1)]

/-- Starting from any valid IV-ROO state `state`, `ivrooRun` produces a valid state preserving
exhaustion, remaining monotone on unexhausted sensors, and terminating with no remaining active
resolvable conflict (every sensor has either a unique orientation or is exhausted at its fallback).
-/
theorem ivrooRun_terminates_without_resolvableConflict {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {state : IVROOState m} (hvalid : RankProfileInBounds cands state.ranks) :
    RankProfileInBounds cands (ivrooRun cands s₀ ρ r score overlap state).ranks ∧
      (∀ k : Fin m, state.exhausted k = true →
        (ivrooRun cands s₀ ρ r score overlap state).exhausted k = true ∧
          (ivrooRun cands s₀ ρ r score overlap state).ranks k = state.ranks k) ∧
      (∀ k : Fin m,
        (ivrooRun cands s₀ ρ r score overlap state).exhausted k = false →
        state.ranks k ≤ (ivrooRun cands s₀ ρ r score overlap state).ranks k) ∧
      ¬ HasResolvableConflict cands s₀ ρ r score
        (ivrooRun cands s₀ ρ r score overlap state) := by
  rw [ivrooRun_def]
  obtain ⟨hv, hex, hle⟩ := iterate_ivrooStep_valid_and_mono cands s₀ ρ r score overlap
    (remainingBudget cands state) state hvalid
  exact ⟨hv, hex, hle, iterate_ivrooStep_no_conflict cands s₀ ρ r score overlap
    (remainingBudget cands state) state hvalid le_rfl⟩

end CollaborativeAdjustment

/-! ### 4. Performance Metric and Intended-Domain Four-Sensor Deployment Witness -/

section PerformanceAndDeployment

/-- Percentage ratio `(methodCov / oracleCov) * 100` comparing achieved coverage `methodCov`
against the idealized oracle benchmark `oracleCov`. -/
@[expose] noncomputable def oraclePerformanceRatio (methodCov oracleCov : ℝ) : ℝ :=
  (methodCov / oracleCov) * 100

/-- Definitional unfolding of `oraclePerformanceRatio`. -/
theorem oraclePerformanceRatio_def (methodCov oracleCov : ℝ) :
    oraclePerformanceRatio methodCov oracleCov = (methodCov / oracleCov) * 100 :=
  rfl

/-- When `0 ≤ methodCov ≤ oracleCov` and `0 < oracleCov`, the percentage performance ratio lies
in `[0, 100]`. -/
theorem oraclePerformanceRatio_bounds {methodCov oracleCov : ℝ}
    (h0 : 0 ≤ methodCov) (hle : methodCov ≤ oracleCov) (horacle : 0 < oracleCov) :
    0 ≤ oraclePerformanceRatio methodCov oracleCov ∧
      oraclePerformanceRatio methodCov oracleCov ≤ 100 := by
  rw [oraclePerformanceRatio_def]
  exact ⟨mul_nonneg (div_nonneg h0 horacle.le) (by norm_num),
    mul_le_of_le_one_left (by norm_num) ((div_le_one horacle).mpr hle)⟩

/-- Symmetric four-sensor nominal deployment `{(250, 250), (750, 250), (750, 750), (250, 750)}`
on the `[0, 1000] × [0, 1000]` region of interest. -/
noncomputable def intendedFourSensorSites : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[250, 250], !₂[750, 250], !₂[750, 750], !₂[250, 750]]

/-- The four sites of `intendedFourSensorSites` are pairwise distinct. -/
theorem intendedFourSensorSites_injective : Function.Injective intendedFourSensorSites := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [intendedFourSensorSites] at hij ⊢

/-- The nominal Voronoi cell of sensor `0` in `intendedFourSensorSites` is the lower-left
quadrant `{p | p 0 ≤ 500 ∧ p 1 ≤ 500}`. -/
theorem voronoiCellOf_intendedFourSensorSites_zero :
    voronoiCellOf intendedFourSensorSites 0 = {p | p 0 ≤ 500 ∧ p 1 ≤ 500} := by
  rw [voronoiCellOf_eq_halfSpaces]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, ne_eq,
    IsEmpty.forall_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [intendedFourSensorSites, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceEq, not_false_eq_true, forall_true_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma voronoiCellOf_intendedFourSensorSites_one :
    voronoiCellOf intendedFourSensorSites 1 = {p | 500 ≤ p 0 ∧ p 1 ≤ 500} := by
  rw [voronoiCellOf_eq_halfSpaces]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, ne_eq,
    IsEmpty.forall_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [intendedFourSensorSites, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceEq, not_false_eq_true, forall_true_left, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  constructor
  · rintro ⟨h0, h2, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The shared center vertex `(500, 500)` belongs to every sensor's Voronoi cell in
`intendedFourSensorSites`. -/
theorem centerVertex_mem_voronoiCellOf_intendedFourSensorSites :
    ∀ i : Fin 4, !₂[500, 500] ∈ voronoiCellOf intendedFourSensorSites i := by
  intro i
  rw [voronoiCellOf_eq_halfSpaces]
  intro j _
  fin_cases i <;> fin_cases j <;>
    simp [intendedFourSensorSites, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.norm_sq_eq] <;> norm_num

/-- The shared center vertex `(500, 500)` satisfies the `50`-unit perimeter clearance
constraint on `[0, 1000] × [0, 1000]`. -/
theorem rectBoundaryDist_centerVertex_ge :
    (50 : ℝ) ≤ rectBoundaryDist 1000 1000 !₂[500, 500] := by
  rw [le_rectBoundaryDist_iff]
  norm_num

/-- In `intendedFourSensorSites`, sensor `0` has strictly positive linearized radius of
robust feasibility bounded above by half its inter-sensor spacing `250`. -/
theorem dsnRRF_intendedFourSensorSites_pos :
    0 < dsnRRF intendedFourSensorSites 0 ∧ dsnRRF intendedFourSensorSites 0 ≤ 250 := by
  rw [dsnRRF_eq_sSup_dsnMinMargin (by norm_num) intendedFourSensorSites_injective 0]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq, show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbdd : BddAbove (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) := by
    refine ⟨250, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hle250 : sSup (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) ≤ 250 := by
    refine csSup_le ⟨_, ⟨intendedFourSensorSites 0,
      self_mem_voronoiCellOf intendedFourSensorSites 0, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hmargin_pos : 0 < dsnMinMargin (by norm_num) intendedFourSensorSites 0
      (intendedFourSensorSites 0) := by
    rw [dsnMinMargin_def, Finset.lt_inf'_iff]
    intro j hj
    have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine div_pos ?_ (dsnSupportFun_pos
      (fun hij ↦ hj_ne (intendedFourSensorSites_injective hij.symm)) _)
    fin_cases j
    · exact absurd rfl hj_ne
    all_goals
      rw [voronoiCoeffB_def, voronoiCoeffA_def]
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
  have hlt : 0 < sSup (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) :=
    lt_of_lt_of_le hmargin_pos
      (le_csSup hbdd ⟨intendedFourSensorSites 0,
        self_mem_voronoiCellOf intendedFourSensorSites 0, rfl⟩)
  exact ⟨hlt, hle250⟩

/-- In `intendedFourSensorSites`, sensor `0` has linearized radius of robust feasibility strictly
exceeding `100`, certifying that `ρ = 100` in `ivrooRun_intendedConflict_resolves` lies well within
the feasible RRF regime. -/
theorem hundred_lt_dsnRRF_intendedFourSensorSites :
    (100 : ℝ) < dsnRRF intendedFourSensorSites 0 := by
  rw [dsnRRF_eq_sSup_dsnMinMargin (by norm_num) intendedFourSensorSites_injective 0]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq, show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbdd : BddAbove (dsnMinMargin (by norm_num) intendedFourSensorSites 0 ''
      voronoiCellOf intendedFourSensorSites 0) := by
    refine ⟨250, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hle := dsnMinMargin_le_half_dist (by norm_num) intendedFourSensorSites 0 1
      (by decide) x
    rwa [hdist01, show (500 : ℝ) / 2 = 250 by norm_num] at hle
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ voronoiCellOf intendedFourSensorSites 0 := by
    rw [voronoiCellOf_intendedFourSensorSites_zero, Set.mem_ofPred_eq]
    simp only [PiLp.zero_apply]
    norm_num
  have hnorm0 : ‖intendedFourSensorSites 0‖ < 400 := by
    have hsq : ‖intendedFourSensorSites 0‖ ^ 2 < 400 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 0)]
  have hnorm1 : ‖intendedFourSensorSites 1‖ < 800 := by
    have hsq : ‖intendedFourSensorSites 1‖ ^ 2 < 800 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 1)]
  have hnorm2 : ‖intendedFourSensorSites 2‖ < 1100 := by
    have hsq : ‖intendedFourSensorSites 2‖ ^ 2 < 1100 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val, Fin.isValue,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 2)]
  have hnorm3 : ‖intendedFourSensorSites 3‖ < 800 := by
    have hsq : ‖intendedFourSensorSites 3‖ ^ 2 < 800 ^ 2 := by
      simp only [intendedFourSensorSites, Matrix.cons_val, Fin.isValue,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (intendedFourSensorSites 3)]
  have hmargin_gt : (100 : ℝ) < dsnMinMargin (by norm_num) intendedFourSensorSites 0 0 := by
    rw [dsnMinMargin_def, Finset.lt_inf'_iff]
    intro j hj
    have hj_ne : j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hsup_pos :
        0 < dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites j) 0 :=
      dsnSupportFun_pos (fun hij ↦ hj_ne (intendedFourSensorSites_injective hij.symm)) 0
    rw [lt_div_iff₀ hsup_pos, inner_zero_right, sub_zero]
    fin_cases j
    · exact absurd rfl hj_ne
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 1) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 1)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 1) 0 < 2400 := by
        rw [dsnSupportFun_def, norm_zero]; linarith
      rw [hb]; linarith
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 2) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 2)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 2) = 1000000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val,
          Fin.isValue, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 2) 0 < 3000 := by
        rw [dsnSupportFun_def, norm_zero]; linarith
      rw [hb]; linarith
    · change 100 * dsnSupportFun (intendedFourSensorSites 0) (intendedFourSensorSites 3) 0 <
        voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 3)
      have hb :
          voronoiCoeffB (intendedFourSensorSites 0) (intendedFourSensorSites 3) = 500000 := by
        rw [voronoiCoeffB_def]
        simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val,
          Fin.isValue, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        norm_num
      have hsup : dsnSupportFun (intendedFourSensorSites 0)
        (intendedFourSensorSites 3) 0 < 2400 := by
        rw [dsnSupportFun_def, norm_zero]; linarith
      rw [hb]; linarith
  exact lt_of_lt_of_le hmargin_gt (le_csSup hbdd ⟨0, hzero_mem, rfl⟩)

private lemma sector_intended0_subset :
    sensingSector (robustSensorPosToward (intendedFourSensorSites 0) !₂[500, 500] 100) 150
      (vertexAngle (intendedFourSensorSites 0) !₂[500, 500]) (Real.pi / 3) ⊆
      voronoiCellOf intendedFourSensorSites 0 := by
  intro p hp
  rw [mem_sensingSector_iff] at hp
  rw [voronoiCellOf_intendedFourSensorSites_zero, Set.mem_ofPred_eq]
  set s_w := robustSensorPosToward (intendedFourSensorSites 0) !₂[500, 500] 100
  have hd_gt : (350 : ℝ) < Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsw0 : s_w 0 < 325 := by
    rw [robustSensorPosToward_apply_zero]
    simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hsw1 : s_w 1 < 325 := by
    rw [robustSensorPosToward_apply_one]
    simp only [intendedFourSensorSites, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 250) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hp0_le : p 0 - s_w 0 ≤ 150 := by
    have h1 : |p 0 - s_w 0| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 0
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 0 - s_w 0), hp.1]
  have hp1_le : p 1 - s_w 1 ≤ 150 := by
    have h1 : |p 1 - s_w 1| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 1
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 1 - s_w 1), hp.1]
  exact ⟨by linarith, by linarith⟩

private lemma sector_intended1_subset :
    sensingSector (robustSensorPosToward (intendedFourSensorSites 1) !₂[500, 500] 100) 175
      (vertexAngle (intendedFourSensorSites 1) !₂[500, 500]) (Real.pi / 3) ⊆
      voronoiCellOf intendedFourSensorSites 1 := by
  intro p hp
  rw [mem_sensingSector_iff] at hp
  rw [voronoiCellOf_intendedFourSensorSites_one, Set.mem_ofPred_eq]
  set s_w := robustSensorPosToward (intendedFourSensorSites 1) !₂[500, 500] 100
  have hd_gt : (350 : ℝ) < Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsw0 : 675 < s_w 0 := by
    rw [robustSensorPosToward_apply_zero]
    simp only [intendedFourSensorSites, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    have hneg : ((500 : ℝ) - 750) /
        Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) =
        -(250 / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2)) := by
      ring
    linarith
  have hsw1 : s_w 1 < 325 := by
    rw [robustSensorPosToward_apply_one]
    simp only [intendedFourSensorSites, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdiv : (250 : ℝ) / Real.sqrt (((500 : ℝ) - 750) ^ 2 + ((500 : ℝ) - 250) ^ 2) <
        250 / 350 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_gt
    linarith
  have hp0_ge : -(175 : ℝ) ≤ p 0 - s_w 0 := by
    have h1 : |p 0 - s_w 0| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 0
    rw [← dist_eq_norm] at h1
    linarith [neg_abs_le (p 0 - s_w 0), hp.1]
  have hp1_le : p 1 - s_w 1 ≤ 175 := by
    have h1 : |p 1 - s_w 1| ≤ ‖p - s_w‖ := PiLp.norm_apply_le (p - s_w) 1
    rw [← dist_eq_norm] at h1
    linarith [le_abs_self (p 1 - s_w 1), hp.1]
  exact ⟨by linarith, by linarith⟩

private lemma foldl_ivrooPairStep_split {m : ℕ}
    (cands : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (s₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (ρ r : Fin m → ℝ)
    (score : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (overlap : Fin m → (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {l₁ l₂ : List (Fin m × Fin m)} {p₀ : Fin m × Fin m} {state₀ state₁ : IVROOState m}
    (hl : ivrooPairs m = l₁ ++ p₀ :: l₂)
    (hpre : ∀ p ∈ l₁, ¬ IsActivePairConflict cands s₀ ρ r score state₀ p.1 p.2)
    (hstep : ivrooPairStep cands s₀ ρ r score overlap state₀ p₀ = state₁)
    (hpost : ∀ p ∈ l₂, ¬ IsActivePairConflict cands s₀ ρ r score state₁ p.1 p.2) :
    ivrooStep cands s₀ ρ r score overlap state₀ = state₁ := by
  rw [ivrooStep_def, hl, List.foldl_append,
    foldl_ivrooPairStep_eq_self cands s₀ ρ r score overlap l₁ state₀ hpre,
    List.foldl_cons, hstep]
  exact foldl_ivrooPairStep_eq_self cands s₀ ρ r score overlap l₂ state₁ hpost

/-- Concrete four-sensor conflict-resolution witness on `[0, 1000] × [0, 1000]`: when sensors `0`
and `1` both initially select the shared center vertex `(500, 500)` and sensor `0` has strictly
smaller robust cell coverage (`r₀ = 150 < 175 = r₁`), `ivrooRun` reassigns sensor `0` to its
secondary candidate `(100, 500)` while leaving sensor `1` oriented toward `(500, 500)`. -/
theorem ivrooRun_intendedConflict_resolves :
    let cands : Fin 4 → List (EuclideanSpace ℝ (Fin 2)) :=
      ![[!₂[500, 500], !₂[100, 500]], [!₂[500, 500], !₂[900, 500]],
        [!₂[900, 900]], [!₂[100, 900]]]
    let ρ : Fin 4 → ℝ := fun _ ↦ 100
    let r : Fin 4 → ℝ := ![150, 175, 150, 150]
    let score : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i v ↦
      candidateCoverage (intendedFourSensorSites i) (ρ i) (r i) (Real.pi / 3)
        (voronoiCellOf intendedFourSensorSites i) v
    let overlap : Fin 4 → (Fin 4 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ _ _ ↦ 0
    let state₀ : IVROOState 4 := initialIVROOState 4
    let stateStar := ivrooRun cands intendedFourSensorSites ρ r score overlap state₀
    RankProfileInBounds cands stateStar.ranks ∧
      ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score stateStar ∧
      selectedVertex cands state₀.ranks 0 = !₂[500, 500] ∧
      selectedVertex cands stateStar.ranks 0 = !₂[100, 500] ∧
      selectedVertex cands stateStar.ranks 0 ≠ !₂[500, 500] ∧
      selectedVertex cands stateStar.ranks 1 = !₂[500, 500] ∧
      stateStar.exhausted = fun _ ↦ false := by
  intro cands ρ r score overlap state₀ stateStar
  have hbud : remainingBudget cands state₀ = 6 := by
    simp [remainingBudget_def, Fin.sum_univ_four, cands, state₀, initialIVROOState]
  have hscore_lt : score 0 !₂[500, 500] < score 1 !₂[500, 500] := by
    have hs0 : score 0 !₂[500, 500] = (Real.pi / 3 / 2) * (150 : ℝ) ^ 2 := by
      dsimp only [score, ρ, r]
      rw [candidateCoverage_def]
      exact sectorCellArea_eq_full_of_subset sector_intended0_subset (by norm_num) (by positivity)
        (by linarith [Real.pi_pos])
    have hs1 : score 1 !₂[500, 500] = (Real.pi / 3 / 2) * (175 : ℝ) ^ 2 := by
      dsimp only [score, ρ, r]
      rw [candidateCoverage_def]
      exact sectorCellArea_eq_full_of_subset sector_intended1_subset (by norm_num) (by positivity)
        (by linarith [Real.pi_pos])
    rw [hs0, hs1]; nlinarith [Real.pi_pos]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq,
      show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hconf01 : IsActivePairConflict cands intendedFourSensorSites ρ r score state₀ 0 1 := by
    refine ⟨by decide, by simp [state₀, initialIVROOState], ?_, ?_, ?_⟩
    · simp [selectedVertex_def, cands, state₀, initialIVROOState]
    · rw [hdist01]; norm_num [ρ, r]
    · simpa [selectedVertex_def, cands, state₀, initialIVROOState] using hscore_lt
  let state₁ : IVROOState 4 := ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ false⟩
  have hpair01 : ivrooPairStep cands intendedFourSensorSites ρ r score overlap state₀ (0, 1) =
      state₁ := by
    have hlt0 : state₀.ranks 0 + 1 < (cands 0).length := by simp [state₀, initialIVROOState, cands]
    rw [ivrooPairStep]; simp only [hconf01, hlt0, ↓reduceIte]
    ext k <;> simp [state₀, initialIVROOState, state₁]
  have hpre : ∀ p ∈ ([(0, 0)] : List (Fin 4 × Fin 4)),
      ¬ IsActivePairConflict cands intendedFourSensorSites ρ r score state₀ p.1 p.2 := by
    rintro ⟨i, j⟩ hp ⟨hij, _⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; exact hij rfl
  have hno_conf₁ : ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score state₁ := by
    rintro ⟨i, j, hij, _, hsel, _, _⟩
    fin_cases i <;> fin_cases j <;>
      simp [selectedVertex_def, cands, state₁] at hsel <;> exact hij rfl
  have hiv : ivrooPairs 4 = [(0, 0)] ++ (0, 1) :: (ivrooPairs 4).drop 2 := by decide
  have hstep₀ : ivrooStep cands intendedFourSensorSites ρ r score overlap state₀ = state₁ :=
    foldl_ivrooPairStep_split cands intendedFourSensorSites ρ r score overlap hiv hpre hpair01
      fun p _ hp ↦ hno_conf₁ ⟨p.1, p.2, hp⟩
  have hstateStar : stateStar = state₁ := by
    dsimp only [stateStar]
    rw [ivrooRun_def, hbud, Function.iterate_succ_apply, hstep₀,
      iterate_ivrooStep_fixed cands intendedFourSensorSites ρ r score overlap state₁
        (ivrooStep_of_not_conflict cands intendedFourSensorSites ρ r score overlap state₁
          hno_conf₁) 5]
  have hvalid₁ : RankProfileInBounds cands state₁.ranks := by
    intro i; fin_cases i <;> simp [cands, state₁]
  refine ⟨hstateStar ▸ hvalid₁, hstateStar ▸ hno_conf₁, ?_, ?_, ?_, ?_, ?_⟩
  · simp [selectedVertex_def, cands, state₀, initialIVROOState]
  · rw [hstateStar]; simp [selectedVertex_def, cands, state₁]
  · rw [hstateStar]; simp [selectedVertex_def, cands, state₁]
  · rw [hstateStar]; simp [selectedVertex_def, cands, state₁]
  · rw [hstateStar]

/-- Exhaustion-and-fallback witness for `ivrooRun`: when sensor `0` has candidate list
`[(500, 500), (100, 500)]` and conflicts at `(500, 500)` with sensor `3` and at `(100, 500)` with
sensor `1`, `ivrooRun` tries `(100, 500)`, then marks sensor `0` exhausted and reverts it via
`minOverlapRank` to `(500, 500)` rather than leaving it at the last candidate `(100, 500)`. -/
theorem ivrooRun_exhaustion_fallback_resolves :
    let cands : Fin 4 → List (EuclideanSpace ℝ (Fin 2)) :=
      ![[!₂[500, 500], !₂[100, 500]], [!₂[100, 500]], [!₂[900, 900]], [!₂[500, 500]]]
    let ρ : Fin 4 → ℝ := fun _ ↦ 100
    let r : Fin 4 → ℝ := ![150, 175, 150, 175]
    let score : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i _ ↦ (i : ℝ)
    let overlap : Fin 4 → (Fin 4 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ _ v ↦ if v = !₂[500, 500] then 10 else 20
    let state₀ : IVROOState 4 := initialIVROOState 4
    let stateStar := ivrooRun cands intendedFourSensorSites ρ r score overlap state₀
    RankProfileInBounds cands stateStar.ranks ∧
      ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score stateStar ∧
      stateStar.exhausted 0 = true ∧
      selectedVertex cands stateStar.ranks 0 = !₂[500, 500] ∧
      selectedVertex cands stateStar.ranks 0 ≠ !₂[100, 500] := by
  intro cands ρ r score overlap state₀ stateStar
  have hbud : remainingBudget cands state₀ = 5 := by
    simp [remainingBudget_def, Fin.sum_univ_four, cands, state₀, initialIVROOState]
  have hdist01 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 1) = 500 := by
    rw [intendedFourSensorSites]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_planar_eq, show ((250 : ℝ) - 750) ^ 2 + ((250 : ℝ) - 250) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdist03 : dist (intendedFourSensorSites 0) (intendedFourSensorSites 3) = 500 := by
    rw [intendedFourSensorSites]; simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
    rw [dist_planar_eq, show ((250 : ℝ) - 250) ^ 2 + ((250 : ℝ) - 750) ^ 2 = 500 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hconf03 : IsActivePairConflict cands intendedFourSensorSites ρ r score state₀ 0 3 := by
    refine ⟨by decide, by simp [state₀, initialIVROOState], ?_, ?_, ?_⟩
    · simp [selectedVertex_def, cands, state₀, initialIVROOState]
    · rw [hdist03]; norm_num [ρ, r]
    · simp [score]
  let state₁ : IVROOState 4 := ⟨fun k ↦ if k = 0 then 1 else 0, fun _ ↦ false⟩
  have hpair03 : ivrooPairStep cands intendedFourSensorSites ρ r score overlap state₀ (0, 3) =
      state₁ := by
    have hlt0 : state₀.ranks 0 + 1 < (cands 0).length := by simp [state₀, initialIVROOState, cands]
    rw [ivrooPairStep]; simp only [hconf03, hlt0, ↓reduceIte]
    ext k <;> simp [state₀, initialIVROOState, state₁]
  have hpre₀ : ∀ p ∈ ([(0, 0), (0, 1), (0, 2)] : List (Fin 4 × Fin 4)),
      ¬ IsActivePairConflict cands intendedFourSensorSites ρ r score state₀ p.1 p.2 := by
    rintro ⟨i, j⟩ hp ⟨hij, _, hsel, _, _⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij rfl
    · simp [selectedVertex_def, cands, state₀, initialIVROOState] at hsel
    · simp [selectedVertex_def, cands, state₀, initialIVROOState] at hsel
  have hpost₀ : ∀ p ∈ (ivrooPairs 4).drop 4,
      ¬ IsActivePairConflict cands intendedFourSensorSites ρ r score state₁ p.1 p.2 := by
    rintro ⟨i, j⟩ hp ⟨hij, _, hsel, _, hsc⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact (by decide : ¬ ∃ q : Fin 4, (0, q) ∈ (ivrooPairs 4).drop 4) ⟨j, hp⟩
    fin_cases i <;> fin_cases j <;>
      first | exact hi0 rfl | exact hij rfl |
        (simp [selectedVertex_def, cands, state₁] at hsel; done) |
        (simp [score] at hsc; norm_num at hsc)
  have hiv₀ : ivrooPairs 4 = [(0, 0), (0, 1), (0, 2)] ++ (0, 3) :: (ivrooPairs 4).drop 4 := by
    decide
  have hstep₀ : ivrooStep cands intendedFourSensorSites ρ r score overlap state₀ = state₁ :=
    foldl_ivrooPairStep_split cands intendedFourSensorSites ρ r score overlap hiv₀ hpre₀ hpair03
      hpost₀
  have hconf01 : IsActivePairConflict cands intendedFourSensorSites ρ r score state₁ 0 1 := by
    refine ⟨by decide, by simp [state₁], ?_, ?_, ?_⟩
    · simp [selectedVertex_def, cands, state₁]
    · rw [hdist01]; norm_num [ρ, r]
    · simp [score]
  have hmin0 : minOverlapRank (cands 0) (overlap 0 (selectedVertex cands state₁.ranks)) = 0 := by
    apply minOverlapRank_eq_zero_of_head_min
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hne : (!₂[(100 : ℝ), 500] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[500, 500] := by
      intro h; have h0 := congrArg (· 0) h; norm_num at h0
    rcases hv with rfl | rfl <;> simp [overlap, hne]; norm_num
  let state₂ : IVROOState 4 := ⟨fun _ ↦ 0, fun k ↦ if k = 0 then true else false⟩
  have hpair01 : ivrooPairStep cands intendedFourSensorSites ρ r score overlap state₁ (0, 1) =
      state₂ := by
    have hnlt0 : ¬ state₁.ranks 0 + 1 < (cands 0).length := by simp [state₁, cands]
    rw [ivrooPairStep]; simp only [hconf01, hnlt0, ↓reduceIte, hmin0]
    ext k <;> simp [state₁, state₂]
  have hpre₁ : ∀ p ∈ ([(0, 0)] : List (Fin 4 × Fin 4)),
      ¬ IsActivePairConflict cands intendedFourSensorSites ρ r score state₁ p.1 p.2 := by
    rintro ⟨i, j⟩ hp ⟨hij, _⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; exact hij rfl
  have hno_conf₂ : ¬ HasResolvableConflict cands intendedFourSensorSites ρ r score state₂ := by
    rintro ⟨i, j, hij, hex, hsel, _, hsc⟩
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (simp [state₂] at hex; done) |
        (simp [selectedVertex_def, cands, state₂] at hsel; done) |
        (simp [score] at hsc; norm_num at hsc)
  have hiv₁ : ivrooPairs 4 = [(0, 0)] ++ (0, 1) :: (ivrooPairs 4).drop 2 := by decide
  have hstep₁ : ivrooStep cands intendedFourSensorSites ρ r score overlap state₁ = state₂ :=
    foldl_ivrooPairStep_split cands intendedFourSensorSites ρ r score overlap hiv₁ hpre₁ hpair01
      fun p _ hp ↦ hno_conf₂ ⟨p.1, p.2, hp⟩
  have hstateStar : stateStar = state₂ := by
    dsimp only [stateStar]
    rw [ivrooRun_def, hbud, Function.iterate_succ_apply, hstep₀, Function.iterate_succ_apply,
      hstep₁, iterate_ivrooStep_fixed cands intendedFourSensorSites ρ r score overlap state₂
        (ivrooStep_of_not_conflict cands intendedFourSensorSites ρ r score overlap state₂
          hno_conf₂) 3]
  have hvalid₂ : RankProfileInBounds cands state₂.ranks := by
    intro i; fin_cases i <;> simp [cands, state₂]
  refine ⟨hstateStar ▸ hvalid₂, hstateStar ▸ hno_conf₂, ?_, ?_, ?_⟩
  · rw [hstateStar]; simp [state₂]
  · rw [hstateStar]; simp [selectedVertex_def, cands, state₂]
  · rw [hstateStar]; simp [selectedVertex_def, cands, state₂]

end PerformanceAndDeployment

end Papers.arxiv_2510_19407

end

