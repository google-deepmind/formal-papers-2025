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

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.Quadrilateral
public import Papers.arxiv_2510_19407.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sections 4.1 & 5.1: Robust Directional Sensing Geometry and Area Decomposition

This module formalizes Sections 4.1 and 5.1 of Vanshika Datta and C. Nahak,
*A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain*
(`arXiv:2510.19407v2`), under standard Lean axioms:

1. **Worst-case shifted sensor placement and robust coverage condition**:
   `robustSensorPosToward` and `robustSensorPosAngle` with exact displacement norms, polar
   equivalence via `Real.arctan2`, Cartesian coordinate sensing-sector characterization
   `mem_sensingSector_coord_iff`, worst-case ball coverage guarantee
   `worstCaseRangeCoverage_guarantee`, and the concrete range-reduction witness
   `example_single_sensor_shift_95`.
2. **Complete sector inside Voronoi cell (Case 1)**: `sectorCellArea` with exact sector area
   `sectorCellArea_eq_full_of_subset` and upper bound `sectorCellArea_le_full`.
3. **Heron's formula and triangle-fan decomposition (Cases 2 & 4)**: `heronArea` with
   nonnegativity, squared identity under triangle inequalities, unconditional planar triangle
   Lebesgue area `triangleHull_measureReal_eq_heronArea` (covering both non-collinear
   `AffineIndependent` triangles and degenerate collinear triples), and finite triangle-fan area
   additivity `triangleFan_measureReal_eq_sum_heronArea`.
4. **Segment, sideline, and circular-arc boundary equations (Cases 2–4)**: metric betweenness and
   Cartesian line equation on planar segments (`mem_segment_iff_dist_add_dist`,
   `snd_eq_of_mem_segment`), `sectorSidelines` with two-ray characterization
   `mem_sectorSidelines_iff_rays`, and `sectorArc` with polar parameterization
   `mem_sectorArc_iff_polar`, first-quadrant Cartesian bounding-box equivalence
   `mem_sectorArc_iff_coords_of_first_quadrant`, and outside-first-quadrant negative witness
   `exists_mem_sectorArc_not_coords_bounds`.

## Main declarations

- `Papers.arxiv_2510_19407.robustSensorPosToward`,
  `Papers.arxiv_2510_19407.robustSensorPosAngle`,
  `Papers.arxiv_2510_19407.dist_robustSensorPosToward_eq`,
  `Papers.arxiv_2510_19407.dist_robustSensorPosAngle_eq`,
  `Papers.arxiv_2510_19407.robustSensorPosToward_eq_angle`,
  `Papers.arxiv_2510_19407.mem_sensingSector_coord_iff`,
  `Papers.arxiv_2510_19407.worstCaseRangeCoverage_guarantee`,
  `Papers.arxiv_2510_19407.example_single_sensor_shift_95`.
- `Papers.arxiv_2510_19407.sectorCellArea`,
  `Papers.arxiv_2510_19407.sectorCellArea_def`,
  `Papers.arxiv_2510_19407.sectorCellArea_eq_full_of_subset`,
  `Papers.arxiv_2510_19407.sectorCellArea_le_full`.
- `Papers.arxiv_2510_19407.heronArea`,
  `Papers.arxiv_2510_19407.heronArea_def`,
  `Papers.arxiv_2510_19407.heronArea_nonneg`,
  `Papers.arxiv_2510_19407.heronArea_sq_eq`,
  `Papers.arxiv_2510_19407.triangleHull_measureReal_eq_heronArea`,
  `Papers.arxiv_2510_19407.triangleFan_measureReal_eq_sum_heronArea`.
- `Papers.arxiv_2510_19407.mem_segment_iff_dist_add_dist`,
  `Papers.arxiv_2510_19407.snd_eq_of_mem_segment`,
  `Papers.arxiv_2510_19407.sectorSidelines`,
  `Papers.arxiv_2510_19407.mem_sectorSidelines_iff_rays`,
  `Papers.arxiv_2510_19407.sectorArc`,
  `Papers.arxiv_2510_19407.mem_sectorArc_iff_polar`,
  `Papers.arxiv_2510_19407.mem_sectorArc_iff_coords_of_first_quadrant`,
  `Papers.arxiv_2510_19407.exists_mem_sectorArc_not_coords_bounds`.

## Source correspondence

`main.tex` (Sections 4.1 & 5.1):
- Section 4.1 (Sensing Model) & Example 4.1: `worstCaseRangeCoverage_guarantee`,
  `example_single_sensor_shift_95`.
- Section 5: `robustSensorPosToward`, `robustSensorPosAngle`,
  `dist_robustSensorPosToward_eq`, `dist_robustSensorPosAngle_eq`, `robustSensorPosToward_eq_angle`.
- Section 5: `mem_sensingSector_coord_iff`.
- Section 5.1 Case 1: `sectorCellArea`, `sectorCellArea_def`,
  `sectorCellArea_eq_full_of_subset`, `sectorCellArea_le_full`.
- Section 5.1 Cases 2 & 4: `heronArea`, `heronArea_def`,
  `heronArea_nonneg`, `heronArea_sq_eq`, `triangleHull_measureReal_eq_heronArea`,
  `triangleFan_measureReal_eq_sum_heronArea`.
- Section 5.1 Case 2: `mem_segment_iff_dist_add_dist`,
  `snd_eq_of_mem_segment`, `sectorSidelines`, `mem_sectorSidelines_iff_rays`.
- Section 5.1 Case 3: `sectorArc`, `mem_sectorArc_iff_polar`,
  `mem_sectorArc_iff_coords_of_first_quadrant`, `exists_mem_sectorArc_not_coords_bounds`.

## Formalization Notes

1. **First-quadrant domain condition on Eq. (5.6) (Section 5.1 Case 3, `main.tex:533-539`)**:
   Eq. (5.6) characterizes points `p = (a_0, b_0)` on the outer circular arc of radius `r_i`
   centered at `(x_i^w, y_i^w)` via `d(s_i^w, p) = r_i` and the Cartesian coordinate intervals
   `a_0 ∈ [r_i cos(o_i + θ_s / 2) + x_i^w, r_i cos(o_i - θ_s / 2) + x_i^w]` and
   `b_0 ∈ [r_i sin(o_i - θ_s / 2) + y_i^w, r_i sin(o_i + θ_s / 2) + y_i^w]`. This equivalence holds
   when the angular interval `[o_i - θ_s / 2, o_i + θ_s / 2]` lies in the first quadrant
   `[0, π / 2]` (`mem_sectorArc_iff_coords_of_first_quadrant`), and fails outside the first
   quadrant—for example at `o = π / 2, θ = π / 2` (`exists_mem_sectorArc_not_coords_bounds`) or
   `o = π, θ = π / 2` (`unitDir_pi_mem_sectorArc_not_coords_bounds`)—where `cos` or `sin` is not
   monotone/antitone or non-negative across the arc.
2. **Sector area `1/2` factor in Section 4.1 prose vs Section 5.1 Case 1**: Section 4.1 prose writes
   `A_s = θ_s · r_s^2` for the effective coverage area of a sensor with full viewing angle `θ_s`
   and range `r_s`, omitting the factor of `1/2`, whereas Section 5.1 Case 1 states the exact
   circular sector area `A_i = (θ_s / 2) r_s^2` (`sectorCellArea_eq_full_of_subset`, witnessed at
   `r = 2, θ = π / 2` by `sectorCellArea_quarter_disk_witness`).
-/

public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2510_19407

/-! ### 1. Robust Shifted Sensor Placement and Coverage Condition -/

section RobustSensorPlacement

/-- Worst-case shifted sensor position `s₀ + (ρ / dist V s₀) • (V - s₀)` displaced along the ray
from nominal location `s₀` toward target vertex `V`. -/
@[expose] noncomputable def robustSensorPosToward (s₀ V : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  s₀ + (ρ / dist V s₀) • (V - s₀)

/-- Definitional unfolding of `robustSensorPosToward`. -/
theorem robustSensorPosToward_def (s₀ V : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    robustSensorPosToward s₀ V ρ = s₀ + (ρ / dist V s₀) • (V - s₀) :=
  rfl

/-- First Cartesian coordinate of `robustSensorPosToward s₀ V ρ`. -/
theorem robustSensorPosToward_apply_zero (s₀ V : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    robustSensorPosToward s₀ V ρ 0 =
      s₀ 0 + ρ * ((V 0 - s₀ 0) / Real.sqrt ((V 0 - s₀ 0) ^ 2 + (V 1 - s₀ 1) ^ 2)) := by
  rw [robustSensorPosToward_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

/-- Second Cartesian coordinate of `robustSensorPosToward s₀ V ρ`. -/
theorem robustSensorPosToward_apply_one (s₀ V : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    robustSensorPosToward s₀ V ρ 1 =
      s₀ 1 + ρ * ((V 1 - s₀ 1) / Real.sqrt ((V 0 - s₀ 0) ^ 2 + (V 1 - s₀ 1) ^ 2)) := by
  rw [robustSensorPosToward_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

/-- Shifted sensor position `s₀ + ρ • EuclideanGeometry.unitDir o` displaced by signed distance
`ρ` from nominal location `s₀` along boresight angle `o`. -/
@[expose] noncomputable def robustSensorPosAngle (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ o : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  s₀ + ρ • EuclideanGeometry.unitDir o

/-- Definitional unfolding of `robustSensorPosAngle`. -/
theorem robustSensorPosAngle_def (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ o : ℝ) :
    robustSensorPosAngle s₀ ρ o = s₀ + ρ • EuclideanGeometry.unitDir o :=
  rfl

/-- First Cartesian coordinate of `robustSensorPosAngle s₀ ρ o`. -/
@[simp, grind =]
theorem robustSensorPosAngle_apply_zero (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ o : ℝ) :
    robustSensorPosAngle s₀ ρ o 0 = s₀ 0 + ρ * Real.cos o := by
  rw [robustSensorPosAngle_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero]

/-- Second Cartesian coordinate of `robustSensorPosAngle s₀ ρ o`. -/
@[simp, grind =]
theorem robustSensorPosAngle_apply_one (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ o : ℝ) :
    robustSensorPosAngle s₀ ρ o 1 = s₀ 1 + ρ * Real.sin o := by
  rw [robustSensorPosAngle_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_one]

/-- When `V ≠ s₀`, `robustSensorPosToward s₀ V ρ` lies at Euclidean distance `|ρ|` from `s₀`. -/
theorem dist_robustSensorPosToward_eq {s₀ V : EuclideanSpace ℝ (Fin 2)} (hV : V ≠ s₀) (ρ : ℝ) :
    dist (robustSensorPosToward s₀ V ρ) s₀ = |ρ| := by
  have hd : dist V s₀ ≠ 0 := dist_ne_zero.mpr hV
  rw [robustSensorPosToward_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (dist_pos.mpr hV), ← dist_eq_norm, div_mul_cancel₀ _ hd]

/-- The shifted position `robustSensorPosAngle s₀ ρ o` lies at Euclidean distance `|ρ|` from `s₀`.
-/
theorem dist_robustSensorPosAngle_eq (s₀ : EuclideanSpace ℝ (Fin 2)) (ρ o : ℝ) :
    dist (robustSensorPosAngle s₀ ρ o) s₀ = |ρ| := by
  rw [robustSensorPosAngle_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    EuclideanGeometry.norm_unitDir, mul_one]

/-- Equivalence between vertex-directed shift `robustSensorPosToward s₀ V ρ` and polar shift
`robustSensorPosAngle s₀ ρ o` when `V ≠ s₀` and `o = Real.arctan2 (V 1 - s₀ 1) (V 0 - s₀ 0)`. -/
theorem robustSensorPosToward_eq_angle {s₀ V : EuclideanSpace ℝ (Fin 2)} {o : ℝ} (hV : V ≠ s₀)
    (ho : o = Real.arctan2 (V 1 - s₀ 1) (V 0 - s₀ 0)) (ρ : ℝ) :
    robustSensorPosToward s₀ V ρ = robustSensorPosAngle s₀ ρ o := by
  have hnorm_pos : 0 < Real.sqrt ((V 0 - s₀ 0) ^ 2 + (V 1 - s₀ 1) ^ 2) := by
    have hd : 0 < dist V s₀ := dist_pos.mpr hV
    rw [EuclideanSpace.dist_eq] at hd
    simpa only [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hd
  ext i
  fin_cases i
  · change robustSensorPosToward s₀ V ρ 0 = robustSensorPosAngle s₀ ρ o 0
    rw [robustSensorPosToward_apply_zero, robustSensorPosAngle_apply_zero, ho]
    have hcos := Real.norm_mul_cos_arctan2 (V 1 - s₀ 1) (V 0 - s₀ 0)
    rw [mul_comm] at hcos
    rw [div_eq_of_eq_mul hnorm_pos.ne' hcos.symm]
  · change robustSensorPosToward s₀ V ρ 1 = robustSensorPosAngle s₀ ρ o 1
    rw [robustSensorPosToward_apply_one, robustSensorPosAngle_apply_one, ho]
    have hsin := Real.norm_mul_sin_arctan2 (V 1 - s₀ 1) (V 0 - s₀ 0)
    rw [mul_comm] at hsin
    rw [div_eq_of_eq_mul hnorm_pos.ne' hsin.symm]

private lemma norm_sub_eq_sqrt_coords (p s_w : EuclideanSpace ℝ (Fin 2)) :
    ‖p - s_w‖ = Real.sqrt ((p 0 - s_w 0) ^ 2 + (p 1 - s_w 1) ^ 2) := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Cartesian coordinate characterization of `sensingSector s_w r o θ` for `0 ≤ r`. -/
theorem mem_sensingSector_coord_iff {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) :
    p ∈ sensingSector s_w r o θ ↔
      Real.sqrt ((p 0 - s_w 0) ^ 2 + (p 1 - s_w 1) ^ 2) ≤ r ∧
        Real.sqrt ((p 0 - s_w 0) ^ 2 + (p 1 - s_w 1) ^ 2) * Real.cos (θ / 2) ≤
          (p 0 - s_w 0) * Real.cos o + (p 1 - s_w 1) * Real.sin o := by
  have hinner : ⟪EuclideanGeometry.unitDir o, p - s_w⟫_ℝ =
      (p 0 - s_w 0) * Real.cos o + (p 1 - s_w 1) * Real.sin o := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.sub_apply, EuclideanGeometry.unitDir_apply_zero,
      EuclideanGeometry.unitDir_apply_one]
  have hdist_sq : dist p s_w ^ 2 = (p 0 - s_w 0) ^ 2 + (p 1 - s_w 1) ^ 2 := by
    rw [dist_eq_norm, norm_sub_eq_sqrt_coords, Real.sq_sqrt (by positivity)]
  have hdist_iff : dist p s_w ≤ r ↔
      Real.sqrt ((p 0 - s_w 0) ^ 2 + (p 1 - s_w 1) ^ 2) ≤ r := by
    rw [Real.sqrt_le_iff, and_iff_right hr, ← hdist_sq]
    exact (sq_le_sq₀ dist_nonneg hr).symm
  rw [mem_sensingSector_iff, norm_sub_eq_sqrt_coords, hinner, hdist_iff]

/-- Worst-case range coverage guarantee: if `0 ≤ ρ` and `dist p s₀ ≤ r - ρ`, then `p` lies
within distance `r` of every perturbed sensor position `s ∈ Metric.closedBall s₀ ρ`. -/
theorem worstCaseRangeCoverage_guarantee {s₀ p : EuclideanSpace ℝ (Fin 2)} {r ρ : ℝ}
    (hρ : 0 ≤ ρ) (hdist : dist p s₀ ≤ r - ρ) :
    ∀ s ∈ Metric.closedBall s₀ ρ, dist p s ≤ r := by
  intro s hs
  by_cases hs0 : s = s₀
  · rw [hs0]
    linarith [hdist, hρ]
  · have hs_le : dist s s₀ ≤ ρ := Metric.mem_closedBall.mp hs
    have htri : dist p s ≤ dist p s₀ + dist s s₀ := dist_triangle_right p s s₀
    linarith

/-- Concrete witness for a single sensor with nominal coverage range `100` and positional
uncertainty radius `5`: the robust range `100 - 5` equals `95`, and any point `p` within distance
`95` of nominal location `s₀` lies within distance `100` of every perturbed position
`s ∈ Metric.closedBall s₀ 5`. -/
theorem example_single_sensor_shift_95 (s₀ p : EuclideanSpace ℝ (Fin 2)) :
    (100 : ℝ) - 5 = 95 ∧
      (dist p s₀ ≤ (100 : ℝ) - 5 → ∀ s ∈ Metric.closedBall s₀ 5, dist p s ≤ 100) :=
  ⟨by norm_num, fun hdist ↦ worstCaseRangeCoverage_guarantee (by norm_num) hdist⟩

end RobustSensorPlacement

/-! ### 2. Complete Sector Inside Voronoi Cell -/

section CompleteSectorCase

/-- Planar Lebesgue area of the intersection of `sensingSector s_w r o θ` with a region `VC`. -/
@[expose] noncomputable def sectorCellArea (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  volume.real (sensingSector s_w r o θ ∩ VC)

/-- Definitional unfolding of `sectorCellArea`. -/
theorem sectorCellArea_def (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ)
    (VC : Set (EuclideanSpace ℝ (Fin 2))) :
    sectorCellArea s_w r o θ VC = volume.real (sensingSector s_w r o θ ∩ VC) :=
  rfl

/-- When the entire sensing sector `sensingSector s_w r o θ` lies inside `VC` with `0 ≤ r` and
`0 ≤ θ ≤ 2 * π`, `sectorCellArea s_w r o θ VC` equals `(θ / 2) * r ^ 2`. -/
theorem sectorCellArea_eq_full_of_subset {s_w : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    {VC : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : sensingSector s_w r o θ ⊆ VC) (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    sectorCellArea s_w r o θ VC = (θ / 2) * r ^ 2 := by
  rw [sectorCellArea_def, Set.inter_eq_left.mpr hsub, sensingSector_def]
  exact EuclideanGeometry.measureReal_annularSector_zero s_w hr hθ0 hθ2

/-- For `0 ≤ r` and `0 ≤ θ ≤ 2 * π`, `sectorCellArea s_w r o θ VC` is at most `(θ / 2) * r ^ 2`.
-/
theorem sectorCellArea_le_full (s_w : EuclideanSpace ℝ (Fin 2)) {r o θ : ℝ}
    (VC : Set (EuclideanSpace ℝ (Fin 2)))
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    sectorCellArea s_w r o θ VC ≤ (θ / 2) * r ^ 2 := by
  rw [sectorCellArea_def,
    ← sectorCellArea_eq_full_of_subset (Set.Subset.refl _) hr hθ0 hθ2, sectorCellArea_def,
    Set.inter_self]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left
    (isCompact_sensingSector s_w r o θ).measure_ne_top

/-- Concrete witness for the circular-sector area formula with `r = 2` and `θ = π / 2`: when
`sensingSector s_w 2 o (π / 2) ⊆ VC`, the covered area equals `π` rather than `θ * r ^ 2 = 2 * π`.
-/
theorem sectorCellArea_quarter_disk_witness {s_w : EuclideanSpace ℝ (Fin 2)} {o : ℝ}
    {VC : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : sensingSector s_w 2 o (Real.pi / 2) ⊆ VC) :
    sectorCellArea s_w 2 o (Real.pi / 2) VC = Real.pi ∧
      (Real.pi / 2) * (2 : ℝ) ^ 2 = 2 * Real.pi := by
  refine ⟨?_, by ring⟩
  rw [sectorCellArea_eq_full_of_subset hsub (by norm_num) (by positivity)
    (by linarith [Real.pi_pos])]
  ring

end CompleteSectorCase

/-! ### 3. Heron's Formula and Triangle-Fan Area Decomposition -/

section HeronAndTriangleFan

/-- Heron's triangle area formula `√(d * (d - e₁) * (d - e₂) * (d - e₃))` where
`d = (e₁ + e₂ + e₃) / 2` is the semiperimeter. -/
@[expose] noncomputable def heronArea (e₁ e₂ e₃ : ℝ) : ℝ :=
  let d := (e₁ + e₂ + e₃) / 2
  Real.sqrt (d * (d - e₁) * (d - e₂) * (d - e₃))

/-- Definitional unfolding of `heronArea`. -/
theorem heronArea_def (e₁ e₂ e₃ : ℝ) :
    heronArea e₁ e₂ e₃ =
      let d := (e₁ + e₂ + e₃) / 2
      Real.sqrt (d * (d - e₁) * (d - e₂) * (d - e₃)) :=
  rfl

/-- `heronArea e₁ e₂ e₃` is always nonnegative. -/
theorem heronArea_nonneg (e₁ e₂ e₃ : ℝ) : 0 ≤ heronArea e₁ e₂ e₃ :=
  Real.sqrt_nonneg _

/-- Under the three triangle inequalities `e₁ ≤ e₂ + e₃`, `e₂ ≤ e₁ + e₃`, and `e₃ ≤ e₁ + e₂`,
`heronArea e₁ e₂ e₃ ^ 2` equals `d * (d - e₁) * (d - e₂) * (d - e₃)`. -/
theorem heronArea_sq_eq {e₁ e₂ e₃ : ℝ}
    (h₁ : e₁ ≤ e₂ + e₃) (h₂ : e₂ ≤ e₁ + e₃) (h₃ : e₃ ≤ e₁ + e₂) :
    heronArea e₁ e₂ e₃ ^ 2 =
      let d := (e₁ + e₂ + e₃) / 2
      d * (d - e₁) * (d - e₂) * (d - e₃) := by
  rw [heronArea_def]
  apply Real.sq_sqrt
  have hd : 0 ≤ (e₁ + e₂ + e₃) / 2 := by linarith
  have hd1 : 0 ≤ (e₁ + e₂ + e₃) / 2 - e₁ := by linarith
  have hd2 : 0 ≤ (e₁ + e₂ + e₃) / 2 - e₂ := by linarith
  have hd3 : 0 ≤ (e₁ + e₂ + e₃) / 2 - e₃ := by linarith
  positivity

/-- Planar Lebesgue area of the convex hull of any three points
`p₀, p₁, p₂ : EuclideanSpace ℝ (Fin 2)` equals
`heronArea (dist p₀ p₁) (dist p₁ p₂) (dist p₂ p₀)` (for both non-collinear and collinear
triples). -/
theorem triangleHull_measureReal_eq_heronArea (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      heronArea (dist p₀ p₁) (dist p₁ p₂) (dist p₂ p₀) := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  have hrange : Set.range pts = ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, pts]
    tauto
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := Polygon.mk pts
  have he0 : poly.edgeLength 0 = dist p₀ p₁ := by
    simp [Polygon.edgeLength_def, poly, pts]
  have he1 : poly.edgeLength 1 = dist p₁ p₂ := by
    simp [Polygon.edgeLength_def, poly, pts]
  have he2 : poly.edgeLength 2 = dist p₂ p₀ := by
    simp [Polygon.edgeLength_def, poly, pts]
  have hs : poly.semiperimeter = (dist p₀ p₁ + dist p₁ p₂ + dist p₂ p₀) / 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_three, he0, he1, he2]
    ring
  have htri1 : dist p₀ p₁ ≤ dist p₁ p₂ + dist p₂ p₀ := by
    simpa [dist_comm, add_comm] using dist_triangle p₀ p₂ p₁
  have htri2 : dist p₁ p₂ ≤ dist p₀ p₁ + dist p₂ p₀ := by
    simpa [dist_comm, add_comm] using dist_triangle p₁ p₀ p₂
  have htri3 : dist p₂ p₀ ≤ dist p₀ p₁ + dist p₁ p₂ := by
    simpa [dist_comm, add_comm] using dist_triangle p₂ p₁ p₀
  have hsq_heron : heronArea (dist p₀ p₁) (dist p₁ p₂) (dist p₂ p₀) ^ 2 =
      poly.signedArea EuclideanGeometry.stdPlaneOrientation ^ 2 := by
    rw [heronArea_sq_eq htri1 htri2 htri3,
      poly.signedArea_three_sq_eq_heron EuclideanGeometry.stdPlaneOrientation,
      Fin.prod_univ_three, hs, he0, he1, he2]
    ring
  have hheron_abs : heronArea (dist p₀ p₁) (dist p₁ p₂) (dist p₂ p₀) =
      |poly.signedArea EuclideanGeometry.stdPlaneOrientation| := by
    conv_rhs at hsq_heron => rw [← sq_abs]
    exact (sq_eq_sq₀ (heronArea_nonneg _ _ _) (abs_nonneg _)).mp hsq_heron
  rw [hheron_abs, ← hrange]
  by_cases hind : AffineIndependent ℝ pts
  · let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
    have hpoly : t.toPolygon = poly := by
      apply Polygon.ext
      intro i
      fin_cases i <;> rfl
    have harea := t.measureReal_convexHull_eq_abs_signedArea
    rwa [hpoly] at harea
  · have hsub : convexHull ℝ (Set.range pts) ⊆
        (affineSpan ℝ (Set.range pts) : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun _ hx ↦ convexHull_subset_affineSpan (Set.range pts) hx
    have hfinrank_le : Module.finrank ℝ (vectorSpan ℝ (Set.range pts)) ≤ 1 :=
      (finrank_vectorSpan_le_iff_not_affineIndependent ℝ pts (n := 1) (Fintype.card_fin 3)).mpr
        hind
    have hne_top : affineSpan ℝ (Set.range pts) ≠ ⊤ := by
      intro htop
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range pts)) = 2 := by
        rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
          finrank_euclideanSpace_fin]
      omega
    have hvol0 : volume (convexHull ℝ (Set.range pts)) = 0 :=
      measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hne_top)
    have harea0 : poly.signedArea EuclideanGeometry.stdPlaneOrientation = 0 := by
      rw [Polygon.signedArea_three]
      have hform0 : EuclideanGeometry.stdPlaneOrientation.areaForm
          (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) = 0 := by
        by_contra hne0
        exact hind ((EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
          p₀ p₁ p₂).mp hne0)
      rw [hform0, mul_zero]
    rw [measureReal_def, hvol0, ENNReal.toReal_zero, harea0, abs_zero]

/-- **Triangle-fan Lebesgue area decomposition**: if `N` triangles with common apex `s_w` and
consecutive boundary vertices `v j.castSucc`, `v j.succ` have pairwise measure-zero
intersections, then the Lebesgue area of their union equals the sum of their Heron areas. -/
theorem triangleFan_measureReal_eq_sum_heronArea {N : ℕ}
    (s_w : EuclideanSpace ℝ (Fin 2)) (v : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hpw : Pairwise fun j k : Fin N ↦
      volume (convexHull ℝ ({s_w, v j.castSucc, v j.succ} : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ ({s_w, v k.castSucc, v k.succ} : Set (EuclideanSpace ℝ (Fin 2)))) = 0) :
    volume.real (⋃ j : Fin N,
        convexHull ℝ ({s_w, v j.castSucc, v j.succ} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ∑ j : Fin N,
        heronArea (dist s_w (v j.castSucc)) (dist (v j.castSucc) (v j.succ))
          (dist (v j.succ) s_w) := by
  let T : Fin N → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    convexHull ℝ ({s_w, v j.castSucc, v j.succ} : Set (EuclideanSpace ℝ (Fin 2)))
  have hcomp : ∀ j : Fin N, IsCompact (T j) := fun j ↦
    (Set.toFinite ({s_w, v j.castSucc, v j.succ} :
      Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull ℝ
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin N)), NullMeasurableSet (T j) volume :=
    fun j _ ↦ (hcomp j).isClosed.measurableSet.nullMeasurableSet
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      (fun j k ↦ AEDisjoint volume (T j) (T k)) :=
    fun j _ k _ hjk ↦ hpw hjk
  have hne_top : ∀ j ∈ (Finset.univ : Finset (Fin N)), volume (T j) ≠ ⊤ :=
    fun j _ ↦ (hcomp j).measure_ne_top
  have hunion : (⋃ j : Fin N, T j) = ⋃ j ∈ (Finset.univ : Finset (Fin N)), T j := by
    simp
  rw [hunion, MeasureTheory.measureReal_biUnion_finset₀ hdisj hmeas hne_top]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact triangleHull_measureReal_eq_heronArea s_w (v j.castSucc) (v j.succ)

end HeronAndTriangleFan

/-! ### 4. Segment, Sideline, and Sector Arc Boundary Equations -/

section BoundaryEquations

/-- Metric betweenness characterization of planar line segments in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_segment_iff_dist_add_dist {u v w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ segment ℝ u v ↔ dist u w + dist w v = dist u v := by
  rw [mem_segment_iff_wbtw, dist_add_dist_eq_iff]

/-- Cartesian line equation on a planar segment: if `w ∈ segment ℝ u v` and `u 0 ≠ v 0`, then
`w 1 = v 1 + ((v 1 - u 1) / (v 0 - u 0)) * (w 0 - v 0)`. -/
theorem snd_eq_of_mem_segment {u v w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ segment ℝ u v) (hx : u 0 ≠ v 0) :
    w 1 = v 1 + ((v 1 - u 1) / (v 0 - u 0)) * (w 0 - v 0) := by
  rw [segment_eq_image'] at hw
  obtain ⟨t, _, rfl⟩ := hw
  have hsub0 : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hsub0]
  ring

/-- The two radial sidelines of `sensingSector s_w r o θ`. -/
@[expose] def sectorSidelines (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.annularSectorSidelines s_w 0 r o θ

/-- Definitional unfolding of `sectorSidelines`. -/
theorem sectorSidelines_def (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    sectorSidelines s_w r o θ = EuclideanGeometry.annularSectorSidelines s_w 0 r o θ :=
  rfl

/-- Membership characterization for `sectorSidelines`. -/
@[simp, grind =]
theorem mem_sectorSidelines_iff {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ sectorSidelines s_w r o θ ↔
      dist p s_w ≤ r ∧ ⟪EuclideanGeometry.unitDir o, p - s_w⟫_ℝ = ‖p - s_w‖ * Real.cos (θ / 2) := by
  rw [sectorSidelines_def, EuclideanGeometry.mem_annularSectorSidelines_iff]
  exact and_iff_right_of_imp fun _ ↦ dist_nonneg

/-- Two-ray parameterization of `sectorSidelines s_w r o θ` for `0 ≤ r` and `0 ≤ θ ≤ 2 * π`. -/
theorem mem_sectorSidelines_iff_rays {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    p ∈ sectorSidelines s_w r o θ ↔
      ∃ ρ ∈ Set.Icc 0 r,
        p = s_w + ρ • EuclideanGeometry.unitDir (o - θ / 2) ∨
          p = s_w + ρ • EuclideanGeometry.unitDir (o + θ / 2) := by
  by_cases hp : p = s_w
  · subst hp
    simp only [mem_sectorSidelines_iff, dist_self, sub_self, inner_zero_right, norm_zero, zero_mul,
      and_true]
    exact ⟨fun _ ↦ ⟨0, ⟨le_rfl, hr⟩, Or.inl (by simp)⟩, fun _ ↦ hr⟩
  · rw [sectorSidelines_def]
    exact EuclideanGeometry.mem_annularSectorSidelines_iff_rays le_rfl hθ0 hθ2

/-- The outer circular arc of `sensingSector s_w r o θ`. -/
@[expose] def sectorArc (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.annularSector s_w r r o θ

/-- Definitional unfolding of `sectorArc`. -/
theorem sectorArc_def (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) :
    sectorArc s_w r o θ = EuclideanGeometry.annularSector s_w r r o θ :=
  rfl

/-- Membership characterization for `sectorArc`. -/
@[simp, grind =]
theorem mem_sectorArc_iff {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ} :
    p ∈ sectorArc s_w r o θ ↔
      dist p s_w = r ∧ ‖p - s_w‖ * Real.cos (θ / 2) ≤ ⟪EuclideanGeometry.unitDir o, p - s_w⟫_ℝ := by
  rw [sectorArc_def, EuclideanGeometry.mem_annularSector_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨le_antisymm h2 h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.ge, h1.le, h2⟩⟩

/-- Polar parameterization of `sectorArc s_w r o θ` for `0 ≤ r` and `0 ≤ θ ≤ 2 * π`. -/
theorem mem_sectorArc_iff_polar {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    p ∈ sectorArc s_w r o θ ↔
      ∃ φ ∈ Set.Icc (o - θ / 2) (o + θ / 2), p = s_w + r • EuclideanGeometry.unitDir φ := by
  rw [sectorArc_def, EuclideanGeometry.mem_annularSector_iff_polar hr hθ0 hθ2]
  constructor
  · rintro ⟨ρ, hρ, φ, hφ, rfl⟩
    have hρ_eq : ρ = r := le_antisymm hρ.2 hρ.1
    exact ⟨φ, hφ, by rw [hρ_eq]⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨r, ⟨le_rfl, le_rfl⟩, φ, hφ, rfl⟩

/-- First-quadrant Cartesian bounding-box equivalence for `sectorArc s_w r o θ` when `0 ≤ r`,
`0 ≤ θ`, and `[o - θ / 2, o + θ / 2] ⊆ [0, π / 2]`. -/
theorem mem_sectorArc_iff_coords_of_first_quadrant {s_w p : EuclideanSpace ℝ (Fin 2)} {r o θ : ℝ}
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hlo : 0 ≤ o - θ / 2) (hhi : o + θ / 2 ≤ Real.pi / 2) :
    p ∈ sectorArc s_w r o θ ↔
      dist p s_w = r ∧
        p 0 ∈ Set.Icc (s_w 0 + r * Real.cos (o + θ / 2)) (s_w 0 + r * Real.cos (o - θ / 2)) ∧
        p 1 ∈ Set.Icc (s_w 1 + r * Real.sin (o - θ / 2)) (s_w 1 + r * Real.sin (o + θ / 2)) := by
  rw [sectorArc_def]
  exact EuclideanGeometry.mem_arc_iff_coords_of_first_quadrant hr hθ hlo hhi

/-- Existential witness showing that the Cartesian bounding-box characterization of `sectorArc`
fails outside the first quadrant (`o = π / 2, θ = π / 2`). -/
theorem exists_mem_sectorArc_not_coords_bounds :
    ∃ (s_w : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
      p ∈ sectorArc s_w r o θ ∧
      ¬ (p 0 ∈ Set.Icc (s_w 0 + r * Real.cos (o + θ / 2)) (s_w 0 + r * Real.cos (o - θ / 2)) ∧
         p 1 ∈ Set.Icc (s_w 1 + r * Real.sin (o - θ / 2)) (s_w 1 + r * Real.sin (o + θ / 2))) := by
  simpa only [sectorArc_def] using EuclideanGeometry.exists_mem_arc_not_coords_bounds

/-- Negative witness along the negative x-axis (`o = π, θ = π / 2, r = 1`): `s_w + unitDir π`
belongs to `sectorArc s_w 1 π (π / 2)` yet violates the Cartesian coordinate interval on `p 0`.
-/
theorem unitDir_pi_mem_sectorArc_not_coords_bounds (s_w : EuclideanSpace ℝ (Fin 2)) :
    s_w + EuclideanGeometry.unitDir Real.pi ∈ sectorArc s_w 1 Real.pi (Real.pi / 2) ∧
      ¬ ((s_w + EuclideanGeometry.unitDir Real.pi) 0 ∈
            Set.Icc (s_w 0 + 1 * Real.cos (Real.pi + Real.pi / 2 / 2))
              (s_w 0 + 1 * Real.cos (Real.pi - Real.pi / 2 / 2)) ∧
         (s_w + EuclideanGeometry.unitDir Real.pi) 1 ∈
            Set.Icc (s_w 1 + 1 * Real.sin (Real.pi - Real.pi / 2 / 2))
              (s_w 1 + 1 * Real.sin (Real.pi + Real.pi / 2 / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [mem_sectorArc_iff_polar zero_le_one (by positivity) (by linarith [Real.pi_pos])]
    exact ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by rw [one_smul]⟩
  · rintro ⟨hx, _⟩
    have hcos : Real.cos (Real.pi + Real.pi / 2 / 2) = -Real.sqrt 2 / 2 := by
      rw [show Real.pi + Real.pi / 2 / 2 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_four, neg_div]
    have hx0 : (s_w + EuclideanGeometry.unitDir Real.pi) 0 = s_w 0 - 1 := by
      simp [PiLp.add_apply, EuclideanGeometry.unitDir_apply_zero, sub_eq_add_neg]
    have h1 : -Real.sqrt 2 / 2 ≤ (-1 : ℝ) := by
      have hle := hx.1
      rw [hx0, one_mul, hcos] at hle
      linarith
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end BoundaryEquations

end Papers.arxiv_2510_19407

end
