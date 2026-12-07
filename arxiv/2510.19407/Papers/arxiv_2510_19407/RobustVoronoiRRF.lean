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

public import Papers.arxiv_2510_19407.Preliminaries

import Mathlib.Analysis.Convex.Extreme

/-!
# Section 3: Radius of Robust Feasibility for Directional Sensor Networks

This module formalizes Section 3 (Radius of Robust Feasibility for Directional Sensor Networks) of
Vanshika Datta and C. Nahak, *A Radius of Robust Feasibility Approach to Directional Sensors in
Uncertain Terrain* (`arXiv:2510.19407v2`), under standard Lean axioms:

1. **Voronoi half-space coefficients and exact ball uncertainty**: `voronoiCoeffA`, `voronoiCoeffB`,
   `dist_sq_le_dist_sq_iff_voronoiCoeff`, `exactRobustVoronoiCell`, `nonlinearCoeffUncertainty`,
   `mem_exactRobustVoronoiCell_iff_nonlinearCoeff`, `mem_exactRobustVoronoiCell_iff_metric`, and
   `exactRobustVoronoiCell_eq_empty_of_dist_div_two_lt`.
2. **First-order Taylor linearization, perturbation body, and support function**: `linVoronoiB`,
   `voronoiCoeffB_add_eq_linVoronoiB_add`, `norm_voronoiCoeffA_sub_le`, `abs_linVoronoiB_sub_le`,
   `voronoiCoeffB_add_eq_linVoronoiB_of_norm_eq`, `abs_voronoiCoeffB_sub_le`,
   `dsnUncertaintyUnit`, `convex_dsnUncertaintyUnit`, `isCompact_dsnUncertaintyUnit`,
   `zero_mem_interior_dsnUncertaintyUnit`, `dsnSupportFun`, `dsnSupportFun_pos`, and
   `sSup_inner_sub_dsnUncertaintyUnit_eq`.
3. **Linearized DSN RRF formula and literal-infimum counterexample**: `linearRobustVoronoiCell`,
   `mem_linearRobustVoronoiCell_iff_support`, `dsnRRF`, `dsnMinMargin`,
   `dsnMinMargin_le_half_dist`, `dsnRRF_eq_sSup_dsnMinMargin`, and
   `theorem_main_literal_inf_counterexample`.
4. **Farthest-point vertex property of bounded convex polytopes vs. sector area counterexample**:
   `isMaxOn_dist_mem_extremePoints`, `exists_extremePoint_isMaxOn_dist`,
   `voronoi_polytope_farthest_point_is_vertex`, and `theorem_t4_area_counterexample`.

## Main declarations

- `Papers.arxiv_2510_19407.voronoiCoeffA`, `Papers.arxiv_2510_19407.voronoiCoeffB`,
  `Papers.arxiv_2510_19407.dist_sq_le_dist_sq_iff_voronoiCoeff`,
  `Papers.arxiv_2510_19407.exactRobustVoronoiCell`,
  `Papers.arxiv_2510_19407.nonlinearCoeffUncertainty`,
  `Papers.arxiv_2510_19407.mem_exactRobustVoronoiCell_iff_nonlinearCoeff`,
  `Papers.arxiv_2510_19407.mem_exactRobustVoronoiCell_iff_metric`,
  `Papers.arxiv_2510_19407.exactRobustVoronoiCell_eq_empty_of_dist_div_two_lt`.
- `Papers.arxiv_2510_19407.linVoronoiB`,
  `Papers.arxiv_2510_19407.voronoiCoeffB_add_eq_linVoronoiB_add`,
  `Papers.arxiv_2510_19407.norm_voronoiCoeffA_sub_le`,
  `Papers.arxiv_2510_19407.abs_linVoronoiB_sub_le`,
  `Papers.arxiv_2510_19407.voronoiCoeffB_add_eq_linVoronoiB_of_norm_eq`,
  `Papers.arxiv_2510_19407.abs_voronoiCoeffB_sub_le`,
  `Papers.arxiv_2510_19407.dsnUncertaintyUnit`,
  `Papers.arxiv_2510_19407.convex_dsnUncertaintyUnit`,
  `Papers.arxiv_2510_19407.isCompact_dsnUncertaintyUnit`,
  `Papers.arxiv_2510_19407.zero_mem_interior_dsnUncertaintyUnit`,
  `Papers.arxiv_2510_19407.dsnSupportFun`, `Papers.arxiv_2510_19407.dsnSupportFun_pos`,
  `Papers.arxiv_2510_19407.sSup_inner_sub_dsnUncertaintyUnit_eq`.
- `Papers.arxiv_2510_19407.linearRobustVoronoiCell`,
  `Papers.arxiv_2510_19407.mem_linearRobustVoronoiCell_iff_support`,
  `Papers.arxiv_2510_19407.dsnRRF`, `Papers.arxiv_2510_19407.dsnMinMargin`,
  `Papers.arxiv_2510_19407.dsnMinMargin_le_half_dist`,
  `Papers.arxiv_2510_19407.dsnRRF_eq_sSup_dsnMinMargin`,
  `Papers.arxiv_2510_19407.theorem_main_literal_inf_counterexample`.
- `Papers.arxiv_2510_19407.isMaxOn_dist_mem_extremePoints`,
  `Papers.arxiv_2510_19407.exists_extremePoint_isMaxOn_dist`,
  `Papers.arxiv_2510_19407.voronoi_polytope_farthest_point_is_vertex`,
  `Papers.arxiv_2510_19407.theorem_t4_area_counterexample`.

## Source correspondence

`main.tex` (Section 3, Radius of Robust Feasibility for Directional
Sensor Networks):
- Eq. (3.1) (`main.tex:279`) and Eq. (3.3) (`main.tex:288`): `voronoiCoeffA`,
  `voronoiCoeffB`, `dist_sq_le_dist_sq_iff_voronoiCoeff`, `exactRobustVoronoiCell`,
  `nonlinearCoeffUncertainty`, `mem_exactRobustVoronoiCell_iff_nonlinearCoeff`,
  `mem_exactRobustVoronoiCell_iff_metric`, `exactRobustVoronoiCell_eq_empty_of_dist_div_two_lt`.
- Eq. (3.4) (`main.tex:306`) and surrounding first-order Taylor expansion: `linVoronoiB`,
  `voronoiCoeffB_add_eq_linVoronoiB_add`, `norm_voronoiCoeffA_sub_le`, `abs_linVoronoiB_sub_le`,
  `voronoiCoeffB_add_eq_linVoronoiB_of_norm_eq`, `abs_voronoiCoeffB_sub_le`,
  `dsnUncertaintyUnit`, `convex_dsnUncertaintyUnit`, `isCompact_dsnUncertaintyUnit`,
  `zero_mem_interior_dsnUncertaintyUnit`, `dsnSupportFun`, `dsnSupportFun_pos`,
  `sSup_inner_sub_dsnUncertaintyUnit_eq`.
- Definition 3.1 (`RRF for DSN`) and Theorem 3.1 (`main.tex:315-328`): `linearRobustVoronoiCell`,
  `mem_linearRobustVoronoiCell_iff_support`, `dsnRRF`, `dsnMinMargin`,
  `dsnMinMargin_le_half_dist`, `dsnRRF_eq_sSup_dsnMinMargin`,
  `theorem_main_literal_inf_counterexample`.
- Theorem 3.2 (`main.tex:331-342`): `isMaxOn_dist_mem_extremePoints`,
  `exists_extremePoint_isMaxOn_dist`, `voronoi_polytope_farthest_point_is_vertex`,
  `theorem_t4_area_counterexample`.

## Formalization Notes

- **Theorem 3.1 (`main.tex:315-328`, inf-vs-sup and unbound `α`)**: The compiled statement in
  `main.tex` writes `\inf_{x \in \mathcal{F}^\alpha}` with `α` left unbound on the right-hand
  side instead of maximizing the point-wise margin over `x ∈ VC(s_i)`. On the two-sensor
  configuration `s = ![(0, 0), (2, 0)]`, the true RRF is `dsnRRF s 0 = 1`, whereas for every
  `α ∈ [0, 1)`, taking the infimum over `linearRobustVoronoiCell s 0 α` yields `α < 1`
  (`theorem_main_literal_inf_counterexample`). The repaired statement `dsnRRF_eq_sSup_dsnMinMargin`
  takes the supremum over `voronoiCellOf s i` for `1 < m` and `Function.Injective s`.
- **Theorem 3.2 (`main.tex:331-342`, farthest vertex vs. sector area maximization)**: The proof of
  Theorem 3.2 establishes that the farthest point from `s_i` in a bounded convex polygonal Voronoi
  cell is a vertex (`voronoi_polytope_farthest_point_is_vertex`), whereas orienting a finite-range
  directional sector toward a Voronoi vertex need not maximize covered Voronoi area
  (`theorem_t4_area_counterexample`).
-/

public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2510_19407

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]
  ring

/-! ### 1. Voronoi Half-Space Coefficients and Exact Ball Uncertainty -/

section ExactBallUncertainty

/-- Normal vector `2 • (sⱼ - sᵢ)` of the Voronoi perpendicular-bisector half-space between
sensor positions `sᵢ` and `sⱼ`. -/
@[expose] def voronoiCoeffA (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (sⱼ - sᵢ)

/-- Definitional unfolding of `voronoiCoeffA`. -/
theorem voronoiCoeffA_def (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    voronoiCoeffA sᵢ sⱼ = (2 : ℝ) • (sⱼ - sᵢ) :=
  rfl

/-- Right-hand threshold `‖sⱼ‖ ^ 2 - ‖sᵢ‖ ^ 2` of the Voronoi perpendicular-bisector half-space
between sensor positions `sᵢ` and `sⱼ`. -/
@[expose] noncomputable def voronoiCoeffB (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖sⱼ‖ ^ 2 - ‖sᵢ‖ ^ 2

/-- Definitional unfolding of `voronoiCoeffB`. -/
theorem voronoiCoeffB_def (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    voronoiCoeffB sᵢ sⱼ = ‖sⱼ‖ ^ 2 - ‖sᵢ‖ ^ 2 :=
  rfl

/-- Equivalence between squared Euclidean distance comparison `dist x sᵢ ^ 2 ≤ dist x sⱼ ^ 2`
and the linear Voronoi half-space inequality `⟪voronoiCoeffA sᵢ sⱼ, x⟫_ℝ ≤ voronoiCoeffB sᵢ sⱼ`.
-/
theorem dist_sq_le_dist_sq_iff_voronoiCoeff (x sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    dist x sᵢ ^ 2 ≤ dist x sⱼ ^ 2 ↔ ⟪voronoiCoeffA sᵢ sⱼ, x⟫_ℝ ≤ voronoiCoeffB sᵢ sⱼ := by
  rw [voronoiCoeffA_def, voronoiCoeffB_def, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real x sᵢ, norm_sub_sq_real x sⱼ, real_inner_smul_left,
    inner_sub_left, real_inner_comm sⱼ x, real_inner_comm sᵢ x]
  constructor <;> intro h <;> linarith

/-- Exact nonlinear robust Voronoi cell of sensor `i` under independent closed Euclidean ball
perturbations `Metric.closedBall (s k) α` of radius `α`. -/
@[expose] def exactRobustVoronoiCell {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m)
    (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin m, j ≠ i → ∀ sᵢ ∈ Metric.closedBall (s i) α,
    ∀ sⱼ ∈ Metric.closedBall (s j) α, ⟪voronoiCoeffA sᵢ sⱼ, x⟫_ℝ ≤ voronoiCoeffB sᵢ sⱼ}

/-- Definitional unfolding of `exactRobustVoronoiCell`. -/
theorem exactRobustVoronoiCell_def {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m)
    (α : ℝ) :
    exactRobustVoronoiCell s i α =
      {x | ∀ j : Fin m, j ≠ i → ∀ sᵢ ∈ Metric.closedBall (s i) α,
        ∀ sⱼ ∈ Metric.closedBall (s j) α, ⟪voronoiCoeffA sᵢ sⱼ, x⟫_ℝ ≤ voronoiCoeffB sᵢ sⱼ} :=
  rfl

/-- Membership characterization for `exactRobustVoronoiCell`. -/
@[simp, grind =]
theorem mem_exactRobustVoronoiCell_iff {m : ℕ} {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exactRobustVoronoiCell s i α ↔
      ∀ j : Fin m, j ≠ i → ∀ sᵢ ∈ Metric.closedBall (s i) α,
        ∀ sⱼ ∈ Metric.closedBall (s j) α, ⟪voronoiCoeffA sᵢ sⱼ, x⟫_ℝ ≤ voronoiCoeffB sᵢ sⱼ :=
  Iff.rfl

/-- Exact nonlinear coefficient uncertainty set induced by closed-ball perturbations of radius
`α` around `sᵢ` and `sⱼ`. -/
@[expose] noncomputable def nonlinearCoeffUncertainty (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2))
    (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ∃ u ∈ Metric.closedBall sᵢ α, ∃ v ∈ Metric.closedBall sⱼ α,
    p = (voronoiCoeffA u v, voronoiCoeffB u v)}

/-- Definitional unfolding of `nonlinearCoeffUncertainty`. -/
theorem nonlinearCoeffUncertainty_def (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    nonlinearCoeffUncertainty sᵢ sⱼ α =
      {p | ∃ u ∈ Metric.closedBall sᵢ α, ∃ v ∈ Metric.closedBall sⱼ α,
        p = (voronoiCoeffA u v, voronoiCoeffB u v)} :=
  rfl

/-- Membership characterization for `nonlinearCoeffUncertainty`. -/
@[simp, grind =]
theorem mem_nonlinearCoeffUncertainty_iff {sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ nonlinearCoeffUncertainty sᵢ sⱼ α ↔
      ∃ u ∈ Metric.closedBall sᵢ α, ∃ v ∈ Metric.closedBall sⱼ α,
        p = (voronoiCoeffA u v, voronoiCoeffB u v) :=
  Iff.rfl

/-- Equivalence between `exactRobustVoronoiCell s i α` and robust satisfaction of the linear
inequalities over `nonlinearCoeffUncertainty (s i) (s j) α`. -/
theorem mem_exactRobustVoronoiCell_iff_nonlinearCoeff {m : ℕ}
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exactRobustVoronoiCell s i α ↔
      ∀ j : Fin m, j ≠ i → ∀ p ∈ nonlinearCoeffUncertainty (s i) (s j) α, ⟪p.1, x⟫_ℝ ≤ p.2 := by
  simp only [mem_exactRobustVoronoiCell_iff, mem_nonlinearCoeffUncertainty_iff]
  constructor
  · rintro hx j hji p ⟨u, hu, v, hv, rfl⟩
    exact hx j hji u hu v hv
  · intro hx j hji u hu v hv
    exact hx j hji (voronoiCoeffA u v, voronoiCoeffB u v) ⟨u, hu, v, hv, rfl⟩

private lemma exists_mem_closedBall_dist_eq_add {x c : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ u ∈ Metric.closedBall c α, dist x u = dist x c + α := by
  by_cases hxc : x = c
  · subst hxc
    refine ⟨x + α • EuclideanGeometry.unitDir 0, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hα, EuclideanGeometry.norm_unitDir, mul_one]
    · rw [dist_self, zero_add, dist_eq_norm,
        show x - (x + α • EuclideanGeometry.unitDir 0) = -(α • EuclideanGeometry.unitDir 0) by
          abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hα, EuclideanGeometry.norm_unitDir, mul_one]
  · have hpos : 0 < ‖c - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxc))
    refine ⟨c + (α * ‖c - x‖⁻¹) • (c - x), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hα (inv_nonneg.mpr hpos.le)), mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
    · have hsub : (c + (α * ‖c - x‖⁻¹) • (c - x)) - x = (1 + α * ‖c - x‖⁻¹) • (c - x) := by
        module
      have hscale : 0 ≤ 1 + α * ‖c - x‖⁻¹ := by positivity
      rw [dist_comm x, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hscale, add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, ← dist_eq_norm, dist_comm c x]

private lemma exists_mem_closedBall_dist_eq_max_sub {x c : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ v ∈ Metric.closedBall c α, dist x v = max 0 (dist x c - α) := by
  rcases le_total (dist x c) α with hle | hge
  · refine ⟨x, Metric.mem_closedBall.mpr hle, ?_⟩
    rw [dist_self, max_eq_left (sub_nonpos.mpr hle)]
  · rcases eq_or_lt_of_le hge with heq | hlt
    · refine ⟨x, Metric.mem_closedBall.mpr heq.symm.le, ?_⟩
      rw [dist_self, heq, sub_self, max_self]
    · have hpos : 0 < ‖c - x‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact hα.trans_lt hlt
      refine ⟨c - (α * ‖c - x‖⁻¹) • (c - x), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hα (inv_nonneg.mpr hpos.le)), mul_assoc,
          inv_mul_cancel₀ hpos.ne', mul_one]
      · have hsub : (c - (α * ‖c - x‖⁻¹) • (c - x)) - x = (1 - α * ‖c - x‖⁻¹) • (c - x) := by
          module
        have hle1 : α * ‖c - x‖⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hpos, one_mul, ← dist_eq_norm, dist_comm]
          exact hge
        rw [dist_comm x, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle1),
          sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, ← dist_eq_norm,
          dist_comm c x, max_eq_right (sub_nonneg.mpr hge)]

/-- Exact metric characterization of `exactRobustVoronoiCell s i α` for `0 ≤ α`: a point `x`
belongs to `exactRobustVoronoiCell s i α` if and only if for every `j ≠ i`, the worst-case
perturbed distance `dist x (s i) + α` does not exceed `max 0 (dist x (s j) - α)`. -/
theorem mem_exactRobustVoronoiCell_iff_metric {m : ℕ}
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m} {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exactRobustVoronoiCell s i α ↔
      ∀ j : Fin m, j ≠ i → dist x (s i) + α ≤ max 0 (dist x (s j) - α) := by
  simp only [mem_exactRobustVoronoiCell_iff, ← dist_sq_le_dist_sq_iff_voronoiCoeff,
    sq_le_sq₀ dist_nonneg dist_nonneg]
  constructor
  · intro hx j hji
    obtain ⟨u, hu, hdu⟩ := exists_mem_closedBall_dist_eq_add (x := x) (c := s i) hα
    obtain ⟨v, hv, hdv⟩ := exists_mem_closedBall_dist_eq_max_sub (x := x) (c := s j) hα
    rw [← hdu, ← hdv]
    exact hx j hji u hu v hv
  · intro hx j hji u hu v hv
    have hdu : dist x u ≤ dist x (s i) + α := by
      linarith [dist_triangle x (s i) u, Metric.mem_closedBall.mp hu, dist_comm (s i) u]
    have hdv : max 0 (dist x (s j) - α) ≤ dist x v := by
      refine max_le dist_nonneg ?_
      linarith [dist_triangle x v (s j), Metric.mem_closedBall.mp hv]
    exact hdu.trans ((hx j hji).trans hdv)

/-- When `dist (s i) (s j) / 2 < α` for some `j ≠ i`, the exact robust Voronoi cell
`exactRobustVoronoiCell s i α` is empty. -/
theorem exactRobustVoronoiCell_eq_empty_of_dist_div_two_lt {m : ℕ}
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i j : Fin m} (hji : j ≠ i) {α : ℝ}
    (hα : dist (s i) (s j) / 2 < α) :
    exactRobustVoronoiCell s i α = ∅ := by
  have hα_pos : 0 < α := (div_nonneg dist_nonneg zero_le_two).trans_lt hα
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hmet := (mem_exactRobustVoronoiCell_iff_metric hα_pos.le).mp hx j hji
  have hpos : 0 < dist x (s i) + α := add_pos_of_nonneg_of_pos dist_nonneg hα_pos
  have hsub : dist x (s i) + α ≤ dist x (s j) - α := by
    rcases le_max_iff.mp hmet with h0 | h1
    · linarith
    · exact h1
  linarith [dist_triangle x (s i) (s j)]

end ExactBallUncertainty

/-! ### 2. First-Order Taylor Linearization, Perturbation Body, and Support Function -/

section LinearizationAndSupport

/-- First-order Taylor linearization of `voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ)` around `(sᵢ, sⱼ)`.
-/
@[expose] noncomputable def linVoronoiB (sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  voronoiCoeffB sᵢ sⱼ + 2 * (⟪sⱼ, Δsⱼ⟫_ℝ - ⟪sᵢ, Δsᵢ⟫_ℝ)

/-- Definitional unfolding of `linVoronoiB`. -/
theorem linVoronoiB_def (sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)) :
    linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ = voronoiCoeffB sᵢ sⱼ + 2 * (⟪sⱼ, Δsⱼ⟫_ℝ - ⟪sᵢ, Δsᵢ⟫_ℝ) :=
  rfl

/-- Exact second-order remainder identity for `voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ)`. -/
theorem voronoiCoeffB_add_eq_linVoronoiB_add (sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)) :
    voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) =
      linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ + (‖Δsⱼ‖ ^ 2 - ‖Δsᵢ‖ ^ 2) := by
  rw [voronoiCoeffB_def, linVoronoiB_def, voronoiCoeffB_def,
    norm_add_sq_real sⱼ Δsⱼ, norm_add_sq_real sᵢ Δsᵢ]
  ring

/-- Upper bound `‖voronoiCoeffA (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffA sᵢ sⱼ‖ ≤ 4 * α` when
`‖Δsᵢ‖ ≤ α` and `‖Δsⱼ‖ ≤ α`. -/
theorem norm_voronoiCoeffA_sub_le {sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hᵢ : ‖Δsᵢ‖ ≤ α) (hⱼ : ‖Δsⱼ‖ ≤ α) :
    ‖voronoiCoeffA (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffA sᵢ sⱼ‖ ≤ 4 * α := by
  have hsub : voronoiCoeffA (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffA sᵢ sⱼ =
      (2 : ℝ) • (Δsⱼ - Δsᵢ) := by
    simp only [voronoiCoeffA_def]
    module
  rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two]
  calc
    2 * ‖Δsⱼ - Δsᵢ‖ ≤ 2 * (‖Δsⱼ‖ + ‖Δsᵢ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le Δsⱼ Δsᵢ) zero_le_two
    _ ≤ 2 * (α + α) := mul_le_mul_of_nonneg_left (add_le_add hⱼ hᵢ) zero_le_two
    _ = 4 * α := by ring

/-- Upper bound `|linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ - voronoiCoeffB sᵢ sⱼ| ≤ 2 * α * (‖sⱼ‖ + ‖sᵢ‖)`
when `‖Δsᵢ‖ ≤ α` and `‖Δsⱼ‖ ≤ α`. -/
theorem abs_linVoronoiB_sub_le {sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hᵢ : ‖Δsᵢ‖ ≤ α) (hⱼ : ‖Δsⱼ‖ ≤ α) :
    |linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ - voronoiCoeffB sᵢ sⱼ| ≤ 2 * α * (‖sⱼ‖ + ‖sᵢ‖) := by
  have hsub : linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ - voronoiCoeffB sᵢ sⱼ =
      2 * (⟪sⱼ, Δsⱼ⟫_ℝ - ⟪sᵢ, Δsᵢ⟫_ℝ) := by
    rw [linVoronoiB_def]
    ring
  rw [hsub, abs_mul, abs_of_nonneg zero_le_two]
  have h1 : |⟪sⱼ, Δsⱼ⟫_ℝ - ⟪sᵢ, Δsᵢ⟫_ℝ| ≤ |⟪sⱼ, Δsⱼ⟫_ℝ| + |⟪sᵢ, Δsᵢ⟫_ℝ| :=
    abs_sub _ _
  have h2 : |⟪sⱼ, Δsⱼ⟫_ℝ| + |⟪sᵢ, Δsᵢ⟫_ℝ| ≤ ‖sⱼ‖ * ‖Δsⱼ‖ + ‖sᵢ‖ * ‖Δsᵢ‖ :=
    add_le_add (abs_real_inner_le_norm sⱼ Δsⱼ) (abs_real_inner_le_norm sᵢ Δsᵢ)
  have h3 : ‖sⱼ‖ * ‖Δsⱼ‖ + ‖sᵢ‖ * ‖Δsᵢ‖ ≤ ‖sⱼ‖ * α + ‖sᵢ‖ * α :=
    add_le_add (mul_le_mul_of_nonneg_left hⱼ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hᵢ (norm_nonneg _))
  nlinarith

/-- When `‖Δsᵢ‖ = ‖Δsⱼ‖`, the exact perturbed threshold `voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ)`
coincides identically with its first-order Taylor linearization `linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ`. -/
theorem voronoiCoeffB_add_eq_linVoronoiB_of_norm_eq
    {sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)} (hnorm : ‖Δsᵢ‖ = ‖Δsⱼ‖) :
    voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) = linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ := by
  rw [voronoiCoeffB_add_eq_linVoronoiB_add, hnorm, sub_self, add_zero]

/-- Second-order deviation bound `|voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffB sᵢ sⱼ| ≤
2 * α * (‖sⱼ‖ + ‖sᵢ‖) + α ^ 2` when `‖Δsᵢ‖ ≤ α` and `‖Δsⱼ‖ ≤ α`. -/
theorem abs_voronoiCoeffB_sub_le {sᵢ sⱼ Δsᵢ Δsⱼ : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hᵢ : ‖Δsᵢ‖ ≤ α) (hⱼ : ‖Δsⱼ‖ ≤ α) :
    |voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffB sᵢ sⱼ| ≤
      2 * α * (‖sⱼ‖ + ‖sᵢ‖) + α ^ 2 := by
  have hsub : voronoiCoeffB (sᵢ + Δsᵢ) (sⱼ + Δsⱼ) - voronoiCoeffB sᵢ sⱼ =
      (linVoronoiB sᵢ sⱼ Δsᵢ Δsⱼ - voronoiCoeffB sᵢ sⱼ) + (‖Δsⱼ‖ ^ 2 - ‖Δsᵢ‖ ^ 2) := by
    rw [voronoiCoeffB_add_eq_linVoronoiB_add]
    ring
  have hsq : |‖Δsⱼ‖ ^ 2 - ‖Δsᵢ‖ ^ 2| ≤ α ^ 2 :=
    abs_le.mpr ⟨by nlinarith [norm_nonneg Δsᵢ, norm_nonneg Δsⱼ],
      by nlinarith [norm_nonneg Δsᵢ, norm_nonneg Δsⱼ]⟩
  rw [hsub]
  exact (abs_add_le _ _).trans (add_le_add (abs_linVoronoiB_sub_le hᵢ hⱼ) hsq)

/-- Unit box-ball perturbation body
`closedBall 0 4 ×ˢ Icc (-(2 * (‖sⱼ‖ + ‖sᵢ‖))) (2 * (‖sⱼ‖ + ‖sᵢ‖))` for the linearized Voronoi
constraint between `sᵢ` and `sⱼ`. -/
@[expose] noncomputable def dsnUncertaintyUnit (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ×ˢ
    Set.Icc (-(2 * (‖sⱼ‖ + ‖sᵢ‖))) (2 * (‖sⱼ‖ + ‖sᵢ‖))

/-- Definitional unfolding of `dsnUncertaintyUnit`. -/
theorem dsnUncertaintyUnit_def (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    dsnUncertaintyUnit sᵢ sⱼ =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ×ˢ
        Set.Icc (-(2 * (‖sⱼ‖ + ‖sᵢ‖))) (2 * (‖sⱼ‖ + ‖sᵢ‖)) :=
  rfl

/-- Membership characterization for `dsnUncertaintyUnit`. -/
@[simp, grind =]
theorem mem_dsnUncertaintyUnit_iff {sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} :
    z ∈ dsnUncertaintyUnit sᵢ sⱼ ↔
      ‖z.1‖ ≤ 4 ∧ z.2 ∈ Set.Icc (-(2 * (‖sⱼ‖ + ‖sᵢ‖))) (2 * (‖sⱼ‖ + ‖sᵢ‖)) := by
  rw [dsnUncertaintyUnit_def, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]

/-- `dsnUncertaintyUnit sᵢ sⱼ` is convex. -/
theorem convex_dsnUncertaintyUnit (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (dsnUncertaintyUnit sᵢ sⱼ) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).prod (convex_Icc _ _)

/-- `dsnUncertaintyUnit sᵢ sⱼ` is compact. -/
theorem isCompact_dsnUncertaintyUnit (sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (dsnUncertaintyUnit sᵢ sⱼ) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).prod isCompact_Icc

/-- For distinct sensor positions `sᵢ ≠ sⱼ`, the origin `(0, 0)` lies in the interior of
`dsnUncertaintyUnit sᵢ sⱼ`. -/
theorem zero_mem_interior_dsnUncertaintyUnit {sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)} (hne : sᵢ ≠ sⱼ) :
    (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ interior (dsnUncertaintyUnit sᵢ sⱼ) := by
  have hsum : 0 < ‖sⱼ‖ + ‖sᵢ‖ := by
    by_contra hle
    push Not at hle
    have hi0 : sᵢ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg sᵢ, norm_nonneg sⱼ])
    have hj0 : sⱼ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg sᵢ, norm_nonneg sⱼ])
    exact hne (hi0.trans hj0.symm)
  rw [dsnUncertaintyUnit_def, interior_prod_eq, interior_Icc]
  refine ⟨interior_mono Metric.ball_subset_closedBall ?_, neg_lt_zero.mpr (by positivity),
    by positivity⟩
  rw [Metric.isOpen_ball.interior_eq]
  exact Metric.mem_ball_self (by norm_num)

/-- Support function `4 * ‖x‖ + 2 * (‖sⱼ‖ + ‖sᵢ‖)` of `dsnUncertaintyUnit sᵢ sⱼ` evaluated in the
direction `(x, -1)`. -/
@[expose] noncomputable def dsnSupportFun (sᵢ sⱼ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * ‖x‖ + 2 * (‖sⱼ‖ + ‖sᵢ‖)

/-- Definitional unfolding of `dsnSupportFun`. -/
theorem dsnSupportFun_def (sᵢ sⱼ x : EuclideanSpace ℝ (Fin 2)) :
    dsnSupportFun sᵢ sⱼ x = 4 * ‖x‖ + 2 * (‖sⱼ‖ + ‖sᵢ‖) :=
  rfl

/-- For distinct sensor positions `sᵢ ≠ sⱼ`, `dsnSupportFun sᵢ sⱼ x` is strictly positive. -/
theorem dsnSupportFun_pos {sᵢ sⱼ : EuclideanSpace ℝ (Fin 2)} (hne : sᵢ ≠ sⱼ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < dsnSupportFun sᵢ sⱼ x := by
  have hsum : 0 < ‖sⱼ‖ + ‖sᵢ‖ := by
    by_contra hle
    push Not at hle
    have hi0 : sᵢ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg sᵢ, norm_nonneg sⱼ])
    have hj0 : sⱼ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg sᵢ, norm_nonneg sⱼ])
    exact hne (hi0.trans hj0.symm)
  rw [dsnSupportFun_def]
  positivity

private lemma inner_sub_le_dsnSupportFun (sᵢ sⱼ x : EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : z ∈ dsnUncertaintyUnit sᵢ sⱼ) :
    ⟪z.1, x⟫_ℝ - z.2 ≤ dsnSupportFun sᵢ sⱼ x := by
  rcases mem_dsnUncertaintyUnit_iff.mp hz with ⟨hz1, hz2⟩
  have h1 : ⟪z.1, x⟫_ℝ ≤ 4 * ‖x‖ :=
    (real_inner_le_norm z.1 x).trans (mul_le_mul_of_nonneg_right hz1 (norm_nonneg x))
  have h2 : -z.2 ≤ 2 * (‖sⱼ‖ + ‖sᵢ‖) := by linarith [hz2.1]
  rw [dsnSupportFun_def]
  linarith

private lemma exists_mem_dsnUncertaintyUnit_inner_sub_eq (sᵢ sⱼ x : EuclideanSpace ℝ (Fin 2)) :
    ∃ z ∈ dsnUncertaintyUnit sᵢ sⱼ, ⟪z.1, x⟫_ℝ - z.2 = dsnSupportFun sᵢ sⱼ x := by
  let r : ℝ := 2 * (‖sⱼ‖ + ‖sᵢ‖)
  have hr_nn : 0 ≤ r := by positivity
  by_cases hx : x = 0
  · refine ⟨(0, -r), mem_dsnUncertaintyUnit_iff.mpr ⟨by simp, ⟨le_rfl, by linarith⟩⟩, ?_⟩
    simp [hx, dsnSupportFun_def, r]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin 2) := (4 * ‖x‖⁻¹) • x
    have hu_norm : ‖u‖ = 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hx_pos.ne',
        mul_one]
    have hu_inner : ⟪u, x⟫_ℝ = 4 * ‖x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc, sq,
        inv_mul_cancel_left₀ hx_pos.ne']
    refine ⟨(u, -r), mem_dsnUncertaintyUnit_iff.mpr ⟨hu_norm.le, ⟨le_rfl, by linarith⟩⟩, ?_⟩
    simp [hu_inner, dsnSupportFun_def, r]

/-- Exact evaluation of the support function of `dsnUncertaintyUnit sᵢ sⱼ` at `(x, -1)`:
`sSup ((fun z ↦ ⟪z.1, x⟫_ℝ - z.2) '' dsnUncertaintyUnit sᵢ sⱼ) = dsnSupportFun sᵢ sⱼ x`. -/
theorem sSup_inner_sub_dsnUncertaintyUnit_eq (sᵢ sⱼ x : EuclideanSpace ℝ (Fin 2)) :
    sSup ((fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪z.1, x⟫_ℝ - z.2) ''
      dsnUncertaintyUnit sᵢ sⱼ) = dsnSupportFun sᵢ sⱼ x := by
  obtain ⟨z₀, hz₀, heq⟩ := exists_mem_dsnUncertaintyUnit_inner_sub_eq sᵢ sⱼ x
  refine le_antisymm (csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_) (le_csSup ?_ ⟨z₀, hz₀, heq⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact inner_sub_le_dsnSupportFun sᵢ sⱼ x hz
  · refine ⟨dsnSupportFun sᵢ sⱼ x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact inner_sub_le_dsnSupportFun sᵢ sⱼ x hz

end LinearizationAndSupport

/-! ### 3. Linearized DSN RRF Formula and Literal-Infimum Counterexample -/

section LinearizedDSNFormula

/-- Linearized robust Voronoi cell `linearRobustVoronoiCell s i α` of sensor `i` at perturbation
radius `α`. -/
@[expose] def linearRobustVoronoiCell {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m)
    (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin m, j ≠ i → ∀ z ∈ dsnUncertaintyUnit (s i) (s j),
    ⟪voronoiCoeffA (s i) (s j) + α • z.1, x⟫_ℝ ≤ voronoiCoeffB (s i) (s j) + α * z.2}

/-- Definitional unfolding of `linearRobustVoronoiCell`. -/
theorem linearRobustVoronoiCell_def {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m)
    (α : ℝ) :
    linearRobustVoronoiCell s i α =
      {x | ∀ j : Fin m, j ≠ i → ∀ z ∈ dsnUncertaintyUnit (s i) (s j),
        ⟪voronoiCoeffA (s i) (s j) + α • z.1, x⟫_ℝ ≤ voronoiCoeffB (s i) (s j) + α * z.2} :=
  rfl

/-- Membership characterization for `linearRobustVoronoiCell`. -/
@[simp, grind =]
theorem mem_linearRobustVoronoiCell_iff {m : ℕ} {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ linearRobustVoronoiCell s i α ↔
      ∀ j : Fin m, j ≠ i → ∀ z ∈ dsnUncertaintyUnit (s i) (s j),
        ⟪voronoiCoeffA (s i) (s j) + α • z.1, x⟫_ℝ ≤ voronoiCoeffB (s i) (s j) + α * z.2 :=
  Iff.rfl

/-- Support-function characterization of `linearRobustVoronoiCell s i α` for `0 ≤ α`. -/
theorem mem_linearRobustVoronoiCell_iff_support {m : ℕ}
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m} {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ linearRobustVoronoiCell s i α ↔
      ∀ j : Fin m, j ≠ i →
        α * dsnSupportFun (s i) (s j) x ≤
          voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ := by
  rw [mem_linearRobustVoronoiCell_iff]
  refine forall₂_congr fun j _ ↦ ?_
  have hrewrite : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ,
      (⟪voronoiCoeffA (s i) (s j) + α • z.1, x⟫_ℝ ≤ voronoiCoeffB (s i) (s j) + α * z.2) ↔
        α * (⟪z.1, x⟫_ℝ - z.2) ≤
          voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ := fun z ↦ by
    rw [inner_add_left, real_inner_smul_left]
    constructor <;> intro h <;> linarith
  simp_rw [hrewrite]
  constructor
  · intro h
    obtain ⟨z₀, hz₀, heq⟩ := exists_mem_dsnUncertaintyUnit_inner_sub_eq (s i) (s j) x
    rw [← heq]
    exact h z₀ hz₀
  · intro h z hz
    exact (mul_le_mul_of_nonneg_left (inner_sub_le_dsnSupportFun (s i) (s j) x hz) hα).trans h

/-- Radius of robust feasibility `dsnRRF s i` of directional sensor `i` under the linearized
uncertainty model. -/
@[expose] noncomputable def dsnRRF {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ (linearRobustVoronoiCell s i α).Nonempty}

/-- Definitional unfolding of `dsnRRF`. -/
theorem dsnRRF_def {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    dsnRRF s i = sSup {α : ℝ | 0 ≤ α ∧ (linearRobustVoronoiCell s i α).Nonempty} :=
  rfl

/-- `dsnRRF s i` is always nonnegative. -/
theorem dsnRRF_nonneg {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    0 ≤ dsnRRF s i :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Nonemptiness of `Finset.univ.filter (· ≠ i)` whenever `1 < m`. -/
theorem filter_ne_nonempty {m : ℕ} (hm : 1 < m) (i : Fin m) :
    (Finset.univ.filter (· ≠ i)).Nonempty := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩⟩
    have hval : (1 : ℕ) = 0 := by simpa [hi] using congrArg Fin.val h
    omega
  · refine ⟨⟨0, Nat.zero_lt_of_lt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩⟩
    exact hi (congrArg Fin.val h).symm

/-- Point-wise minimum linearized robustness margin at `x` for sensor `i` across all other
sensors `j ≠ i` (`1 < m`). -/
@[expose] noncomputable def dsnMinMargin {m : ℕ} (hm : 1 < m)
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Finset.univ.filter (· ≠ i)).inf' (filter_ne_nonempty hm i) fun j ↦
    (voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ) /
      dsnSupportFun (s i) (s j) x

/-- Definitional unfolding of `dsnMinMargin`. -/
theorem dsnMinMargin_def {m : ℕ} (hm : 1 < m) (s : Fin m → EuclideanSpace ℝ (Fin 2))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin 2)) :
    dsnMinMargin hm s i x =
      (Finset.univ.filter (· ≠ i)).inf' (filter_ne_nonempty hm i) fun j ↦
        (voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ) /
          dsnSupportFun (s i) (s j) x :=
  rfl

private lemma le_dsnMinMargin_iff {m : ℕ} (hm : 1 < m) (s : Fin m → EuclideanSpace ℝ (Fin 2))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    α ≤ dsnMinMargin hm s i x ↔
      ∀ j : Fin m, j ≠ i →
        α ≤ (voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ) /
          dsnSupportFun (s i) (s j) x := by
  rw [dsnMinMargin_def, Finset.le_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_linearRobustVoronoiCell_iff_le_dsnMinMargin {m : ℕ} (hm : 1 < m)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : Function.Injective s) (i : Fin m)
    {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ linearRobustVoronoiCell s i α ↔ α ≤ dsnMinMargin hm s i x := by
  rw [mem_linearRobustVoronoiCell_iff_support hα, le_dsnMinMargin_iff]
  refine forall₂_congr fun j hji ↦ ?_
  have hpos : 0 < dsnSupportFun (s i) (s j) x :=
    dsnSupportFun_pos (fun hij ↦ hji (hs hij.symm)) x
  exact (le_div_iff₀ hpos).symm

private lemma zero_le_dsnMinMargin_iff_mem_voronoiCellOf {m : ℕ} (hm : 1 < m)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : Function.Injective s) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dsnMinMargin hm s i x ↔ x ∈ voronoiCellOf s i := by
  rw [← mem_linearRobustVoronoiCell_iff_le_dsnMinMargin hm hs i le_rfl x,
    mem_linearRobustVoronoiCell_iff_support le_rfl, mem_voronoiCellOf_iff]
  refine forall₂_congr fun j _ ↦ ?_
  rw [zero_mul, sub_nonneg, ← dist_sq_le_dist_sq_iff_voronoiCoeff,
    sq_le_sq₀ dist_nonneg dist_nonneg]

/-- For every `j ≠ i`, the point-wise margin `dsnMinMargin hm s i x` is bounded above by half
the inter-sensor distance `dist (s i) (s j) / 2`. -/
theorem dsnMinMargin_le_half_dist {m : ℕ} (hm : 1 < m) (s : Fin m → EuclideanSpace ℝ (Fin 2))
    (i j : Fin m) (hji : j ≠ i) (x : EuclideanSpace ℝ (Fin 2)) :
    dsnMinMargin hm s i x ≤ dist (s i) (s j) / 2 := by
  have hmem : j ∈ Finset.univ.filter (· ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
  have hinf : dsnMinMargin hm s i x ≤
      (voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ) /
        dsnSupportFun (s i) (s j) x :=
    Finset.inf'_le (f := fun k ↦ (voronoiCoeffB (s i) (s k) -
      ⟪voronoiCoeffA (s i) (s k), x⟫_ℝ) / dsnSupportFun (s i) (s k) x) hmem
  refine hinf.trans ?_
  have hsup_nn : 0 ≤ dsnSupportFun (s i) (s j) x := by
    rw [dsnSupportFun_def]
    positivity
  rcases eq_or_lt_of_le hsup_nn with hzero | hpos
  · rw [← hzero, div_zero]
    exact div_nonneg dist_nonneg zero_le_two
  · rw [div_le_iff₀ hpos]
    have hdiff_eq : voronoiCoeffB (s i) (s j) - ⟪voronoiCoeffA (s i) (s j), x⟫_ℝ =
        dist x (s j) ^ 2 - dist x (s i) ^ 2 := by
      rw [voronoiCoeffA_def, voronoiCoeffB_def, dist_eq_norm, dist_eq_norm,
        norm_sub_sq_real x (s j), norm_sub_sq_real x (s i), real_inner_smul_left,
        inner_sub_left, real_inner_comm (s j) x, real_inner_comm (s i) x]
      ring
    rw [hdiff_eq]
    have h1 : dist x (s j) - dist x (s i) ≤ dist (s i) (s j) := by
      linarith [dist_triangle x (s i) (s j)]
    have h2 : dist x (s j) + dist x (s i) ≤ 2 * ‖x‖ + (‖s j‖ + ‖s i‖) := by
      linarith [dist_triangle x 0 (s j), dist_triangle x 0 (s i),
        dist_zero_right x, dist_zero_left (s j), dist_zero_left (s i)]
    rcases le_total (dist x (s j)) (dist x (s i)) with hneg | hnn
    · have hsq_le : dist x (s j) ^ 2 - dist x (s i) ^ 2 ≤ 0 := by
        nlinarith [dist_nonneg (x := x) (y := s j), dist_nonneg (x := x) (y := s i)]
      exact hsq_le.trans (mul_nonneg (div_nonneg dist_nonneg zero_le_two) hsup_nn)
    · have hprod : (dist x (s j) - dist x (s i)) * (dist x (s j) + dist x (s i)) ≤
          dist (s i) (s j) * (2 * ‖x‖ + (‖s j‖ + ‖s i‖)) :=
        mul_le_mul h1 h2 (by positivity) dist_nonneg
      rw [dsnSupportFun_def]
      linarith

/-- **Repaired exact RRF formula for directional sensor networks**: for any configuration of at
least two pairwise distinct sensors (`1 < m`, `Function.Injective s`), `dsnRRF s i` equals the
supremum of `dsnMinMargin hm s i` over the nominal Voronoi cell `voronoiCellOf s i`. -/
theorem dsnRRF_eq_sSup_dsnMinMargin {m : ℕ} (hm : 1 < m)
    {s : Fin m → EuclideanSpace ℝ (Fin 2)} (hs : Function.Injective s) (i : Fin m) :
    dsnRRF s i = sSup (dsnMinMargin hm s i '' voronoiCellOf s i) := by
  obtain ⟨j₀, hj₀⟩ := filter_ne_nonempty hm i
  have hj₀_ne : j₀ ≠ i := (Finset.mem_filter.mp hj₀).2
  let M : ℝ := dist (s i) (s j₀) / 2
  have hB_ne : (dsnMinMargin hm s i '' voronoiCellOf s i).Nonempty :=
    ⟨dsnMinMargin hm s i (s i), ⟨s i, self_mem_voronoiCellOf s i, rfl⟩⟩
  have hB_bdd : BddAbove (dsnMinMargin hm s i '' voronoiCellOf s i) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact dsnMinMargin_le_half_dist hm s i j₀ hj₀_ne x
  have hA_ne : {α : ℝ | 0 ≤ α ∧ (linearRobustVoronoiCell s i α).Nonempty}.Nonempty := by
    refine ⟨0, le_rfl, s i, ?_⟩
    exact (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin hm hs i le_rfl (s i)).mpr
      ((zero_le_dsnMinMargin_iff_mem_voronoiCellOf hm hs i (s i)).mpr
        (self_mem_voronoiCellOf s i))
  have hA_bdd : BddAbove {α : ℝ | 0 ≤ α ∧ (linearRobustVoronoiCell s i α).Nonempty} := by
    refine ⟨M, ?_⟩
    rintro α ⟨hα, x, hx⟩
    exact ((mem_linearRobustVoronoiCell_iff_le_dsnMinMargin hm hs i hα x).mp hx).trans
      (dsnMinMargin_le_half_dist hm s i j₀ hj₀_ne x)
  rw [dsnRRF_def]
  refine le_antisymm (csSup_le hA_ne ?_) (csSup_le hB_ne ?_)
  · rintro α ⟨hα, x, hx⟩
    have hle : α ≤ dsnMinMargin hm s i x :=
      (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin hm hs i hα x).mp hx
    have hx_vc : x ∈ voronoiCellOf s i :=
      (zero_le_dsnMinMargin_iff_mem_voronoiCellOf hm hs i x).mp (hα.trans hle)
    exact hle.trans (le_csSup hB_bdd ⟨x, hx_vc, rfl⟩)
  · rintro _ ⟨x, hx_vc, rfl⟩
    have hnn : 0 ≤ dsnMinMargin hm s i x :=
      (zero_le_dsnMinMargin_iff_mem_voronoiCellOf hm hs i x).mpr hx_vc
    have hx_lin : x ∈ linearRobustVoronoiCell s i (dsnMinMargin hm s i x) :=
      (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin hm hs i hnn x).mpr le_rfl
    exact le_csSup hA_bdd ⟨hnn, ⟨x, hx_lin⟩⟩

private lemma two_sensor_margin_eval (x : EuclideanSpace ℝ (Fin 2)) :
    dsnMinMargin (by norm_num) (![!₂[(0 : ℝ), 0], !₂[2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2))
      0 x = (1 - x 0) / (‖x‖ + 1) := by
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[2, 0]]
  have hfilt : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by decide
  rw [dsnMinMargin_def]
  have h1 : (1 : Fin 2) ∈ Finset.univ.filter (· ≠ (0 : Fin 2)) := by decide
  have hinf : (Finset.univ.filter (· ≠ (0 : Fin 2))).inf' (filter_ne_nonempty (by norm_num) 0)
      (fun j ↦ (voronoiCoeffB (s 0) (s j) - ⟪voronoiCoeffA (s 0) (s j), x⟫_ℝ) /
        dsnSupportFun (s 0) (s j) x) =
      (voronoiCoeffB (s 0) (s 1) - ⟪voronoiCoeffA (s 0) (s 1), x⟫_ℝ) /
        dsnSupportFun (s 0) (s 1) x := by
    refine le_antisymm (Finset.inf'_le _ h1) (Finset.le_inf' _ _ fun j hj ↦ ?_)
    have hj1 : j = 1 := by
      have : j ∈ ({1} : Finset (Fin 2)) := hfilt ▸ hj
      simpa using this
    subst hj1
    exact le_rfl
  rw [hinf]
  have hs0 : s 0 = 0 := by ext i; fin_cases i <;> simp [s]
  have hnorm1 : ‖s 1‖ = 2 := by
    have hsq : ‖s 1‖ ^ 2 = 2 ^ 2 := by
      rw [norm_sq_fin_two]
      simp [s]
    nlinarith [norm_nonneg (s 1)]
  have hB : voronoiCoeffB (s 0) (s 1) = 4 := by
    rw [voronoiCoeffB_def, hs0, norm_zero, hnorm1]
    norm_num
  have hA : ⟪voronoiCoeffA (s 0) (s 1), x⟫_ℝ = 4 * x 0 := by
    rw [voronoiCoeffA_def, real_inner_smul_left, inner_sub_left, hs0, inner_zero_left, sub_zero,
      inner_fin_two]
    simp [s]
    ring
  have hsup : dsnSupportFun (s 0) (s 1) x = 4 * (‖x‖ + 1) := by
    rw [dsnSupportFun_def, hs0, norm_zero, hnorm1]
    ring
  rw [hB, hA, hsup]
  field_simp

/-- Counterexample showing that taking the infimum over `linearRobustVoronoiCell s 0 α` for
`α ∈ [0, 1)` returns `α < 1 = dsnRRF s 0` on the two-sensor configuration `![!₂[0, 0], !₂[2, 0]]`.
-/
theorem theorem_main_literal_inf_counterexample :
    let s : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[2, 0]]
    Function.Injective s ∧ dsnRRF s 0 = 1 ∧
      ∀ α ∈ Set.Ico (0 : ℝ) 1,
        sInf (dsnMinMargin (by norm_num) s 0 '' linearRobustVoronoiCell s 0 α) = α ∧
          α < dsnRRF s 0 := by
  intro s
  have hs : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hdist01 : dist (s 0) (s 1) = 2 := by
    have hsq : dist (s 0) (s 1) ^ 2 = 2 ^ 2 := by
      rw [dist_eq_norm, norm_sq_fin_two]
      simp [s]
    nlinarith [dist_nonneg (x := s 0) (y := s 1)]
  have hrrf : dsnRRF s 0 = 1 := by
    rw [dsnRRF_eq_sSup_dsnMinMargin (by norm_num) hs 0]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨s 0, self_mem_voronoiCellOf s 0, rfl⟩⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      have hle := dsnMinMargin_le_half_dist (by norm_num) s 0 1 (by decide) x
      rwa [hdist01, show (2 : ℝ) / 2 = 1 by norm_num] at hle
    · refine le_csSup ?_ ⟨s 0, self_mem_voronoiCellOf s 0, ?_⟩
      · refine ⟨1, ?_⟩
        rintro _ ⟨x, _, rfl⟩
        have hle := dsnMinMargin_le_half_dist (by norm_num) s 0 1 (by decide) x
        rwa [hdist01, show (2 : ℝ) / 2 = 1 by norm_num] at hle
      · rw [two_sensor_margin_eval]
        simp [s]
  refine ⟨hs, hrrf, fun α ⟨hα0, hα1⟩ ↦ ⟨?_, by linarith⟩⟩
  let xα : EuclideanSpace ℝ (Fin 2) := !₂[(1 - α) / (1 + α), 0]
  have hdenom_pos : 0 < 1 + α := by linarith
  have hxα0 : xα 0 = (1 - α) / (1 + α) := by simp [xα]
  have hxα_norm : ‖xα‖ = (1 - α) / (1 + α) := by
    have hpos : 0 < (1 - α) / (1 + α) := div_pos (by linarith) hdenom_pos
    have hsq : ‖xα‖ ^ 2 = ((1 - α) / (1 + α)) ^ 2 := by
      rw [norm_sq_fin_two]
      simp only [xα, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
    nlinarith [norm_nonneg xα]
  have hxα_margin : dsnMinMargin (by norm_num) s 0 xα = α := by
    rw [two_sensor_margin_eval, hxα0, hxα_norm]
    field_simp
    ring
  have hxα_mem : xα ∈ linearRobustVoronoiCell s 0 α :=
    (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin (by norm_num) hs 0 hα0 xα).mpr
      hxα_margin.ge
  refine le_antisymm (csInf_le ⟨α, ?_⟩ ⟨xα, hxα_mem, hxα_margin⟩)
    (le_csInf ⟨α, ⟨xα, hxα_mem, hxα_margin⟩⟩ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin (by norm_num) hs 0 hα0 x).mp hx
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_linearRobustVoronoiCell_iff_le_dsnMinMargin (by norm_num) hs 0 hα0 x).mp hx

end LinearizedDSNFormula

/-! ### 4. Farthest-Point Vertex Property of Convex Polytopes vs. Area Maximization -/

section FarthestVertexAndArea

private lemma convex_combo_norm_sq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  linear_combination a * ‖u‖ ^ 2 * hab + b * ‖v‖ ^ 2 * hab

/-- In any real inner product space, any point maximizing distance to `s` over a convex set `P`
is an extreme point of `P`. -/
theorem isMaxOn_dist_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : Convex ℝ P) (s : E) {p : E}
    (hp : p ∈ P) (hmax : IsMaxOn (fun q ↦ dist q s) P p) :
    p ∈ extremePoints ℝ P := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hp, fun x hx y hy hxy ↦ ?_⟩
  rcases hxy with ⟨a, b, ha, hb, hab, rfl⟩
  have hmid : a • x + b • y ∈ P := hP hx hy ha.le hb.le hab
  have hu_le : ‖x - s‖ ^ 2 ≤ ‖a • x + b • y - s‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmax hx)
  have hv_le : ‖y - s‖ ^ 2 ≤ ‖a • x + b • y - s‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmax hy)
  have hsub : a • x + b • y - s = a • (x - s) + b • (y - s) := by
    calc
      a • x + b • y - s = a • x + b • y - (1 : ℝ) • s := by rw [one_smul]
      _ = a • x + b • y - (a + b) • s := by rw [hab]
      _ = a • (x - s) + b • (y - s) := by module
  have hid := convex_combo_norm_sq_add (x - s) (y - s) hab
  rw [← hsub] at hid
  have hle_sum : a * ‖x - s‖ ^ 2 + b * ‖y - s‖ ^ 2 ≤
      a * ‖a • x + b • y - s‖ ^ 2 + b * ‖a • x + b • y - s‖ ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hu_le ha.le) (mul_le_mul_of_nonneg_left hv_le hb.le)
  have hrhs : a * ‖a • x + b • y - s‖ ^ 2 + b * ‖a • x + b • y - s‖ ^ 2 =
      ‖a • x + b • y - s‖ ^ 2 := by
    calc
      a * ‖a • x + b • y - s‖ ^ 2 + b * ‖a • x + b • y - s‖ ^ 2
        = (a + b) * ‖a • x + b • y - s‖ ^ 2 := by ring
      _ = 1 * ‖a • x + b • y - s‖ ^ 2 := by rw [hab]
      _ = ‖a • x + b • y - s‖ ^ 2 := one_mul _
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hnorm_zero : ‖(x - s) - (y - s)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(x - s) - (y - s)‖, hmax hmid]
  have hxy_eq : x = y := by
    have hsub0 : (x - s) - (y - s) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)
    have hdiff : x - y = 0 := by
      calc
        x - y = (x - s) - (y - s) := by module
        _ = 0 := hsub0
    exact sub_eq_zero.mp hdiff
  subst hxy_eq
  rw [← add_smul, hab, one_smul]

/-- For any nonempty finite set `V` in a real inner product space and any point `s`, there exists
an extreme point of `convexHull ℝ (V : Set E)` maximizing distance to `s` over the convex hull. -/
theorem exists_extremePoint_isMaxOn_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : Finset E) (hV : V.Nonempty) (s : E) :
    ∃ v ∈ extremePoints ℝ (convexHull ℝ (V : Set E)),
      IsMaxOn (fun p ↦ dist p s) (convexHull ℝ (V : Set E)) v := by
  have hcomp : IsCompact (convexHull ℝ (V : Set E)) :=
    V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hne : (convexHull ℝ (V : Set E)).Nonempty :=
    ⟨hV.choose, subset_convexHull ℝ _ hV.choose_spec⟩
  obtain ⟨v, hv, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  exact ⟨v, isMaxOn_dist_mem_extremePoints (convex_convexHull ℝ _) s hv hmax, hmax⟩

/-- If a bounded Voronoi cell intersection `voronoiCellOf s i ∩ R` is the convex hull of a
nonempty finite vertex set `V`, then its farthest point from `s i` is attained at some vertex
`v ∈ V`. -/
theorem voronoi_polytope_farthest_point_is_vertex {m : ℕ}
    (s : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m)
    (R : Set (EuclideanSpace ℝ (Fin 2))) (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (hV : V.Nonempty)
    (hpoly : voronoiCellOf s i ∩ R = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ v ∈ V, IsMaxOn (fun p ↦ dist p (s i)) (voronoiCellOf s i ∩ R) v := by
  obtain ⟨v, hv_ext, hv_max⟩ := exists_extremePoint_isMaxOn_dist V hV (s i)
  refine ⟨v, (@extremePoints_convexHull_subset ℝ) hv_ext, ?_⟩
  rwa [hpoly]

private lemma rect_voronoiCell_eq :
    voronoiCellOf (![!₂[(0 : ℝ), 0], !₂[2, 0], !₂[-2, 0], !₂[0, 4], !₂[0, -4]] :
        Fin 5 → EuclideanSpace ℝ (Fin 2)) 0 =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} := by
  let s : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[0, 0], !₂[2, 0], !₂[-2, 0], !₂[0, 4], !₂[0, -4]]
  change voronoiCellOf s 0 = _
  rw [voronoiCellOf_eq_halfSpaces]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, ne_eq, not_true_eq_false,
    IsEmpty.forall_iff, true_and, inner_fin_two, norm_sq_fin_two, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Set.mem_Icc]
  simp only [s, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceEq, not_false_eq_true,
    forall_true_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma rect_eq_convexHull :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} =
      convexHull ℝ ({!₂[1, 2], !₂[-1, 2], !₂[-1, -2], !₂[1, -2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 2], !₂[-1, 2], !₂[-1, -2], !₂[1, -2]}
  let P : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2}
  change P = convexHull ℝ V
  have hP_conv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    refine ⟨(convex_Icc (-1 : ℝ) 1) hx0 hy0 ha hb hab,
      (convex_Icc (-2 : ℝ) 2) hx1 hy1 ha hb hab⟩
  refine le_antisymm ?_ (convexHull_min ?_ hP_conv)
  · intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    let tx : ℝ := (p 0 + 1) / 2
    let ty : ℝ := (p 1 + 2) / 4
    have htx0 : 0 ≤ tx := by dsimp [tx]; linarith
    have htx1 : 0 ≤ 1 - tx := by dsimp [tx]; linarith
    have htx_sum : tx + (1 - tx) = 1 := by ring
    have hty0 : 0 ≤ ty := by dsimp [ty]; linarith
    have hty1 : 0 ≤ 1 - ty := by dsimp [ty]; linarith
    have hty_sum : ty + (1 - ty) = 1 := by ring
    have h11 : (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V (by simp [V])
    have h01 : (!₂[-1, 2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V (by simp [V])
    have h00 : (!₂[-1, -2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V (by simp [V])
    have h10 : (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V (by simp [V])
    have htop : tx • (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) +
        (1 - tx) • (!₂[-1, 2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      (convex_convexHull ℝ V) h11 h01 htx0 htx1 htx_sum
    have hbot : tx • (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) +
        (1 - tx) • (!₂[-1, -2] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ V :=
      (convex_convexHull ℝ V) h10 h00 htx0 htx1 htx_sum
    have hcomb := (convex_convexHull ℝ V) htop hbot hty0 hty1 hty_sum
    have hp_eq : p = ty • (tx • (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) +
        (1 - tx) • (!₂[-1, 2] : EuclideanSpace ℝ (Fin 2))) +
        (1 - ty) • (tx • (!₂[1, -2] : EuclideanSpace ℝ (Fin 2)) +
        (1 - tx) • (!₂[-1, -2] : EuclideanSpace ℝ (Fin 2))) := by
      ext i
      fin_cases i <;> simp [tx, ty] <;> ring
    rwa [hp_eq]
  · intro v hv
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [P]

private lemma sector_pi_div_two_subset_rect :
    sensingSector (!₂[(0 : ℝ), 0]) 2 (Real.pi / 2) (Real.pi / 3) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} := by
  intro p hp
  rw [mem_sensingSector_iff] at hp
  rcases hp with ⟨hdist, hang⟩
  have hs0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  simp only [hs0, dist_zero_right, sub_zero, EuclideanGeometry.unitDir_pi_div_two] at hdist hang
  have hnorm_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 4 := by
    have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := (sq_le_sq₀ (norm_nonneg p) zero_le_two).mpr hdist
    rw [norm_sq_fin_two] at hsq
    linarith
  have hin : ⟪EuclideanGeometry.planarPoint 0 1, p⟫_ℝ = p 1 := by
    rw [inner_fin_two]
    simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have hcos : Real.cos (Real.pi / 3 / 2) = √3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  rw [hin, hcos] at hang
  have hp1_nn : 0 ≤ p 1 := le_trans (by positivity) hang
  have hang_sq : (‖p‖ * (√3 / 2)) ^ 2 ≤ p 1 ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg p) (by positivity)) hp1_nn).mpr hang
  have hp_sq_eq : (‖p‖ * (√3 / 2)) ^ 2 = (3 / 4) * (p 0 ^ 2 + p 1 ^ 2) := by
    calc
      (‖p‖ * (√3 / 2)) ^ 2 = ‖p‖ ^ 2 * ((√3) ^ 2 / 4) := by ring
      _ = (p 0 ^ 2 + p 1 ^ 2) * (3 / 4) := by rw [norm_sq_fin_two, Real.sq_sqrt (by norm_num)]
      _ = (3 / 4) * (p 0 ^ 2 + p 1 ^ 2) := by ring
  rw [hp_sq_eq] at hang_sq
  have hp0_sq : p 0 ^ 2 ≤ 1 := by linarith
  have hp1_sq : p 1 ^ 2 ≤ 4 := by linarith [sq_nonneg (p 0)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private lemma quad_box_ineqs {p0 p1 v0 v1 : ℝ}
    (hv0_sq : v0 ^ 2 = 1) (hv1_sq : v1 ^ 2 = 4)
    (hd0_lo : -(1 / 20) < p0 - (6 / 5) * v0) (hd0_hi : p0 - (6 / 5) * v0 < 1 / 20)
    (hd1_lo : -(1 / 20) < p1 - (3 / 5) * v1) (hd1_hi : p1 - (3 / 5) * v1 < 1 / 20) :
    1 < p0 ^ 2 ∧ p0 ^ 2 + p1 ^ 2 ≤ 4 ∧ 0 < v0 * p0 + v1 * p1 ∧
      15 * (p0 ^ 2 + p1 ^ 2) ≤ 4 * (v0 * p0 + v1 * p1) ^ 2 := by
  let d0 : ℝ := p0 - (6 / 5) * v0
  let d1 : ℝ := p1 - (3 / 5) * v1
  have hp0_eq : p0 = (6 / 5) * v0 + d0 := by ring
  have hp1_eq : p1 = (3 / 5) * v1 + d1 := by ring
  have hv0_le : -1 ≤ v0 ∧ v0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hv1_le : -2 ≤ v1 ∧ v1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hd0_sq : d0 ^ 2 < 1 / 400 := by
    have h1 : -(1 / 20 : ℝ) < d0 := hd0_lo
    have h2 : d0 < 1 / 20 := hd0_hi
    nlinarith
  have hd1_sq : d1 ^ 2 < 1 / 400 := by
    have h1 : -(1 / 20 : ℝ) < d1 := hd1_lo
    have h2 : d1 < 1 / 20 := hd1_hi
    nlinarith
  have hv0d0 : -(1 / 20) ≤ v0 * d0 ∧ v0 * d0 ≤ 1 / 20 := by
    rcases le_total 0 d0 with hd_nn | hd_np
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hv1d1 : -(1 / 10) ≤ v1 * d1 ∧ v1 * d1 ≤ 1 / 10 := by
    rcases le_total 0 d1 with hd_nn | hd_np
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hp0_sq_eq : p0 ^ 2 = (36 / 25) * v0 ^ 2 + (12 / 5) * (v0 * d0) + d0 ^ 2 := by
    rw [hp0_eq]; ring
  have hp1_sq_eq : p1 ^ 2 = (9 / 25) * v1 ^ 2 + (6 / 5) * (v1 * d1) + d1 ^ 2 := by
    rw [hp1_eq]; ring
  have hp0_gt : 1 < p0 ^ 2 := by linarith [sq_nonneg d0]
  have hp0_lt : p0 ^ 2 < 25 / 16 := by linarith
  have hp1_lt : p1 ^ 2 < 25 / 16 := by linarith
  have hsum_le : p0 ^ 2 + p1 ^ 2 ≤ 25 / 8 := by linarith
  have hdot_eq : v0 * p0 + v1 * p1 = (6 / 5) * v0 ^ 2 + v0 * d0 + (3 / 5) * v1 ^ 2 + v1 * d1 := by
    rw [hp0_eq, hp1_eq]; ring
  have hdot_ge : 69 / 20 ≤ v0 * p0 + v1 * p1 := by linarith
  have hdot_sq : (69 / 20 : ℝ) ^ 2 ≤ (v0 * p0 + v1 * p1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hdot_ge 2
  exact ⟨hp0_gt, by linarith, by linarith, by linarith⟩

private lemma vertex_ball_subset_sector_diff {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : v 0 ^ 2 = 1) (hv1 : v 1 ^ 2 = 4) :
    let o_v : ℝ := Real.arctan2 (v 1) (v 0)
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(6 / 5) * v 0, (3 / 5) * v 1]
    Metric.ball q (1 / 20) ⊆
      sensingSector (!₂[(0 : ℝ), 0]) 2 o_v (Real.pi / 3) \
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} := by
  intro o_v q p hp
  have hs0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  have hpq : ‖p - q‖ < 1 / 20 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  rcases abs_lt.mp ((PiLp.norm_apply_le (p - q) 0).trans_lt hpq) with ⟨hd0_lo, hd0_hi⟩
  rcases abs_lt.mp ((PiLp.norm_apply_le (p - q) 1).trans_lt hpq) with ⟨hd1_lo, hd1_hi⟩
  have hq0 : q 0 = (6 / 5) * v 0 := by simp [q]
  have hq1 : q 1 = (3 / 5) * v 1 := by simp [q]
  simp only [PiLp.sub_apply, hq0, hq1] at hd0_lo hd0_hi hd1_lo hd1_hi
  obtain ⟨hp0_gt, hsum_le, hdot_pos, hpoly_le⟩ :=
    quad_box_ineqs hv0 hv1 hd0_lo hd0_hi hd1_lo hd1_hi
  have hnot_rect : p ∉
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} := by
    rintro ⟨⟨hlo, hhi⟩, _⟩
    have hle1 : p 0 ^ 2 ≤ 1 := by nlinarith
    linarith
  refine ⟨?_, hnot_rect⟩
  rw [mem_sensingSector_iff, hs0, dist_zero_right, sub_zero]
  have hnorm_le : ‖p‖ ≤ 2 := by
    have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by rw [norm_sq_fin_two]; exact hsum_le.trans (by norm_num)
    nlinarith [norm_nonneg p]
  have hsqrt5 : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = √5 := by
    rw [hv0, hv1]
    norm_num
  have hcos_ov : Real.cos o_v = v 0 / √5 := by
    have hmul := Real.norm_mul_cos_arctan2 (v 1) (v 0)
    rw [hsqrt5] at hmul
    exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hmul)
  have hsin_ov : Real.sin o_v = v 1 / √5 := by
    have hmul := Real.norm_mul_sin_arctan2 (v 1) (v 0)
    rw [hsqrt5] at hmul
    exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hmul)
  have hin : ⟪EuclideanGeometry.unitDir o_v, p⟫_ℝ = (v 0 * p 0 + v 1 * p 1) / √5 := by
    rw [inner_fin_two, EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      hcos_ov, hsin_ov]
    ring
  have hcos_pi6 : Real.cos (Real.pi / 3 / 2) = √3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  refine ⟨hnorm_le, ?_⟩
  rw [hin, hcos_pi6]
  have hsq_le : (‖p‖ * (√3 / 2)) ^ 2 ≤ ((v 0 * p 0 + v 1 * p 1) / √5) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, norm_sq_fin_two, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    linarith
  exact (abs_le_of_sq_le_sq' hsq_le (div_nonneg hdot_pos.le (by positivity))).2

/-- Counterexample showing that orienting a finite-range directional sensor toward any Voronoi
vertex can yield strictly less covered Voronoi area than an interior orientation: on the five-sensor
rectangular Voronoi cell `[-1, 1] × [-2, 2]` with range `2` and aperture `π / 3`, the vertical
orientation `π / 2` stays completely inside the cell with area `2 * π / 3`, whereas every
vertex-directed orientation spills outside the cell and covers strictly less area. -/
theorem theorem_t4_area_counterexample :
    let s : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 0], !₂[2, 0], !₂[-2, 0], !₂[0, 4], !₂[0, -4]]
    let V : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {!₂[1, 2], !₂[-1, 2], !₂[-1, -2], !₂[1, -2]}
    (voronoiCellOf s 0 = {p | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} ∧
      voronoiCellOf s 0 = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (sensingSector (s 0) 2 (Real.pi / 2) (Real.pi / 3) ⊆ voronoiCellOf s 0 ∧
      volume.real (sensingSector (s 0) 2 (Real.pi / 2) (Real.pi / 3) ∩ voronoiCellOf s 0) =
        2 * Real.pi / 3) ∧
    (∀ v ∈ V,
      let o_v : ℝ := Real.arctan2 (v 1 - s 0 1) (v 0 - s 0 0)
      volume.real (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) <
        2 * Real.pi / 3) := by
  intro s V
  have hvc : voronoiCellOf s 0 = {p | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-2) 2} :=
    rect_voronoiCell_eq
  have hconv : voronoiCellOf s 0 = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hvc, rect_eq_convexHull]
    simp [V]
  have hsub : sensingSector (s 0) 2 (Real.pi / 2) (Real.pi / 3) ⊆ voronoiCellOf s 0 := by
    rw [hvc]
    exact sector_pi_div_two_subset_rect
  have harea : volume.real (sensingSector (s 0) 2 (Real.pi / 2) (Real.pi / 3) ∩
      voronoiCellOf s 0) = 2 * Real.pi / 3 := by
    rw [Set.inter_eq_left.mpr hsub, sensingSector_def,
      EuclideanGeometry.measureReal_annularSector_zero _ zero_le_two (by positivity)
        (by linarith [Real.pi_pos])]
    ring
  refine ⟨⟨hvc, hconv⟩, ⟨hsub, harea⟩, fun v hv ↦ ?_⟩
  dsimp only
  set o_v : ℝ := Real.arctan2 (v 1 - s 0 1) (v 0 - s 0 0)
  have hs00 : s 0 0 = 0 := by simp [s]
  have hs01 : s 0 1 = 0 := by simp [s]
  have hov_eq : o_v = Real.arctan2 (v 1) (v 0) := by simp [o_v, hs00, hs01]
  have hv_sq : v 0 ^ 2 = 1 ∧ v 1 ^ 2 = 4 := by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(6 / 5) * v 0, (3 / 5) * v 1]
  have hball_sub : Metric.ball q (1 / 20) ⊆
      sensingSector (s 0) 2 o_v (Real.pi / 3) \ voronoiCellOf s 0 := by
    rw [hov_eq, hvc]
    exact vertex_ball_subset_sector_diff hv_sq.1 hv_sq.2
  have hball_pos : 0 < volume (Metric.ball q (1 / 20)) :=
    Metric.measure_ball_pos volume q (by norm_num)
  have hsec_vol : volume (sensingSector (s 0) 2 o_v (Real.pi / 3)) =
      ENNReal.ofReal (2 * Real.pi / 3) := by
    rw [sensingSector_def, EuclideanGeometry.volume_annularSector (s 0) le_rfl zero_le_two
      (by positivity) (by linarith [Real.pi_pos])]
    congr 1
    ring
  have hsec_ne_top : volume (sensingSector (s 0) 2 o_v (Real.pi / 3)) ≠ ⊤ := by
    rw [hsec_vol]
    exact ENNReal.ofReal_ne_top
  have hdisj : Disjoint (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0)
      (Metric.ball q (1 / 20)) := by
    rw [Set.disjoint_left]
    intro p hp_inter hp_ball
    exact (hball_sub hp_ball).2 hp_inter.2
  have hunion_sub :
      (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) ∪
        Metric.ball q (1 / 20) ⊆
      sensingSector (s 0) 2 o_v (Real.pi / 3) :=
    Set.union_subset Set.inter_subset_left (hball_sub.trans Set.sdiff_subset)
  have hvol_lt :
      volume (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) <
        volume (sensingSector (s 0) 2 o_v (Real.pi / 3)) := by
    have hsum :
        volume (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) +
          volume (Metric.ball q (1 / 20)) ≤
        volume (sensingSector (s 0) 2 o_v (Real.pi / 3)) := by
      rw [← measure_union hdisj measurableSet_ball]
      exact measure_mono hunion_sub
    have hlt_add :
        volume (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) <
          volume (sensingSector (s 0) 2 o_v (Real.pi / 3) ∩ voronoiCellOf s 0) +
            volume (Metric.ball q (1 / 20)) :=
      ENNReal.lt_add_right
        (ne_top_of_le_ne_top hsec_ne_top (measure_mono Set.inter_subset_left))
        hball_pos.ne'
    exact hlt_add.trans_le hsum
  have htoReal : volume.real (sensingSector (s 0) 2 o_v (Real.pi / 3)) = 2 * Real.pi / 3 := by
    rw [measureReal_def, hsec_vol, ENNReal.toReal_ofReal (by positivity)]
  rw [← htoReal, measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono hsec_ne_top hvol_lt

end FarthestVertexAndArea

end Papers.arxiv_2510_19407

end
