module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v2), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Papers.arxiv_2510_12926.Defs

/-!
# Geometry of Continuous CSPs, Perceptron–Lorentz Equivalence, and Wedged Spheres

This module formalizes the geometric properties of the continuous constraint satisfaction
problems introduced in Sections 2, 3, and 4.1 of Jaron Kent-Dobias,
*"Structure of solutions to continuous constraint satisfaction problems through the statistics of
wedged and inscribed spheres"* (`arXiv:2510.12926v2`), proved under standard Lean axioms:

* **Spherical perceptron as a random Lorentz gas on the sphere** (Section 2, Eqs. 6–7):
  each pattern `ξ` induces an obstacle centered at `x^μ = -(√N / ‖ξ‖) ξ` on the sphere
  `‖x‖² = N` with radius `R^μ = √(2N) √(1 + κ / (√N ‖ξ‖))`, reproducing the linear constraint
  `⟪ξ, x⟫ ≥ κ` via `‖x - x^μ‖² ≥ (R^μ)²`, with flat great-circle boundaries at `κ = 0`,
  positively curved obstacles for `κ < 0`, and negatively curved obstacles for `κ > 0`.
* **Convexity for `κ ≥ 0`** (Section 2, line 260): the intersection of the closed ball
  `‖x‖² ≤ N` with the pattern half-spaces `⟪ξ^μ, x⟫ ≥ κ` is convex for every `κ`, and for
  `κ ≥ 0` radial projection onto the sphere `‖x‖² = N` preserves feasibility.
* **Radial gap-ball vs. configuration-ball correspondence** (Section 3, lines 289–298):
  for a strictly increasing radial constraint `h^μ(x) = h ‖x^μ - x‖`, a constraint `μ` lies in
  the open gap ball of radius `r` at margin `κ` if and only if the configuration open ball of
  radius `h⁻¹(κ + r) - h⁻¹(κ)` around `x` contains a violating configuration `x'`.
* **Shift invariance of wedged spheres** (Section 3.1, line 358):
  `gapSphere P κ r x = gapSphere P (κ + r) 0 x`, `wedgedCenters P κ r = wedgedCenters P (κ + r) 0`,
  and `#_r(κ) = #_0(κ + r)`.
* **Necessary load bound for wedged points** (Section 4.1, lines 1172–1175):
  any spherical perceptron instance admitting a wedged sphere center satisfies `M ≥ N - 1`
  and hence `α = M / N ≥ (N - 1) / N`.

## Main declarations

* `Papers.arxiv_2510_12926.perceptronObstacleCenter` / `perceptronObstacleRadius`: obstacle
  center and radius for the spherical perceptron on `‖x‖² = N`.
* `Papers.arxiv_2510_12926.perceptron_lorentz_distance_sq_eq` /
  `perceptron_constraint_iff_lorentz`: exact equivalence between the spherical perceptron and
  the random Lorentz gas on the sphere.
* `Papers.arxiv_2510_12926.convex_perceptronHalfspaceIntersection` /
  `radialProjection_mem_solutionSet_of_nonneg`: convexity and radial projection for `κ ≥ 0`.
* `Papers.arxiv_2510_12926.mem_gapOpenBall_iff_exists_violating_in_ball`: exact correspondence
  between open gap balls and configuration-space balls of radius `h⁻¹(κ + r) - h⁻¹(κ)`.
* `Papers.arxiv_2510_12926.wedgedCount_shift`: shift invariance `#_r(κ) = #_0(κ + r)`.
* `Papers.arxiv_2510_12926.card_patterns_ge_dim_of_wedgedCenters_nonempty`: `M ≥ N - 1` bound.

## Source correspondence

* `inscribed_spheres.tex`, Section 2, Eqs. (6)–(7), lines 246–260.
* `inscribed_spheres.tex`, Section 3, lines 289–298.
* `inscribed_spheres.tex`, Section 3.1, line 358.
* `inscribed_spheres.tex`, Section 4.1, lines 1172–1175.
-/

public section

namespace Papers.arxiv_2510_12926

/-! ### Spherical perceptron as a random Lorentz gas on the sphere -/

/-- The spherical obstacle center `x^μ = -(√N / ‖ξ‖) ξ` corresponding to a pattern `ξ`
in the spherical perceptron (Section 2, Eq. 6). -/
@[nolint defsWithUnderscore]
noncomputable def perceptronObstacleCenter {N : ℕ}
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (-(Real.sqrt (N : ℝ) / ‖ξ‖)) • ξ

theorem perceptronObstacleCenter_def {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    perceptronObstacleCenter ξ = (-(Real.sqrt (N : ℝ) / ‖ξ‖)) • ξ := by
  unfold perceptronObstacleCenter; rfl

/-- The spherical obstacle radius `R^μ = √(2N) √(1 + κ / (√N ‖ξ‖))` corresponding to a
pattern of norm `normξ = ‖ξ‖` at margin `κ` (Section 2, Eq. 7). -/
@[nolint defsWithUnderscore]
noncomputable def perceptronObstacleRadius (N : ℕ) (κ normξ : ℝ) : ℝ :=
  Real.sqrt (2 * (N : ℝ)) * Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ))

theorem perceptronObstacleRadius_def (N : ℕ) (κ normξ : ℝ) :
    perceptronObstacleRadius N κ normξ =
      Real.sqrt (2 * (N : ℝ)) * Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) := by
  unfold perceptronObstacleRadius; rfl

/-- For `N > 0` and any nonzero pattern `ξ`, the obstacle center `x^μ = -(√N / ‖ξ‖) ξ` lies
on the perceptron sphere `‖x‖² = N` (Section 2, line 249). -/
theorem perceptronObstacleCenter_mem_sphere {N : ℕ} (_hN : 0 < N)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ≠ 0) :
    perceptronObstacleCenter ξ ∈ perceptronSphere N := by
  rw [mem_perceptronSphere_iff, perceptronObstacleCenter_def, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [div_mul_cancel₀ _ hnorm, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Exact squared-distance identity relating the spherical perceptron constraint `⟪ξ, x⟫ - κ`
to the random Lorentz gas obstacle constraint `‖x - x^μ‖² - (R^μ)²` on `‖x‖² = N`
(Section 2, Eqs. 6–7). -/
theorem perceptron_lorentz_distance_sq_eq {N : ℕ} (hN : 0 < N)
    {ξ x : EuclideanSpace ℝ (Fin N)} (hξ : ξ ≠ 0) (hx : x ∈ perceptronSphere N) {κ : ℝ}
    (hκ : 0 ≤ 1 + κ / (Real.sqrt (N : ℝ) * ‖ξ‖)) :
    ‖x - perceptronObstacleCenter ξ‖ ^ 2 - (perceptronObstacleRadius N κ ‖ξ‖) ^ 2 =
      (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * (@inner ℝ _ _ ξ x - κ) := by
  have hc : perceptronObstacleCenter ξ ∈ perceptronSphere N :=
    perceptronObstacleCenter_mem_sphere hN hξ
  rw [mem_perceptronSphere_iff] at hx hc
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
  have hnorm_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hdist :
      ‖x - perceptronObstacleCenter ξ‖ ^ 2 =
        2 * (N : ℝ) + (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * @inner ℝ _ _ ξ x := by
    rw [norm_sub_sq_real, hx, hc, perceptronObstacleCenter_def, inner_smul_right,
      real_inner_comm]
    ring
  have hrad :
      (perceptronObstacleRadius N κ ‖ξ‖) ^ 2 =
        2 * (N : ℝ) + (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * κ := by
    rw [perceptronObstacleRadius_def, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hκ]
    have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt hN_pos.le).symm
    calc
      2 * (N : ℝ) * (1 + κ / (Real.sqrt (N : ℝ) * ‖ξ‖))
          = 2 * (N : ℝ) + 2 * (Real.sqrt (N : ℝ) ^ 2) * κ / (Real.sqrt (N : ℝ) * ‖ξ‖) := by
              rw [← hN_sq]
              ring
      _ = 2 * (N : ℝ) + (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * κ := by
              field_simp [hsqrtN_ne, hnorm_ne]
  rw [hdist, hrad]
  ring

/-- On the sphere `‖x‖² = N`, the linear perceptron constraint `⟪ξ, x⟫ ≥ κ` is equivalent to
the random Lorentz gas obstacle exclusion constraint `‖x - x^μ‖² ≥ (R^μ)²`
(Section 2, Eqs. 6–7). -/
theorem perceptron_constraint_iff_lorentz {N : ℕ} (hN : 0 < N)
    {ξ x : EuclideanSpace ℝ (Fin N)} (hξ : ξ ≠ 0) (hx : x ∈ perceptronSphere N) {κ : ℝ}
    (hκ : 0 ≤ 1 + κ / (Real.sqrt (N : ℝ) * ‖ξ‖)) :
    κ ≤ @inner ℝ _ _ ξ x ↔
      (perceptronObstacleRadius N κ ‖ξ‖) ^ 2 ≤ ‖x - perceptronObstacleCenter ξ‖ ^ 2 := by
  have hscale : 0 < 2 * Real.sqrt (N : ℝ) / ‖ξ‖ :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))) (norm_pos_iff.mpr hξ)
  have heq := perceptron_lorentz_distance_sq_eq hN hξ hx hκ
  constructor
  · intro h
    have hpos : 0 ≤ (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * (@inner ℝ _ _ ξ x - κ) :=
      mul_nonneg hscale.le (sub_nonneg.mpr h)
    linarith
  · intro h
    have hpos : 0 ≤ (2 * Real.sqrt (N : ℝ) / ‖ξ‖) * (@inner ℝ _ _ ξ x - κ) := by linarith
    have hsub : 0 ≤ @inner ℝ _ _ ξ x - κ := nonneg_of_mul_nonneg_right hpos hscale
    linarith

/-- On the sphere `‖x‖² = N`, the perceptron constraint boundary `⟪ξ, x⟫ = κ` coincides with
the obstacle sphere boundary `‖x - x^μ‖² = (R^μ)²` (Section 2, Eqs. 6–7). -/
theorem perceptron_constraint_eq_iff_lorentz {N : ℕ} (hN : 0 < N)
    {ξ x : EuclideanSpace ℝ (Fin N)} (hξ : ξ ≠ 0) (hx : x ∈ perceptronSphere N) {κ : ℝ}
    (hκ : 0 ≤ 1 + κ / (Real.sqrt (N : ℝ) * ‖ξ‖)) :
    @inner ℝ _ _ ξ x = κ ↔
      ‖x - perceptronObstacleCenter ξ‖ ^ 2 = (perceptronObstacleRadius N κ ‖ξ‖) ^ 2 := by
  have hscale : 2 * Real.sqrt (N : ℝ) / ‖ξ‖ ≠ 0 :=
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)))
      (norm_pos_iff.mpr hξ)).ne'
  have heq := perceptron_lorentz_distance_sq_eq hN hξ hx hκ
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at heq
    linarith
  · intro h
    rw [h, sub_self] at heq
    rcases mul_eq_zero.mp heq.symm with h0 | hsub
    · exact absurd h0 hscale
    · linarith

/-- Zero margin `κ = 0` corresponds to obstacle radius `R^μ = √(2N)`, where the intersection with
`‖x‖² = N` is a great circle splitting the sphere into two hemispheres
(Section 2, lines 254–257). -/
theorem perceptronObstacleRadius_eq_iff {N : ℕ} (hN : 0 < N) {κ normξ : ℝ}
    (hnorm : 0 < normξ) :
    κ = 0 ↔ perceptronObstacleRadius N κ normξ = Real.sqrt (2 * (N : ℝ)) := by
  have h2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hN))
  have hden_ne : Real.sqrt (N : ℝ) * normξ ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hnorm).ne'
  rw [perceptronObstacleRadius_def]
  constructor
  · intro hκ
    rw [hκ, zero_div, add_zero, Real.sqrt_one, mul_one]
  · intro hR
    have hsq1 : Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) = 1 :=
      mul_left_cancel₀ h2N_pos.ne' (hR.trans (mul_one _).symm)
    have hpos1 : 0 ≤ 1 + κ / (Real.sqrt (N : ℝ) * normξ) := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsq1
      norm_num at hsq1
    have h1 : 1 + κ / (Real.sqrt (N : ℝ) * normξ) = 1 := by
      rw [← Real.sq_sqrt hpos1, hsq1, one_pow]
    have hdiv : κ / (Real.sqrt (N : ℝ) * normξ) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hden_ne

/-- Negative margin `κ < 0` corresponds to obstacle radius `R^μ < √(2N)` (positively curved
obstacles on the sphere; Section 2, lines 257–258). -/
theorem perceptronObstacleRadius_lt_iff {N : ℕ} (hN : 0 < N) {κ normξ : ℝ}
    (hnorm : 0 < normξ) (hpos : 0 < 1 + κ / (Real.sqrt (N : ℝ) * normξ)) :
    κ < 0 ↔ perceptronObstacleRadius N κ normξ < Real.sqrt (2 * (N : ℝ)) := by
  have h2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hN))
  have hden_pos : 0 < Real.sqrt (N : ℝ) * normξ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hnorm
  rw [perceptronObstacleRadius_def]
  constructor
  · intro hκ
    have hlt1 : 1 + κ / (Real.sqrt (N : ℝ) * normξ) < 1 := by
      linarith [div_neg_of_neg_of_pos hκ hden_pos]
    have hsqrt_lt : Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) < 1 := by
      simpa using Real.sqrt_lt_sqrt hpos.le hlt1
    calc
      Real.sqrt (2 * (N : ℝ)) * Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ))
          < Real.sqrt (2 * (N : ℝ)) * 1 := mul_lt_mul_of_pos_left hsqrt_lt h2N_pos
      _ = Real.sqrt (2 * (N : ℝ)) := mul_one _
  · intro hR
    have hsqrt_lt : Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) < 1 := by
      nlinarith
    have hlt1 : 1 + κ / (Real.sqrt (N : ℝ) * normξ) < 1 := by
      have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt hpos.le, one_pow] at hsq
      exact hsq
    have hdiv_neg : κ / (Real.sqrt (N : ℝ) * normξ) < 0 := by linarith
    rcases div_neg_iff.mp hdiv_neg with ⟨_, hneg⟩ | ⟨hκ, _⟩
    · linarith
    · exact hκ

/-- Positive margin `κ > 0` corresponds to obstacle radius `R^μ > √(2N)` (negatively curved
obstacles on the sphere; Section 2, lines 258–260). -/
theorem perceptronObstacleRadius_gt_iff {N : ℕ} (hN : 0 < N) {κ normξ : ℝ}
    (hnorm : 0 < normξ) :
    0 < κ ↔ Real.sqrt (2 * (N : ℝ)) < perceptronObstacleRadius N κ normξ := by
  have h2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hN))
  have hden_pos : 0 < Real.sqrt (N : ℝ) * normξ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hnorm
  rw [perceptronObstacleRadius_def]
  constructor
  · intro hκ
    have hgt1 : 1 < 1 + κ / (Real.sqrt (N : ℝ) * normξ) := by
      linarith [div_pos hκ hden_pos]
    have hsqrt_gt : 1 < Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one hgt1
    calc
      Real.sqrt (2 * (N : ℝ)) = Real.sqrt (2 * (N : ℝ)) * 1 := (mul_one _).symm
      _ < Real.sqrt (2 * (N : ℝ)) * Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) :=
          mul_lt_mul_of_pos_left hsqrt_gt h2N_pos
  · intro hR
    have hsqrt_gt : 1 < Real.sqrt (1 + κ / (Real.sqrt (N : ℝ) * normξ)) := by
      nlinarith
    have hpos1 : 0 < 1 + κ / (Real.sqrt (N : ℝ) * normξ) :=
      Real.sqrt_pos.mp (by linarith)
    have hgt1 : 1 < 1 + κ / (Real.sqrt (N : ℝ) * normξ) := by
      have hsq := pow_lt_pow_left₀ hsqrt_gt zero_le_one two_ne_zero
      rw [one_pow, Real.sq_sqrt hpos1.le] at hsq
      exact hsq
    have hdiv_pos : 0 < κ / (Real.sqrt (N : ℝ) * normξ) := by linarith
    rcases div_pos_iff.mp hdiv_pos with ⟨hκ, _⟩ | ⟨_, hneg⟩
    · exact hκ
    · linarith

/-! ### Convexity of the perceptron ball–half-space intersection for `κ ≥ 0` -/

/-- For any patterns `ξ^μ` and margin `κ`, the intersection of the closed ball `‖x‖² ≤ N` with
the half-spaces `⟪ξ^μ, x⟫ ≥ κ` is convex (Section 2, line 260). -/
theorem convex_perceptronHalfspaceIntersection {N M : ℕ}
    (pattern : Fin M → EuclideanSpace ℝ (Fin N)) (κ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin N) |
      ‖x‖ ^ 2 ≤ (N : ℝ) ∧ ∀ μ : Fin M, κ ≤ @inner ℝ _ _ (pattern μ) x} := by
  have hset :
      {x : EuclideanSpace ℝ (Fin N) |
        ‖x‖ ^ 2 ≤ (N : ℝ) ∧ ∀ μ : Fin M, κ ≤ @inner ℝ _ _ (pattern μ) x} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt (N : ℝ)) ∩
          ⋂ μ : Fin M, {x : EuclideanSpace ℝ (Fin N) | κ ≤ @inner ℝ _ _ (pattern μ) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_iInter]
    refine and_congr_left' ?_
    constructor
    · intro h
      have hsq : ‖x‖ ^ 2 ≤ Real.sqrt (N : ℝ) ^ 2 := by
        rwa [Real.sq_sqrt (Nat.cast_nonneg N)]
      exact abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _) |>.2
    · intro h
      have hsq := pow_le_pow_left₀ (norm_nonneg x) h 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  rw [hset]
  refine (convex_closedBall _ _).inter (convex_iInter fun μ ↦ ?_)
  refine convex_halfSpace_ge ?_ κ
  exact
    { map_add := fun u v ↦ inner_add_right (pattern μ) u v
      map_smul := fun c u ↦ inner_smul_right (pattern μ) u c }

/-- When `κ ≥ 0`, every nonzero point `x` in the convex ball–half-space intersection projects
radially onto a feasible point `(√N / ‖x‖) x` on the perceptron sphere `‖x‖² = N`
(Section 2, line 260). -/
theorem radialProjection_mem_solutionSet_of_nonneg {N M : ℕ} (_hN : 0 < N)
    {pattern : Fin M → EuclideanSpace ℝ (Fin N)} {κ : ℝ} (hκ : 0 ≤ κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx0 : x ≠ 0) (hx_ball : ‖x‖ ^ 2 ≤ (N : ℝ))
    (hx_half : ∀ μ : Fin M, κ ≤ @inner ℝ _ _ (pattern μ) x) :
    (Real.sqrt (N : ℝ) / ‖x‖) • x ∈ (sphericalPerceptronCSP pattern).solutionSet κ := by
  rw [ContinuousCSP.mem_solutionSet_iff, sphericalPerceptronCSP_configSpace,
    mem_perceptronSphere_iff]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsqrtN_nonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg (N : ℝ)
  have hscale_nonneg : 0 ≤ Real.sqrt (N : ℝ) / ‖x‖ := div_nonneg hsqrtN_nonneg hnorm_pos.le
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale_nonneg,
      div_mul_cancel₀ _ hnorm_pos.ne', Real.sq_sqrt (Nat.cast_nonneg N)]
  · intro μ
    rw [sphericalPerceptronCSP_constraint, inner_smul_right]
    have hnorm_le : ‖x‖ ≤ Real.sqrt (N : ℝ) := by
      have hsq : ‖x‖ ^ 2 ≤ Real.sqrt (N : ℝ) ^ 2 := by
        rwa [Real.sq_sqrt (Nat.cast_nonneg N)]
      exact abs_le_of_sq_le_sq' hsq hsqrtN_nonneg |>.2
    have hscale_ge_one : 1 ≤ Real.sqrt (N : ℝ) / ‖x‖ :=
      (one_le_div hnorm_pos).mpr hnorm_le
    calc
      κ = 1 * κ := (one_mul κ).symm
      _ ≤ (Real.sqrt (N : ℝ) / ‖x‖) * κ :=
          mul_le_mul_of_nonneg_right hscale_ge_one hκ
      _ ≤ (Real.sqrt (N : ℝ) / ‖x‖) * @inner ℝ _ _ (pattern μ) x :=
          mul_le_mul_of_nonneg_left (hx_half μ) hscale_nonneg

/-! ### Radial gap-ball vs. configuration-ball correspondence -/

/-- For a strictly increasing radial constraint `h^μ(x) = h ‖x^μ - x‖` with inverse `hInv`,
a constraint `μ` belongs to the open gap ball of radius `r` at margin `κ` around a feasible
point `x` (`h^μ(x) ≥ κ`) if and only if the configuration-space open ball of radius
`hInv (κ + r) - hInv κ` around `x` contains a configuration `x'` violating `h^μ(x') < κ`
(Section 3, lines 289–298). -/
theorem mem_gapOpenBall_iff_exists_violating_in_ball {N M : ℕ} (P : ContinuousCSP N M)
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (h hInv : ℝ → ℝ) (μ : Fin M)
    (hP : ∀ y : EuclideanSpace ℝ (Fin N), P.constraint μ y = h ‖obstacle μ - y‖)
    (hmono : StrictMonoOn h (Set.Ici (0 : ℝ)))
    (hright : ∀ y : ℝ, h 0 ≤ y → h (hInv y) = y)
    (hInv_nonneg : ∀ y : ℝ, 0 ≤ hInv y)
    (hInv_eq_zero : ∀ y : ℝ, y ≤ h 0 → hInv y = 0)
    {κ r : ℝ} (hκ : 0 < hInv κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : κ ≤ h ‖obstacle μ - x‖) :
    μ ∈ gapOpenBall P κ r x ↔
      ∃ x' : EuclideanSpace ℝ (Fin N),
        ‖x - x'‖ < hInv (κ + r) - hInv κ ∧ h ‖obstacle μ - x'‖ < κ := by
  have hκ_gt_h0 : h 0 < κ := by
    by_contra hle
    push Not at hle
    linarith [hInv_eq_zero κ hle]
  have h_hInv_κ : h (hInv κ) = κ := hright κ hκ_gt_h0.le
  set d : ℝ := ‖obstacle μ - x‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hd_ge_hInv_κ : hInv κ ≤ d := by
    by_contra hlt
    push Not at hlt
    have : h d < h (hInv κ) := hmono hd_nonneg (hInv_nonneg κ) hlt
    linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hκ hd_ge_hInv_κ
  rw [mem_gapOpenBall_iff, hP x, sub_lt_iff_lt_add']
  constructor
  · intro hlt
    have h0_lt_κr : h 0 < κ + r := lt_trans hκ_gt_h0 (lt_of_le_of_lt hx hlt)
    have h_hInv_κr : h (hInv (κ + r)) = κ + r := hright (κ + r) h0_lt_κr.le
    have hd_lt_hInv_κr : d < hInv (κ + r) := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [congrArg h heq]
      · have : h (hInv (κ + r)) < h d := hmono (hInv_nonneg (κ + r)) hd_nonneg hgt
        linarith
    set δ : ℝ := min (hInv κ) (hInv (κ + r) - d)
    have hδ_pos : 0 < δ := lt_min hκ (sub_pos.mpr hd_lt_hInv_κr)
    set t : ℝ := hInv κ - δ / 2
    have ht_nonneg : 0 ≤ t := by
      have hδ_le1 : δ ≤ hInv κ := min_le_left _ _
      dsimp only [t]
      linarith
    have ht_lt_hInv_κ : t < hInv κ := by
      dsimp only [t]
      linarith
    have ht_lt_d : t < d := lt_of_lt_of_le ht_lt_hInv_κ hd_ge_hInv_κ
    refine ⟨obstacle μ - (t / d) • (obstacle μ - x), ?_, ?_⟩
    · have hdiff :
          x - (obstacle μ - (t / d) • (obstacle μ - x)) =
            -((d - t) / d) • (obstacle μ - x) := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        calc
          x - (obstacle μ - (t / d) • (obstacle μ - x))
              = (t / d - 1) • (obstacle μ - x) := by
                  rw [sub_smul, one_smul]
                  abel
          _ = -((d - t) / d) • (obstacle μ - x) := by
                  congr 1
                  field_simp [hd_ne]
                  ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht_lt_d.le) hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne']
      have hδ_le2 : δ ≤ hInv (κ + r) - d := min_le_right _ _
      dsimp only [t]
      linarith
    · have hobs :
          obstacle μ - (obstacle μ - (t / d) • (obstacle μ - x)) =
            (t / d) • (obstacle μ - x) := by
        abel
      rw [hobs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg ht_nonneg hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
      calc
        h t < h (hInv κ) := hmono ht_nonneg (hInv_nonneg κ) ht_lt_hInv_κ
        _ = κ := h_hInv_κ
  · rintro ⟨x', hx'_ball, hx'_viol⟩
    set d' : ℝ := ‖obstacle μ - x'‖
    have hd'_nonneg : 0 ≤ d' := norm_nonneg _
    have hd'_lt_hInv_κ : d' < hInv κ := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [congrArg h heq]
      · have : h (hInv κ) < h d' := hmono (hInv_nonneg κ) hd'_nonneg hgt
        linarith
    have hd_lt_hInv_κr : d < hInv (κ + r) := by
      have htri : d ≤ d' + ‖x - x'‖ := by
        calc
          ‖obstacle μ - x‖ = ‖(obstacle μ - x') + (x' - x)‖ := by congr 1; abel
          _ ≤ ‖obstacle μ - x'‖ + ‖x' - x‖ := norm_add_le _ _
          _ = d' + ‖x - x'‖ := by rw [norm_sub_rev x' x]
      linarith
    have h0_lt_κr : h 0 < κ + r := by
      by_contra hle
      push Not at hle
      have h0 : hInv (κ + r) = 0 := hInv_eq_zero (κ + r) hle
      linarith
    calc
      h d < h (hInv (κ + r)) := hmono hd_nonneg (hInv_nonneg (κ + r)) hd_lt_hInv_κr
      _ = κ + r := hright (κ + r) h0_lt_κr.le

/-- When the configuration space is full Euclidean space `Ω = EuclideanSpace ℝ (Fin N)`
(`P.configSpace = Set.univ`, as in `randomLorentzGasCSP`), the violating point `x'` automatically
lies in `P.configSpace`. -/
theorem mem_gapOpenBall_iff_exists_violating_in_configSpace {N M : ℕ} (P : ContinuousCSP N M)
    (hΩ : P.configSpace = Set.univ)
    (obstacle : Fin M → EuclideanSpace ℝ (Fin N)) (h hInv : ℝ → ℝ) (μ : Fin M)
    (hP : ∀ y : EuclideanSpace ℝ (Fin N), P.constraint μ y = h ‖obstacle μ - y‖)
    (hmono : StrictMonoOn h (Set.Ici (0 : ℝ)))
    (hright : ∀ y : ℝ, h 0 ≤ y → h (hInv y) = y)
    (hInv_nonneg : ∀ y : ℝ, 0 ≤ hInv y)
    (hInv_eq_zero : ∀ y : ℝ, y ≤ h 0 → hInv y = 0)
    {κ r : ℝ} (hκ : 0 < hInv κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : κ ≤ h ‖obstacle μ - x‖) :
    μ ∈ gapOpenBall P κ r x ↔
      ∃ x' ∈ P.configSpace,
        ‖x - x'‖ < hInv (κ + r) - hInv κ ∧ h ‖obstacle μ - x'‖ < κ := by
  rw [mem_gapOpenBall_iff_exists_violating_in_ball P obstacle h hInv μ hP hmono hright
    hInv_nonneg hInv_eq_zero hκ hx]
  simp [hΩ]

/-! ### Shift invariance of wedged spheres -/

/-- Shifting margin `κ` to `κ + r` and radius `r` to `0` preserves the gap sphere
`{μ | h^μ(x) - κ = r}` (Section 3.1, line 358). -/
theorem gapSphere_shift {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gapSphere P κ r x = gapSphere P (κ + r) 0 x := by
  ext μ
  simp only [mem_gapSphere_iff P]
  constructor <;> intro h <;> linarith

/-- Shifting margin `κ` to `κ + r` and radius `r` to `0` preserves the set of wedged sphere
centers (Section 3.1, line 358). -/
theorem wedgedCenters_shift {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ) :
    wedgedCenters P κ r = wedgedCenters P (κ + r) 0 := by
  ext x
  simp only [mem_wedgedCenters_iff P, add_zero, gapSphere_shift P]

/-- The count of wedged spheres of radius `r` at margin `κ` equals the count of wedged points
(zero-radius wedged spheres) at margin `κ + r`: `#_r(κ) = #_0(κ + r)` (Section 3.1, line 358). -/
theorem wedgedCount_shift {N M : ℕ} (P : ContinuousCSP N M) (κ r : ℝ) :
    wedgedCount P κ r = wedgedCount P (κ + r) 0 := by
  rw [wedgedCount_def P, wedgedCount_def P, wedgedCenters_shift P]

/-! ### Necessary load bound for wedged points in the spherical perceptron -/

/-- In the spherical perceptron on `‖x‖² = N`, if a wedged sphere center exists at `(κ, r)`,
then at least `D = N - 1` patterns must be present: `N - 1 ≤ M` (Section 4.1, lines 1172–1175). -/
theorem card_patterns_ge_dim_of_wedgedCenters_nonempty {N M : ℕ}
    {pattern : Fin M → EuclideanSpace ℝ (Fin N)} {κ r : ℝ}
    (h : (wedgedCenters (sphericalPerceptronCSP pattern) κ r).Nonempty) :
    N - 1 ≤ M := by
  rcases h with ⟨x, hx⟩
  rw [mem_wedgedCenters_iff, sphericalPerceptronCSP_dim] at hx
  have hle := Finset.card_le_univ (gapSphere (sphericalPerceptronCSP pattern) κ r x)
  rw [hx.2.2, Fintype.card_fin] at hle
  exact hle

/-- Consequently, when `N > 0`, the existence of a wedged sphere center in the spherical
perceptron implies `α = M / N ≥ (N - 1) / N` (Section 4.1, lines 1172–1175). -/
theorem load_ge_of_wedgedCenters_nonempty {N M : ℕ} (hN : 0 < N)
    {pattern : Fin M → EuclideanSpace ℝ (Fin N)} {κ r : ℝ}
    (h : (wedgedCenters (sphericalPerceptronCSP pattern) κ r).Nonempty) :
    ((N : ℝ) - 1) / (N : ℝ) ≤ (sphericalPerceptronCSP pattern).load := by
  have hle : N - 1 ≤ M := card_patterns_ge_dim_of_wedgedCenters_nonempty h
  have hle_real : ((N - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hle
  rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one] at hle_real
  rw [ContinuousCSP.load_def]
  exact div_le_div_of_nonneg_right hle_real (Nat.cast_nonneg N)

end Papers.arxiv_2510_12926
