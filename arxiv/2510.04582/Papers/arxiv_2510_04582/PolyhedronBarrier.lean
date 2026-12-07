module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Chok, Domenic Petzinna, "Constrained
   Dikin-Langevin diffusion for polyhedra", arXiv:2510.04582 (v3),
   https://arxiv.org/abs/2510.04582v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polyhedral Barrier Geometry and Appendix A Matrix Bounds

This module formalizes the polyhedral constraint geometry, the logarithmic barrier function,
its gradient and Hessian, the Dikin ellipsoid feasibility theorem, the Dikin covariance matrix
and its square root and matrix divergence, the constrained Boltzmann distribution and Fokker–Planck
zero-flux identity, the Appendix A Part 1 and Part 2 spectral and Cauchy–Schwarz bounds, and the
concrete `d`-dimensional box polyhedron instance from *Constrained Dikin–Langevin diffusion for
polyhedra* (`arXiv:2510.04582v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_04582.Polyhedron`: polyhedral specification by `K` normal vectors
  `a : Fin K → EuclideanSpace ℝ (Fin d)` and thresholds `b : Fin K → ℝ`.
* `Papers.arxiv_2510_04582.Polyhedron.slack`: affine face slack `s_i(x) = b_i - ⟪a_i, x⟫`.
* `Papers.arxiv_2510_04582.Polyhedron.carrier` and
  `Papers.arxiv_2510_04582.Polyhedron.strictInterior`: closed feasible polyhedron `U` and
  strict interior `U° = U \ ∂U`.
* `Papers.arxiv_2510_04582.Polyhedron.strictInterior_eq_interior`,
  `Papers.arxiv_2510_04582.Polyhedron.strictInterior_eq_carrier_diff_frontier`, and
  `Papers.arxiv_2510_04582.Polyhedron.frontier_carrier_eq`: exact topological interior and
  boundary characterizations.
* `Papers.arxiv_2510_04582.Polyhedron.boltzmannPartition` and
  `Papers.arxiv_2510_04582.Polyhedron.boltzmannDensity`: constrained Boltzmann partition function
  `Z_β` and normalized density `ρ_β`.
* `Papers.arxiv_2510_04582.Polyhedron.logBarrier`,
  `Papers.arxiv_2510_04582.Polyhedron.logBarrierGrad`,
  `Papers.arxiv_2510_04582.Polyhedron.relaxationPotential`, and
  `Papers.arxiv_2510_04582.Polyhedron.barrierHessian`: logarithmic barrier `J(x)`, gradient
  `∇J(x)`, relaxation potential `H_λ(x)`, and Hessian `H(x) = ∇²J(x)`.
* `Papers.arxiv_2510_04582.Polyhedron.dikinEllipsoid` and
  `Papers.arxiv_2510_04582.Polyhedron.dikinEllipsoid_subset_carrier`: Dikin ellipsoid `E_x` and
  the fundamental containment `E_x ⊆ U` for `x ∈ U°`.
* `Papers.arxiv_2510_04582.Polyhedron.dikinCovariance`,
  `Papers.arxiv_2510_04582.Polyhedron.dikinSqrt`, and
  `Papers.arxiv_2510_04582.Polyhedron.dikinDivergence`: Dikin covariance `C(x) = H(x)⁻¹`,
  symmetric positive semidefinite square root `C(x)^{1/2}`, and matrix divergence `∇ · C(x)`.
* `Papers.arxiv_2510_04582.Polyhedron.maxSlack`,
  `Papers.arxiv_2510_04582.Polyhedron.barrierHessianLowerBound`, and
  `Papers.arxiv_2510_04582.Polyhedron.covarianceUpperBound`: uniform slack bound `s̄_i`,
  uniform positive definite Hessian lower bound `H_*`, and uniform covariance upper bound `M`.
* `Papers.arxiv_2510_04582.Polyhedron.quadForm_dikinCovariance_le_slack_sq`,
  `Papers.arxiv_2510_04582.Polyhedron.abs_bilinear_dikinCovariance_le_slack_mul_slack`,
  `Papers.arxiv_2510_04582.Polyhedron.norm_dikinSqrt_mulVec_le_slack`,
  `Papers.arxiv_2510_04582.Polyhedron.abs_inner_dikinCovariance_grad_le`,
  `Papers.arxiv_2510_04582.Polyhedron.inner_dikinDivergence_eq`, and
  `Papers.arxiv_2510_04582.Polyhedron.abs_inner_dikinDivergence_le`: Appendix A Part 1 and Part 2
  face quadratic form, Cauchy–Schwarz, diffusion, and drift bounds.
* `Papers.arxiv_2510_04582.Polyhedron.sum_fderiv_dikinCovariance_eq_dikinDivergence` and
  `Papers.arxiv_2510_04582.Polyhedron.sum_fderiv_dikinCovariance_mul_exp_eq`: exact matrix
  divergence derivative identity `(∇ · C(x))_i = ∑_j ∂_j C_{i,j}(x)` and Fokker–Planck stationary
  flux identity on `U°`.
* `Papers.arxiv_2510_04582.boxPolyhedron`: axis-aligned `d`-dimensional box polyhedron
  `U = [-b_1, b_1] × ⋯ × [-b_d, b_d]` with compactness and nonempty interior proofs.

## Source correspondence

* Section 1, Equation `\label{eq:optimization_problem}` and Equation (2) (lines 88–97):
  `Polyhedron`, `Polyhedron.carrier`, `Polyhedron.exists_isMinOn_carrier`,
  `Polyhedron.boltzmannPartition`, `Polyhedron.boltzmannDensity`,
  `Polyhedron.integral_boltzmannDensity_eq_one`.
* Section 2.1, Equation `\label{eq:metropolis_proposal_and_barrier_hessian}` (lines 121–126):
  `Polyhedron.logBarrier`, `Polyhedron.barrierHessian`, `Polyhedron.dikinCovariance`,
  `Polyhedron.dikinEllipsoid`, `Polyhedron.dikinEllipsoid_subset_carrier`.
* Section 2.2, Equation `\label{eq:alternative_riemannian_langevin}` (lines 136–157):
  `Polyhedron.relaxationPotential`, `Polyhedron.sum_fderiv_dikinCovariance_eq_dikinDivergence`,
  `Polyhedron.sum_fderiv_dikinCovariance_mul_exp_eq`.
* Section 3.1, Equation `\label{eq:dikin_langevin_sde}` and Remark 1 (lines 165–208):
  `Polyhedron.strictInterior`, `Polyhedron.strictInterior_eq_carrier_diff_frontier`,
  `Polyhedron.dikinDivergence`.
* Appendix A, Section `\label{sec:proof_theorem_invariant_subspace}`, Parts 1–2 (lines 916–943):
  `Polyhedron.maxSlack`, `Polyhedron.barrierHessianLowerBound`,
  `Polyhedron.posDef_barrierHessianLowerBound`, `Polyhedron.quadForm_dikinCovariance_le_slack_sq`,
  `Polyhedron.abs_bilinear_dikinCovariance_le_slack_mul_slack`,
  `Polyhedron.norm_dikinSqrt_mulVec_le_slack`, `Polyhedron.abs_inner_dikinCovariance_grad_le`,
  `Polyhedron.inner_dikinDivergence_eq`, `Polyhedron.abs_inner_dikinDivergence_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder Gradient

namespace Papers.arxiv_2510_04582

/-! ### Section 1: Polyhedral Domain, Slacks, Topological Interior, and Boltzmann Distribution -/

/-- A polyhedron in `ℝ^d` specified by `K` linear inequality constraints `⟪a_i, x⟫ ≤ b_i` for
`i : Fin K`. -/
@[ext]
structure Polyhedron (d K : ℕ) where
  /-- Outward normal vectors `a_i ∈ ℝ^d` of the `K` half-space constraints. -/
  a : Fin K → EuclideanSpace ℝ (Fin d)
  /-- Constraint thresholds `b_i ∈ ℝ` of the `K` half-space constraints. -/
  b : Fin K → ℝ

namespace Polyhedron

variable {d K : ℕ}

/-- Helper lemma expressing the Euclidean inner product as a vector `dotProduct`. -/
private theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The `i`-th affine slack function `s_i(x) = b_i - ⟪a_i, x⟫`. -/
noncomputable def slack (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.b i - ⟪P.a i, x⟫

/-- Definitional unfolding of `Polyhedron.slack` as a function. -/
theorem slack_def (P : Polyhedron d K) (i : Fin K) :
    P.slack i = fun x ↦ P.b i - ⟪P.a i, x⟫ := rfl

/-- Evaluation of the `i`-th slack function `s_i(x) = b_i - ⟪a_i, x⟫`. -/
@[simp, grind =]
theorem slack_apply (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slack i x = P.b i - ⟪P.a i, x⟫ := rfl

/-- Difference of slacks at two points: `s_i(y) - s_i(x) = -⟪a_i, y - x⟫`. -/
theorem slack_sub_slack (P : Polyhedron d K) (i : Fin K) (x y : EuclideanSpace ℝ (Fin d)) :
    P.slack i y - P.slack i x = -⟪P.a i, y - x⟫ := by
  simp only [slack_apply, inner_sub_right]; ring

/-- Affine perturbation identity for the `i`-th slack:
`s_i(x + v) = s_i(x) - ⟪a_i, v⟫`. -/
theorem slack_add (P : Polyhedron d K) (i : Fin K) (x v : EuclideanSpace ℝ (Fin d)) :
    P.slack i (x + v) = P.slack i x - ⟪P.a i, v⟫ := by
  simp only [slack_apply, inner_add_right]; ring

/-- Each affine slack function `s_i` is continuous on `ℝ^d`. -/
@[fun_prop]
theorem continuous_slack (P : Polyhedron d K) (i : Fin K) : Continuous (P.slack i) :=
  continuous_const.sub (continuous_const.inner continuous_id)

/-- Each affine slack function `s_i` has Fréchet derivative `-innerSL ℝ (P.a i)` at every point. -/
theorem hasFDerivAt_slack (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (P.slack i) (-innerSL ℝ (P.a i)) x :=
  ((innerSL ℝ (P.a i)).hasFDerivAt).const_sub (P.b i)

/-- Each affine slack function `s_i` is differentiable everywhere. -/
@[fun_prop]
theorem differentiable_slack (P : Polyhedron d K) (i : Fin K) : Differentiable ℝ (P.slack i) :=
  fun x ↦ (P.hasFDerivAt_slack i x).differentiableAt

/-- The closed polyhedral domain `U = {x ∈ ℝ^d : ∀ i, 0 ≤ s_i(x)}`. -/
def carrier (P : Polyhedron d K) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin K, 0 ≤ P.slack i x}

/-- Definitional unfolding of `Polyhedron.carrier`. -/
theorem carrier_def (P : Polyhedron d K) :
    P.carrier = {x | ∀ i : Fin K, 0 ≤ P.slack i x} := rfl

/-- Membership in `Polyhedron.carrier` holds if and only if all slacks are nonnegative. -/
@[simp, grind =]
theorem mem_carrier {P : Polyhedron d K} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.carrier ↔ ∀ i : Fin K, 0 ≤ P.slack i x := Iff.rfl

/-- Alternative characterization of membership in `P.carrier` via `⟪a_i, x⟫ ≤ b_i`. -/
theorem mem_carrier_iff_inner_le {P : Polyhedron d K} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.carrier ↔ ∀ i : Fin K, ⟪P.a i, x⟫ ≤ P.b i := by simp [mem_carrier, sub_nonneg]

/-- The strict interior `U° = {x ∈ ℝ^d : ∀ i, 0 < s_i(x)}` where all constraints are strictly
satisfied. -/
def strictInterior (P : Polyhedron d K) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin K, 0 < P.slack i x}

/-- Definitional unfolding of `Polyhedron.strictInterior`. -/
theorem strictInterior_def (P : Polyhedron d K) :
    P.strictInterior = {x | ∀ i : Fin K, 0 < P.slack i x} := rfl

/-- Membership in `Polyhedron.strictInterior` holds if and only if all slacks are strictly
positive. -/
@[simp, grind =]
theorem mem_strictInterior {P : Polyhedron d K} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.strictInterior ↔ ∀ i : Fin K, 0 < P.slack i x := Iff.rfl

/-- Alternative characterization of membership in `P.strictInterior` via `⟪a_i, x⟫ < b_i`. -/
theorem mem_strictInterior_iff_inner_lt {P : Polyhedron d K} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.strictInterior ↔ ∀ i : Fin K, ⟪P.a i, x⟫ < P.b i := by
  simp [mem_strictInterior, sub_pos]

/-- The strict interior `U°` is a subset of the closed polyhedron `U`. -/
theorem strictInterior_subset_carrier (P : Polyhedron d K) : P.strictInterior ⊆ P.carrier :=
  fun _ hx i ↦ le_of_lt (hx i)

/-- The polyhedral domain `U` is a closed set in `ℝ^d`. -/
theorem isClosed_carrier (P : Polyhedron d K) : IsClosed P.carrier := by
  have h : P.carrier = ⋂ i : Fin K, {x | 0 ≤ P.slack i x} := by ext x; simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (P.continuous_slack i)

/-- The polyhedral domain `U` is measurable. -/
theorem measurableSet_carrier (P : Polyhedron d K) : MeasurableSet P.carrier :=
  P.isClosed_carrier.measurableSet

/-- The strict interior `U°` is an open set in `ℝ^d`. -/
theorem isOpen_strictInterior (P : Polyhedron d K) : IsOpen P.strictInterior := by
  have h : P.strictInterior = ⋂ i : Fin K, {x | 0 < P.slack i x} := by ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (P.continuous_slack i)

/-- The polyhedral domain `U` is convex. -/
theorem convex_carrier (P : Polyhedron d K) : Convex ℝ P.carrier := by
  intro x hx y hy u v hu hv huv i
  simp only [slack_apply, inner_add_right, inner_smul_right]
  have h1 := hx i; have h2 := hy i
  simp only [slack_apply] at h1 h2
  calc
    0 ≤ u * (P.b i - ⟪P.a i, x⟫) + v * (P.b i - ⟪P.a i, y⟫) :=
      add_nonneg (mul_nonneg hu h1) (mul_nonneg hv h2)
    _ = (u + v) * P.b i - (u * ⟪P.a i, x⟫ + v * ⟪P.a i, y⟫) := by ring
    _ = P.b i - (u * ⟪P.a i, x⟫ + v * ⟪P.a i, y⟫) := by rw [huv, one_mul]

/-- The strict interior `U°` is convex. -/
theorem convex_strictInterior (P : Polyhedron d K) : Convex ℝ P.strictInterior := by
  intro x hx y hy u v hu hv huv i
  simp only [slack_apply, inner_add_right, inner_smul_right]
  have h1 := hx i; have h2 := hy i
  simp only [slack_apply] at h1 h2
  have huv_pos : 0 < u * (P.b i - ⟪P.a i, x⟫) + v * (P.b i - ⟪P.a i, y⟫) := by
    rcases lt_or_eq_of_le hu with hu' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' h1) (mul_nonneg hv (le_of_lt h2))
    · have hv' : 0 < v := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_refl 0) (le_of_lt h1)) (mul_pos hv' h2)
  calc
    0 < u * (P.b i - ⟪P.a i, x⟫) + v * (P.b i - ⟪P.a i, y⟫) := huv_pos
    _ = (u + v) * P.b i - (u * ⟪P.a i, x⟫ + v * ⟪P.a i, y⟫) := by ring
    _ = P.b i - (u * ⟪P.a i, x⟫ + v * ⟪P.a i, y⟫) := by rw [huv, one_mul]

/-- A point belongs to the strict interior `U°` if and only if there is a uniform positive lower
bound `ε > 0` on all face slacks `s_i(x)`. -/
theorem mem_strictInterior_iff_exists_pos_le_slack (P : Polyhedron d K)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.strictInterior ↔ ∃ ε > 0, ∀ i : Fin K, ε ≤ P.slack i x := by
  constructor
  · intro hx
    rcases isEmpty_or_nonempty (Fin K) with hK | hK
    · exact ⟨1, zero_lt_one, fun i ↦ hK.elim i⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ P.slack i x), ?_, ?_⟩
      · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hx i
      · exact fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  · rintro ⟨ε, hε, hle⟩ i
    exact lt_of_lt_of_le hε (hle i)

/-- The strict interior `U°` is always contained in the topological interior `interior U`. -/
theorem strictInterior_subset_interior (P : Polyhedron d K) :
    P.strictInterior ⊆ interior P.carrier :=
  interior_maximal P.strictInterior_subset_carrier P.isOpen_strictInterior

/-- When the strict interior `U°` is nonempty, `U°` coincides exactly with the topological
interior `interior U`. -/
theorem strictInterior_eq_interior (P : Polyhedron d K) (h : P.strictInterior.Nonempty) :
    P.strictInterior = interior P.carrier := by
  apply Subset.antisymm P.strictInterior_subset_interior
  rcases h with ⟨x₀, hx₀⟩
  intro x hx i
  by_cases ha : P.a i = 0
  · have h0 : P.slack i x = P.slack i x₀ := by simp [slack_apply, ha]
    rw [h0]; exact hx₀ i
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    have hnorm : 0 < ‖P.a i‖ := norm_pos_iff.mpr ha
    let t : ℝ := r / (2 * ‖P.a i‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos zero_lt_two hnorm)
    have hy_mem : x + t • P.a i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖P.a i‖ = r / 2 := by dsimp [t]; field_simp [hnorm.ne']
      linarith
    have hy_carr : 0 ≤ P.slack i (x + t • P.a i) := hball hy_mem i
    rw [slack_add, inner_smul_right, real_inner_self_eq_norm_mul_norm] at hy_carr
    have hpos : 0 < t * (‖P.a i‖ * ‖P.a i‖) := mul_pos ht_pos (mul_pos hnorm hnorm)
    linarith

/-- When the strict interior `U°` is nonempty, `U° = U \ ∂U` (matching `U^\circ := U \setminus
\partial U` in Section 3.1). -/
theorem strictInterior_eq_carrier_diff_frontier (P : Polyhedron d K)
    (h : P.strictInterior.Nonempty) :
    P.strictInterior = P.carrier \ frontier P.carrier := by
  rw [P.strictInterior_eq_interior h, P.isClosed_carrier.frontier_eq,
    Set.sdiff_sdiff_right_self, inter_eq_right.mpr interior_subset]

/-- When the strict interior `U°` is nonempty, the topological boundary `∂U` consists precisely of
feasible points where at least one slack vanishes. -/
theorem frontier_carrier_eq (P : Polyhedron d K) (h : P.strictInterior.Nonempty) :
    frontier P.carrier = {x ∈ P.carrier | ∃ i : Fin K, P.slack i x = 0} := by
  rw [P.isClosed_carrier.frontier_eq, ← P.strictInterior_eq_interior h]
  ext x
  simp only [Set.mem_sdiff, mem_carrier, mem_strictInterior, not_forall, Set.mem_ofPred_eq,
    and_congr_right_iff]
  intro hx
  exact exists_congr fun i ↦ ⟨fun hle ↦ le_antisymm (not_lt.mp hle) (hx i), fun heq ↦ by linarith⟩

/-- Distance to the boundary `∂U` vanishes if and only if `x ∈ ∂U` (provided `∂U` is nonempty),
matching the boundary-hitting condition `\mathrm{dist}(X_t, \partial U) = 0`. -/
theorem infDist_frontier_eq_zero_iff (P : Polyhedron d K) (h : (frontier P.carrier).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} :
    Metric.infDist x (frontier P.carrier) = 0 ↔ x ∈ frontier P.carrier :=
  (isClosed_frontier.mem_iff_infDist_zero h).symm

/-- Existence of a global minimizer for a continuous objective `f` on a nonempty compact
polyhedron `U` (Section 1, Equation `\label{eq:optimization_problem}`). -/
theorem exists_isMinOn_carrier (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (hne : P.carrier.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f P.carrier) :
    ∃ x_star ∈ P.carrier, IsMinOn f P.carrier x_star :=
  hcomp.exists_isMinOn hne hf

/-- The Boltzmann partition function `Z_β = ∫_{x ∈ U} exp(-β f(x)) dx` at inverse temperature
`β`. -/
noncomputable def boltzmannPartition (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : ℝ :=
  ∫ x in P.carrier, Real.exp (-β * f x)

/-- Definitional unfolding of `Polyhedron.boltzmannPartition`. -/
theorem boltzmannPartition_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    P.boltzmannPartition f β = ∫ x in P.carrier, Real.exp (-β * f x) := rfl

/-- The constrained Boltzmann density `ρ_β(x) = Z_β⁻¹ 1_U(x) exp(-β f(x))` supported on `U`. -/
noncomputable def boltzmannDensity (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (P.boltzmannPartition f β)⁻¹ * P.carrier.indicator (fun y ↦ Real.exp (-β * f y)) x

/-- Definitional unfolding of `Polyhedron.boltzmannDensity`. -/
theorem boltzmannDensity_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    P.boltzmannDensity f β =
      fun x ↦ (P.boltzmannPartition f β)⁻¹ *
        P.carrier.indicator (fun y ↦ Real.exp (-β * f y)) x := rfl

/-- Pointwise evaluation of `Polyhedron.boltzmannDensity`. -/
@[simp, grind =]
theorem boltzmannDensity_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.boltzmannDensity f β x =
      (P.boltzmannPartition f β)⁻¹ * P.carrier.indicator (fun y ↦ Real.exp (-β * f y)) x := rfl

/-- The Boltzmann partition function `Z_β` is always nonnegative. -/
theorem boltzmannPartition_nonneg (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : 0 ≤ P.boltzmannPartition f β :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- The Boltzmann density `ρ_β(x)` is nonnegative everywhere on `ℝ^d`. -/
theorem boltzmannDensity_nonneg (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.boltzmannDensity f β x :=
  mul_nonneg (inv_nonneg.mpr (P.boltzmannPartition_nonneg f β))
    (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x)

/-- On a compact polyhedron with nonempty strict interior, the Boltzmann integrand
`x ↦ exp(-β f(x))` is integrable on `U` for any continuous `f`. -/
theorem integrableOn_exp_neg_mul (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f P.carrier) (β : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (-β * f x)) P.carrier :=
  (ContinuousOn.rexp (continuousOn_const.mul hf)).integrableOn_compact hcomp

/-- On a compact polyhedron with nonempty strict interior, the Boltzmann partition function `Z_β`
is strictly positive for any continuous `f`. -/
theorem boltzmannPartition_pos (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (hint : P.strictInterior.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f P.carrier) (β : ℝ) : 0 < P.boltzmannPartition f β := by
  rw [boltzmannPartition_def, setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    (P.integrableOn_exp_neg_mul hcomp hf β)]
  have hsupp :
      Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β * f x)) = univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [hsupp, univ_inter]
  exact lt_of_lt_of_le (P.isOpen_strictInterior.measure_pos volume hint)
    (measure_mono P.strictInterior_subset_carrier)

/-- The constrained Boltzmann density `ρ_β` integrates to `1` over `ℝ^d`. -/
theorem integral_boltzmannDensity_eq_one (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (hint : P.strictInterior.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f P.carrier) (β : ℝ) : ∫ x, P.boltzmannDensity f β x = 1 := by
  simp only [boltzmannDensity_apply]
  rw [integral_const_mul, integral_indicator P.measurableSet_carrier, ← boltzmannPartition_def]
  exact inv_mul_cancel₀ (P.boltzmannPartition_pos hcomp hint hf β).ne'

/-! ### Section 2: Logarithmic Barrier, Barrier Hessian, Dikin Ellipsoid, and Dikin Covariance -/

/-- The logarithmic barrier function `J(x) = -∑_{i=1}^K log(b_i - ⟪a_i, x⟫)` of the polyhedron. -/
noncomputable def logBarrier (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ i : Fin K, Real.log (P.slack i x)

/-- Definitional unfolding of `Polyhedron.logBarrier`. -/
theorem logBarrier_def (P : Polyhedron d K) :
    P.logBarrier = fun x ↦ -∑ i : Fin K, Real.log (P.slack i x) := rfl

/-- Pointwise evaluation of `Polyhedron.logBarrier`. -/
@[simp, grind =]
theorem logBarrier_apply (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.logBarrier x = -∑ i : Fin K, Real.log (P.slack i x) := rfl

/-- The gradient `∇J(x) = ∑_{i=1}^K s_i(x)⁻¹ a_i` of the logarithmic barrier on `U°`. -/
noncomputable def logBarrierGrad (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin K, (P.slack i x)⁻¹ • P.a i

/-- Definitional unfolding of `Polyhedron.logBarrierGrad`. -/
theorem logBarrierGrad_def (P : Polyhedron d K) :
    P.logBarrierGrad = fun x ↦ ∑ i : Fin K, (P.slack i x)⁻¹ • P.a i := rfl

/-- Pointwise evaluation of `Polyhedron.logBarrierGrad`. -/
@[simp, grind =]
theorem logBarrierGrad_apply (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.logBarrierGrad x = ∑ i : Fin K, (P.slack i x)⁻¹ • P.a i := rfl

/-- The barrier-penalized relaxation potential `H_λ(x) = f(x) - λ J(x)` from Section 2.2. -/
noncomputable def relaxationPotential (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x - lam * P.logBarrier x

/-- Definitional unfolding of `Polyhedron.relaxationPotential`. -/
theorem relaxationPotential_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    P.relaxationPotential f lam = fun x ↦ f x - lam * P.logBarrier x := rfl

/-- Pointwise evaluation of `Polyhedron.relaxationPotential`. -/
@[simp, grind =]
theorem relaxationPotential_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.relaxationPotential f lam x = f x - lam * P.logBarrier x := rfl

/-- On the strict interior `U°`, the logarithmic barrier `J` has Fréchet derivative
`innerSL ℝ (P.logBarrierGrad x)`. -/
theorem hasFDerivAt_logBarrier (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    HasFDerivAt P.logBarrier (innerSL ℝ (P.logBarrierGrad x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin K, Real.log (P.slack i y))
      (∑ i : Fin K, (P.slack i x)⁻¹ • (-innerSL ℝ (P.a i))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (P.hasFDerivAt_slack i x).log (hx i).ne'
  have hneg : HasFDerivAt P.logBarrier
      (-(∑ i : Fin K, (P.slack i x)⁻¹ • (-innerSL ℝ (P.a i)))) x := hsum.neg
  have hlin : -(∑ i : Fin K, (P.slack i x)⁻¹ • (-innerSL ℝ (P.a i))) =
      innerSL ℝ (P.logBarrierGrad x) := by ext v; simp [logBarrierGrad_apply]
  rwa [hlin] at hneg

/-- On the strict interior `U°`, the logarithmic barrier `J` has gradient `P.logBarrierGrad x`. -/
theorem hasGradientAt_logBarrier (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    HasGradientAt P.logBarrier (P.logBarrierGrad x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (P.hasFDerivAt_logBarrier hx)

/-- On the strict interior `U°`, `gradient P.logBarrier x = P.logBarrierGrad x`. -/
theorem gradient_logBarrier (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    gradient P.logBarrier x = P.logBarrierGrad x :=
  (P.hasGradientAt_logBarrier hx).gradient

/-- The barrier Hessian matrix `H(x) = ∇²J(x) = ∑_{i=1}^K (a_i a_iᵀ) / s_i(x)²`. -/
noncomputable def barrierHessian (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun p q ↦ ∑ i : Fin K, (P.a i p * P.a i q) / (P.slack i x) ^ 2

/-- Definitional unfolding of `Polyhedron.barrierHessian`. -/
theorem barrierHessian_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.barrierHessian x = fun p q ↦ ∑ i : Fin K, (P.a i p * P.a i q) / (P.slack i x) ^ 2 := rfl

/-- Entrywise evaluation of `Polyhedron.barrierHessian`. -/
@[simp, grind =]
theorem barrierHessian_apply (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.barrierHessian x p q = ∑ i : Fin K, (P.a i p * P.a i q) / (P.slack i x) ^ 2 := rfl

/-- Decomposition of the barrier Hessian as a sum of rank-one face matrices
`(1 / s_i(x)²) • a_i a_iᵀ`. -/
theorem barrierHessian_eq_sum_vecMulVec (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.barrierHessian x =
      ∑ i : Fin K, ((1 / (P.slack i x) ^ 2) • Matrix.vecMulVec (P.a i).ofLp (P.a i).ofLp) := by
  ext p q
  simp [barrierHessian_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, div_eq_inv_mul]

/-- The barrier Hessian `H(x)` is symmetric for every `x ∈ ℝ^d`. -/
theorem isSymm_barrierHessian (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.barrierHessian x).IsSymm := by
  ext p q; simp only [transpose_apply, barrierHessian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The barrier Hessian `H(x)` is Hermitian for every `x ∈ ℝ^d`. -/
theorem isHermitian_barrierHessian (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.barrierHessian x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (P.isSymm_barrierHessian x)

/-- Helper identity `(u uᵀ) v = (u · v) u` and `vᵀ (u uᵀ) v = (u · v)²`. -/
private theorem dotProduct_vecMulVec_self (u v : Fin d → ℝ) :
    dotProduct v (Matrix.vecMulVec u u *ᵥ v) = (dotProduct u v) ^ 2 := by
  have h1 : Matrix.vecMulVec u u *ᵥ v = (dotProduct u v) • u := by
    ext p
    simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm v u, pow_two]

/-- Quadratic form identity for the barrier Hessian on raw coordinate vectors `v : Fin d → ℝ`:
`vᵀ H(x) v = ∑_{i=1}^K (a_i · v)² / s_i(x)²`. -/
theorem quadForm_barrierHessian_vec (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) :
    dotProduct v (P.barrierHessian x *ᵥ v) =
      ∑ i : Fin K, (dotProduct (P.a i).ofLp v) ^ 2 / (P.slack i x) ^ 2 := by
  rw [P.barrierHessian_eq_sum_vecMulVec x, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self, one_div,
    inv_mul_eq_div]

/-- Quadratic form identity for the barrier Hessian on `EuclideanSpace ℝ (Fin d)`:
`vᵀ H(x) v = ∑_{i=1}^K ⟪a_i, v⟫² / s_i(x)²`. -/
theorem quadForm_barrierHessian (P : Polyhedron d K) (x v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (P.barrierHessian x *ᵥ v.ofLp) =
      ∑ i : Fin K, ⟪P.a i, v⟫ ^ 2 / (P.slack i x) ^ 2 := by
  rw [P.quadForm_barrierHessian_vec x v.ofLp]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_eq_dotProduct]

/-- The barrier Hessian `H(x)` is positive semidefinite for every `x ∈ ℝ^d`. -/
theorem posSemidef_barrierHessian (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.barrierHessian x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (P.isHermitian_barrierHessian x) fun v ↦ ?_
  rw [star_trivial, P.quadForm_barrierHessian_vec x v]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Fréchet derivative of each entry `(p, q)` of the barrier Hessian `H(x)` on `U°`:
`D(H_{p,q})(x) = ∑_{i=1}^K ((2 a_{i,p} a_{i,q}) / s_i(x)³) ⟪a_i, ·⟫`. -/
theorem hasFDerivAt_barrierHessian_entry (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) (p q : Fin d) :
    HasFDerivAt (fun y ↦ P.barrierHessian y p q)
      (∑ i : Fin K, ((2 * P.a i p * P.a i q) / (P.slack i x) ^ 3) • innerSL ℝ (P.a i)) x := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hs : P.slack i x ≠ 0 := (hx i).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹)
      (-(2 * P.slack i x ^ 1) / (P.slack i x ^ 2) ^ 2) (P.slack i x) :=
    (hasDerivAt_pow 2 (P.slack i x)).inv (pow_ne_zero 2 hs)
  have hmul : HasDerivAt (fun t : ℝ ↦ (P.a i p * P.a i q) / t ^ 2)
      ((P.a i p * P.a i q) * (-(2 * P.slack i x ^ 1) / (P.slack i x ^ 2) ^ 2)) (P.slack i x) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (P.a i p * P.a i q)
  have hcomp : HasFDerivAt (fun y ↦ (P.a i p * P.a i q) / (P.slack i y) ^ 2)
      (((P.a i p * P.a i q) * (-(2 * P.slack i x ^ 1) / (P.slack i x ^ 2) ^ 2)) •
        (-innerSL ℝ (P.a i))) x :=
    hmul.comp_hasFDerivAt x (P.hasFDerivAt_slack i x)
  have hlin :
      ((P.a i p * P.a i q) * (-(2 * P.slack i x ^ 1) / (P.slack i x ^ 2) ^ 2)) •
        (-innerSL ℝ (P.a i)) =
      ((2 * P.a i p * P.a i q) / (P.slack i x) ^ 3) • innerSL ℝ (P.a i) := by
    ext v; simp only [smul_apply, neg_apply, smul_eq_mul]
    have halg : (P.a i p * P.a i q) * (-(2 * P.slack i x ^ 1) / (P.slack i x ^ 2) ^ 2) =
        -((2 * P.a i p * P.a i q) / P.slack i x ^ 3) := by field_simp [hs]
    rw [halg]; ring
  rwa [hlin] at hcomp

/-- Each entry `(p, q)` of the barrier Hessian `H` is differentiable at every `x ∈ U°`. -/
theorem differentiableAt_barrierHessian_entry (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) (p q : Fin d) :
    DifferentiableAt ℝ (fun y ↦ P.barrierHessian y p q) x :=
  (P.hasFDerivAt_barrierHessian_entry hx p q).differentiableAt

/-- Coordinate partial derivative of `H_{p,q}(x)` along the `j`-th standard basis vector
`EuclideanSpace.single j 1`:
`∂_j H_{p,q}(x) = 2 ∑_{i=1}^K (a_{i,p} a_{i,q} a_{i,j}) / s_i(x)³`. -/
theorem fderiv_barrierHessian_entry_single (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) (p q j : Fin d) :
    fderiv ℝ (fun y ↦ P.barrierHessian y p q) x (EuclideanSpace.single j 1) =
      2 * ∑ i : Fin K, (P.a i p * P.a i q * P.a i j) / (P.slack i x) ^ 3 := by
  rw [(P.hasFDerivAt_barrierHessian_entry hx p q).fderiv]
  simp only [sum_apply, smul_apply, innerSL_apply_apply, inner_eq_dotProduct, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : dotProduct (P.a i).ofLp (EuclideanSpace.single j (1 : ℝ)).ofLp = P.a i j := by
    simp [dotProduct]
  rw [hdot]; ring

/-- One-dimensional directional derivative `HasDerivAt` of `t ↦ H_{p,q}(x + t e_j)` at `t = 0`. -/
theorem hasDerivAt_barrierHessian_entry (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) (p q j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ P.barrierHessian (x + t • EuclideanSpace.single j 1) p q)
      (2 * ∑ i : Fin K, (P.a i p * P.a i q * P.a i j) / (P.slack i x) ^ 3) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)) |>.const_add x
  have hAt : x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = x := by simp
  have hfd : HasFDerivAt (fun y ↦ P.barrierHessian y p q)
      (fderiv ℝ (fun y ↦ P.barrierHessian y p q) x)
      (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) :=
    hAt.symm ▸ (P.differentiableAt_barrierHessian_entry hx p q).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  rwa [P.fderiv_barrierHessian_entry_single hx p q j] at hcomp

/-- The Dikin ellipsoid `E_x = {y ∈ ℝ^d : (y - x)ᵀ H(x) (y - x) ≤ 1}` centered at `x`
(Section 2.1, line 125). -/
def dikinEllipsoid (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | dotProduct (y - x).ofLp (P.barrierHessian x *ᵥ (y - x).ofLp) ≤ 1}

/-- Definitional unfolding of `Polyhedron.dikinEllipsoid`. -/
theorem dikinEllipsoid_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinEllipsoid x =
      {y | dotProduct (y - x).ofLp (P.barrierHessian x *ᵥ (y - x).ofLp) ≤ 1} := rfl

/-- Membership in the Dikin ellipsoid `E_x`. -/
@[simp, grind =]
theorem mem_dikinEllipsoid {P : Polyhedron d K} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ P.dikinEllipsoid x ↔
      dotProduct (y - x).ofLp (P.barrierHessian x *ᵥ (y - x).ofLp) ≤ 1 := Iff.rfl

/-- The center `x` always belongs to its Dikin ellipsoid `E_x`. -/
theorem self_mem_dikinEllipsoid (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ P.dikinEllipsoid x := by simp [mem_dikinEllipsoid]

/-- Fundamental feasibility property of the Dikin ellipsoid: for every interior point `x ∈ U°`,
the Dikin ellipsoid `E_x` is entirely contained in the feasible polyhedron `U`. -/
theorem dikinEllipsoid_subset_carrier (P : Polyhedron d K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    P.dikinEllipsoid x ⊆ P.carrier := by
  intro y hy i
  rw [mem_dikinEllipsoid, P.quadForm_barrierHessian x (y - x)] at hy
  have hle1 : ⟪P.a i, y - x⟫ ^ 2 / (P.slack i x) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin K ↦ ⟪P.a j, y - x⟫ ^ 2 / (P.slack j x) ^ 2)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans hy
  have hs_pos : 0 < P.slack i x := hx i
  have habs : |⟪P.a i, y - x⟫| ≤ P.slack i x := by
    have h1 := sq_le_sq.mp ((div_le_one (sq_pos_of_pos hs_pos)).mp hle1)
    rwa [abs_of_pos hs_pos] at h1
  have hinner : ⟪P.a i, y - x⟫ ≤ P.slack i x := (le_abs_self _).trans habs
  have hsub := P.slack_sub_slack i x y
  linarith

/-- The Dikin covariance (inverse barrier Hessian) matrix `C(x) = [∇²J(x)]⁻¹`
(Section 2.1, Equation `\label{eq:metropolis_proposal_and_barrier_hessian}`). -/
noncomputable def dikinCovariance (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (P.barrierHessian x)⁻¹

/-- Definitional unfolding of `Polyhedron.dikinCovariance`. -/
theorem dikinCovariance_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinCovariance x = (P.barrierHessian x)⁻¹ := rfl

/-- Entrywise evaluation of `Polyhedron.dikinCovariance`. -/
@[simp, grind =]
theorem dikinCovariance_apply (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.dikinCovariance x p q = (P.barrierHessian x)⁻¹ p q := rfl

/-- The Dikin covariance matrix `C(x)` is positive semidefinite for every `x ∈ ℝ^d`. -/
theorem posSemidef_dikinCovariance (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinCovariance x).PosSemidef := (P.posSemidef_barrierHessian x).inv

/-- The Dikin covariance matrix `C(x)` is Hermitian for every `x ∈ ℝ^d`. -/
theorem isHermitian_dikinCovariance (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinCovariance x).IsHermitian := (P.posSemidef_dikinCovariance x).isHermitian

/-- The Dikin covariance matrix `C(x)` is symmetric for every `x ∈ ℝ^d`. -/
theorem isSymm_dikinCovariance (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinCovariance x).IsSymm :=
  isHermitian_iff_isSymm.mp (P.isHermitian_dikinCovariance x)

/-- The symmetric positive semidefinite matrix square root `C(x)^{1/2}` defined via the continuous
functional calculus. -/
noncomputable def dikinSqrt (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (P.dikinCovariance x)

/-- Definitional unfolding of `Polyhedron.dikinSqrt`. -/
theorem dikinSqrt_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinSqrt x = CFC.sqrt (P.dikinCovariance x) := rfl

/-- The matrix square root `C(x)^{1/2}` is positive semidefinite for every `x ∈ ℝ^d`. -/
theorem posSemidef_dikinSqrt (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinSqrt x).PosSemidef := (CFC.sqrt_nonneg (P.dikinCovariance x)).posSemidef

/-- The matrix square root `C(x)^{1/2}` is symmetric for every `x ∈ ℝ^d`. -/
theorem isSymm_dikinSqrt (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinSqrt x).IsSymm :=
  isHermitian_iff_isSymm.mp (P.posSemidef_dikinSqrt x).isHermitian

/-- Squaring `C(x)^{1/2}` recovers the Dikin covariance `C(x)`:
`C(x)^{1/2} C(x)^{1/2} = C(x)`. -/
@[simp]
theorem dikinSqrt_mul_self (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinSqrt x * P.dikinSqrt x = P.dikinCovariance x :=
  CFC.sqrt_mul_sqrt_self (P.dikinCovariance x)
    (ha := (P.posSemidef_dikinCovariance x).nonneg)

/-- The closed-form Dikin matrix divergence vector
`∇ · C(x) = -2 C(x) ∑_{i=1}^K ((a_iᵀ C(x) a_i) / s_i(x)³) a_i` (Section 3.1, line 179). -/
noncomputable def dikinDivergence (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((-2 : ℝ) • (P.dikinCovariance x *ᵥ
    ∑ i : Fin K,
      ((dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)) /
        (P.slack i x) ^ 3) • (P.a i).ofLp))

/-- Definitional unfolding of `Polyhedron.dikinDivergence`. -/
theorem dikinDivergence_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinDivergence x =
      WithLp.toLp 2 ((-2 : ℝ) • (P.dikinCovariance x *ᵥ
        ∑ i : Fin K,
          ((dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)) /
            (P.slack i x) ^ 3) • (P.a i).ofLp)) := rfl

/-- Coordinate evaluation of `Polyhedron.dikinDivergence`. -/
@[simp, grind =]
theorem dikinDivergence_apply (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    P.dikinDivergence x p =
      -2 * (P.dikinCovariance x *ᵥ
        ∑ i : Fin K,
          ((dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)) /
            (P.slack i x) ^ 3) • (P.a i).ofLp) p := rfl

/-! ### Section 3: Appendix A Part 1 & Part 2 Bounds and Matrix Divergence Derivative Theorem -/

/-- The maximum slack `s̄_i = sup_{y ∈ U} s_i(y)` on the polyhedron `U`
(Appendix A, Part 1, line 918). -/
noncomputable def maxSlack (P : Polyhedron d K) (i : Fin K) : ℝ :=
  sSup (P.slack i '' P.carrier)

/-- Definitional unfolding of `Polyhedron.maxSlack`. -/
theorem maxSlack_def (P : Polyhedron d K) (i : Fin K) :
    P.maxSlack i = sSup (P.slack i '' P.carrier) := rfl

/-- On a compact polyhedron `U`, the image of `U` under each slack function `s_i` is bounded
above. -/
theorem bddAbove_image_slack_carrier (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (i : Fin K) : BddAbove (P.slack i '' P.carrier) :=
  (hcomp.image (P.continuous_slack i)).bddAbove

/-- For every feasible point `x ∈ U` in a compact polyhedron, `s_i(x) ≤ s̄_i`. -/
theorem slack_le_maxSlack (P : Polyhedron d K) (hcomp : IsCompact P.carrier) (i : Fin K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.carrier) :
    P.slack i x ≤ P.maxSlack i :=
  le_csSup (P.bddAbove_image_slack_carrier hcomp i) (mem_image_of_mem (P.slack i) hx)

/-- On a compact polyhedron with nonempty strict interior `U°`, each maximum slack `s̄_i` is
strictly positive. -/
theorem maxSlack_pos (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (hint : P.strictInterior.Nonempty) (i : Fin K) : 0 < P.maxSlack i := by
  rcases hint with ⟨x₀, hx₀⟩
  exact lt_of_lt_of_le (hx₀ i)
    (P.slack_le_maxSlack hcomp i (P.strictInterior_subset_carrier hx₀))

/-- The uniform barrier Hessian lower bound matrix `H_* = ∑_{i=1}^K (a_i a_iᵀ) / s̄_i²`
(Appendix A, Part 1, line 918). -/
noncomputable def barrierHessianLowerBound (P : Polyhedron d K) : Matrix (Fin d) (Fin d) ℝ :=
  fun p q ↦ ∑ i : Fin K, (P.a i p * P.a i q) / (P.maxSlack i) ^ 2

/-- Definitional unfolding of `Polyhedron.barrierHessianLowerBound`. -/
theorem barrierHessianLowerBound_def (P : Polyhedron d K) :
    P.barrierHessianLowerBound =
      fun p q ↦ ∑ i : Fin K, (P.a i p * P.a i q) / (P.maxSlack i) ^ 2 := rfl

/-- Entrywise evaluation of `Polyhedron.barrierHessianLowerBound`. -/
@[simp, grind =]
theorem barrierHessianLowerBound_apply (P : Polyhedron d K) (p q : Fin d) :
    P.barrierHessianLowerBound p q =
      ∑ i : Fin K, (P.a i p * P.a i q) / (P.maxSlack i) ^ 2 := rfl

/-- Decomposition of `H_*` as a sum of rank-one face matrices `(1 / s̄_i²) • a_i a_iᵀ`. -/
theorem barrierHessianLowerBound_eq_sum_vecMulVec (P : Polyhedron d K) :
    P.barrierHessianLowerBound =
      ∑ i : Fin K, ((1 / (P.maxSlack i) ^ 2) • Matrix.vecMulVec (P.a i).ofLp (P.a i).ofLp) := by
  ext p q
  simp [barrierHessianLowerBound_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, div_eq_inv_mul]

/-- The lower bound matrix `H_*` is symmetric. -/
theorem isSymm_barrierHessianLowerBound (P : Polyhedron d K) :
    P.barrierHessianLowerBound.IsSymm := by
  ext p q; simp only [transpose_apply, barrierHessianLowerBound_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The lower bound matrix `H_*` is Hermitian. -/
theorem isHermitian_barrierHessianLowerBound (P : Polyhedron d K) :
    P.barrierHessianLowerBound.IsHermitian :=
  isHermitian_iff_isSymm.mpr P.isSymm_barrierHessianLowerBound

/-- Quadratic form identity for `H_*` on coordinate vectors `v : Fin d → ℝ`:
`vᵀ H_* v = ∑_{i=1}^K (a_i · v)² / s̄_i²`. -/
theorem quadForm_barrierHessianLowerBound_vec (P : Polyhedron d K) (v : Fin d → ℝ) :
    dotProduct v (P.barrierHessianLowerBound *ᵥ v) =
      ∑ i : Fin K, (dotProduct (P.a i).ofLp v) ^ 2 / (P.maxSlack i) ^ 2 := by
  rw [P.barrierHessianLowerBound_eq_sum_vecMulVec, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self, one_div,
    inv_mul_eq_div]

/-- Quadratic form identity for `H_*` on `EuclideanSpace ℝ (Fin d)`:
`vᵀ H_* v = ∑_{i=1}^K ⟪a_i, v⟫² / s̄_i²`. -/
theorem quadForm_barrierHessianLowerBound (P : Polyhedron d K) (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (P.barrierHessianLowerBound *ᵥ v.ofLp) =
      ∑ i : Fin K, ⟪P.a i, v⟫ ^ 2 / (P.maxSlack i) ^ 2 := by
  rw [P.quadForm_barrierHessianLowerBound_vec v.ofLp]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_eq_dotProduct]

/-- The lower bound matrix `H_*` is positive semidefinite. -/
theorem posSemidef_barrierHessianLowerBound (P : Polyhedron d K) :
    P.barrierHessianLowerBound.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg P.isHermitian_barrierHessianLowerBound fun v ↦ ?_
  rw [star_trivial, P.quadForm_barrierHessianLowerBound_vec v]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On the strict interior `U°` of a compact polyhedron, `H(x) ≽ H_*` in the Loewner order
(Appendix A, Part 1, line 918). -/
theorem posSemidef_barrierHessian_sub_lowerBound (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    (P.barrierHessian x - P.barrierHessianLowerBound).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((P.isHermitian_barrierHessian x).sub P.isHermitian_barrierHessianLowerBound) fun v ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, P.quadForm_barrierHessian_vec x v,
    P.quadForm_barrierHessianLowerBound_vec v]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hx i))
    (pow_le_pow_left₀ (hx i).le
      (P.slack_le_maxSlack hcomp i (P.strictInterior_subset_carrier hx)) 2)

/-- When `U` is compact with nonempty strict interior `U°`, the uniform lower bound matrix `H_*`
is strictly positive definite (`H_* ≻ 0`, Appendix A, Part 1, line 920). -/
theorem posDef_barrierHessianLowerBound (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (hint : P.strictInterior.Nonempty) :
    P.barrierHessianLowerBound.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos P.isHermitian_barrierHessianLowerBound fun v hv ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ dotProduct v (P.barrierHessianLowerBound *ᵥ v) := by
    simpa using P.posSemidef_barrierHessianLowerBound.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hsum_zero : ∑ i : Fin K, (dotProduct (P.a i).ofLp v) ^ 2 / (P.maxSlack i) ^ 2 = 0 := by
    rw [← P.quadForm_barrierHessianLowerBound_vec v, ← hzero]
  have hterm_zero : ∀ i : Fin K, (dotProduct (P.a i).ofLp v) ^ 2 / (P.maxSlack i) ^ 2 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsum_zero i (Finset.mem_univ i)
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun hw ↦ hv (funext fun p ↦ congrFun (congrArg WithLp.ofLp hw) p)
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hinner_zero : ∀ i : Fin K, ⟪P.a i, w⟫ = 0 := fun i ↦ by
    have hm_pos : 0 < P.maxSlack i := P.maxSlack_pos hcomp hint i
    have hsq0 : (dotProduct (P.a i).ofLp v) ^ 2 = 0 :=
      (div_eq_zero_iff.mp (hterm_zero i)).resolve_right (sq_pos_of_pos hm_pos).ne'
    rw [inner_eq_dotProduct]; exact sq_eq_zero_iff.mp hsq0
  rcases hint with ⟨x₀, hx₀⟩
  have hray : ∀ t : ℝ, x₀ + t • w ∈ P.carrier := fun t i ↦ by
    rw [slack_add, inner_smul_right, hinner_zero i, mul_zero, sub_zero]; exact (hx₀ i).le
  rcases hcomp.isBounded.exists_pos_norm_le with ⟨R, hR_pos, hR⟩
  let t : ℝ := (R + ‖x₀‖ + 1) / ‖w‖
  have ht_pos : 0 < t := div_pos (by positivity) hw_norm_pos
  have hnorm_le : ‖x₀ + t • w‖ ≤ R := hR (x₀ + t • w) (hray t)
  have htw : ‖t • w‖ ≤ ‖x₀ + t • w‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • w) x₀
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htw
  have htw_eq : t * ‖w‖ = R + ‖x₀‖ + 1 := div_mul_cancel₀ _ hw_norm_pos.ne'
  linarith

/-- On the strict interior `U°` of a compact polyhedron, the barrier Hessian `H(x)` is strictly
positive definite. -/
theorem posDef_barrierHessian (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    (P.barrierHessian x).PosDef := by
  simpa using (P.posDef_barrierHessianLowerBound hcomp ⟨x, hx⟩).add_posSemidef
    (P.posSemidef_barrierHessian_sub_lowerBound hcomp hx)

/-- On the strict interior `U°` of a compact polyhedron, `H(x)` is invertible (`IsUnit`). -/
theorem isUnit_barrierHessian (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    IsUnit (P.barrierHessian x) := (P.posDef_barrierHessian hcomp hx).isUnit

/-- On the strict interior `U°` of a compact polyhedron, `det H(x) > 0`. -/
theorem det_barrierHessian_pos (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    0 < (P.barrierHessian x).det := (P.posDef_barrierHessian hcomp hx).det_pos

/-- Right inverse identity `H(x) C(x) = I` on `U°` for a compact polyhedron. -/
theorem barrierHessian_mul_dikinCovariance (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    P.barrierHessian x * P.dikinCovariance x = 1 :=
  mul_nonsing_inv (P.barrierHessian x)
    ((isUnit_iff_isUnit_det _).mp (P.isUnit_barrierHessian hcomp hx))

/-- Left inverse identity `C(x) H(x) = I` on `U°` for a compact polyhedron. -/
theorem dikinCovariance_mul_barrierHessian (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    P.dikinCovariance x * P.barrierHessian x = 1 :=
  nonsing_inv_mul (P.barrierHessian x)
    ((isUnit_iff_isUnit_det _).mp (P.isUnit_barrierHessian hcomp hx))

/-- On the strict interior `U°` of a compact polyhedron, the Dikin covariance `C(x) = H(x)⁻¹` is
strictly positive definite. -/
theorem posDef_dikinCovariance (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    (P.dikinCovariance x).PosDef := (P.posDef_barrierHessian hcomp hx).inv

/-- Loewner order upper bound `C(x) ≼ H_*⁻¹` on `U°` for a compact polyhedron
(Appendix A, Part 1, line 920). -/
theorem posSemidef_inv_lowerBound_sub_dikinCovariance (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    (P.barrierHessianLowerBound⁻¹ - P.dikinCovariance x).PosSemidef := by
  have hA : P.barrierHessianLowerBound.PosDef :=
    P.posDef_barrierHessianLowerBound hcomp ⟨x, hx⟩
  have hB : (P.barrierHessian x).PosDef := P.posDef_barrierHessian hcomp hx
  have hBA : (P.barrierHessian x - P.barrierHessianLowerBound).PosSemidef :=
    P.posSemidef_barrierHessian_sub_lowerBound hcomp hx
  let _ : Invertible P.barrierHessianLowerBound := hA.isUnit.invertible
  let _ : Invertible P.barrierHessianLowerBound⁻¹ := hA.inv.isUnit.invertible
  let _ : Invertible (P.barrierHessian x) := hB.isUnit.invertible
  have hblock :
      (fromBlocks (P.barrierHessian x) (1 : Matrix (Fin d) (Fin d) ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)ᴴ P.barrierHessianLowerBound⁻¹).PosSemidef := by
    rw [PosDef.fromBlocks₂₂ (P.barrierHessian x) (1 : Matrix (Fin d) (Fin d) ℝ) hA.inv]
    simpa [Matrix.inv_inv_of_invertible P.barrierHessianLowerBound] using hBA
  rw [PosDef.fromBlocks₁₁ (1 : Matrix (Fin d) (Fin d) ℝ) P.barrierHessianLowerBound⁻¹ hB] at hblock
  simpa [dikinCovariance_def] using hblock

/-- Explicit uniform upper bound constant `M = 1 + ∑_{p,q} |(H_*⁻¹)_{p,q}|` on the Dikin
covariance matrix `C(x)` over `U°` (Appendix A, Part 1, line 920). -/
noncomputable def covarianceUpperBound (P : Polyhedron d K) : ℝ :=
  1 + ∑ p : Fin d, ∑ q : Fin d, |P.barrierHessianLowerBound⁻¹ p q|

/-- Definitional unfolding of `Polyhedron.covarianceUpperBound`. -/
theorem covarianceUpperBound_def (P : Polyhedron d K) :
    P.covarianceUpperBound =
      1 + ∑ p : Fin d, ∑ q : Fin d, |P.barrierHessianLowerBound⁻¹ p q| := rfl

/-- The covariance upper bound constant `M` is strictly positive. -/
theorem covarianceUpperBound_pos (P : Polyhedron d K) : 0 < P.covarianceUpperBound := by
  rw [covarianceUpperBound_def]
  have hsum : 0 ≤ ∑ p : Fin d, ∑ q : Fin d, |P.barrierHessianLowerBound⁻¹ p q| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- Uniform quadratic form upper bound `vᵀ C(x) v ≤ M ‖v‖²` for all `x ∈ U°` and `v ∈ ℝ^d`
(Appendix A, Part 1, line 920). -/
theorem quadForm_dikinCovariance_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp (P.dikinCovariance x *ᵥ v.ofLp) ≤ P.covarianceUpperBound * ‖v‖ ^ 2 := by
  have hdiff : 0 ≤ dotProduct v.ofLp
      ((P.barrierHessianLowerBound⁻¹ - P.dikinCovariance x) *ᵥ v.ofLp) := by
    simpa using
      (P.posSemidef_inv_lowerBound_sub_dikinCovariance hcomp hx).dotProduct_mulVec_nonneg v.ofLp
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
  have hcoord : ∀ p : Fin d, |v p| ≤ ‖v‖ := fun p ↦ by
    have hsq : (v p) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ (v i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ p)
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg v)] at habs
  have hH : dotProduct v.ofLp (P.barrierHessianLowerBound⁻¹ *ᵥ v.ofLp) ≤
      (∑ p : Fin d, ∑ q : Fin d, |P.barrierHessianLowerBound⁻¹ p q|) * ‖v‖ ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
    calc
      v p * (P.barrierHessianLowerBound⁻¹ p q * v q)
        ≤ |v p * (P.barrierHessianLowerBound⁻¹ p q * v q)| := le_abs_self _
      _ = |P.barrierHessianLowerBound⁻¹ p q| * (|v p| * |v q|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |P.barrierHessianLowerBound⁻¹ p q| * (‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoord p) (hcoord q) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |P.barrierHessianLowerBound⁻¹ p q| * ‖v‖ ^ 2 := by ring
  have hM : (∑ p : Fin d, ∑ q : Fin d, |P.barrierHessianLowerBound⁻¹ p q|) * ‖v‖ ^ 2 ≤
      P.covarianceUpperBound * ‖v‖ ^ 2 := by
    rw [covarianceUpperBound_def]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact hdiff.trans (hH.trans hM)

/-- Loewner order bound `C(x) ≼ M I` on `U°` for a compact polyhedron
(Appendix A, Part 1, line 920). -/
theorem posSemidef_covarianceUpperBound_sub_dikinCovariance (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    (P.covarianceUpperBound • (1 : Matrix (Fin d) (Fin d) ℝ) -
      P.dikinCovariance x).PosSemidef := by
  have h1 : (P.covarianceUpperBound • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext p q; simp [Matrix.one_apply, eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (h1.sub (P.isHermitian_dikinCovariance x)) fun v ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hnorm : dotProduct v v = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, w, pow_two]
  rw [hnorm]
  exact P.quadForm_dikinCovariance_le hcomp hx w

/-- Each single-face rank-one term `(a_i a_iᵀ) / s_i(x)²` is dominated by `H(x)` in the Loewner
order: `H(x) - (1 / s_i(x)²) a_i a_iᵀ ≽ 0` (Appendix A, Part 1, line 922). -/
theorem posSemidef_barrierHessian_sub_single_face (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    (P.barrierHessian x -
      (1 / (P.slack i x) ^ 2) • Matrix.vecMulVec (P.a i).ofLp (P.a i).ofLp).PosSemidef := by
  have hsymm :
      ((1 / (P.slack i x) ^ 2) • Matrix.vecMulVec (P.a i).ofLp (P.a i).ofLp).IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext p q; simp [Matrix.vecMulVec_apply, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((P.isHermitian_barrierHessian x).sub hsymm) fun v ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, P.quadForm_barrierHessian_vec x v,
    smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self, one_div,
    inv_mul_eq_div]
  exact Finset.single_le_sum (f := fun j : Fin K ↦ (dotProduct (P.a j).ofLp v) ^ 2 /
      (P.slack j x) ^ 2)
    (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)

/-- Fundamental face quadratic form bound `a_iᵀ C(x) a_i ≤ s_i(x)²` on `U°`
(Appendix A, Part 1, line 928). -/
theorem quadForm_dikinCovariance_le_slack_sq (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K) :
    dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) ≤ (P.slack i x) ^ 2 := by
  let w : Fin d → ℝ := P.dikinCovariance x *ᵥ (P.a i).ofLp
  have hHw : P.barrierHessian x *ᵥ w = (P.a i).ofLp := by
    dsimp [w]; rw [mulVec_mulVec, P.barrierHessian_mul_dikinCovariance hcomp hx, one_mulVec]
  have hquad : dotProduct w (P.barrierHessian x *ᵥ w) = dotProduct (P.a i).ofLp w := by
    rw [hHw, dotProduct_comm]
  have hle : (dotProduct (P.a i).ofLp w) ^ 2 / (P.slack i x) ^ 2 ≤
      dotProduct w (P.barrierHessian x *ᵥ w) := by
    rw [P.quadForm_barrierHessian_vec x w]
    exact Finset.single_le_sum
      (f := fun j : Fin K ↦ (dotProduct (P.a j).ofLp w) ^ 2 / (P.slack j x) ^ 2)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  rw [hquad] at hle
  have hmul : (dotProduct (P.a i).ofLp w) ^ 2 ≤ dotProduct (P.a i).ofLp w * (P.slack i x) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (hx i))).mp hle
  have hq_nonneg : 0 ≤ dotProduct (P.a i).ofLp w := by
    simpa [w] using (P.posSemidef_dikinCovariance x).dotProduct_mulVec_nonneg (P.a i).ofLp
  nlinarith

/-- Normalized face quadratic form bound `(a_iᵀ C(x) a_i) / s_i(x)² ≤ 1` on `U°`
(Appendix A, Part 1, line 926). -/
theorem quadForm_dikinCovariance_div_slack_sq_le_one (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior)
    (i : Fin K) :
    dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) / (P.slack i x) ^ 2 ≤ 1 :=
  (div_le_one (sq_pos_of_pos (hx i))).mpr (P.quadForm_dikinCovariance_le_slack_sq hcomp hx i)

/-- Cauchy–Schwarz bound in the `C(x)`-inner product:
`|a_iᵀ C(x) a_j| ≤ s_i(x) s_j(x)` for all `x ∈ U°` and `i, j ∈ {1, ..., K}`
(Appendix A, Part 1, line 928). -/
theorem abs_bilinear_dikinCovariance_le_slack_mul_slack (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior)
    (i j : Fin K) :
    |dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp)| ≤
      P.slack i x * P.slack j x := by
  have hcs :=
    (P.posDef_dikinCovariance hcomp hx).star_dotProduct_mulVec_mul_le (P.a i).ofLp (P.a j).ofLp
  simp only [star_trivial] at hcs
  have hi := P.quadForm_dikinCovariance_le_slack_sq hcomp hx i
  have hj := P.quadForm_dikinCovariance_le_slack_sq hcomp hx j
  have hsq : (dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp)) ^ 2 ≤
      (P.slack i x * P.slack j x) ^ 2 := by
    rw [pow_two]
    refine hcs.trans ?_
    calc
      dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) *
          dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp)
        ≤ (P.slack i x) ^ 2 * (P.slack j x) ^ 2 :=
        mul_le_mul hi hj (by
          simpa using (P.posSemidef_dikinCovariance x).dotProduct_mulVec_nonneg (P.a j).ofLp)
          (sq_nonneg _)
      _ = (P.slack i x * P.slack j x) ^ 2 := by ring
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_pos (mul_pos (hx i) (hx j))] at habs

/-- Norm identity `‖C(x)^{1/2} v‖² = vᵀ C(x) v` for every `x, v ∈ ℝ^d`. -/
theorem norm_dikinSqrt_mulVec_sq (P : Polyhedron d K) (x v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (P.dikinSqrt x *ᵥ v.ofLp)‖ ^ 2 =
      dotProduct v.ofLp (P.dikinCovariance x *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : (∑ p : Fin d, ((WithLp.toLp 2 (P.dikinSqrt x *ᵥ v.ofLp)) p) ^ 2) =
      dotProduct (P.dikinSqrt x *ᵥ v.ofLp) (P.dikinSqrt x *ᵥ v.ofLp) := by
    simp [dotProduct, pow_two]
  rw [h1, dotProduct_mulVec, vecMul_mulVec, (P.isSymm_dikinSqrt x).eq, P.dikinSqrt_mul_self x,
    ← dotProduct_mulVec]

/-- Normal diffusion bound `‖C(x)^{1/2} a_i‖ ≤ s_i(x)` on `U°`
(Appendix A, Part 2, line 931). -/
theorem norm_dikinSqrt_mulVec_le_slack (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K) :
    ‖WithLp.toLp 2 (P.dikinSqrt x *ᵥ (P.a i).ofLp)‖ ≤ P.slack i x := by
  have hsq : ‖WithLp.toLp 2 (P.dikinSqrt x *ᵥ (P.a i).ofLp)‖ ^ 2 ≤ (P.slack i x) ^ 2 := by
    rw [P.norm_dikinSqrt_mulVec_sq x (P.a i)]
    exact P.quadForm_dikinCovariance_le_slack_sq hcomp hx i
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (hx i)] at habs

/-- Potential drift bound `|a_iᵀ C(x) g| ≤ s_i(x) √M G` for any vector `g` with `‖g‖ ≤ G`
(Appendix A, Part 2, line 932). -/
theorem abs_inner_dikinCovariance_grad_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K)
    {g : EuclideanSpace ℝ (Fin d)} {G : ℝ} (hG : ‖g‖ ≤ G) :
    |dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ g.ofLp)| ≤
      P.slack i x * Real.sqrt P.covarianceUpperBound * G := by
  have hcs :=
    (P.posDef_dikinCovariance hcomp hx).star_dotProduct_mulVec_mul_le (P.a i).ofLp g.ofLp
  simp only [star_trivial] at hcs
  have hi := P.quadForm_dikinCovariance_le_slack_sq hcomp hx i
  have hg := P.quadForm_dikinCovariance_le hcomp hx g
  have hG_nonneg : 0 ≤ G := (norm_nonneg g).trans hG
  have hg' : dotProduct g.ofLp (P.dikinCovariance x *ᵥ g.ofLp) ≤
      (Real.sqrt P.covarianceUpperBound * G) ^ 2 := by
    calc
      dotProduct g.ofLp (P.dikinCovariance x *ᵥ g.ofLp)
        ≤ P.covarianceUpperBound * ‖g‖ ^ 2 := hg
      _ ≤ P.covarianceUpperBound * G ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hG 2)
          P.covarianceUpperBound_pos.le
      _ = (Real.sqrt P.covarianceUpperBound) ^ 2 * G ^ 2 := by
        rw [Real.sq_sqrt P.covarianceUpperBound_pos.le]
      _ = (Real.sqrt P.covarianceUpperBound * G) ^ 2 := by ring
  have hsq : (dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ g.ofLp)) ^ 2 ≤
      (P.slack i x * Real.sqrt P.covarianceUpperBound * G) ^ 2 := by
    rw [pow_two]
    refine hcs.trans ?_
    calc
      dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) *
          dotProduct g.ofLp (P.dikinCovariance x *ᵥ g.ofLp)
        ≤ (P.slack i x) ^ 2 * (Real.sqrt P.covarianceUpperBound * G) ^ 2 :=
        mul_le_mul hi hg' (by
          simpa using (P.posSemidef_dikinCovariance x).dotProduct_mulVec_nonneg g.ofLp)
          (sq_nonneg _)
      _ = (P.slack i x * Real.sqrt P.covarianceUpperBound * G) ^ 2 := by ring
  have habs := sq_le_sq.mp hsq
  have hrhs_nonneg : 0 ≤ P.slack i x * Real.sqrt P.covarianceUpperBound * G :=
    mul_nonneg (mul_nonneg (hx i).le (Real.sqrt_nonneg _)) hG_nonneg
  rwa [abs_of_nonneg hrhs_nonneg] at habs

/-- Normal projection identity for the Dikin matrix divergence:
`⟪a_i, ∇ · C(x)⟫ = -2 ∑_{j=1}^K ((a_jᵀ C(x) a_j)(a_jᵀ C(x) a_i)) / s_j(x)³`
(Appendix A, Part 2, line 937). -/
theorem inner_dikinDivergence_eq (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    ⟪P.a i, P.dikinDivergence x⟫ =
      -2 * ∑ j : Fin K,
        (dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp) *
          dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)) /
        (P.slack j x) ^ 3 := by
  rw [inner_eq_dotProduct, dikinDivergence_def]
  change dotProduct (P.a i).ofLp ((-2 : ℝ) • (P.dikinCovariance x *ᵥ
    ∑ j : Fin K,
      ((dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp)) /
        (P.slack j x) ^ 3) • (P.a j).ofLp)) = _
  rw [dotProduct_smul, smul_eq_mul, mulVec_sum, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hsymm : dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp) =
      dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      (P.isSymm_dikinCovariance x).eq]
  rw [hsymm]; ring

/-- Normal divergence drift bound `|⟪a_i, ∇ · C(x)⟫| ≤ 2 K s_i(x)` on `U°`
(Appendix A, Part 2, line 941). -/
theorem abs_inner_dikinDivergence_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K) :
    |⟪P.a i, P.dikinDivergence x⟫| ≤ 2 * (K : ℝ) * P.slack i x := by
  rw [P.inner_dikinDivergence_eq x i, abs_mul, abs_neg, abs_of_pos zero_lt_two]
  have hsum :
      |∑ j : Fin K,
        (dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp) *
          dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)) /
        (P.slack j x) ^ 3| ≤
      ∑ _j : Fin K, P.slack i x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hsj_pos : 0 < P.slack j x := hx j
    have hqj_nonneg : 0 ≤ dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp) := by
      simpa using (P.posSemidef_dikinCovariance x).dotProduct_mulVec_nonneg (P.a j).ofLp
    have hqj_le := P.quadForm_dikinCovariance_le_slack_sq hcomp hx j
    have hqji_le := P.abs_bilinear_dikinCovariance_le_slack_mul_slack hcomp hx j i
    rw [abs_div, abs_mul, abs_of_nonneg hqj_nonneg, abs_of_pos (pow_pos hsj_pos 3)]
    refine (div_le_iff₀' (pow_pos hsj_pos 3)).mpr ?_
    calc
      dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a j).ofLp) *
          |dotProduct (P.a j).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp)|
        ≤ (P.slack j x) ^ 2 * (P.slack j x * P.slack i x) :=
        mul_le_mul hqj_le hqji_le (abs_nonneg _) (sq_nonneg _)
      _ = (P.slack j x) ^ 3 * P.slack i x := by ring
  have hconst : (∑ _j : Fin K, P.slack i x) = (K : ℝ) * P.slack i x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Any matrix-valued map with differentiable entries has a differentiable determinant. -/
private theorem differentiableAt_matrix_det
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ p q : Fin d, DifferentiableAt ℝ (fun y ↦ M y p q) x) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) x := by
  have hdet : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • ∏ p : Fin d, M y (σ p) p := by
    ext y; exact det_apply (M y)
  rw [hdet]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    ((HasFDerivAt.finsetProd fun p _ ↦ (hM (σ p) p).hasFDerivAt).differentiableAt).const_smul
      (Equiv.Perm.sign σ)

/-- Each entry `(i, j)` of the Dikin covariance `C(x) = H(x)⁻¹` is differentiable at every interior
point `x ∈ U°` of a compact polyhedron. -/
theorem differentiableAt_dikinCovariance_entry (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ P.dikinCovariance y i j) x := by
  have hinv : (fun y ↦ P.dikinCovariance y i j) =
      fun y ↦ ((P.barrierHessian y).det)⁻¹ * (P.barrierHessian y).adjugate i j := by
    ext y; simp [Matrix.inv_def]
  rw [hinv]
  have hdet : DifferentiableAt ℝ (fun y ↦ (P.barrierHessian y).det) x :=
    differentiableAt_matrix_det fun p q ↦ P.differentiableAt_barrierHessian_entry hx p q
  have hadj : DifferentiableAt ℝ (fun y ↦ (P.barrierHessian y).adjugate i j) x := by
    have hadj_eq : (fun y ↦ (P.barrierHessian y).adjugate i j) =
        fun y ↦ ((P.barrierHessian y).updateRow j (Pi.single i 1)).det := by
      ext y; exact adjugate_apply (P.barrierHessian y) i j
    rw [hadj_eq]
    refine differentiableAt_matrix_det fun p q ↦ ?_
    by_cases hp : p = j
    · subst hp
      have hrow : (fun y ↦ (P.barrierHessian y).updateRow p (Pi.single i 1) p q) =
          fun _ ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) q := by ext y; simp
      rw [hrow]; exact differentiableAt_const _
    · have hrow : (fun y ↦ (P.barrierHessian y).updateRow j (Pi.single i 1) p q) =
          fun y ↦ P.barrierHessian y p q := by
        ext y; exact congrFun (updateRow_ne hp) q
      rw [hrow]; exact P.differentiableAt_barrierHessian_entry hx p q
  exact (hdet.inv (P.det_barrierHessian_pos hcomp hx).ne').mul hadj

/-- Fréchet derivative formula for each entry `(i, j)` of the Dikin covariance `C(x) = H(x)⁻¹`
on `U°`:
`D(C_{i,j})(x)(v) = - ∑_{k,l} C_{i,k}(x) D(H_{k,l})(x)(v) C_{l,j}(x)`. -/
theorem fderiv_dikinCovariance_entry_apply (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ P.dikinCovariance y i j) x v =
      -∑ k : Fin d, ∑ l : Fin d,
        P.dikinCovariance x i k *
          fderiv ℝ (fun y ↦ P.barrierHessian y k l) x v *
          P.dikinCovariance x l j := by
  have hprod_zero : ∀ l : Fin d,
      ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ P.dikinCovariance y i k) x v * P.barrierHessian x k l +
          P.dikinCovariance x i k * fderiv ℝ (fun y ↦ P.barrierHessian y k l) x v) = 0 := by
    intro l
    have hfd_sum : HasFDerivAt
        (fun y ↦ ∑ k : Fin d, P.dikinCovariance y i k * P.barrierHessian y k l)
        (∑ k : Fin d,
          (P.dikinCovariance x i k • fderiv ℝ (fun y ↦ P.barrierHessian y k l) x +
            P.barrierHessian x k l • fderiv ℝ (fun y ↦ P.dikinCovariance y i k) x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        (P.differentiableAt_dikinCovariance_entry hcomp hx i k).hasFDerivAt.fun_mul
          (P.differentiableAt_barrierHessian_entry hx k l).hasFDerivAt
    have hev : (fun y ↦ ∑ k : Fin d, P.dikinCovariance y i k * P.barrierHessian y k l) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i l := by
      filter_upwards [P.isOpen_strictInterior.mem_nhds hx] with y hy
      have hmul := congrFun (congrFun (P.dikinCovariance_mul_barrierHessian hcomp hy) i) l
      simpa [Matrix.mul_apply] using hmul
    have hfd_const : HasFDerivAt
        (fun y ↦ ∑ k : Fin d, P.dikinCovariance y i k * P.barrierHessian y k l) 0 x :=
      (hasFDerivAt_const (𝕜 := ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) i l) x).congr_of_eventuallyEq hev
    have heq := DFunLike.congr_fun (hfd_sum.unique hfd_const) v
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at heq
    rw [← heq]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_l :
      ∑ l : Fin d,
        (∑ k : Fin d,
          (fderiv ℝ (fun y ↦ P.dikinCovariance y i k) x v * P.barrierHessian x k l +
            P.dikinCovariance x i k * fderiv ℝ (fun y ↦ P.barrierHessian y k l) x v)) *
        P.dikinCovariance x l j = 0 := by
    simp only [hprod_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib] at hsum_l
  have hfirst :
      (∑ l : Fin d,
        (∑ k : Fin d, fderiv ℝ (fun y ↦ P.dikinCovariance y i k) x v * P.barrierHessian x k l) *
        P.dikinCovariance x l j) =
      fderiv ℝ (fun y ↦ P.dikinCovariance y i j) x v := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hHC : ∀ k : Fin d,
        ∑ l : Fin d, P.barrierHessian x k l * P.dikinCovariance x l j =
          (1 : Matrix (Fin d) (Fin d) ℝ) k j := fun k ↦ by
      have hmul := congrFun (congrFun (P.barrierHessian_mul_dikinCovariance hcomp hx) k) j
      simpa [Matrix.mul_apply] using hmul
    simp_rw [← Finset.mul_sum, hHC, Matrix.one_apply]
    simp
  rw [hfirst] at hsum_l
  have hsecond :
      (∑ l : Fin d,
        (∑ k : Fin d, P.dikinCovariance x i k * fderiv ℝ (fun y ↦ P.barrierHessian y k l) x v) *
        P.dikinCovariance x l j) =
      ∑ k : Fin d, ∑ l : Fin d,
        P.dikinCovariance x i k *
          fderiv ℝ (fun y ↦ P.barrierHessian y k l) x v *
          P.dikinCovariance x l j := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hsecond] at hsum_l
  linarith

/-- Matrix divergence derivative theorem: on the strict interior `U°` of a compact polyhedron,
the coordinate divergence `∑_j ∂_j C_{i,j}(x)` equals the closed-form vector
`(∇ · C(x))_i = P.dikinDivergence x i` (Section 2.2 line 153 and Section 3.1 line 179). -/
theorem sum_fderiv_dikinCovariance_eq_dikinDivergence (P : Polyhedron d K)
    (hcomp : IsCompact P.carrier) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior)
    (i : Fin d) :
    ∑ j : Fin d, fderiv ℝ (fun y ↦ P.dikinCovariance y i j) x (EuclideanSpace.single j 1) =
      P.dikinDivergence x i := by
  have h1 : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ P.dikinCovariance y i j) x (EuclideanSpace.single j 1) =
      ∑ k : Fin d, -2 * P.dikinCovariance x i k *
        ∑ m : Fin K,
          ((∑ l : Fin d, (P.a m).ofLp l * (P.dikinCovariance x l j * (P.a m).ofLp j)) /
            (P.slack m x) ^ 3) * (P.a m).ofLp k := fun j ↦ by
    rw [P.fderiv_dikinCovariance_entry_apply hcomp hx i j (EuclideanSpace.single j 1),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [P.fderiv_barrierHessian_entry_single hx k _ j]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm, dikinDivergence_apply]
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fokker–Planck stationary zero-flux identity on `U°`:
`∑_j ∂_j (C_{i,j}(x) exp(-β f(x))) = ((∇ · C(x))_i - β (C(x) ∇f(x))_i) exp(-β f(x))`
(Section 2.2 Equation `\label{eq:alternative_riemannian_langevin}`, Section 3.1, and Remark 1). -/
theorem sum_fderiv_dikinCovariance_mul_exp_eq (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : DifferentiableAt ℝ f x) (β : ℝ) (i : Fin d) :
    ∑ j : Fin d,
        fderiv ℝ (fun y ↦ P.dikinCovariance y i j * Real.exp (-β * f y)) x
          (EuclideanSpace.single j 1) =
      (P.dikinDivergence x i - β * (P.dikinCovariance x *ᵥ (gradient f x).ofLp) i) *
        Real.exp (-β * f x) := by
  have hexp : HasFDerivAt (fun y ↦ Real.exp (-β * f y))
      (Real.exp (-β * f x) • ((-β) • fderiv ℝ f x)) x :=
    (hf.hasFDerivAt.const_smul (-β)).exp
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ P.dikinCovariance y i j * Real.exp (-β * f y)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ P.dikinCovariance y i j) x (EuclideanSpace.single j 1) *
        Real.exp (-β * f x) -
      β * (P.dikinCovariance x i j * (gradient f x).ofLp j) * Real.exp (-β * f x) := by
    intro j
    have hC := (P.differentiableAt_dikinCovariance_entry hcomp hx i j).hasFDerivAt
    rw [(hC.fun_mul hexp).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left, inner_eq_dotProduct]
    have hdot : dotProduct (gradient f x).ofLp (EuclideanSpace.single j (1 : ℝ)).ofLp =
        (gradient f x).ofLp j := by simp [dotProduct]
    rw [hdot]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    P.sum_fderiv_dikinCovariance_eq_dikinDivergence hcomp hx i, ← Finset.mul_sum]
  simp only [mulVec, dotProduct]
  ring

end Polyhedron

/-! ### Section 4: Concrete Axis-Aligned Box Polyhedron Instance -/

/-- Helper mapping a face index `k : Fin (2 * d)` of the `d`-dimensional box polyhedron to its
coordinate axis `k % d : Fin d`. -/
def boxCoord {d : ℕ} (k : Fin (2 * d)) : Fin d :=
  ⟨k.val % d, Nat.mod_lt k.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.isLt))⟩

/-- The `d`-dimensional axis-aligned box polyhedron
`U = {x ∈ ℝ^d : -b_i ≤ x_i ≤ b_i, i = 1, ..., d}` represented by `K = 2d` half-space constraints
(Section 4.1, lines 284–291). -/
noncomputable def boxPolyhedron {d : ℕ} (b : Fin d → ℝ) : Polyhedron d (2 * d) where
  a k := if k.val < d then EuclideanSpace.single (boxCoord k) (1 : ℝ)
    else -EuclideanSpace.single (boxCoord k) (1 : ℝ)
  b k := b (boxCoord k)

/-- Definitional unfolding of `boxPolyhedron`. -/
theorem boxPolyhedron_def {d : ℕ} (b : Fin d → ℝ) :
    boxPolyhedron b =
      { a := fun k ↦ if k.val < d then EuclideanSpace.single (boxCoord k) (1 : ℝ)
          else -EuclideanSpace.single (boxCoord k) (1 : ℝ)
        b := fun k ↦ b (boxCoord k) } := rfl

/-- Slack evaluation for a face `k : Fin (2 * d)` of `boxPolyhedron b`:
`s_k(x) = b_{k % d} - x_{k % d}` for `k < d`, and `s_k(x) = b_{k % d} + x_{k % d}` for `k ≥ d`. -/
theorem boxPolyhedron_slack_apply {d : ℕ} (b : Fin d → ℝ) (k : Fin (2 * d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (boxPolyhedron b).slack k x =
      if k.val < d then b (boxCoord k) - x (boxCoord k) else b (boxCoord k) + x (boxCoord k) := by
  simp only [Polyhedron.slack_apply, boxPolyhedron]
  split_ifs with h
  · simp [Polyhedron.inner_eq_dotProduct, dotProduct]
  · simp [Polyhedron.inner_eq_dotProduct, dotProduct, sub_neg_eq_add]

/-- Membership in `(boxPolyhedron b).carrier` holds if and only if `-b_i ≤ x_i ≤ b_i` for all
coordinates `i : Fin d`. -/
theorem mem_boxPolyhedron_carrier_iff {d : ℕ} (b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (boxPolyhedron b).carrier ↔ ∀ i : Fin d, -b i ≤ x i ∧ x i ≤ b i := by
  simp only [Polyhedron.mem_carrier, boxPolyhedron_slack_apply]
  constructor
  · intro hx i
    let k₁ : Fin (2 * d) := ⟨i.val, by omega⟩
    let k₂ : Fin (2 * d) := ⟨d + i.val, by omega⟩
    have hk₁ : k₁.val < d := i.isLt
    have hk₂ : ¬ k₂.val < d := by dsimp [k₂]; omega
    have hc₁ : boxCoord k₁ = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hc₂ : boxCoord k₂ = i := by
      apply Fin.ext; dsimp [boxCoord, k₂]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    have h1 := hx k₁; have h2 := hx k₂
    simp only [hk₁, ↓reduceIte, hc₁] at h1; simp only [hk₂, ↓reduceIte, hc₂] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hx k; rcases hx (boxCoord k) with ⟨hlo, hhi⟩; split_ifs <;> linarith

/-- Membership in `(boxPolyhedron b).strictInterior` holds if and only if `-b_i < x_i < b_i` for
all coordinates `i : Fin d`. -/
theorem mem_boxPolyhedron_strictInterior_iff {d : ℕ} (b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (boxPolyhedron b).strictInterior ↔ ∀ i : Fin d, -b i < x i ∧ x i < b i := by
  simp only [Polyhedron.mem_strictInterior, boxPolyhedron_slack_apply]
  constructor
  · intro hx i
    let k₁ : Fin (2 * d) := ⟨i.val, by omega⟩
    let k₂ : Fin (2 * d) := ⟨d + i.val, by omega⟩
    have hk₁ : k₁.val < d := i.isLt
    have hk₂ : ¬ k₂.val < d := by dsimp [k₂]; omega
    have hc₁ : boxCoord k₁ = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hc₂ : boxCoord k₂ = i := by
      apply Fin.ext; dsimp [boxCoord, k₂]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    have h1 := hx k₁; have h2 := hx k₂
    simp only [hk₁, ↓reduceIte, hc₁] at h1; simp only [hk₂, ↓reduceIte, hc₂] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hx k; rcases hx (boxCoord k) with ⟨hlo, hhi⟩; split_ifs <;> linarith

/-- When all half-widths `b_i` are strictly positive, the origin `0` belongs to the strict interior
of `boxPolyhedron b`. -/
theorem zero_mem_boxPolyhedron_strictInterior {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ i : Fin d, 0 < b i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ (boxPolyhedron b).strictInterior := by
  rw [mem_boxPolyhedron_strictInterior_iff]; intro i; have hi := hb i; simp [hi]

/-- When all half-widths `b_i` are strictly positive, the strict interior of `boxPolyhedron b` is
nonempty. -/
theorem nonempty_boxPolyhedron_strictInterior {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ i : Fin d, 0 < b i) :
    (boxPolyhedron b).strictInterior.Nonempty :=
  ⟨0, zero_mem_boxPolyhedron_strictInterior hb⟩

/-- The axis-aligned box polyhedron `(boxPolyhedron b).carrier` is compact in `ℝ^d`. -/
theorem isCompact_boxPolyhedron_carrier {d : ℕ} (b : Fin d → ℝ) :
    IsCompact (boxPolyhedron b).carrier := by
  refine Metric.isCompact_of_isClosed_isBounded (boxPolyhedron b).isClosed_carrier ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ i : Fin d, (b i) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mem_boxPolyhedron_carrier_iff] at hx
  rcases hx i with ⟨hlo, hhi⟩
  rw [Real.norm_eq_abs, sq_abs]
  have habs : |x i| ≤ |b i| := abs_le.mpr ⟨(neg_le_neg (le_abs_self (b i))).trans hlo,
    hhi.trans (le_abs_self (b i))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

end Papers.arxiv_2510_04582
