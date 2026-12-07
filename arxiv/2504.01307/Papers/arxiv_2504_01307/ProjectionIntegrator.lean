module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2504_01307.DiscreteVariationalDerivative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Semi-Analytical Multiple Invariants-Preserving Projection Integrators

This module formalizes the multiple invariants-preserving projection framework for conservative
partial differential equations under standard Lean axioms. Given `n` conserved functionals
`H_1, ..., H_n` on a real inner product space `F` (such as the smooth `2l`-periodic profile space
`SmoothPeriodic l ⊂ L²([-l, l])` without requiring norm-completeness of `F`), we construct the
joint invariant level set, the continuous and discrete tangent spaces associated with discrete
variational derivatives, and the continuous orthogonal projection operator `discreteTangentProj`
onto the discrete tangent space.

Building on this geometric structure, we formalize the discrete-tangent multi-invariant
conservation criterion, the predictor–projection semi-analytical integrator, the `s`-stage
Runge–Kutta and projection Runge–Kutta integrators, the preservation of `p`-th order local
accuracy under discrete-tangent orthogonal projection, and a complete mathematical analysis of
time-symmetry for projected one-step flows.

## Main declarations

* `invariantLevelSet`, `continuousGradientSpan`, `continuousTangentSpace`: joint level set of `n`
  invariants and its continuous gradient span and orthogonal tangent space.
* `discreteGradientSpan`, `discreteTangentSpace`: span `Y(v, w)` of `n` discrete variational
  derivatives and discrete tangent space `T_{(v, w)} M`, with orthogonal-complement equivalence,
  diagonal consistency, and symmetry under `IsSymmetricDVD`.
* `invariants_eq_of_sub_mem_discreteTangentSpace`, `invariants_eq_of_div_mem_discreteTangentSpace`,
  `invariants_eq_initial_of_div_mem_discreteTangentSpace`: single- and multi-step conservation of
  all `n` invariants whenever the discrete time difference lies in `T_{(u^{k+1}, u^k)} M`.
* `discreteTangentProj`: continuous orthogonal projection operator `𝓟(v, w) : F →L[ℝ] F` onto
  `T_{(v, w)} M` on any real inner product space `F`, with `id - 𝓟(v, w)` equal to the orthogonal
  projection onto `Y(v, w)` and explicit orthonormal-basis and Gram–Schmidt expansion formulas.
* `IsProjectionStep`: semi-analytical projection integrator
  `u^{k+1} = u^k + 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)` and exact conservation of all `n` invariants.
* `IsSymmetricFlow`, `isProjectionStep_rev_iff`, `IsTwoPointProjectionStep`, `symmetrizedIncrement`,
  and the `SmoothPeriodic Real.pi` counterexample (`transportEnergy`, `transportAVFDVD`,
  `expTransportFlow`, `transportForwardCosStep`): exact residual characterization of
  time-reversibility, sharp repaired two-point symmetric projection integrator, and
  standing-assumption counterexample to un-symmetrized one-endpoint projection symmetry.
* `IsRKStep`, `IsProjectionRKStep`: `s`-stage Runge–Kutta and projection Runge–Kutta integrators,
  equivalence with projected `ButcherTableau.stageOut` and `ButcherTableau.explicitStep`, and exact
  multi-invariant conservation.
* `projectionLocalDefect`, `norm_projectionLocalDefect_le`, `norm_projectionLocalDefect_le_pow`,
  `projectionLocalDefect_isBigO_pow`: sharp `1`-Lipschitz defect contraction and preservation of
  order-`p` local accuracy in quantitative and asymptotic `=O[𝓝 0]` forms.

## Source correspondence

* Section 3 (`\label{sec: DVDI}`, lines 225–245), eq. (11) & Def. 3.1:
  `invariantLevelSet`, `continuousGradientSpan`, `continuousTangentSpace`, `discreteGradientSpan`,
  `discreteTangentSpace`.
* Section 3, Lemma 3.1 (`\label{lem:cons}`, lines 248–267):
  `invariants_eq_of_sub_mem_discreteTangentSpace`, `invariants_eq_of_div_mem_discreteTangentSpace`,
  `invariants_eq_initial_of_div_mem_discreteTangentSpace`.
* Section 3, eqs. (12)–(13) & Remark 3.2 (lines
  268–289): `discreteTangentProj`, `id_sub_discreteTangentProj_eq_starProjection`,
  `discreteTangentProj_eq_sub_sum_orthonormalBasis`,
  `discreteTangentProj_eq_sub_sum_gramSchmidtNormed`, `IsProjectionStep`,
  `IsProjectionStep.invariants_eq`.
* Section 3, Remark 3.3 (lines 290–291): `IsSymmetricFlow`, `isProjectionStep_rev_iff`,
  `IsTwoPointProjectionStep`, `symmetrizedIncrement`, and the periodic transport counterexample on
  `SmoothPeriodic Real.pi`.
* Section 3, Defs. 3.2–3.3 (`\label{RKmetheod}`, lines 293–325):
  `IsRKStep`, `IsProjectionRKStep`, `isProjectionRKStep_iff_stageOut`,
  `isProjectionRKStep_iff_isProjectionStep_explicitStep`, `IsProjectionRKStep.invariants_eq`.
* Section 3, Theorem 3.1 & eqs. (16)–(18) (`\label{proofeq1}`–`\label{proofeq3}`, lines 326–396):
  `projectionLocalDefect`, `projectionLocalDefect_eq_discreteTangentProj`,
  `norm_projectionLocalDefect_le`, `abs_inner_predictor_sub_le`,
  `norm_projectionLocalDefect_le_pow`, `projectionLocalDefect_isBigO_pow`.

## Formalization Notes

* Section 3, Remark 3.3 (arXiv:2504.01307v2, lines 290–291) states without proof that if the
  discrete variational derivatives `δℋ_i / δ(u^{k+1}, u^k)` and the underlying one-step flow `ψ_h`
  are both symmetric (`ψ_{-h} ∘ ψ_h = id`), then `u^{k+1} = u^k + 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)`
  is symmetric as well. Because `ψ_h(u^k) - u^k` evaluates `ψ_h` asymmetrically at `u^k` alone
  while `𝓟(u^{k+1}, u^k)` is symmetric, swapping `(u^k, u^{k+1}, h) ↦ (u^{k+1}, u^k, -h)` leaves a
  generally nonzero residual `𝓟(u^{k+1}, u^k)(ψ_h(u^k) + ψ_{-h}(u^{k+1}) - (u^k + u^{k+1}))`
  (`isProjectionStep_rev_iff`). On `SmoothPeriodic Real.pi` for `u_t = ∂_x u` with quadratic energy
  `ℋ_1[u] = (1/2) ‖u‖²`, symmetric AVF DVD `(u + v) / 2`, and the time-symmetric second-order flow
  `(ψ_h u)(x) = exp(h³) u(x + h)`, the profile `u_0(x) = cos x` at `h = π / 2` admits a unique
  forward projection step `v_1` (`existsUnique_isProjectionStep_expTransportFlow`), yet the reverse
  step from `v_1` with `-π / 2` fails to return to `u_0`
  (`not_isProjectionStep_expTransportFlow_rev`). Time-symmetry holds when `ψ_h` already conserves
  all `ℋ_i` (`isProjectionStep_rev_of_invariants_eq`) or when `ψ_h(u^k) - u^k` is replaced by a
  skew-adjoint two-point increment such as `((ψ_h(u^k) - u^k) + (u^{k+1} - ψ_{-h}(u^{k+1}))) / 2`
  (`isTwoPointProjectionStep_symm_iff`, `isTwoPointProjectionStep_symmetrizedIncrement_symm_iff`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval

namespace Papers.arxiv_2504_01307

/-! ### Multiple invariants, level sets, and continuous / discrete tangent spaces -/

section InvariantLevelSet
variable {F : Type*} {n : ℕ}

/-- Joint invariant level set `M = { u ∈ F | ∀ i, H_i(u) = H_i(u₀) }` determined by `n` real-valued
functionals `H : Fin n → F → ℝ` and an initial state `u₀ : F`. -/
def invariantLevelSet (H : Fin n → F → ℝ) (u₀ : F) : Set F :=
  { u : F | ∀ i : Fin n, H i u = H i u₀ }
/-- Unfolding identity for `invariantLevelSet`. -/
theorem invariantLevelSet_def (H : Fin n → F → ℝ) (u₀ : F) :
    invariantLevelSet H u₀ = { u : F | ∀ i : Fin n, H i u = H i u₀ } := by rfl
/-- Membership characterization for `invariantLevelSet`. -/
@[simp, grind =] theorem mem_invariantLevelSet_iff {H : Fin n → F → ℝ} {u₀ u : F} :
    u ∈ invariantLevelSet H u₀ ↔ ∀ i : Fin n, H i u = H i u₀ := by rfl
/-- Every state `u₀` belongs to its own joint invariant level set. -/
theorem self_mem_invariantLevelSet (H : Fin n → F → ℝ) (u₀ : F) :
    u₀ ∈ invariantLevelSet H u₀ := fun _ ↦ rfl
/-- Any member `u` of `invariantLevelSet H u₀` defines the same invariant level set as `u₀`. -/
theorem invariantLevelSet_eq_of_mem {H : Fin n → F → ℝ} {u₀ u : F}
    (hu : u ∈ invariantLevelSet H u₀) : invariantLevelSet H u = invariantLevelSet H u₀ := by
  ext w; simp only [mem_invariantLevelSet_iff]
  exact ⟨fun hw i ↦ (hw i).trans (hu i), fun hw i ↦ (hw i).trans (hu i).symm⟩

end InvariantLevelSet

section TangentSpaces
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Finite-dimensional subspace spanned by the continuous variational derivatives
`{ δH_1(u), ..., δH_n(u) }` at a state `u : F`. -/
def continuousGradientSpan (δH : Fin n → F → F) (u : F) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ δH i u)
/-- Unfolding identity for `continuousGradientSpan`. -/
theorem continuousGradientSpan_def (δH : Fin n → F → F) (u : F) :
    continuousGradientSpan δH u = Submodule.span ℝ (Set.range fun i : Fin n ↦ δH i u) := by rfl
/-- Each variational derivative `δH i u` lies in `continuousGradientSpan δH u`. -/
theorem apply_mem_continuousGradientSpan (δH : Fin n → F → F) (u : F) (i : Fin n) :
    δH i u ∈ continuousGradientSpan δH u := Submodule.subset_span (Set.mem_range_self i)

/-- Continuous tangent space `T_u M = (span { δH_1(u), ..., δH_n(u) })ᗮ` at `u : F`. -/
noncomputable def continuousTangentSpace (δH : Fin n → F → F) (u : F) : Submodule ℝ F :=
  (continuousGradientSpan δH u)ᗮ
/-- Unfolding identity for `continuousTangentSpace`. -/
theorem continuousTangentSpace_def (δH : Fin n → F → F) (u : F) :
    continuousTangentSpace δH u = (continuousGradientSpan δH u)ᗮ := by rfl
/-- A vector `η` belongs to `continuousTangentSpace δH u` if and only if `⟪δH i u, η⟫ = 0` for all
`i : Fin n`. -/
@[simp, grind =] theorem mem_continuousTangentSpace_iff {δH : Fin n → F → F} {u η : F} :
    η ∈ continuousTangentSpace δH u ↔ ∀ i : Fin n, ⟪δH i u, η⟫_ℝ = 0 := by
  rw [continuousTangentSpace_def, continuousGradientSpan_def, Submodule.mem_orthogonal]
  refine ⟨fun h i ↦ h (δH i u) (Submodule.subset_span (Set.mem_range_self i)), fun h z hz ↦ ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- Subspace `Y(v, w) = span { dvd_1(v, w), ..., dvd_n(v, w) }` spanned by `n` discrete variational
derivatives evaluated at `(v, w)`. -/
def discreteGradientSpan (dvd : Fin n → F → F → F) (v w : F) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ dvd i v w)
/-- Unfolding identity for `discreteGradientSpan`. -/
theorem discreteGradientSpan_def (dvd : Fin n → F → F → F) (v w : F) :
    discreteGradientSpan dvd v w = Submodule.span ℝ (Set.range fun i : Fin n ↦ dvd i v w) := by rfl
/-- Each discrete variational derivative `dvd i v w` belongs to `discreteGradientSpan dvd v w`. -/
theorem apply_mem_discreteGradientSpan (dvd : Fin n → F → F → F) (v w : F) (i : Fin n) :
    dvd i v w ∈ discreteGradientSpan dvd v w := Submodule.subset_span (Set.mem_range_self i)

/-- Discrete tangent space `T_{(v, w)} M = { η ∈ F | ∀ i, ⟪dvd_i(v, w), η⟫ = 0 }` at `(v, w)`. -/
def discreteTangentSpace (dvd : Fin n → F → F → F) (v w : F) : Submodule ℝ F where
  carrier := { η : F | ∀ i : Fin n, ⟪dvd i v w, η⟫_ℝ = 0 }
  add_mem' {x y} hx hy i := by rw [inner_add_right, hx i, hy i, add_zero]
  zero_mem' i := inner_zero_right (dvd i v w)
  smul_mem' c {x} hx i := by rw [real_inner_smul_right, hx i, mul_zero]
/-- Membership characterization for `discreteTangentSpace`: `η` is a discrete tangent vector at
`(v, w)` if and only if `⟪dvd i v w, η⟫ = 0` for every `i : Fin n`. -/
@[simp, grind =] theorem mem_discreteTangentSpace_iff {dvd : Fin n → F → F → F} {v w η : F} :
    η ∈ discreteTangentSpace dvd v w ↔ ∀ i : Fin n, ⟪dvd i v w, η⟫_ℝ = 0 := by rfl

/-- The discrete tangent space `T_{(v, w)} M` coincides with the orthogonal complement of the
discrete gradient span `Y(v, w)`. -/
theorem discreteTangentSpace_eq_orthogonal (dvd : Fin n → F → F → F) (v w : F) :
    discreteTangentSpace dvd v w = (discreteGradientSpan dvd v w)ᗮ := by
  ext η; rw [mem_discreteTangentSpace_iff, discreteGradientSpan_def, Submodule.mem_orthogonal]
  refine ⟨fun h z hz ↦ ?_, fun h i ↦ h (dvd i v w) (Submodule.subset_span (Set.mem_range_self i))⟩
  induction hz using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
/-- On the diagonal `(u, u)`, the discrete gradient span reduces to the continuous gradient span. -/
theorem discreteGradientSpan_diag_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (u : F) : discreteGradientSpan dvd u u = continuousGradientSpan δH u := by
  rw [discreteGradientSpan_def, continuousGradientSpan_def]
  congr 1; ext z; simp only [Set.mem_range, (hdvd _).diag_eq u]
/-- On the diagonal `(u, u)`, the discrete tangent space coincides with `continuousTangentSpace`. -/
theorem discreteTangentSpace_diag_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (u : F) : discreteTangentSpace dvd u u = continuousTangentSpace δH u := by
  rw [discreteTangentSpace_eq_orthogonal, continuousTangentSpace_def,
    discreteGradientSpan_diag_eq hdvd u]
/-- Symmetry of the discrete gradient span `Y(v, w) = Y(w, v)` when every `dvd i` is symmetric. -/
theorem discreteGradientSpan_symm {dvd : Fin n → F → F → F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (v w : F) :
    discreteGradientSpan dvd v w = discreteGradientSpan dvd w v := by
  rw [discreteGradientSpan_def, discreteGradientSpan_def]
  congr 1; ext z; simp only [Set.mem_range, isSymmetricDVD_iff.mp (hsym _) v w]
/-- Symmetry of `T_{(v, w)} M = T_{(w, v)} M` when every `dvd i` is symmetric. -/
theorem discreteTangentSpace_symm {dvd : Fin n → F → F → F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (v w : F) :
    discreteTangentSpace dvd v w = discreteTangentSpace dvd w v := by
  ext η; simp only [mem_discreteTangentSpace_iff, isSymmetricDVD_iff.mp (hsym _) v w]

/-! ### Discrete-tangent conservation criterion for multiple invariants -/

/-- If `uNext - uCurr` belongs to the discrete tangent space `T_{(uNext, uCurr)} M`, then all `n`
functionals `H i` are preserved across the step `uCurr ↦ uNext`. -/
theorem invariants_eq_of_sub_mem_discreteTangentSpace {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {uCurr uNext : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hmem : uNext - uCurr ∈ discreteTangentSpace dvd uNext uCurr) (i : Fin n) :
    H i uNext = H i uCurr := by
  linarith [(hdvd i).sub_eq_inner uNext uCurr, mem_discreteTangentSpace_iff.mp hmem i]
/-- Discrete-tangent multi-invariant conservation criterion in divided-difference form: if `dt ≠ 0`
and `dt⁻¹ • (uNext - uCurr) ∈ T_{(uNext, uCurr)} M`, then `H i uNext = H i uCurr` for every `i`. -/
theorem invariants_eq_of_div_mem_discreteTangentSpace {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {dt : ℝ} {uCurr uNext : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i)) (hdt : dt ≠ 0)
    (hmem : dt⁻¹ • (uNext - uCurr) ∈ discreteTangentSpace dvd uNext uCurr) (i : Fin n) :
    H i uNext = H i uCurr := by
  have hsub : uNext - uCurr ∈ discreteTangentSpace dvd uNext uCurr := by
    rw [← smul_inv_smul₀ hdt (uNext - uCurr)]
    exact (discreteTangentSpace dvd uNext uCurr).smul_mem dt hmem
  exact invariants_eq_of_sub_mem_discreteTangentSpace hdvd hsub i
/-- Multi-step rollout conservation under the discrete-tangent divided-difference condition: along
any sequence `u : ℕ → F` with `dt ≠ 0` and `(u^{k+1} - u^k) / dt ∈ T_{(u^{k+1}, u^k)} M` for all
`k`, all `n` invariants remain equal to their initial values `H i (u 0)`. -/
theorem invariants_eq_initial_of_div_mem_discreteTangentSpace {H : Fin n → F → ℝ}
    {δH : Fin n → F → F} {dvd : Fin n → F → F → F} {dt : ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i)) (hdt : dt ≠ 0)
    (hsteps : ∀ k : ℕ, dt⁻¹ • (u (k + 1) - u k) ∈ discreteTangentSpace dvd (u (k + 1)) (u k))
    (k : ℕ) (i : Fin n) : H i (u k) = H i (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (invariants_eq_of_div_mem_discreteTangentSpace hdvd hdt (hsteps k) i).trans ih
/-- Every iterate `u k` satisfying the discrete-tangent divided-difference condition stays on the
initial joint invariant level set `invariantLevelSet H (u 0)`. -/
theorem mem_invariantLevelSet_of_div_mem_discreteTangentSpace {H : Fin n → F → ℝ}
    {δH : Fin n → F → F} {dvd : Fin n → F → F → F} {dt : ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i)) (hdt : dt ≠ 0)
    (hsteps : ∀ k : ℕ, dt⁻¹ • (u (k + 1) - u k) ∈ discreteTangentSpace dvd (u (k + 1)) (u k))
    (k : ℕ) : u k ∈ invariantLevelSet H (u 0) :=
  mem_invariantLevelSet_iff.mpr
    (invariants_eq_initial_of_div_mem_discreteTangentSpace hdvd hdt hsteps k)

end TangentSpaces

/-! ### Orthogonal projection onto the discrete tangent space -/

section DiscreteTangentProjection
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The discrete gradient span `Y(v, w)` is always finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalDiscreteGradientSpan (dvd : Fin n → F → F → F) (v w : F) :
    FiniteDimensional ℝ (discreteGradientSpan dvd v w) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i : Fin n ↦ dvd i v w)
/-- As a finite-dimensional real normed space, `Y(v, w)` is automatically complete even when the
ambient pre-Hilbert function space `F` (such as `SmoothPeriodic l`) is not complete. -/
instance instCompleteSpaceDiscreteGradientSpan (dvd : Fin n → F → F → F) (v w : F) :
    CompleteSpace (discreteGradientSpan dvd v w) :=
  FiniteDimensional.completeSpace ℝ (discreteGradientSpan dvd v w)
/-- Unconditional existence of orthogonal projection onto `discreteGradientSpan dvd v w` on any
real inner product space `F`. -/
instance instHasOrthogonalProjectionDiscreteGradientSpan (dvd : Fin n → F → F → F) (v w : F) :
    (discreteGradientSpan dvd v w).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (discreteGradientSpan dvd v w)
/-- Unconditional existence of orthogonal projection onto `discreteTangentSpace dvd v w` on any
real inner product space `F`. -/
instance instHasOrthogonalProjectionDiscreteTangentSpace (dvd : Fin n → F → F → F) (v w : F) :
    (discreteTangentSpace dvd v w).HasOrthogonalProjection := by
  rw [discreteTangentSpace_eq_orthogonal]; infer_instance

private theorem starProjection_congr {U V : Submodule ℝ F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by subst h; rfl

/-- Continuous orthogonal projection operator `𝓟(v, w) : F →L[ℝ] F` onto the discrete tangent space
`T_{(v, w)} M`, defined on any real inner product space `F` without requiring `[CompleteSpace F]`.
-/
noncomputable def discreteTangentProj (dvd : Fin n → F → F → F) (v w : F) : F →L[ℝ] F :=
  (discreteTangentSpace dvd v w).starProjection
/-- Unfolding identity for `discreteTangentProj`. -/
theorem discreteTangentProj_def (dvd : Fin n → F → F → F) (v w : F) :
    discreteTangentProj dvd v w = (discreteTangentSpace dvd v w).starProjection := by rfl
/-- `discreteTangentProj dvd v w` agrees with the orthogonal projection onto
`(discreteGradientSpan dvd v w)ᗮ`. -/
theorem discreteTangentProj_eq_orthogonal_starProjection (dvd : Fin n → F → F → F) (v w : F) :
    discreteTangentProj dvd v w = (discreteGradientSpan dvd v w)ᗮ.starProjection :=
  starProjection_congr (discreteTangentSpace_eq_orthogonal dvd v w)
/-- Every projected vector `discreteTangentProj dvd v w z` lies in `discreteTangentSpace dvd v w`.
-/
theorem discreteTangentProj_mem (dvd : Fin n → F → F → F) (v w z : F) :
    discreteTangentProj dvd v w z ∈ discreteTangentSpace dvd v w :=
  Submodule.starProjection_apply_mem (discreteTangentSpace dvd v w) z
/-- Orthogonality of `discreteTangentProj dvd v w z` against each `dvd i v w`. -/
@[simp] theorem inner_dvd_discreteTangentProj_eq_zero (dvd : Fin n → F → F → F) (v w z : F)
    (i : Fin n) : ⟪dvd i v w, discreteTangentProj dvd v w z⟫_ℝ = 0 :=
  mem_discreteTangentSpace_iff.mp (discreteTangentProj_mem dvd v w z) i
/-- `discreteTangentProj dvd v w` fixes `z` if and only if `z ∈ discreteTangentSpace dvd v w`. -/
theorem discreteTangentProj_eq_self_iff {dvd : Fin n → F → F → F} {v w z : F} :
    discreteTangentProj dvd v w z = z ↔ z ∈ discreteTangentSpace dvd v w :=
  Submodule.starProjection_eq_self_iff
/-- Any discrete tangent vector `z ∈ T_{(v, w)} M` is fixed by `discreteTangentProj dvd v w`. -/
theorem discreteTangentProj_eq_self_of_mem {dvd : Fin n → F → F → F} {v w z : F}
    (hz : z ∈ discreteTangentSpace dvd v w) : discreteTangentProj dvd v w z = z :=
  discreteTangentProj_eq_self_iff.mpr hz
/-- Idempotence `𝓟(v, w)(𝓟(v, w) z) = 𝓟(v, w) z`. -/
@[simp, grind =] theorem discreteTangentProj_idem (dvd : Fin n → F → F → F) (v w z : F) :
    discreteTangentProj dvd v w (discreteTangentProj dvd v w z) = discreteTangentProj dvd v w z :=
  discreteTangentProj_eq_self_of_mem (discreteTangentProj_mem dvd v w z)
/-- Self-adjointness of `discreteTangentProj dvd v w` with respect to the inner product on `F`. -/
theorem inner_discreteTangentProj_left_eq_right (dvd : Fin n → F → F → F) (v w x y : F) :
    ⟪discreteTangentProj dvd v w x, y⟫_ℝ = ⟪x, discreteTangentProj dvd v w y⟫_ℝ :=
  Submodule.inner_starProjection_left_eq_right (discreteTangentSpace dvd v w) x y
/-- Norm non-expansiveness `‖𝓟(v, w) z‖ ≤ ‖z‖` of the discrete tangent projection. -/
theorem norm_discreteTangentProj_le (dvd : Fin n → F → F → F) (v w z : F) :
    ‖discreteTangentProj dvd v w z‖ ≤ ‖z‖ :=
  Submodule.norm_starProjection_apply_le (discreteTangentSpace dvd v w) z
/-- Operator norm bound `‖𝓟(v, w)‖ ≤ 1`. -/
theorem opNorm_discreteTangentProj_le (dvd : Fin n → F → F → F) (v w : F) :
    ‖discreteTangentProj dvd v w‖ ≤ 1 :=
  Submodule.starProjection_norm_le (discreteTangentSpace dvd v w)
/-- Complementary projection identity: `I - 𝓟(v, w)` is the orthogonal projection operator onto the
discrete gradient span `Y(v, w)`. -/
theorem id_sub_discreteTangentProj_eq_starProjection (dvd : Fin n → F → F → F) (v w : F) :
    ContinuousLinearMap.id ℝ F - discreteTangentProj dvd v w =
      (discreteGradientSpan dvd v w).starProjection := by
  rw [discreteTangentProj_eq_orthogonal_starProjection, Submodule.starProjection_orthogonal]; abel
/-- Pointwise complementary projection identity `z - 𝓟(v, w) z = proj_{Y(v, w)}(z)`. -/
theorem sub_discreteTangentProj_eq_starProjection (dvd : Fin n → F → F → F) (v w z : F) :
    z - discreteTangentProj dvd v w z = (discreteGradientSpan dvd v w).starProjection z := by
  simpa using DFunLike.congr_fun (id_sub_discreteTangentProj_eq_starProjection dvd v w) z
/-- The residual `z - 𝓟(v, w) z` always belongs to `discreteGradientSpan dvd v w`. -/
theorem sub_discreteTangentProj_mem_discreteGradientSpan (dvd : Fin n → F → F → F) (v w z : F) :
    z - discreteTangentProj dvd v w z ∈ discreteGradientSpan dvd v w := by
  rw [sub_discreteTangentProj_eq_starProjection]
  exact Submodule.starProjection_apply_mem (discreteGradientSpan dvd v w) z
/-- `discreteTangentProj dvd v w z = 0` if and only if `z ∈ discreteGradientSpan dvd v w`. -/
theorem discreteTangentProj_eq_zero_iff {dvd : Fin n → F → F → F} {v w z : F} :
    discreteTangentProj dvd v w z = 0 ↔ z ∈ discreteGradientSpan dvd v w := by
  rw [← sub_eq_self (a := z), sub_discreteTangentProj_eq_starProjection,
    Submodule.starProjection_eq_self_iff]
/-- Expansion of the orthogonal projection onto `Y(v, w)` with respect to any finite orthonormal
basis `b` of `discreteGradientSpan dvd v w`. -/
theorem discreteGradientSpan_starProjection_eq_sum {dvd : Fin n → F → F → F} {v w : F}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (discreteGradientSpan dvd v w)) (z : F) :
    (discreteGradientSpan dvd v w).starProjection z = ∑ i : ι, ⟪z, (b i : F)⟫_ℝ • (b i : F) := by
  rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
  change (discreteGradientSpan dvd v w).subtype (∑ i : ι, ⟪(b i : F), z⟫_ℝ • b i) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, Submodule.subtype_apply, real_inner_comm]
/-- Orthonormal basis formula `𝓟(v, w) z = z - ∑_i ⟪z, w^i⟫ w^i` valid for every orthonormal basis
`b` of `discreteGradientSpan dvd v w` (without assuming linear independence of the `n` generators).
-/
theorem discreteTangentProj_eq_sub_sum_orthonormalBasis {dvd : Fin n → F → F → F} {v w : F}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (discreteGradientSpan dvd v w)) (z : F) :
    discreteTangentProj dvd v w z = z - ∑ i : ι, ⟪z, (b i : F)⟫_ℝ • (b i : F) := by
  rw [← sub_sub_cancel z (discreteTangentProj dvd v w z),
    sub_discreteTangentProj_eq_starProjection, discreteGradientSpan_starProjection_eq_sum b]
/-- Explicit Gram–Schmidt projection formula: when `i ↦ dvd i v w` is linearly independent over
`ℝ`, the normalized Gram–Schmidt vectors `w^i = gramSchmidtNormed ℝ (fun j ↦ dvd j v w) i` satisfy
`𝓟(v, w) z = z - ∑_{i=1}^n ⟪z, w^i⟫ w^i`. -/
theorem discreteTangentProj_eq_sub_sum_gramSchmidtNormed {dvd : Fin n → F → F → F} {v w : F}
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ dvd i v w)) (z : F) :
    discreteTangentProj dvd v w z =
      z - ∑ i : Fin n,
        ⟪z, InnerProductSpace.gramSchmidtNormed ℝ (fun j : Fin n ↦ dvd j v w) i⟫_ℝ •
          InnerProductSpace.gramSchmidtNormed ℝ (fun j : Fin n ↦ dvd j v w) i := by
  let g : Fin n → F := fun j ↦ dvd j v w
  let gs : Fin n → F := InnerProductSpace.gramSchmidtNormed ℝ g
  have hspan : Submodule.span ℝ (Set.range gs) = discreteGradientSpan dvd v w := by
    rw [discreteGradientSpan_def, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt]
  have hmem : ∀ i : Fin n, gs i ∈ discreteGradientSpan dvd v w := fun i ↦
    hspan ▸ Submodule.subset_span (Set.mem_range_self i)
  let gsSub : Fin n → discreteGradientSpan dvd v w := fun i ↦ ⟨gs i, hmem i⟩
  have hon : Orthonormal ℝ gsSub :=
    (InnerProductSpace.gramSchmidtNormed_orthonormal hli).codRestrict
      (discreteGradientSpan dvd v w) hmem
  have htop : (⊤ : Submodule ℝ (discreteGradientSpan dvd v w)) ≤
      Submodule.span ℝ (Set.range gsSub) := by
    rintro ⟨x, hx⟩ -; rw [← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ hy₁ hy₂ ihy₁ ihy₂ =>
      exact Submodule.add_mem _ (ihy₁ (hspan ▸ hy₁)) (ihy₂ (hspan ▸ hy₂))
    | smul c _ hy ihy => exact Submodule.smul_mem _ c (ihy (hspan ▸ hy))
  let b : OrthonormalBasis (Fin n) ℝ (discreteGradientSpan dvd v w) := OrthonormalBasis.mk hon htop
  have hb : ∀ i : Fin n, (b i : F) = gs i := fun i ↦
    congr_arg Subtype.val (congr_fun (OrthonormalBasis.coe_mk hon htop) i)
  rw [discreteTangentProj_eq_sub_sum_orthonormalBasis b z]; simp only [hb, gs, g]
/-- Closed-form single-invariant (`n = 1`) projection formula
`𝓟(v, w) z = z - (⟪dvd 0 v w, z⟫ / ‖dvd 0 v w‖²) • dvd 0 v w`. -/
theorem discreteTangentProj_fin_one (dvd : Fin 1 → F → F → F) (v w z : F) :
    discreteTangentProj dvd v w z =
      z - (⟪dvd 0 v w, z⟫_ℝ / ‖dvd 0 v w‖ ^ 2) • dvd 0 v w := by
  have hspan : discreteGradientSpan dvd v w = (ℝ ∙ dvd 0 v w) := by
    rw [discreteGradientSpan_def]; congr 1; ext x
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact Set.mem_singleton_iff.mpr hi.symm,
      fun hx ↦ ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩⟩
  have hproj : (discreteGradientSpan dvd v w).starProjection z =
      (ℝ ∙ dvd 0 v w).starProjection z := DFunLike.congr_fun (starProjection_congr hspan) z
  rw [← sub_sub_cancel z (discreteTangentProj dvd v w z),
    sub_discreteTangentProj_eq_starProjection, hproj, Submodule.starProjection_singleton]; rfl
/-- Symmetry `𝓟(v, w) = 𝓟(w, v)` whenever all `n` discrete variational derivatives are symmetric. -/
theorem discreteTangentProj_symm {dvd : Fin n → F → F → F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (v w : F) :
    discreteTangentProj dvd v w = discreteTangentProj dvd w v :=
  starProjection_congr (discreteTangentSpace_symm hsym v w)

end DiscreteTangentProjection

/-! ### Semi-analytical multiple invariants-preserving projection integrator -/

section ProjectionIntegrator
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Single step of the semi-analytical projection integrator driven by an underlying one-step map
`ψ : ℝ → F → F`: `u^{k+1} = u^k + 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)`. -/
def IsProjectionStep (dvd : Fin n → F → F → F) (ψ : ℝ → F → F) (h : ℝ) (uCurr uNext : F) : Prop :=
  uNext = uCurr + discreteTangentProj dvd uNext uCurr (ψ h uCurr - uCurr)
/-- Unfolding identity for `IsProjectionStep`. -/
theorem isProjectionStep_def (dvd : Fin n → F → F → F) (ψ : ℝ → F → F) (h : ℝ) (uCurr uNext : F) :
    IsProjectionStep dvd ψ h uCurr uNext =
      (uNext = uCurr + discreteTangentProj dvd uNext uCurr (ψ h uCurr - uCurr)) := by rfl
/-- Characterization of `IsProjectionStep`. -/
@[simp, grind =] theorem isProjectionStep_iff {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ}
    {uCurr uNext : F} : IsProjectionStep dvd ψ h uCurr uNext ↔
      uNext = uCurr + discreteTangentProj dvd uNext uCurr (ψ h uCurr - uCurr) := by rfl
/-- Equivalence between the two-stage predictor–corrector formulation
`y^{k+1} = ψ_h(u^k), u^{k+1} = u^k + 𝓟(u^{k+1}, u^k)(y^{k+1} - u^k)` and `IsProjectionStep`. -/
theorem exists_predictor_iff_isProjectionStep {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ}
    {uCurr uNext : F} :
    (∃ yNext : F, yNext = ψ h uCurr ∧
      uNext = uCurr + discreteTangentProj dvd uNext uCurr (yNext - uCurr)) ↔
      IsProjectionStep dvd ψ h uCurr uNext :=
  ⟨fun ⟨_, hy, hu⟩ ↦ isProjectionStep_iff.mpr (hy ▸ hu),
    fun hu ↦ ⟨ψ h uCurr, rfl, isProjectionStep_iff.mp hu⟩⟩
/-- Increment form `u^{k+1} - u^k = 𝓟(u^{k+1}, u^k)(ψ_h(u^k) - u^k)` of `IsProjectionStep`. -/
theorem IsProjectionStep.sub_eq_discreteTangentProj {dvd : Fin n → F → F → F} {ψ : ℝ → F → F}
    {h : ℝ} {uCurr uNext : F} (hstep : IsProjectionStep dvd ψ h uCurr uNext) :
    uNext - uCurr = discreteTangentProj dvd uNext uCurr (ψ h uCurr - uCurr) :=
  sub_eq_iff_eq_add'.mpr (isProjectionStep_iff.mp hstep)
/-- Every projection integrator step satisfies `u^{k+1} - u^k ∈ T_{(u^{k+1}, u^k)} M`. -/
theorem IsProjectionStep.sub_mem_discreteTangentSpace {dvd : Fin n → F → F → F} {ψ : ℝ → F → F}
    {h : ℝ} {uCurr uNext : F} (hstep : IsProjectionStep dvd ψ h uCurr uNext) :
    uNext - uCurr ∈ discreteTangentSpace dvd uNext uCurr := by
  rw [hstep.sub_eq_discreteTangentProj]
  exact discreteTangentProj_mem dvd uNext uCurr (ψ h uCurr - uCurr)
/-- Every projection integrator step satisfies `h⁻¹ • (u^{k+1} - u^k) ∈ T_{(u^{k+1}, u^k)} M`. -/
theorem IsProjectionStep.inv_smul_sub_mem_discreteTangentSpace {dvd : Fin n → F → F → F}
    {ψ : ℝ → F → F} {h : ℝ} {uCurr uNext : F} (hstep : IsProjectionStep dvd ψ h uCurr uNext) :
    h⁻¹ • (uNext - uCurr) ∈ discreteTangentSpace dvd uNext uCurr :=
  (discreteTangentSpace dvd uNext uCurr).smul_mem h⁻¹ hstep.sub_mem_discreteTangentSpace
/-- Exact single-step preservation of all `n` invariants `H_1, ..., H_n` by `IsProjectionStep`. -/
theorem IsProjectionStep.invariants_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ} {uCurr uNext : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hstep : IsProjectionStep dvd ψ h uCurr uNext) (i : Fin n) : H i uNext = H i uCurr :=
  invariants_eq_of_sub_mem_discreteTangentSpace hdvd hstep.sub_mem_discreteTangentSpace i
/-- Exact multi-step preservation `H_i(u^k) = H_i(u^0)` for all `k : ℕ` and `i : Fin n` along any
constant- or variable-step trajectory of `IsProjectionStep`. -/
theorem isProjectionStep_invariants_eq_initial {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {hs : ℕ → ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hsteps : ∀ k : ℕ, IsProjectionStep dvd ψ (hs k) (u k) (u (k + 1))) (k : ℕ) (i : Fin n) :
    H i (u k) = H i (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hsteps k).invariants_eq hdvd i).trans ih
/-- Every iterate `u k` of `IsProjectionStep` stays on `invariantLevelSet H (u 0)`. -/
theorem isProjectionStep_mem_invariantLevelSet {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {hs : ℕ → ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hsteps : ∀ k : ℕ, IsProjectionStep dvd ψ (hs k) (u k) (u (k + 1))) (k : ℕ) :
    u k ∈ invariantLevelSet H (u 0) :=
  mem_invariantLevelSet_iff.mpr (isProjectionStep_invariants_eq_initial hdvd hsteps k)

/-- Consistency with conservative underlying flows: if `ψ h uCurr` already preserves all `n`
invariants `H i`, then `uNext = ψ h uCurr` directly satisfies `IsProjectionStep`. -/
theorem isProjectionStep_self_of_invariants_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ} {uCurr : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (ψ h uCurr) = H i uCurr) :
    IsProjectionStep dvd ψ h uCurr (ψ h uCurr) := by
  rw [isProjectionStep_iff]
  have hmem : ψ h uCurr - uCurr ∈ discreteTangentSpace dvd (ψ h uCurr) uCurr := by
    rw [mem_discreteTangentSpace_iff]; intro i; rw [← (hdvd i).sub_eq_inner, hcons i, sub_self]
  rw [discreteTangentProj_eq_self_of_mem hmem, add_sub_cancel]

end ProjectionIntegrator

/-! ### Time-symmetry analysis, repaired two-point projection integrator, and counterexample -/

section TimeSymmetryAnalysis

/-- A one-step time-stepping map `ψ : ℝ → X → X` is time-symmetric (time-reversible) if
`ψ (-h) (ψ h u) = u` for every step size `h : ℝ` and state `u : X`. -/
def IsSymmetricFlow {X : Type*} (ψ : ℝ → X → X) : Prop := ∀ h : ℝ, ∀ u : X, ψ (-h) (ψ h u) = u
/-- Unfolding identity for `IsSymmetricFlow`. -/
theorem isSymmetricFlow_def {X : Type*} (ψ : ℝ → X → X) :
    IsSymmetricFlow ψ = ∀ h : ℝ, ∀ u : X, ψ (-h) (ψ h u) = u := by rfl
/-- Characterization of `IsSymmetricFlow`. -/
@[simp, grind =] theorem isSymmetricFlow_iff {X : Type*} {ψ : ℝ → X → X} :
    IsSymmetricFlow ψ ↔ ∀ h : ℝ, ∀ u : X, ψ (-h) (ψ h u) = u := by rfl
/-- Graph inversion equivalence `ψ h u = v ↔ u = ψ (-h) v` for a symmetric one-step map. -/
theorem IsSymmetricFlow.eq_iff_symm {X : Type*} {ψ : ℝ → X → X} (hψ : IsSymmetricFlow ψ)
    {h : ℝ} {u v : X} : ψ h u = v ↔ u = ψ (-h) v :=
  ⟨fun hv ↦ hv ▸ (hψ h u).symm, fun hu ↦ hu ▸ by simpa only [neg_neg] using hψ (-h) v⟩

section AbstractSymmetry
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Exact time-reversibility criterion for `IsProjectionStep`: when every discrete variational
derivative `dvd i` is symmetric and `(u, v)` satisfies `IsProjectionStep dvd ψ h u v`, the reverse
step `IsProjectionStep dvd ψ (-h) v u` holds if and only if the asymmetrically sampled residual
`ψ h u + ψ (-h) v - (u + v)` has zero discrete-tangent projection at `(v, u)`. -/
theorem isProjectionStep_rev_iff {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ} {u v : F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (hfwd : IsProjectionStep dvd ψ h u v) :
    IsProjectionStep dvd ψ (-h) v u ↔
      discreteTangentProj dvd v u (ψ h u + ψ (-h) v - (u + v)) = 0 := by
  have hP_sym : discreteTangentProj dvd u v = discreteTangentProj dvd v u :=
    discreteTangentProj_symm hsym u v
  have hvu : v - u = discreteTangentProj dvd v u (ψ h u - u) := hfwd.sub_eq_discreteTangentProj
  have hsum : (ψ h u - u) + (ψ (-h) v - v) = ψ h u + ψ (-h) v - (u + v) := by abel
  rw [isProjectionStep_iff, hP_sym, ← sub_eq_iff_eq_add', ← hsum, map_add, ← hvu]
  refine ⟨fun huv ↦ by rw [← huv]; abel, fun hzero ↦ ?_⟩
  calc
    u - v = (u - v) + ((v - u) + discreteTangentProj dvd v u (ψ (-h) v - v)) := by
      rw [hzero, add_zero]
    _ = discreteTangentProj dvd v u (ψ (-h) v - v) := by abel

/-- Equivalent subspace criterion for time-reversibility of `IsProjectionStep`: under symmetric
`dvd`, the reverse step holds if and only if `ψ h u + ψ (-h) v - (u + v)` belongs to
`discreteGradientSpan dvd v u`. -/
theorem isProjectionStep_rev_iff_mem_discreteGradientSpan {dvd : Fin n → F → F → F}
    {ψ : ℝ → F → F} {h : ℝ} {u v : F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (hfwd : IsProjectionStep dvd ψ h u v) :
    IsProjectionStep dvd ψ (-h) v u ↔
      ψ h u + ψ (-h) v - (u + v) ∈ discreteGradientSpan dvd v u :=
  (isProjectionStep_rev_iff hsym hfwd).trans discreteTangentProj_eq_zero_iff

/-- Special case where one-endpoint projection IS symmetric: if `ψ` is a symmetric flow that already
conserves all `n` invariants `H i`, then `v = ψ h u` satisfies both the forward and reverse
`IsProjectionStep` relations. -/
theorem isProjectionStep_rev_of_invariants_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {h : ℝ} {u : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (hψ : IsSymmetricFlow ψ)
    (hcons : ∀ i : Fin n, H i (ψ h u) = H i u) :
    IsProjectionStep dvd ψ h u (ψ h u) ∧ IsProjectionStep dvd ψ (-h) (ψ h u) u := by
  have hfwd : IsProjectionStep dvd ψ h u (ψ h u) :=
    isProjectionStep_self_of_invariants_eq hdvd hcons
  refine ⟨hfwd, (isProjectionStep_rev_iff hsym hfwd).mpr ?_⟩
  rw [hψ h u, show ψ h u + u - (u + ψ h u) = 0 by abel, map_zero]

/-- Repaired two-point projection integrator `u^{k+1} = u^k + 𝓟(u^{k+1}, u^k) Φ_h(u^k, u^{k+1})`
driven by a two-point increment map `Φ : ℝ → F → F → F`. -/
def IsTwoPointProjectionStep (dvd : Fin n → F → F → F) (Φ : ℝ → F → F → F) (h : ℝ)
    (uCurr uNext : F) : Prop :=
  uNext = uCurr + discreteTangentProj dvd uNext uCurr (Φ h uCurr uNext)
/-- Unfolding identity for `IsTwoPointProjectionStep`. -/
theorem isTwoPointProjectionStep_def (dvd : Fin n → F → F → F) (Φ : ℝ → F → F → F) (h : ℝ)
    (uCurr uNext : F) : IsTwoPointProjectionStep dvd Φ h uCurr uNext =
      (uNext = uCurr + discreteTangentProj dvd uNext uCurr (Φ h uCurr uNext)) := by rfl
/-- Characterization of `IsTwoPointProjectionStep`. -/
@[simp, grind =] theorem isTwoPointProjectionStep_iff {dvd : Fin n → F → F → F}
    {Φ : ℝ → F → F → F} {h : ℝ} {uCurr uNext : F} :
    IsTwoPointProjectionStep dvd Φ h uCurr uNext ↔
      uNext = uCurr + discreteTangentProj dvd uNext uCurr (Φ h uCurr uNext) := by rfl

/-- Exact multi-invariant conservation for `IsTwoPointProjectionStep`. -/
theorem IsTwoPointProjectionStep.invariants_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {Φ : ℝ → F → F → F} {h : ℝ} {uCurr uNext : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hstep : IsTwoPointProjectionStep dvd Φ h uCurr uNext) (i : Fin n) :
    H i uNext = H i uCurr := by
  have hsub : uNext - uCurr ∈ discreteTangentSpace dvd uNext uCurr := by
    rw [sub_eq_iff_eq_add'.mpr (isTwoPointProjectionStep_iff.mp hstep)]
    exact discreteTangentProj_mem dvd uNext uCurr (Φ h uCurr uNext)
  exact invariants_eq_of_sub_mem_discreteTangentSpace hdvd hsub i

/-- Sharp repaired time-symmetry theorem: if every `dvd i` is symmetric and the two-point increment
`Φ` satisfies `Φ (-h) v u = -Φ h u v`, then `IsTwoPointProjectionStep dvd Φ` is unconditionally
time-symmetric. -/
theorem isTwoPointProjectionStep_symm_iff {dvd : Fin n → F → F → F} {Φ : ℝ → F → F → F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i))
    (hΦ : ∀ h : ℝ, ∀ u v : F, Φ (-h) v u = -Φ h u v) (h : ℝ) (u v : F) :
    IsTwoPointProjectionStep dvd Φ h u v ↔ IsTwoPointProjectionStep dvd Φ (-h) v u := by
  have imp : ∀ (τ : ℝ) (x y : F),
      IsTwoPointProjectionStep dvd Φ τ x y → IsTwoPointProjectionStep dvd Φ (-τ) y x := by
    intro τ x y hxy; rw [isTwoPointProjectionStep_iff] at hxy ⊢
    rw [discreteTangentProj_symm hsym x y, hΦ τ x y, map_neg]
    exact eq_add_neg_of_add_eq hxy.symm
  exact ⟨imp h u v, fun hvu ↦ by simpa only [neg_neg] using imp (-h) v u hvu⟩

/-- Symmetrized two-point increment `((ψ h u - u) + (v - ψ (-h) v)) / 2` built from any one-step
flow `ψ : ℝ → F → F`. -/
noncomputable def symmetrizedIncrement (ψ : ℝ → F → F) (h : ℝ) (u v : F) : F :=
  (1 / 2 : ℝ) • ((ψ h u - u) + (v - ψ (-h) v))
/-- Unfolding identity for `symmetrizedIncrement`. -/
theorem symmetrizedIncrement_def (ψ : ℝ → F → F) (h : ℝ) (u v : F) :
    symmetrizedIncrement ψ h u v = (1 / 2 : ℝ) • ((ψ h u - u) + (v - ψ (-h) v)) := by rfl
/-- Evaluation formula for `symmetrizedIncrement`. -/
@[simp, grind =] theorem symmetrizedIncrement_apply (ψ : ℝ → F → F) (h : ℝ) (u v : F) :
    symmetrizedIncrement ψ h u v = (1 / 2 : ℝ) • ((ψ h u - u) + (v - ψ (-h) v)) := by rfl
/-- Skew-symmetry `symmetrizedIncrement ψ (-h) v u = -symmetrizedIncrement ψ h u v`. -/
theorem symmetrizedIncrement_neg_swap (ψ : ℝ → F → F) (h : ℝ) (u v : F) :
    symmetrizedIncrement ψ (-h) v u = -symmetrizedIncrement ψ h u v := by
  rw [symmetrizedIncrement_apply, symmetrizedIncrement_apply, neg_neg]; module
/-- When `ψ` is symmetric, `symmetrizedIncrement ψ h u (ψ h u)` equals `ψ h u - u`. -/
theorem symmetrizedIncrement_apply_flow {ψ : ℝ → F → F} (hψ : IsSymmetricFlow ψ) (h : ℝ) (u : F) :
    symmetrizedIncrement ψ h u (ψ h u) = ψ h u - u := by
  rw [symmetrizedIncrement_apply, hψ h u]; module

/-- Exact time-symmetry of the repaired two-point projection integrator driven by
`symmetrizedIncrement ψ`. -/
theorem isTwoPointProjectionStep_symmetrizedIncrement_symm_iff {dvd : Fin n → F → F → F}
    (hsym : ∀ i : Fin n, IsSymmetricDVD (dvd i)) (ψ : ℝ → F → F) (h : ℝ) (u v : F) :
    IsTwoPointProjectionStep dvd (symmetrizedIncrement ψ) h u v ↔
      IsTwoPointProjectionStep dvd (symmetrizedIncrement ψ) (-h) v u :=
  isTwoPointProjectionStep_symm_iff hsym (symmetrizedIncrement_neg_swap ψ) h u v

/-- Order-`p` local defect contraction for the repaired symmetric projection integrator: along any
curve `u : ℝ → F` conserving `H i` from `t` to `t + h`, the local truncation defect of
`IsTwoPointProjectionStep dvd (symmetrizedIncrement ψ)` is bounded by the average of the forward and
backward local errors of `ψ`. -/
theorem norm_twoPoint_symmetrizedIncrement_defect_le {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (ψ : ℝ → F → F) {u : ℝ → F} {t h : ℝ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t)) :
    ‖u (t + h) - u t -
        discreteTangentProj dvd (u (t + h)) (u t)
          (symmetrizedIncrement ψ h (u t) (u (t + h)))‖ ≤
      (1 / 2 : ℝ) * (‖u (t + h) - ψ h (u t)‖ + ‖u t - ψ (-h) (u (t + h))‖) := by
  have hmem : u (t + h) - u t ∈ discreteTangentSpace dvd (u (t + h)) (u t) := by
    rw [mem_discreteTangentSpace_iff]; intro i; rw [← (hdvd i).sub_eq_inner, hcons i, sub_self]
  have hfix : u (t + h) - u t =
      discreteTangentProj dvd (u (t + h)) (u t) (u (t + h) - u t) :=
    (discreteTangentProj_eq_self_of_mem hmem).symm
  have hdiff : (u (t + h) - u t) - symmetrizedIncrement ψ h (u t) (u (t + h)) =
      (1 / 2 : ℝ) • ((u (t + h) - ψ h (u t)) + (ψ (-h) (u (t + h)) - u t)) := by
    rw [symmetrizedIncrement_apply]; module
  calc
    ‖u (t + h) - u t -
        discreteTangentProj dvd (u (t + h)) (u t)
          (symmetrizedIncrement ψ h (u t) (u (t + h)))‖
        = ‖discreteTangentProj dvd (u (t + h)) (u t)
            ((u (t + h) - u t) - symmetrizedIncrement ψ h (u t) (u (t + h)))‖ := by
          conv_lhs => rw [hfix]; rw [← map_sub]
    _ ≤ ‖(u (t + h) - u t) - symmetrizedIncrement ψ h (u t) (u (t + h))‖ :=
          norm_discreteTangentProj_le _ _ _ _
    _ = ‖(1 / 2 : ℝ) • ((u (t + h) - ψ h (u t)) + (ψ (-h) (u (t + h)) - u t))‖ := by rw [hdiff]
    _ ≤ (1 / 2 : ℝ) * (‖u (t + h) - ψ h (u t)‖ + ‖u t - ψ (-h) (u (t + h))‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev (u t)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

end AbstractSymmetry

/-! #### Standing-assumption counterexample on `SmoothPeriodic Real.pi` -/

section PeriodicTransportCounterexample

/-- Positivity witness `0 < π` equipping `SmoothPeriodic Real.pi` with its `L²([-π, π])` inner
product structure inside `Papers.arxiv_2504_01307`. -/
scoped instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- Exact spatial translation flow `(transportShift t u)(x) = u(x + t)` solving the conservative
periodic transport equation `u_t = ∂_x u` on `SmoothPeriodic Real.pi`. -/
def transportShift (t : ℝ) (u : SmoothPeriodic Real.pi) : SmoothPeriodic Real.pi where
  toFun x := u (x + t)
  contDiff := u.contDiff.comp (contDiff_id.add contDiff_const)
  periodic x := by
    change u (x + 2 * Real.pi + t) = u (x + t)
    rw [show x + 2 * Real.pi + t = (x + t) + 2 * Real.pi by ring]; exact u.periodic (x + t)
/-- Pointwise evaluation of `transportShift`. -/
@[simp, grind =] theorem transportShift_apply (t : ℝ) (u : SmoothPeriodic Real.pi) (x : ℝ) :
    transportShift t u x = u (x + t) := by rfl
/-- Zero shift is the identity on `SmoothPeriodic Real.pi`. -/
@[simp, grind =] theorem transportShift_zero (u : SmoothPeriodic Real.pi) :
    transportShift 0 u = u := by ext x; simp
/-- Semigroup law `transportShift s (transportShift t u) = transportShift (t + s) u`. -/
theorem transportShift_transportShift (s t : ℝ) (u : SmoothPeriodic Real.pi) :
    transportShift s (transportShift t u) = transportShift (t + s) u := by
  ext x; simp only [transportShift_apply]; congr 1; ring

/-- `transportShift t` preserves the `L²([-π, π])` norm on `SmoothPeriodic Real.pi`. -/
theorem norm_transportShift (t : ℝ) (u : SmoothPeriodic Real.pi) :
    ‖transportShift t u‖ = ‖u‖ := by
  have hsq : ‖transportShift t u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [SmoothPeriodic.norm_sq_eq_integral, SmoothPeriodic.norm_sq_eq_integral]
    simp only [transportShift_apply]
    rw [intervalIntegral.integral_comp_add_right (fun y ↦ u y ^ 2) t]
    have hper : Function.Periodic (fun y : ℝ ↦ u y ^ 2) (2 * Real.pi) :=
      fun y ↦ by dsimp only; rw [u.periodic y]
    have hint := hper.intervalIntegral_add_eq (-Real.pi + t) (-Real.pi)
    rwa [show (-Real.pi + t) + 2 * Real.pi = Real.pi + t by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise time-derivative PDE identity `(d/dt) (transportShift t u₀)(x) = ∂_x(transportShift t
u₀)(x)`. -/
theorem hasDerivAt_transportShift_apply (u₀ : SmoothPeriodic Real.pi) (t x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ transportShift τ u₀ x)
      (SmoothPeriodic.spatialDeriv (transportShift t u₀) x) t := by
  have hlin₁ : HasDerivAt (fun τ : ℝ ↦ x + τ) 1 t := by
    convert (hasDerivAt_const t x).add (hasDerivAt_id t) using 1
    · ext τ; rfl
    · ring
  have h1 : HasDerivAt (fun τ : ℝ ↦ u₀ (x + τ)) (deriv u₀ (x + t)) t := by
    convert (u₀.differentiable (x + t)).hasDerivAt.comp t hlin₁ using 1
    · ext τ; rfl
    · ring
  have hlin₂ : HasDerivAt (fun y : ℝ ↦ y + t) 1 x := by
    convert (hasDerivAt_id x).add (hasDerivAt_const x t) using 1
    · ext y; rfl
    · ring
  have h2 : SmoothPeriodic.spatialDeriv (transportShift t u₀) x = deriv u₀ (x + t) := by
    rw [SmoothPeriodic.spatialDeriv_apply]
    have hd : HasDerivAt (fun y : ℝ ↦ u₀ (y + t)) (deriv u₀ (x + t)) x := by
      convert (u₀.differentiable (x + t)).hasDerivAt.comp x hlin₂ using 1
      · ext y; rfl
      · ring
    exact hd.deriv
  rwa [h2]

/-- Quadratic `L²([-π, π])` energy functional `ℋ_1[u] = (1/2) ‖u‖² = (1/2) ∫_{-π}^π u(x)² dx` for
the conservative transport PDE `u_t = ∂_x u` on `SmoothPeriodic Real.pi`. -/
noncomputable def transportEnergy (u : SmoothPeriodic Real.pi) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
/-- Unfolding identity for `transportEnergy`. -/
theorem transportEnergy_def (u : SmoothPeriodic Real.pi) :
    transportEnergy u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl
/-- Evaluation formula for `transportEnergy`. -/
@[simp, grind =] theorem transportEnergy_apply (u : SmoothPeriodic Real.pi) :
    transportEnergy u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rfl
/-- Integral representation `transportEnergy u = ∫_{-π}^π (1/2) u(x)² dx` as a concrete zero-order
periodic functional. -/
theorem transportEnergy_eq_zeroOrderIntegralFunctional (u : SmoothPeriodic Real.pi) :
    transportEnergy u =
      zeroOrderIntegralFunctional Real.pi (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) u := by
  rw [transportEnergy_apply, zeroOrderIntegralFunctional_apply, SmoothPeriodic.norm_sq_eq_integral,
    intervalIntegral.integral_const_mul]

/-- Directional variational derivative `δℋ_1 / δu = u` (`id`) of `transportEnergy`. -/
theorem hasVariationalDeriv_transportEnergy :
    HasVariationalDeriv transportEnergy (id : SmoothPeriodic Real.pi → SmoothPeriodic Real.pi) := by
  rw [hasVariationalDeriv_iff]; intro u v
  have hquad : ∀ ε : ℝ, transportEnergy (u + ε • v) =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + ε * ⟪u, v⟫_ℝ + ((1 / 2 : ℝ) * ‖v‖ ^ 2) * ε ^ 2 := fun ε ↦ by
    rw [transportEnergy_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  simp_rw [hquad]
  have hd1 := (hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * ‖u‖ ^ 2)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const ⟪u, v⟫_ℝ)
  have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2)
  convert hd1.add hd2 using 1
  · ext ε; dsimp only [Pi.add_apply, id_eq]
  · simp only [id_eq]; ring

/-- Symmetric average-vector-field discrete variational derivative `dvd(u, v) = (u + v) / 2` of
`transportEnergy` on `SmoothPeriodic Real.pi`. -/
noncomputable def transportAVFDVD (u v : SmoothPeriodic Real.pi) : SmoothPeriodic Real.pi :=
  (1 / 2 : ℝ) • (u + v)
/-- Unfolding identity for `transportAVFDVD`. -/
theorem transportAVFDVD_def (u v : SmoothPeriodic Real.pi) :
    transportAVFDVD u v = (1 / 2 : ℝ) • (u + v) := by rfl
/-- Evaluation formula for `transportAVFDVD`. -/
@[simp, grind =] theorem transportAVFDVD_apply (u v : SmoothPeriodic Real.pi) :
    transportAVFDVD u v = (1 / 2 : ℝ) • (u + v) := by rfl
/-- `transportAVFDVD` is the exact average-vector-field discrete variational derivative of
`transportEnergy`. -/
theorem isWeakAVFDVD_transportAVFDVD : IsWeakAVFDVD id transportAVFDVD := by
  rw [isWeakAVFDVD_iff]; intro u v w
  have hlin : ∀ ξ : ℝ, ⟪id (ξ • u + (1 - ξ) • v), w⟫_ℝ =
      ξ * ⟪u, w⟫_ℝ + (1 - ξ) * ⟪v, w⟫_ℝ := fun ξ ↦ by
    simp only [id_eq, inner_add_left, real_inner_smul_left]
  simp_rw [hlin]
  have hderiv : ∀ ξ ∈ [[(0 : ℝ), 1]], HasDerivAt
      (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2 * ⟪u, w⟫_ℝ + (τ - (1 / 2 : ℝ) * τ ^ 2) * ⟪v, w⟫_ℝ)
      (ξ * ⟪u, w⟫_ℝ + (1 - ξ) * ⟪v, w⟫_ℝ) ξ := fun ξ _ ↦ by
    have hq := ((hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℝ))
    convert (hq.mul_const ⟪u, w⟫_ℝ).add (((hasDerivAt_id ξ).sub hq).mul_const ⟪v, w⟫_ℝ) using 1
    · ext τ; dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · ring
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ ξ * ⟪u, w⟫_ℝ + (1 - ξ) * ⟪v, w⟫_ℝ) volume 0 1 :=
    ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, transportAVFDVD_apply,
    real_inner_smul_left, inner_add_left]; ring

/-- `transportAVFDVD` is a discrete variational derivative of `transportEnergy`. -/
theorem isDiscreteVariationalDeriv_transportAVFDVD :
    IsDiscreteVariationalDeriv transportEnergy id transportAVFDVD := by
  rw [isDiscreteVariationalDeriv_iff]; refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [transportEnergy_apply, transportEnergy_apply, transportAVFDVD_apply,
      real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  · rw [transportAVFDVD_apply]; ext x
    simp only [SmoothPeriodic.smul_apply, SmoothPeriodic.add_apply, id_eq]; ring
/-- `transportAVFDVD` is symmetric in `(u, v)`. -/
theorem isSymmetricDVD_transportAVFDVD : IsSymmetricDVD transportAVFDVD :=
  isWeakAVFDVD_transportAVFDVD.isSymmetricDVD

/-- Time-symmetric second-order one-step flow `(expTransportFlow h u)(x) = exp(h³) u(x + h)` for
`u_t = ∂_x u` on `SmoothPeriodic Real.pi`. -/
noncomputable def expTransportFlow (h : ℝ) (u : SmoothPeriodic Real.pi) : SmoothPeriodic Real.pi :=
  Real.exp (h ^ 3) • transportShift h u
/-- Unfolding identity for `expTransportFlow`. -/
theorem expTransportFlow_def (h : ℝ) (u : SmoothPeriodic Real.pi) :
    expTransportFlow h u = Real.exp (h ^ 3) • transportShift h u := by rfl
/-- Pointwise evaluation of `expTransportFlow`. -/
@[simp, grind =] theorem expTransportFlow_apply (h : ℝ) (u : SmoothPeriodic Real.pi) (x : ℝ) :
    expTransportFlow h u x = Real.exp (h ^ 3) * u (x + h) := by rfl

/-- `expTransportFlow` is strictly time-symmetric (`ψ_{-h}(ψ_h(u)) = u` for all `h` and `u`). -/
theorem isSymmetricFlow_expTransportFlow : IsSymmetricFlow expTransportFlow := by
  rw [isSymmetricFlow_iff]; intro h u; ext x; simp only [expTransportFlow_apply]
  have hexp : Real.exp ((-h) ^ 3) * Real.exp (h ^ 3) = 1 := by
    rw [← Real.exp_add, show (-h) ^ 3 + h ^ 3 = 0 by ring, Real.exp_zero]
  rw [show x + -h + h = x by ring, ← mul_assoc, hexp, one_mul]

/-- Exact local error norm `‖u(t + h) - ψ_h(u(t))‖ = |1 - exp(h³)| * ‖u₀‖` of `expTransportFlow`
along any exact transport trajectory `t ↦ transportShift t u₀`. -/
theorem norm_transportShift_sub_expTransportFlow (u₀ : SmoothPeriodic Real.pi) (t h : ℝ) :
    ‖transportShift (t + h) u₀ - expTransportFlow h (transportShift t u₀)‖ =
      |1 - Real.exp (h ^ 3)| * ‖u₀‖ := by
  have hsub : transportShift (t + h) u₀ - expTransportFlow h (transportShift t u₀) =
      (1 - Real.exp (h ^ 3)) • transportShift (t + h) u₀ := by
    rw [expTransportFlow_def, transportShift_transportShift, sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, norm_transportShift]

/-- Second-order (`O(h^{2+1})`) local accuracy of `expTransportFlow` along every exact solution
`t ↦ transportShift t u₀` of `u_t = ∂_x u` on `SmoothPeriodic Real.pi`. -/
theorem expTransportFlow_local_error_isBigO_pow_three (u₀ : SmoothPeriodic Real.pi) (t : ℝ) :
    (fun h : ℝ ↦ transportShift (t + h) u₀ - expTransportFlow h (transportShift t u₀))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 + 1)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨Real.exp 1 * ‖u₀‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs_h : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
  have hmem_Icc : h ^ 3 ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_pow h 3).trans_le (pow_le_one₀ (abs_nonneg h) habs_h))
  have hexp_lip : ‖Real.exp (h ^ 3) - Real.exp 0‖ ≤ Real.exp 1 * ‖h ^ 3 - 0‖ :=
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (Real.hasDerivAt_exp ξ).hasDerivWithinAt)
      (fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos ξ).le]; exact Real.exp_le_exp.mpr hξ.2)
      ⟨by norm_num, by norm_num⟩ hmem_Icc
  simp only [Real.exp_zero, sub_zero, Real.norm_eq_abs] at hexp_lip
  rw [norm_transportShift_sub_expTransportFlow, abs_sub_comm, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hexp_lip (norm_nonneg u₀)).trans_eq (by ring)

/-- Smooth `2π`-periodic cosine profile `u_0(x) = cos x` on `SmoothPeriodic Real.pi`. -/
noncomputable def cosPeriodic : SmoothPeriodic Real.pi :=
  ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic⟩
/-- Smooth `2π`-periodic sine profile `sin x` on `SmoothPeriodic Real.pi`. -/
noncomputable def sinPeriodic : SmoothPeriodic Real.pi :=
  ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩
/-- Pointwise evaluation of `cosPeriodic`. -/
@[simp, grind =] theorem cosPeriodic_apply (x : ℝ) : cosPeriodic x = Real.cos x := by rfl
/-- Pointwise evaluation of `sinPeriodic`. -/
@[simp, grind =] theorem sinPeriodic_apply (x : ℝ) : sinPeriodic x = Real.sin x := by rfl

private theorem inner_cosPeriodic_sinPeriodic : ⟪cosPeriodic, sinPeriodic⟫_ℝ = 0 := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sin y ^ 2) (Real.cos x * Real.sin x) x :=
    fun x _ ↦ by convert ((Real.hasDerivAt_sin x).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos x * Real.sin x) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable (-Real.pi) Real.pi
  simp only [cosPeriodic_apply, sinPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [Real.sin_pi]

private theorem inner_cosPeriodic_self : ⟪cosPeriodic, cosPeriodic⟫_ℝ = Real.pi := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y + Real.sin y * Real.cos y))
        (Real.cos x * Real.cos x) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).add
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul (1 / 2 : ℝ)) using 1
    · ext y; rfl
    · calc
        Real.cos x * Real.cos x = (1 / 2 : ℝ) * ((Real.cos x ^ 2 + Real.sin x ^ 2) +
            (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by ring
        _ = (1 / 2 : ℝ) * (1 + (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by
            rw [Real.cos_sq_add_sin_sq]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos x * Real.cos x) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable (-Real.pi) Real.pi
  simp only [cosPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, add_zero]; ring

private theorem inner_sinPeriodic_self : ⟪sinPeriodic, sinPeriodic⟫_ℝ = Real.pi := by
  rw [SmoothPeriodic.inner_apply]
  have hderiv : ∀ x ∈ [[(-Real.pi : ℝ), Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - Real.sin y * Real.cos y))
        (Real.sin x * Real.sin x) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).sub
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul (1 / 2 : ℝ)) using 1
    · ext y; rfl
    · calc
        Real.sin x * Real.sin x = (1 / 2 : ℝ) * ((Real.cos x ^ 2 + Real.sin x ^ 2) -
            (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by ring
        _ = (1 / 2 : ℝ) * (1 - (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) := by
            rw [Real.cos_sq_add_sin_sq]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin x * Real.sin x) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable (-Real.pi) Real.pi
  simp only [sinPeriodic_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, sub_zero]; ring

private theorem inner_linComb_cos_sin (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • cosPeriodic + b₁ • sinPeriodic, a₂ • cosPeriodic + b₂ • sinPeriodic⟫_ℝ =
      (a₁ * a₂ + b₁ * b₂) * Real.pi := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_cosPeriodic_self,
    inner_sinPeriodic_self, real_inner_comm cosPeriodic sinPeriodic, inner_cosPeriodic_sinPeriodic]
  ring

private theorem linComb_cos_sin_eq {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    a₁ • cosPeriodic + b₁ • sinPeriodic = a₂ • cosPeriodic + b₂ • sinPeriodic := by
  rw [ha, hb]

/-- Amplification factor `r = exp((π / 2)³) > 1` at step size `h = π / 2`. -/
noncomputable def transportQuarterFactor : ℝ := Real.exp ((Real.pi / 2) ^ 3)

private theorem one_lt_transportQuarterFactor : 1 < transportQuarterFactor := by
  rw [transportQuarterFactor, Real.one_lt_exp_iff]; positivity

/-- Forward projection output `v_1 = ((1 - r²) / (1 + r²)) cos x - (2r / (1 + r²)) sin x` starting
from `cosPeriodic` with step `h = π / 2` under `expTransportFlow`. -/
noncomputable def transportForwardCosStep : SmoothPeriodic Real.pi :=
  ((1 - transportQuarterFactor ^ 2) / (1 + transportQuarterFactor ^ 2)) • cosPeriodic -
    ((2 * transportQuarterFactor) / (1 + transportQuarterFactor ^ 2)) • sinPeriodic

private theorem expTransportFlow_quarter_cosPeriodic :
    expTransportFlow (Real.pi / 2) cosPeriodic = (-transportQuarterFactor) • sinPeriodic := by
  ext x; simp only [expTransportFlow_apply, cosPeriodic_apply, SmoothPeriodic.smul_apply,
    sinPeriodic_apply, Real.cos_add_pi_div_two, transportQuarterFactor]; ring

private theorem expTransportFlow_neg_quarter_cosPeriodic :
    expTransportFlow (-(Real.pi / 2)) cosPeriodic = transportQuarterFactor⁻¹ • sinPeriodic := by
  ext x; simp only [expTransportFlow_apply, cosPeriodic_apply, SmoothPeriodic.smul_apply,
    sinPeriodic_apply, transportQuarterFactor]
  have hcos : Real.cos (x + -(Real.pi / 2)) = Real.sin x := by
    rw [← Real.cos_neg, show -(x + -(Real.pi / 2)) = Real.pi / 2 - x by ring,
      Real.cos_pi_div_two_sub]
  rw [show (-(Real.pi / 2)) ^ 3 = -((Real.pi / 2) ^ 3) by ring, Real.exp_neg, hcos]

private theorem expTransportFlow_neg_quarter_sinPeriodic :
    expTransportFlow (-(Real.pi / 2)) sinPeriodic = (-transportQuarterFactor⁻¹) • cosPeriodic := by
  ext x; simp only [expTransportFlow_apply, sinPeriodic_apply, SmoothPeriodic.smul_apply,
    cosPeriodic_apply, transportQuarterFactor]
  have hsin : Real.sin (x + -(Real.pi / 2)) = -Real.cos x := by
    rw [show x + -(Real.pi / 2) = -(Real.pi / 2 - x) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  rw [show (-(Real.pi / 2)) ^ 3 = -((Real.pi / 2) ^ 3) by ring, Real.exp_neg, hsin]; ring

private theorem transportAVFDVD_forwardCosStep :
    transportAVFDVD transportForwardCosStep cosPeriodic =
      (1 / (1 + transportQuarterFactor ^ 2)) • cosPeriodic +
        ((-transportQuarterFactor) / (1 + transportQuarterFactor ^ 2)) • sinPeriodic := by
  rw [transportAVFDVD_apply, transportForwardCosStep]
  set r := transportQuarterFactor
  have hr : 1 + r ^ 2 ≠ 0 := by positivity
  calc
    (1 / 2 : ℝ) • (((1 - r ^ 2) / (1 + r ^ 2)) • cosPeriodic -
        ((2 * r) / (1 + r ^ 2)) • sinPeriodic + cosPeriodic)
      = ((1 / 2 : ℝ) * ((1 - r ^ 2) / (1 + r ^ 2) + 1)) • cosPeriodic +
          ((1 / 2 : ℝ) * (-((2 * r) / (1 + r ^ 2)))) • sinPeriodic := by module
    _ = (1 / (1 + r ^ 2)) • cosPeriodic + ((-r) / (1 + r ^ 2)) • sinPeriodic :=
          linComb_cos_sin_eq (by field_simp; ring) (by field_simp)

/-- `transportForwardCosStep` solves the forward projection step from `cosPeriodic` at `h = π / 2`.
-/
theorem isProjectionStep_expTransportFlow_fwd :
    IsProjectionStep (fun _ : Fin 1 ↦ transportAVFDVD) expTransportFlow (Real.pi / 2)
      cosPeriodic transportForwardCosStep := by
  have hdiff_v : transportForwardCosStep - cosPeriodic =
      ((-2 * transportQuarterFactor ^ 2) / (1 + transportQuarterFactor ^ 2)) • cosPeriodic +
        ((-2 * transportQuarterFactor) / (1 + transportQuarterFactor ^ 2)) • sinPeriodic := by
    rw [transportForwardCosStep]; set r := transportQuarterFactor
    have hr : 1 + r ^ 2 ≠ 0 := by positivity
    calc
      ((1 - r ^ 2) / (1 + r ^ 2)) • cosPeriodic - ((2 * r) / (1 + r ^ 2)) • sinPeriodic -
          cosPeriodic
        = ((1 - r ^ 2) / (1 + r ^ 2) - 1) • cosPeriodic +
            (-((2 * r) / (1 + r ^ 2))) • sinPeriodic := by module
      _ = ((-2 * r ^ 2) / (1 + r ^ 2)) • cosPeriodic +
            ((-2 * r) / (1 + r ^ 2)) • sinPeriodic :=
          linComb_cos_sin_eq (by field_simp; ring) (by field_simp)
  have hmem : transportForwardCosStep - cosPeriodic ∈
      discreteTangentSpace (fun _ : Fin 1 ↦ transportAVFDVD)
        transportForwardCosStep cosPeriodic := by
    rw [mem_discreteTangentSpace_iff]; intro _
    rw [transportAVFDVD_forwardCosStep, hdiff_v, inner_linComb_cos_sin]; ring
  have hres : (expTransportFlow (Real.pi / 2) cosPeriodic - cosPeriodic) -
      (transportForwardCosStep - cosPeriodic) =
      (transportQuarterFactor ^ 2 - 1) •
        transportAVFDVD transportForwardCosStep cosPeriodic := by
    rw [sub_sub_sub_cancel_right, expTransportFlow_quarter_cosPeriodic,
      transportAVFDVD_forwardCosStep, transportForwardCosStep]
    set r := transportQuarterFactor; have hr : 1 + r ^ 2 ≠ 0 := by positivity
    trans (-((1 - r ^ 2) / (1 + r ^ 2))) • cosPeriodic +
        (-r + (2 * r) / (1 + r ^ 2)) • sinPeriodic
    · module
    · symm; trans ((r ^ 2 - 1) * (1 / (1 + r ^ 2))) • cosPeriodic +
          ((r ^ 2 - 1) * ((-r) / (1 + r ^ 2))) • sinPeriodic
      · module
      · exact linComb_cos_sin_eq (by field_simp; ring) (by field_simp; ring)
  have hproj : discreteTangentProj (fun _ : Fin 1 ↦ transportAVFDVD)
      transportForwardCosStep cosPeriodic
      (expTransportFlow (Real.pi / 2) cosPeriodic - cosPeriodic) =
      transportForwardCosStep - cosPeriodic := by
    rw [discreteTangentProj_def]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy ↦ ?_
    rw [hres, real_inner_smul_left, mem_discreteTangentSpace_iff.mp hy 0, mul_zero]
  rw [isProjectionStep_iff, hproj, add_sub_cancel]

/-- `transportForwardCosStep` is in fact the **unique** solution in the entire infinite-dimensional
space `SmoothPeriodic Real.pi` to the forward projection step from `cosPeriodic` at `h = π / 2`. -/
theorem existsUnique_isProjectionStep_expTransportFlow :
    ∃! v : SmoothPeriodic Real.pi,
      IsProjectionStep (fun _ : Fin 1 ↦ transportAVFDVD) expTransportFlow (Real.pi / 2)
        cosPeriodic v := by
  refine ⟨transportForwardCosStep, isProjectionStep_expTransportFlow_fwd, fun w hw ↦ ?_⟩
  have henergy := hw.invariants_eq (fun _ ↦ isDiscreteVariationalDeriv_transportAVFDVD) 0
  rw [transportEnergy_apply, transportEnergy_apply] at henergy
  have hnorm_u0 : ‖cosPeriodic‖ ^ 2 = Real.pi := by
    rw [← real_inner_self_eq_norm_sq, inner_cosPeriodic_self]
  have hnorm_w : ‖w‖ ^ 2 = Real.pi := by linarith
  have hw_eq := hw.sub_eq_discreteTangentProj
  rw [discreteTangentProj_fin_one, expTransportFlow_quarter_cosPeriodic] at hw_eq
  rw [transportForwardCosStep]
  set r := transportQuarterFactor
  let c : ℝ :=
    (⟪transportAVFDVD w cosPeriodic, (-r) • sinPeriodic - cosPeriodic⟫_ℝ /
      ‖transportAVFDVD w cosPeriodic‖ ^ 2) * (1 / 2)
  have hlin : (1 + c) • w = (-c) • cosPeriodic + (-r) • sinPeriodic := by
    have hstep : w - cosPeriodic = ((-r) • sinPeriodic - cosPeriodic) - c • (w + cosPeriodic) := by
      rw [hw_eq, transportAVFDVD_apply, smul_smul]; rfl
    calc
      (1 + c) • w = (w - cosPeriodic) + c • (w + cosPeriodic) + (1 - c) • cosPeriodic := by module
      _ = ((-r) • sinPeriodic - cosPeriodic - c • (w + cosPeriodic)) +
            c • (w + cosPeriodic) + (1 - c) • cosPeriodic := by rw [hstep]
      _ = (-c) • cosPeriodic + (-r) • sinPeriodic := by module
  have hc_ne : 1 + c ≠ 0 := by
    intro hc0
    have hzero_rhs : (-c) • cosPeriodic + (-r) • sinPeriodic = 0 := by rw [← hlin, hc0, zero_smul]
    have hx0 := congr_fun (congr_arg SmoothPeriodic.toFun hzero_rhs) 0
    simp only [SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply, cosPeriodic_apply,
      sinPeriodic_apply, Real.cos_zero, Real.sin_zero, SmoothPeriodic.zero_apply] at hx0
    linarith
  have hw_span : w = ((-c) / (1 + c)) • cosPeriodic + ((-r) / (1 + c)) • sinPeriodic := by
    calc
      w = (1 / (1 + c)) • ((1 + c) • w) := by rw [smul_smul, one_div_mul_cancel hc_ne, one_smul]
      _ = (1 / (1 + c)) • ((-c) • cosPeriodic + (-r) • sinPeriodic) := by rw [hlin]
      _ = ((1 / (1 + c)) * (-c)) • cosPeriodic + ((1 / (1 + c)) * (-r)) • sinPeriodic := by module
      _ = ((-c) / (1 + c)) • cosPeriodic + ((-r) / (1 + c)) • sinPeriodic :=
        linComb_cos_sin_eq (by ring) (by ring)
  have hnorm_span : ‖w‖ ^ 2 = (((-c) / (1 + c)) ^ 2 + ((-r) / (1 + c)) ^ 2) * Real.pi := by
    rw [← real_inner_self_eq_norm_sq, hw_span, inner_linComb_cos_sin]; ring
  have hunit : ((-c) / (1 + c)) ^ 2 + ((-r) / (1 + c)) ^ 2 = 1 := by
    nlinarith [Real.pi_pos, hnorm_w, hnorm_span]
  have hc_eq : c = (r ^ 2 - 1) / 2 := by
    have hsq_ne : (1 + c) ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
    field_simp at hunit; linarith
  have hr2 : 1 + r ^ 2 ≠ 0 := by positivity
  have h1c : 1 + c = (1 + r ^ 2) / 2 := by rw [hc_eq]; ring
  have ha : (-c) / (1 + c) = (1 - r ^ 2) / (1 + r ^ 2) := by rw [h1c, hc_eq]; field_simp; ring
  have hb : (-r) / (1 + c) = -(2 * r / (1 + r ^ 2)) := by rw [h1c]; field_simp
  rw [hw_span, ha, hb, neg_smul, ← sub_eq_add_neg]

/-- Counterexample to un-symmetrized one-endpoint projection symmetry under all standing
assumptions: even though `SmoothPeriodic Real.pi` is a smooth `2π`-periodic subspace of
`L²([-π, π])`, `∂_x` is skew-adjoint, `transportAVFDVD` is the symmetric AVF discrete variational
derivative of `transportEnergy`, and `expTransportFlow` is time-symmetric and second-order accurate
along `u_t = ∂_x u`, the reverse projection step from `transportForwardCosStep` with step `-π / 2`
does **not** recover `cosPeriodic`. -/
theorem not_isProjectionStep_expTransportFlow_rev :
    ¬ IsProjectionStep (fun _ : Fin 1 ↦ transportAVFDVD) expTransportFlow (-(Real.pi / 2))
        transportForwardCosStep cosPeriodic := by
  rw [isProjectionStep_rev_iff (fun _ ↦ isSymmetricDVD_transportAVFDVD)
    isProjectionStep_expTransportFlow_fwd]
  intro hproj_zero
  have hr1 : 1 < transportQuarterFactor := one_lt_transportQuarterFactor
  have hr_pos : 0 < transportQuarterFactor := lt_trans zero_lt_one hr1
  let η : SmoothPeriodic Real.pi := transportQuarterFactor • cosPeriodic + (1 : ℝ) • sinPeriodic
  have hη_mem : η ∈ discreteTangentSpace (fun _ : Fin 1 ↦ transportAVFDVD)
      transportForwardCosStep cosPeriodic := by
    rw [mem_discreteTangentSpace_iff]; intro _
    rw [transportAVFDVD_forwardCosStep, inner_linComb_cos_sin]; ring
  have hrev_v1 : expTransportFlow (-(Real.pi / 2)) transportForwardCosStep =
      (2 / (1 + transportQuarterFactor ^ 2)) • cosPeriodic +
        ((1 - transportQuarterFactor ^ 2) /
          (transportQuarterFactor * (1 + transportQuarterFactor ^ 2))) • sinPeriodic := by
    have hlin_sub : ∀ (a b : ℝ) (f g : SmoothPeriodic Real.pi),
        expTransportFlow (-(Real.pi / 2)) (a • f - b • g) =
          a • expTransportFlow (-(Real.pi / 2)) f - b • expTransportFlow (-(Real.pi / 2)) g := by
      intro a b f g; ext x
      simp only [expTransportFlow_apply, SmoothPeriodic.sub_apply, SmoothPeriodic.smul_apply]; ring
    rw [transportForwardCosStep, hlin_sub, expTransportFlow_neg_quarter_cosPeriodic,
      expTransportFlow_neg_quarter_sinPeriodic]
    set r := transportQuarterFactor
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr2_ne : 1 + r ^ 2 ≠ 0 := by positivity
    calc
      ((1 - r ^ 2) / (1 + r ^ 2)) • (r⁻¹ • sinPeriodic) -
          ((2 * r) / (1 + r ^ 2)) • ((-r⁻¹) • cosPeriodic)
        = (((2 * r) / (1 + r ^ 2)) * r⁻¹) • cosPeriodic +
            (((1 - r ^ 2) / (1 + r ^ 2)) * r⁻¹) • sinPeriodic := by module
      _ = (2 / (1 + r ^ 2)) • cosPeriodic + ((1 - r ^ 2) / (r * (1 + r ^ 2))) • sinPeriodic :=
          linComb_cos_sin_eq (by field_simp) (by field_simp)
  let z := expTransportFlow (Real.pi / 2) cosPeriodic +
    expTransportFlow (-(Real.pi / 2)) transportForwardCosStep -
    (cosPeriodic + transportForwardCosStep)
  have hz_eq : z = (0 : ℝ) • cosPeriodic +
      ((1 - transportQuarterFactor ^ 2) / transportQuarterFactor) • sinPeriodic := by
    dsimp [z]; rw [expTransportFlow_quarter_cosPeriodic, hrev_v1, transportForwardCosStep]
    set r := transportQuarterFactor
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr2_ne : 1 + r ^ 2 ≠ 0 := by positivity
    trans (2 / (1 + r ^ 2) - 1 - (1 - r ^ 2) / (1 + r ^ 2)) • cosPeriodic +
        (-r + (1 - r ^ 2) / (r * (1 + r ^ 2)) + (2 * r) / (1 + r ^ 2)) • sinPeriodic
    · module
    · exact linComb_cos_sin_eq (by field_simp; ring) (by field_simp; ring)
  have hinner_zero : ⟪z, η⟫_ℝ = 0 := by
    calc
      ⟪z, η⟫_ℝ = ⟪z, discreteTangentProj (fun _ : Fin 1 ↦ transportAVFDVD)
          transportForwardCosStep cosPeriodic η⟫_ℝ := by
        rw [discreteTangentProj_eq_self_of_mem hη_mem]
      _ = ⟪discreteTangentProj (fun _ : Fin 1 ↦ transportAVFDVD)
          transportForwardCosStep cosPeriodic z, η⟫_ℝ :=
        (inner_discreteTangentProj_left_eq_right _ _ _ z η).symm
      _ = ⟪(0 : SmoothPeriodic Real.pi), η⟫_ℝ := by rw [hproj_zero]
      _ = 0 := inner_zero_left η
  have hinner_val : ⟪z, η⟫_ℝ =
      ((1 - transportQuarterFactor ^ 2) / transportQuarterFactor) * Real.pi := by
    rw [hz_eq, inner_linComb_cos_sin]; ring
  have hr2_gt : 1 < transportQuarterFactor ^ 2 := one_lt_pow₀ hr1 two_ne_zero
  have hneg : ((1 - transportQuarterFactor ^ 2) / transportQuarterFactor) * Real.pi < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hr_pos) Real.pi_pos
  linarith

/-- Combined non-reversibility theorem: **no** state `v : SmoothPeriodic Real.pi` simultaneously
satisfies both the forward step from `cosPeriodic` at `h = π / 2` and the reverse step back to
`cosPeriodic` at `-π / 2`. -/
theorem forall_not_symm_isProjectionStep_expTransportFlow (v : SmoothPeriodic Real.pi)
    (hfwd : IsProjectionStep (fun _ : Fin 1 ↦ transportAVFDVD) expTransportFlow (Real.pi / 2)
      cosPeriodic v) :
    ¬ IsProjectionStep (fun _ : Fin 1 ↦ transportAVFDVD) expTransportFlow (-(Real.pi / 2))
        v cosPeriodic := by
  have hv := existsUnique_isProjectionStep_expTransportFlow.unique hfwd
    isProjectionStep_expTransportFlow_fwd
  subst hv; exact not_isProjectionStep_expTransportFlow_rev

end PeriodicTransportCounterexample
end TimeSymmetryAnalysis

/-! ### Runge–Kutta and projection Runge–Kutta semi-analytical integrators -/

section ProjectionRungeKutta
section GeneralRK
variable {F : Type*} [AddCommGroup F] [Module ℝ F] {s : ℕ}

/-- Single step of an `s`-stage Runge–Kutta integrator with Butcher tableau `T` for `u_t = f(u)`. -/
def IsRKStep (T : ButcherTableau s) (f : F → F) (dt : ℝ) (uCurr uNext : F) : Prop :=
  ∃ U : Fin s → F, T.IsStageSolution f dt uCurr U ∧ uNext = T.stageOut f dt uCurr U
/-- Unfolding identity for `IsRKStep`. -/
theorem isRKStep_def (T : ButcherTableau s) (f : F → F) (dt : ℝ) (uCurr uNext : F) :
    IsRKStep T f dt uCurr uNext =
      (∃ U : Fin s → F, T.IsStageSolution f dt uCurr U ∧ uNext = T.stageOut f dt uCurr U) := by rfl
/-- Characterization of `IsRKStep`. -/
@[simp, grind =] theorem isRKStep_iff {T : ButcherTableau s} {f : F → F} {dt : ℝ}
    {uCurr uNext : F} : IsRKStep T f dt uCurr uNext ↔
      ∃ U : Fin s → F, T.IsStageSolution f dt uCurr U ∧ uNext = T.stageOut f dt uCurr U := by rfl
/-- Componentwise expanded characterization of `IsRKStep` in terms of `T.matrix` and `T.weights`. -/
theorem isRKStep_iff_expanded {T : ButcherTableau s} {f : F → F} {dt : ℝ} {uCurr uNext : F} :
    IsRKStep T f dt uCurr uNext ↔ ∃ U : Fin s → F,
      (∀ i : Fin s, U i = uCurr + dt • ∑ j : Fin s, T.matrix i j • f (U j)) ∧
        uNext = uCurr + dt • ∑ i : Fin s, T.weights i • f (U i) := by
  rw [isRKStep_iff]; refine exists_congr fun U ↦ and_congr ?_ (by rw [T.stageOut_apply])
  rw [T.isStageSolution_iff_forall]; exact forall_congr' fun _ ↦ eq_comm
/-- For any explicit Butcher tableau `T`, `IsRKStep` is uniquely realized by `T.explicitStep`. -/
theorem isRKStep_iff_eq_explicitStep {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : F → F) (dt : ℝ) (uCurr uNext : F) :
    IsRKStep T f dt uCurr uNext ↔ uNext = T.explicitStep f dt uCurr := by
  rw [isRKStep_iff]; refine ⟨fun ⟨U, hU, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [hu, T.eq_explicitStages_of_isStageSolution hT hU, ← T.explicitStep_apply]
  · exact ⟨T.explicitStages f dt uCurr, T.isStageSolution_explicitStages hT f dt uCurr,
      hu.trans (T.explicitStep_apply f dt uCurr)⟩

end GeneralRK

section ProjectedRK
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n s : ℕ}

/-- Single step of the `s`-stage projection Runge–Kutta integrator: internal stages `U : Fin s → F`
solve `U_i = u^k + h ∑_j a_{ij} f(U_j)`, and `u^{k+1}` satisfies the projected update
`u^{k+1} = u^k + h • 𝓟(u^{k+1}, u^k)(∑_i b_i f(U_i))`. -/
def IsProjectionRKStep (dvd : Fin n → F → F → F) (T : ButcherTableau s) (f : F → F) (h : ℝ)
    (uCurr uNext : F) : Prop :=
  ∃ U : Fin s → F, T.IsStageSolution f h uCurr U ∧
    uNext = uCurr + h • discreteTangentProj dvd uNext uCurr (∑ i : Fin s, T.weights i • f (U i))
/-- Unfolding identity for `IsProjectionRKStep`. -/
theorem isProjectionRKStep_def (dvd : Fin n → F → F → F) (T : ButcherTableau s) (f : F → F)
    (h : ℝ) (uCurr uNext : F) : IsProjectionRKStep dvd T f h uCurr uNext =
      (∃ U : Fin s → F, T.IsStageSolution f h uCurr U ∧ uNext =
        uCurr + h • discreteTangentProj dvd uNext uCurr (∑ i : Fin s, T.weights i • f (U i))) :=
  by rfl
/-- Characterization of `IsProjectionRKStep`. -/
@[simp, grind =] theorem isProjectionRKStep_iff {dvd : Fin n → F → F → F} {T : ButcherTableau s}
    {f : F → F} {h : ℝ} {uCurr uNext : F} : IsProjectionRKStep dvd T f h uCurr uNext ↔
      ∃ U : Fin s → F, T.IsStageSolution f h uCurr U ∧ uNext =
        uCurr + h • discreteTangentProj dvd uNext uCurr (∑ i : Fin s, T.weights i • f (U i)) :=
  by rfl
/-- Componentwise expanded characterization of `IsProjectionRKStep`. -/
theorem isProjectionRKStep_iff_expanded {dvd : Fin n → F → F → F} {T : ButcherTableau s}
    {f : F → F} {h : ℝ} {uCurr uNext : F} : IsProjectionRKStep dvd T f h uCurr uNext ↔
      ∃ U : Fin s → F, (∀ i : Fin s, U i = uCurr + h • ∑ j : Fin s, T.matrix i j • f (U j)) ∧
        uNext =
          uCurr + h • discreteTangentProj dvd uNext uCurr (∑ i : Fin s, T.weights i • f (U i)) := by
  rw [isProjectionRKStep_iff]; refine exists_congr fun U ↦ and_congr ?_ Iff.rfl
  rw [T.isStageSolution_iff_forall]; exact forall_congr' fun _ ↦ eq_comm
/-- Equivalence of `IsProjectionRKStep` with projecting `T.stageOut f h uCurr U - uCurr`. -/
theorem isProjectionRKStep_iff_stageOut {dvd : Fin n → F → F → F} {T : ButcherTableau s}
    {f : F → F} {h : ℝ} {uCurr uNext : F} : IsProjectionRKStep dvd T f h uCurr uNext ↔
      ∃ U : Fin s → F, T.IsStageSolution f h uCurr U ∧
        uNext = uCurr + discreteTangentProj dvd uNext uCurr (T.stageOut f h uCurr U - uCurr) := by
  rw [isProjectionRKStep_iff]; refine exists_congr fun U ↦ and_congr Iff.rfl ?_
  rw [T.stageOut_apply, add_sub_cancel_left, map_smul]
/-- When `T` is explicit, `IsProjectionRKStep` coincides with `IsProjectionStep` driven by
`T.explicitStep f`. -/
theorem isProjectionRKStep_iff_isProjectionStep_explicitStep {dvd : Fin n → F → F → F}
    {T : ButcherTableau s} (hT : T.IsExplicit) (f : F → F) (h : ℝ) (uCurr uNext : F) :
    IsProjectionRKStep dvd T f h uCurr uNext ↔
      IsProjectionStep dvd (T.explicitStep f) h uCurr uNext := by
  rw [isProjectionRKStep_iff_stageOut, isProjectionStep_iff]
  refine ⟨fun ⟨U, hU, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rwa [T.eq_explicitStages_of_isStageSolution hT hU, ← T.explicitStep_apply] at hu
  · refine ⟨T.explicitStages f h uCurr, T.isStageSolution_explicitStages hT f h uCurr, ?_⟩
    rwa [← T.explicitStep_apply]
/-- On a Banach inner product space under `|h| * T.rowSumNorm * L ≤ θ < 1`, `IsProjectionRKStep`
coincides with projecting `T.rkStep`. -/
theorem isProjectionRKStep_iff_rkStep [CompleteSpace F] {dvd : Fin n → F → F → F}
    (T : ButcherTableau s) {f : F → F} {L θ h : ℝ}
    (hf : ∀ u v : F, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (uCurr uNext : F) :
    IsProjectionRKStep dvd T f h uCurr uNext ↔
      uNext = uCurr + discreteTangentProj dvd uNext uCurr (T.rkStep hf hL hθ hh uCurr - uCurr) := by
  rw [isProjectionRKStep_iff_stageOut]; refine ⟨fun ⟨U, hU, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [T.eq_stages_of_isStageSolution hf hL hθ hh hU] at hu; simpa only [T.rkStep_def] using hu
  · refine ⟨T.stages hf hL hθ hh uCurr, T.isStageSolution_stages hf hL hθ hh uCurr, ?_⟩
    simpa only [T.rkStep_def] using hu
/-- Every `IsProjectionRKStep` places `uNext - uCurr` in `discreteTangentSpace dvd uNext uCurr`. -/
theorem IsProjectionRKStep.sub_mem_discreteTangentSpace {dvd : Fin n → F → F → F}
    {T : ButcherTableau s} {f : F → F} {h : ℝ} {uCurr uNext : F}
    (hstep : IsProjectionRKStep dvd T f h uCurr uNext) :
    uNext - uCurr ∈ discreteTangentSpace dvd uNext uCurr := by
  rcases isProjectionRKStep_iff_stageOut.mp hstep with ⟨U, _, hu⟩
  rw [sub_eq_iff_eq_add'.mpr hu]
  exact discreteTangentProj_mem dvd uNext uCurr (T.stageOut f h uCurr U - uCurr)
/-- Divided-difference discrete-tangent membership `h⁻¹ • (uNext - uCurr) ∈ T_{(uNext, uCurr)} M`
for every `IsProjectionRKStep`. -/
theorem IsProjectionRKStep.inv_smul_sub_mem_discreteTangentSpace {dvd : Fin n → F → F → F}
    {T : ButcherTableau s} {f : F → F} {h : ℝ} {uCurr uNext : F}
    (hstep : IsProjectionRKStep dvd T f h uCurr uNext) :
    h⁻¹ • (uNext - uCurr) ∈ discreteTangentSpace dvd uNext uCurr :=
  (discreteTangentSpace dvd uNext uCurr).smul_mem h⁻¹ hstep.sub_mem_discreteTangentSpace
/-- Simultaneous single-step preservation of all `n` invariants `H_1, ..., H_n` by the `s`-stage
projection Runge–Kutta integrator. -/
theorem IsProjectionRKStep.invariants_eq {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {T : ButcherTableau s} {f : F → F} {h : ℝ} {uCurr uNext : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hstep : IsProjectionRKStep dvd T f h uCurr uNext) (i : Fin n) : H i uNext = H i uCurr :=
  invariants_eq_of_sub_mem_discreteTangentSpace hdvd hstep.sub_mem_discreteTangentSpace i
/-- Exact multi-step preservation `H_i(u^k) = H_i(u^0)` for all `k : ℕ` and `i : Fin n` along any
rollout of `IsProjectionRKStep`. -/
theorem isProjectionRKStep_invariants_eq_initial {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {T : ButcherTableau s} {f : F → F} {hs : ℕ → ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hsteps : ∀ k : ℕ, IsProjectionRKStep dvd T f (hs k) (u k) (u (k + 1)))
    (k : ℕ) (i : Fin n) : H i (u k) = H i (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hsteps k).invariants_eq hdvd i).trans ih
/-- Every iterate `u k` of `IsProjectionRKStep` stays on `invariantLevelSet H (u 0)`. -/
theorem isProjectionRKStep_mem_invariantLevelSet {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {T : ButcherTableau s} {f : F → F} {hs : ℕ → ℝ} {u : ℕ → F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hsteps : ∀ k : ℕ, IsProjectionRKStep dvd T f (hs k) (u k) (u (k + 1))) (k : ℕ) :
    u k ∈ invariantLevelSet H (u 0) :=
  mem_invariantLevelSet_iff.mpr (isProjectionRKStep_invariants_eq_initial hdvd hsteps k)

end ProjectedRK
end ProjectionRungeKutta

/-! ### Preservation of order-`p` local accuracy under discrete-tangent projection -/

section OrderAccuracyPreservation
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Local truncation residual `u(t + h) - u(t) - 𝓟(u(t + h), u(t))(ψ_h(u(t)) - u(t))` obtained by
substituting a reference trajectory `u : ℝ → F` into the projection integrator equation. -/
noncomputable def projectionLocalDefect (dvd : Fin n → F → F → F) (ψ : ℝ → F → F)
    (u : ℝ → F) (t h : ℝ) : F :=
  u (t + h) - u t - discreteTangentProj dvd (u (t + h)) (u t) (ψ h (u t) - u t)
/-- Unfolding identity for `projectionLocalDefect`. -/
theorem projectionLocalDefect_def (dvd : Fin n → F → F → F) (ψ : ℝ → F → F)
    (u : ℝ → F) (t h : ℝ) : projectionLocalDefect dvd ψ u t h =
      u (t + h) - u t - discreteTangentProj dvd (u (t + h)) (u t) (ψ h (u t) - u t) := by rfl
/-- Evaluation formula for `projectionLocalDefect`. -/
@[simp, grind =] theorem projectionLocalDefect_apply (dvd : Fin n → F → F → F) (ψ : ℝ → F → F)
    (u : ℝ → F) (t h : ℝ) : projectionLocalDefect dvd ψ u t h =
      u (t + h) - u t - discreteTangentProj dvd (u (t + h)) (u t) (ψ h (u t) - u t) := by rfl

/-- Exact trajectory tangent-space membership: whenever `u` conserves all `n` functionals `H i`
between `t` and `t + h`, `u(t + h) - u(t)` lies in `discreteTangentSpace dvd (u (t + h)) (u t)`. -/
theorem exact_sub_mem_discreteTangentSpace {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {u : ℝ → F} {t h : ℝ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t)) :
    u (t + h) - u t ∈ discreteTangentSpace dvd (u (t + h)) (u t) := by
  rw [mem_discreteTangentSpace_iff]; intro i; rw [← (hdvd i).sub_eq_inner, hcons i, sub_self]

/-- Exact algebraic factorization of the projection local truncation defect: when `u` conserves all
`H i` between `t` and `t + h`, `projectionLocalDefect` equals the discrete-tangent projection of
the underlying integrator's local error `u(t + h) - ψ_h(u(t))`. -/
theorem projectionLocalDefect_eq_discreteTangentProj {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (ψ : ℝ → F → F) {u : ℝ → F} {t h : ℝ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t)) :
    projectionLocalDefect dvd ψ u t h =
      discreteTangentProj dvd (u (t + h)) (u t) (u (t + h) - ψ h (u t)) := by
  rw [projectionLocalDefect_apply]
  have hfix : u (t + h) - u t =
      discreteTangentProj dvd (u (t + h)) (u t) (u (t + h) - u t) :=
    (discreteTangentProj_eq_self_of_mem (exact_sub_mem_discreteTangentSpace hdvd hcons)).symm
  conv_lhs => rw [hfix]
  rw [← map_sub]; congr 1; abel

/-- Normal-component inner-product estimate: for every vector `w` in
`discreteGradientSpan dvd (u (t + h)) (u t)` with `‖w‖ ≤ 1` (in particular any orthonormal basis
vector of `Y(u(t + h), u(t))`), `|⟪ψ_h(u(t)) - u(t), w⟫| ≤ ‖u(t + h) - ψ_h(u(t))‖`. -/
theorem abs_inner_predictor_sub_le {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (ψ : ℝ → F → F) {u : ℝ → F} {t h : ℝ} {w : F}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t))
    (hw : w ∈ discreteGradientSpan dvd (u (t + h)) (u t)) (hnorm : ‖w‖ ≤ 1) :
    |⟪ψ h (u t) - u t, w⟫_ℝ| ≤ ‖u (t + h) - ψ h (u t)‖ := by
  have horth_exact : ⟪u (t + h) - u t, w⟫_ℝ = 0 := by
    have hmem := exact_sub_mem_discreteTangentSpace hdvd hcons
    rw [discreteTangentSpace_eq_orthogonal, Submodule.mem_orthogonal] at hmem
    rw [real_inner_comm]; exact hmem w hw
  rw [show ψ h (u t) - u t = (ψ h (u t) - u (t + h)) + (u (t + h) - u t) by abel,
    inner_add_left, horth_exact, add_zero]
  calc
    |⟪ψ h (u t) - u (t + h), w⟫_ℝ| ≤ ‖ψ h (u t) - u (t + h)‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ψ h (u t) - u (t + h)‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖u (t + h) - ψ h (u t)‖ := by rw [mul_one, norm_sub_rev]

/-- Sharp `1`-contraction bound on the projection local truncation defect: whenever `u` conserves
all `n` invariants `H i` from `t` to `t + h`, the projection defect never exceeds the local
truncation error `‖u(t + h) - ψ_h(u(t))‖` of the underlying integrator. -/
theorem norm_projectionLocalDefect_le {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} (ψ : ℝ → F → F) {u : ℝ → F} {t h : ℝ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t)) :
    ‖projectionLocalDefect dvd ψ u t h‖ ≤ ‖u (t + h) - ψ h (u t)‖ := by
  rw [projectionLocalDefect_eq_discreteTangentProj ψ hdvd hcons]
  exact norm_discreteTangentProj_le dvd (u (t + h)) (u t) (u (t + h) - ψ h (u t))

/-- Quantitative order-`p` local accuracy preservation: if `‖u(t + h) - ψ_h(u(t))‖ ≤ C * |h| ^ (p +
1)` and `u` conserves all `H i` from `t` to `t + h`, then `‖projectionLocalDefect dvd ψ u t h‖ ≤ C *
|h| ^ (p + 1)`. -/
theorem norm_projectionLocalDefect_le_pow {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {u : ℝ → F} {t h C : ℝ} {p : ℕ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ i : Fin n, H i (u (t + h)) = H i (u t))
    (herr : ‖u (t + h) - ψ h (u t)‖ ≤ C * |h| ^ (p + 1)) :
    ‖projectionLocalDefect dvd ψ u t h‖ ≤ C * |h| ^ (p + 1) :=
  (norm_projectionLocalDefect_le ψ hdvd hcons).trans herr

/-- Asymptotic order-`p` accuracy preservation (`=O[𝓝 0]` form): if `u(t + h) - ψ_h(u(t)) =
O(h^{p+1})` as `h → 0` and `u` conserves all `n` invariants `H i` near `h = 0`, then
`projectionLocalDefect dvd ψ u t h = O(h^{p+1})` as `h → 0`. -/
theorem projectionLocalDefect_isBigO_pow {H : Fin n → F → ℝ} {δH : Fin n → F → F}
    {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {u : ℝ → F} {t : ℝ} {p : ℕ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hcons : ∀ᶠ h : ℝ in 𝓝 0, ∀ i : Fin n, H i (u (t + h)) = H i (u t))
    (hord : (fun h : ℝ ↦ u (t + h) - ψ h (u t)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))) :
    (fun h : ℝ ↦ projectionLocalDefect dvd ψ u t h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
  rw [Asymptotics.isBigO_iff] at hord ⊢
  obtain ⟨C, hC⟩ := hord; refine ⟨C, ?_⟩
  filter_upwards [hcons, hC] with h hh_cons hh_err
  exact (norm_projectionLocalDefect_le ψ hdvd hh_cons).trans hh_err

/-- Specialization of asymptotic order-`p` accuracy preservation when `u` stays globally on
`invariantLevelSet H (u 0)`. -/
theorem projectionLocalDefect_isBigO_pow_of_mem_invariantLevelSet {H : Fin n → F → ℝ}
    {δH : Fin n → F → F} {dvd : Fin n → F → F → F} {ψ : ℝ → F → F} {u : ℝ → F} {t : ℝ} {p : ℕ}
    (hdvd : ∀ i : Fin n, IsDiscreteVariationalDeriv (H i) (δH i) (dvd i))
    (hinv : ∀ τ : ℝ, u τ ∈ invariantLevelSet H (u 0))
    (hord : (fun h : ℝ ↦ u (t + h) - ψ h (u t)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))) :
    (fun h : ℝ ↦ projectionLocalDefect dvd ψ u t h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) :=
  projectionLocalDefect_isBigO_pow hdvd
    (Eventually.of_forall fun h i ↦
      (mem_invariantLevelSet_iff.mp (hinv (t + h)) i).trans
        (mem_invariantLevelSet_iff.mp (hinv t) i).symm)
    hord

end OrderAccuracyPreservation

end Papers.arxiv_2504_01307

end
