module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20742.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Continuity Norm Framework: Determinant Dynamics, Bernoulli Solutions, and Lyapunov Analysis

This module formalizes the determinant evolution laws, near-singularity Bernoulli approximations,
finite-time blowup vs. repulsive stabilization, and logarithmic Lyapunov candidate analysis from
Sections 3.1, 3.3, 3.4, 3.6, and 5.1 of `arXiv:2507.20742v1`
(*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Jacobi's determinant formula (`Papers.arxiv_2507_20742.jacobi_formula_adjugate`,
   `Papers.arxiv_2507_20742.jacobi_formula`,
   `Papers.arxiv_2507_20742.jacobi_formula_within`,
   Section 3.3, Eq. (6))**:
   $\frac{d}{dt}\det[M(t)] = \mathrm{Tr}[\mathrm{adj}(M(t)) M'(t)]$ for arbitrary
   differentiable trajectories and
   $\frac{d}{dt}\det[M(t)] = \det[M(t)]\,\mathrm{Tr}[M^{-1}(t) M'(t)]$ at invertible matrices.
2. **Exact determinant ODEs across all feedback laws
   (`Papers.arxiv_2507_20742.det_evolution_of_radialFeedback`,
   `Papers.arxiv_2507_20742.det_evolution_of_scalarDetFeedback`,
   `Papers.arxiv_2507_20742.det_evolution_of_singularFeedback`,
   `Papers.arxiv_2507_20742.det_evolution_of_regularizedFeedback`,
   Section 3.3, Eqs. (7)–(11), and Section 5.1, Eq. (25))**:
   proves the Bernoulli ODE $\frac{d}{dt}\det[M(t)] = \det[M(t)](\mathrm{Tr}[A(t)+B(t)] +
   \gamma n \det[M(t)])$ for matrix-proportional feedback
   `radialFeedback M γ = (γ * det M) • M` (even without invertibility hypotheses), alongside the
   exact trace-inverse / adjugate ODEs for `scalarDetFeedback`, `singularFeedback`, and
   `regularizedFeedback`.
3. **Closed-form Bernoulli determinant solution, quadratic near-singularity linearization bound,
   and blowup vs. stabilization (`Papers.arxiv_2507_20742.bernoulli_det_solution`,
   `Papers.arxiv_2507_20742.near_singularity_det_linearization_bound`,
   `Papers.arxiv_2507_20742.repulsive_feedback_det_lower_bound`,
   `Papers.arxiv_2507_20742.nonlinear_feedback_finite_time_blowup`,
   Section 3.4, Eqs. (12)–(13))**:
   derives the exact Bernoulli solution for Eq. (11), establishes an explicit $O((\det M_0)^2)$
   error bound for the near-singularity exponential approximation $\det M(t) \approx
   \det M(t_0) \exp(\int_{t_0}^t \mathrm{Tr}[A+B])$, proves global nonvanishing for repulsive
   feedback ($\gamma \det M(t_0) \le 0$), and proves finite-time blowup for same-sign superlinear
   feedback ($\gamma > 0, \det M(t_0) > 0$).
4. **Logarithmic Lyapunov candidate analysis
   (`Papers.arxiv_2507_20742.lyapunovDetCandidate`,
   `Papers.arxiv_2507_20742.hasDerivAt_log_det_of_radialFeedback`,
   `Papers.arxiv_2507_20742.hasDerivAt_lyapunovDetCandidate_of_det_gt_one`,
   `Papers.arxiv_2507_20742.hasDerivAt_lyapunovDetCandidate_of_det_lt_one`,
   `Papers.arxiv_2507_20742.not_differentiableAt_lyapunovDetCandidate_of_det_eq_one`,
   `Papers.arxiv_2507_20742.lyapunov_decay_of_det_gt_one`,
   `Papers.arxiv_2507_20742.lyapunov_decay_of_det_lt_one`,
   Sections 3.1 and 3.6, Remark 1)**:
   establishes exact piecewise derivatives of $V(t) = |\log \det M(t)|$ on $\{\det M > 1\}$ and
   $\{0 < \det M < 1\}$, non-differentiability corners at transverse crossings of $\det M = 1$,
   and exact decay criteria toward the unit-determinant manifold.

## Main declarations

* `Papers.arxiv_2507_20742.jacobi_formula_adjugate`, `Papers.arxiv_2507_20742.jacobi_formula`,
  `Papers.arxiv_2507_20742.jacobi_formula_within`
* `Papers.arxiv_2507_20742.det_evolution_of_radialFeedback`
* `Papers.arxiv_2507_20742.det_evolution_of_scalarDetFeedback`
* `Papers.arxiv_2507_20742.det_evolution_of_singularFeedback`
* `Papers.arxiv_2507_20742.det_evolution_of_regularizedFeedback`
* `Papers.arxiv_2507_20742.traceFactor`, `Papers.arxiv_2507_20742.bernoulli_det_solution`
* `Papers.arxiv_2507_20742.near_singularity_det_linearization_bound`
* `Papers.arxiv_2507_20742.repulsive_feedback_det_lower_bound`
* `Papers.arxiv_2507_20742.nonlinear_feedback_finite_time_blowup`
* `Papers.arxiv_2507_20742.lyapunovDetCandidate`,
  `Papers.arxiv_2507_20742.hasDerivAt_lyapunovDetCandidate_of_det_gt_one`,
  `Papers.arxiv_2507_20742.hasDerivAt_lyapunovDetCandidate_of_det_lt_one`,
  `Papers.arxiv_2507_20742.not_differentiableAt_lyapunovDetCandidate_of_det_eq_one`
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Matrix Topology

namespace Papers.arxiv_2507_20742

section AdjugateTraceHelpers

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [CommRing 𝕜]

private lemma trace_adjugate_mul_left_mul (M A : Matrix n n 𝕜) :
    (M.adjugate * (A * M)).trace = M.det * A.trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M.adjugate * A) M, ← Matrix.mul_assoc,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma trace_adjugate_mul_mul_right (M B : Matrix n n 𝕜) :
    (M.adjugate * (M * B)).trace = M.det * B.trace := by
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]

end AdjugateTraceHelpers

section JacobiAndFeedbackODEs

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Jacobi's adjugate formula** for any differentiable matrix trajectory `M : ℝ → Matrix n n 𝕜`
with `HasDerivAt M M' t` (without requiring `M t` to be invertible):
`HasDerivAt (fun s ↦ (M s).det) ((M t).adjugate * M').trace t`. -/
theorem jacobi_formula_adjugate {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).adjugate * M').trace t := by
  have hcomp := ((Matrix.differentiable_det (M t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t hM
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (M t) M' = ((M t).adjugate * M').trace
  exact Matrix.fderiv_det_apply_adjugate (M t) M'

/-- **Jacobi's trace-inverse formula** for a differentiable trajectory `M : ℝ → Matrix n n 𝕜`
at any invertible point `IsUnit (M t)`:
`HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * M').trace) t`. -/
theorem jacobi_formula {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {t : ℝ}
    (hunit : IsUnit (M t)) (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * M').trace) t := by
  have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det (M t)).mp hunit
  have hadj : (M t).adjugate = (M t).det • (M t)⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv (M t) hdet)
  have hj := jacobi_formula_adjugate hM
  rwa [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hj

/-- **Jacobi's formula within a set `S : Set ℝ`** at an invertible point `IsUnit (M t)`. -/
theorem jacobi_formula_within {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {S : Set ℝ} {t : ℝ}
    (hunit : IsUnit (M t)) (hM : HasDerivWithinAt M M' S t) :
    HasDerivWithinAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * M').trace) S t := by
  have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det (M t)).mp hunit
  have hadj : (M t).adjugate = (M t).det • (M t)⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv (M t) hdet)
  have hcomp :=
    ((Matrix.differentiable_det (M t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hM
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (M t) M' = (M t).det * ((M t)⁻¹ * M').trace
  rw [Matrix.fderiv_det_apply_adjugate (M t) M', hadj, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

/-- **Determinant Evolution Theorem for matrix-proportional feedback `radialFeedback`**:
if `HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t`, then `(M s).det` satisfies
`HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((A t + B t).trace + γ * card n * (M t).det)) t`
(valid for every differentiable trajectory without needing prior invertibility of `M t`). -/
theorem det_evolution_of_radialFeedback {M A B : ℝ → Matrix n n 𝕜} {γ : 𝕜} {t : ℝ}
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    HasDerivAt (fun s ↦ (M s).det)
      ((M t).det * ((A t + B t).trace + γ * (Fintype.card n : 𝕜) * (M t).det)) t := by
  refine (jacobi_formula_adjugate hM).congr_deriv ?_
  rw [radialFeedback_apply, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_adjugate_mul_left_mul, trace_adjugate_mul_mul_right, Matrix.mul_smul,
    Matrix.adjugate_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Matrix.trace_add]
  ring

/-- Within-set version of `det_evolution_of_radialFeedback` on `S : Set ℝ`. -/
theorem det_evolution_within_of_radialFeedback {M A B : ℝ → Matrix n n 𝕜} {γ : 𝕜}
    {S : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) γ) S t) :
    HasDerivWithinAt (fun s ↦ (M s).det)
      ((M t).det * ((A t + B t).trace + γ * (Fintype.card n : 𝕜) * (M t).det)) S t := by
  have hcomp :=
    ((Matrix.differentiable_det (M t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hM
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (M t) (A t * M t + M t * B t + radialFeedback (M t) γ) = _
  rw [Matrix.fderiv_det_apply_adjugate, radialFeedback_apply, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, trace_adjugate_mul_left_mul,
    trace_adjugate_mul_mul_right, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Matrix.trace_add]
  ring

/-- **Determinant evolution for scalar-identity determinant feedback `scalarDetFeedback`**:
when `M t` is invertible and `HasDerivAt M (A t * M t + M t * B t + scalarDetFeedback (M t) γ) t`,
the determinant satisfies
`HasDerivAt (fun s ↦ (M s).det)
  ((M t).det * ((A t + B t).trace + γ * (M t).det * (M t)⁻¹.trace)) t`. -/
theorem det_evolution_of_scalarDetFeedback {M A B : ℝ → Matrix n n 𝕜} {γ : 𝕜} {t : ℝ}
    (hunit : IsUnit (M t))
    (hM : HasDerivAt M (A t * M t + M t * B t + scalarDetFeedback (M t) γ) t) :
    HasDerivAt (fun s ↦ (M s).det)
      ((M t).det * ((A t + B t).trace + γ * (M t).det * (M t)⁻¹.trace)) t := by
  have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det (M t)).mp hunit
  have hadj : (M t).adjugate = (M t).det • (M t)⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv (M t) hdet)
  refine (jacobi_formula_adjugate hM).congr_deriv ?_
  rw [scalarDetFeedback_apply, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_adjugate_mul_left_mul, trace_adjugate_mul_mul_right, Matrix.mul_smul, Matrix.mul_one,
    hadj, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_add]
  ring

/-- **Determinant evolution for singular inverse-modulated feedback `singularFeedback`**:
when `M t` is invertible and `HasDerivAt M (A t * M t + M t * B t + singularFeedback (M t) γ) t`,
the determinant satisfies
`HasDerivAt (fun s ↦ (M s).det)
  ((M t).det * ((A t + B t).trace + γ * (M t).det * ((M t)⁻¹ * (M t)⁻¹).trace)) t`. -/
theorem det_evolution_of_singularFeedback {M A B : ℝ → Matrix n n 𝕜} {γ : 𝕜} {t : ℝ}
    (hunit : IsUnit (M t))
    (hM : HasDerivAt M (A t * M t + M t * B t + singularFeedback (M t) γ) t) :
    HasDerivAt (fun s ↦ (M s).det)
      ((M t).det * ((A t + B t).trace + γ * (M t).det * ((M t)⁻¹ * (M t)⁻¹).trace)) t := by
  have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det (M t)).mp hunit
  have hadj : (M t).adjugate = (M t).det • (M t)⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv (M t) hdet)
  refine (jacobi_formula_adjugate hM).congr_deriv ?_
  rw [singularFeedback_apply, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_adjugate_mul_left_mul, trace_adjugate_mul_mul_right, Matrix.mul_smul, Matrix.mul_smul,
    hadj, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Matrix.trace_add]
  ring

/-- **Determinant evolution for Tikhonov-regularized feedback `regularizedFeedback`**:
for any real trajectory solving
`HasDerivAt M (A t * M t + M t * B t + regularizedFeedback (M t) γ ε) t`, `(M s).det` has
derivative `(M t).det * (A t + B t).trace +
  γ * (M t).det * ((M t).adjugate * (((M t)ᵀ * M t + ε • 1)⁻¹ * (M t)ᵀ)).trace`. -/
theorem det_evolution_of_regularizedFeedback {M A B : ℝ → Matrix n n ℝ} {γ ε : ℝ} {t : ℝ}
    (hM : HasDerivAt M (A t * M t + M t * B t + regularizedFeedback (M t) γ ε) t) :
    HasDerivAt (fun s ↦ (M s).det)
      ((M t).det * (A t + B t).trace +
        γ * (M t).det * ((M t).adjugate * (((M t)ᵀ * M t + ε • 1)⁻¹ * (M t)ᵀ)).trace) t := by
  refine (jacobi_formula_adjugate hM).congr_deriv ?_
  rw [regularizedFeedback_apply, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_adjugate_mul_left_mul, trace_adjugate_mul_mul_right, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_add]
  ring

end JacobiAndFeedbackODEs

section TraceFactorDefs

variable {n : Type*} [Fintype n]

/-- Integrating factor `Φ(t) = exp (∫ τ in t₀..t, (A τ + B τ).trace)` for the linear trace
part of the determinant evolution equation. -/
noncomputable def traceFactor (A B : ℝ → Matrix n n ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (∫ τ in t₀..t, (A τ + B τ).trace)

/-- Defining formula for `Papers.arxiv_2507_20742.traceFactor`. -/
theorem traceFactor_def (A B : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    traceFactor A B t₀ t = Real.exp (∫ τ in t₀..t, (A τ + B τ).trace) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.traceFactor`. -/
@[simp, grind =]
theorem traceFactor_apply (A B : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    traceFactor A B t₀ t = Real.exp (∫ τ in t₀..t, (A τ + B τ).trace) := rfl

/-- `traceFactor A B t₀ t` is everywhere strictly positive. -/
theorem traceFactor_pos (A B : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    0 < traceFactor A B t₀ t :=
  Real.exp_pos _

/-- At the base time `t₀`, `traceFactor A B t₀ t₀ = 1`. -/
theorem traceFactor_self (A B : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    traceFactor A B t₀ t₀ = 1 := by
  rw [traceFactor_apply, intervalIntegral.integral_same, Real.exp_zero]

end TraceFactorDefs

section BernoulliDeterminantDynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any differentiable solution `d : ℝ → ℝ` on `[t₀, t_f]` to the quadratic Bernoulli ODE
`d'(t) = d(t) * (g(t) + c * d(t))` with continuous `g` on `[t₀, t_f]` and `d(t₀) ≠ 0`
never vanishes on `[t₀, t_f]`. -/
theorem bernoulli_nonvanishing {d g : ℝ → ℝ} {c t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hg : ContinuousOn g (Icc t₀ t_f)) (hd0 : d t₀ ≠ 0)
    (hd : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt d (d t * (g t + c * d t)) (Icc t₀ t_f) t) :
    ∀ t ∈ Icc t₀ t_f, d t ≠ 0 := by
  have hd_cont : ContinuousOn d (Icc t₀ t_f) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have hcoeff : ContinuousOn (fun t ↦ g t + c * d t) (Icc t₀ t_f) :=
    hg.add (continuousOn_const.mul hd_cont)
  have hlin : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt d ((g t + c * d t) • d t) (Icc t₀ t_f) t := by
    intro t ht
    refine (hd t ht).congr_deriv ?_
    rw [smul_eq_mul, mul_comm]
  intro t ht
  rw [TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (convex_Icc t₀ t_f).ordConnected
    hcoeff hlin (left_mem_Icc.mpr h_tf) ht, smul_eq_mul]
  exact mul_ne_zero (Real.exp_ne_zero _) hd0

/-- **Exact Bernoulli closed-form solution**: if `d : ℝ → ℝ` solves
`HasDerivWithinAt d (d t * (g t + c * d t)) (Icc t₀ t_f) t` with continuous `g` on `[t₀, t_f]`
and `d t₀ ≠ 0`, then setting `Φ t := Real.exp (∫ τ in t₀..t, g τ)`, we have for every
`t ∈ [t₀, t_f]`:
`d t * (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ) = d t₀ * Φ t`,
`1 - c * d t₀ * ∫ τ in t₀..t, Φ τ ≠ 0`, and
`d t = (d t₀ * Φ t) / (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ)`. -/
theorem bernoulli_solution {d g : ℝ → ℝ} {c t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hg : ContinuousOn g (Icc t₀ t_f)) (hd0 : d t₀ ≠ 0)
    (hd : ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt d (d t * (g t + c * d t)) (Icc t₀ t_f) t) :
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in t₀..s, g τ)
    ∀ t ∈ Icc t₀ t_f,
      d t * (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ) = d t₀ * Φ t ∧
      (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ ≠ 0) ∧
      d t = (d t₀ * Φ t) / (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ) := by
  intro Φ t ht
  have hne : ∀ s ∈ Icc t₀ t_f, d s ≠ 0 := bernoulli_nonvanishing h_tf hg hd0 hd
  let gext := TauCeti.extendIcc t₀ t_f h_tf g
  have hgext : Continuous gext := TauCeti.continuous_extendIcc_of_continuousOn h_tf hg
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in t₀..s, gext τ)
  have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (gext s * Ψ s) s := fun s ↦ by
    simpa only [mul_comm] using (hgext.integral_hasStrictDerivAt t₀ s).hasDerivAt.exp
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hΨ_deriv s).continuousAt
  have hΨ_eq : ∀ s ∈ Icc t₀ t_f, Ψ s = Φ s := by
    intro s hs
    have hsub : uIcc t₀ s ⊆ Icc t₀ t_f := Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) hs
    simp only [Ψ, Φ]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ TauCeti.extendIcc_of_mem h_tf g (hsub hτ)
  let u : ℝ → ℝ := fun s ↦ Ψ s / d s
  have hu_deriv : ∀ s ∈ Icc t₀ t_f, HasDerivWithinAt u (-c * Ψ s) (Icc t₀ t_f) s := by
    intro s hs
    have hds := hd s hs
    have hΨs := (hΨ_deriv s).hasDerivWithinAt (s := Icc t₀ t_f)
    refine (hΨs.div hds (hne s hs)).congr_deriv ?_
    dsimp only [gext]
    rw [TauCeti.extendIcc_of_mem h_tf g hs]
    have hds_ne : d s ≠ 0 := hne s hs
    field_simp
    ring
  let I : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, (-c * Ψ τ)
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (-c * Ψ s) s :=
    fun s ↦ (continuous_const.mul hΨ_cont).integral_hasStrictDerivAt t₀ s |>.hasDerivAt
  have hdiff_zero : ∀ s ∈ Icc t₀ t_f,
      HasDerivWithinAt (fun r ↦ u r - I r) 0 (Icc t₀ t_f) s := by
    intro s hs
    have hsub : HasDerivWithinAt (u - I) 0 (Icc t₀ t_f) s := by
      simpa only [sub_self] using (hu_deriv s hs).sub (hI_deriv s).hasDerivWithinAt
    exact hsub
  have hconst : u t - I t = u t₀ - I t₀ := by
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_zero
      (fun _ _ ↦ norm_zero.le) (convex_Icc t₀ t_f) (left_mem_Icc.mpr h_tf) ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hΨt0 : Ψ t₀ = 1 := by simp [Ψ]
  have hIt0 : I t₀ = 0 := by simp [I]
  have hIt_eq : I t = -c * ∫ τ in t₀..t, Φ τ := by
    simp only [I, intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦
      hΨ_eq τ (Set.uIcc_subset_Icc (left_mem_Icc.mpr h_tf) ht hτ)
  have hu_eq : Ψ t / d t = 1 / d t₀ - c * ∫ τ in t₀..t, Φ τ := by
    have h1 : u t = u t₀ + I t := by linarith
    dsimp only [u] at h1
    rw [hΨt0, hIt_eq] at h1
    linarith
  have hdt_ne : d t ≠ 0 := hne t ht
  have hmul_eq : d t * (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ) = d t₀ * Φ t := by
    rw [← hΨ_eq t ht]
    have h2 : Ψ t = d t * (1 / d t₀ - c * ∫ τ in t₀..t, Φ τ) := by
      rw [(div_eq_iff hdt_ne).mp hu_eq, mul_comm]
    calc
      d t * (1 - c * d t₀ * ∫ τ in t₀..t, Φ τ)
          = d t₀ * (d t * (1 / d t₀ - c * ∫ τ in t₀..t, Φ τ)) := by field_simp
      _ = d t₀ * Ψ t := by rw [← h2]
  have hdenom_ne : 1 - c * d t₀ * ∫ τ in t₀..t, Φ τ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul_eq
    have hprod_ne : d t₀ * Φ t ≠ 0 := mul_ne_zero hd0 (Real.exp_ne_zero _)
    exact hprod_ne hmul_eq.symm
  exact ⟨hmul_eq, hdenom_ne, (eq_div_iff hdenom_ne).mpr hmul_eq⟩

/-- **Exact closed-form determinant solution for `radialFeedback` evolution**: if
`M : ℝ → Matrix n n ℝ` solves `HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) γ)
(Icc t₀ t_f) t` with continuous `A, B` on `[t₀, t_f]` and `(M t₀).det ≠ 0`, then for all
`t ∈ [t₀, t_f]`,
`(M t).det = ((M t₀).det * traceFactor A B t₀ t) /
  (1 - γ * card n * (M t₀).det * ∫ τ in t₀..t, traceFactor A B t₀ τ)`. -/
theorem bernoulli_det_solution {M A B : ℝ → Matrix n n ℝ} {γ t₀ t_f : ℝ} (h_tf : t₀ ≤ t_f)
    (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hM₀ : (M t₀).det ≠ 0)
    (hM : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) γ) (Icc t₀ t_f) t) :
    ∀ t ∈ Icc t₀ t_f,
      (M t).det * (1 - γ * (Fintype.card n : ℝ) * (M t₀).det *
        ∫ τ in t₀..t, traceFactor A B t₀ τ) = (M t₀).det * traceFactor A B t₀ t ∧
      (1 - γ * (Fintype.card n : ℝ) * (M t₀).det *
        ∫ τ in t₀..t, traceFactor A B t₀ τ ≠ 0) ∧
      (M t).det = ((M t₀).det * traceFactor A B t₀ t) /
        (1 - γ * (Fintype.card n : ℝ) * (M t₀).det * ∫ τ in t₀..t, traceFactor A B t₀ τ) := by
  have hg : ContinuousOn (fun t ↦ (A t + B t).trace) (Icc t₀ t_f) :=
    continuous_id.matrix_trace.comp_continuousOn (hA.add hB)
  have hd : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt (fun s ↦ (M s).det)
        ((M t).det * ((A t + B t).trace + (γ * (Fintype.card n : ℝ)) * (M t).det))
        (Icc t₀ t_f) t := by
    intro t ht
    simpa only [mul_assoc] using det_evolution_within_of_radialFeedback (hM t ht)
  exact bernoulli_solution h_tf hg hM₀ hd

/-- **Quadratic near-singularity linearization bound**: when `|(γ * card n * (M t₀).det) *
∫ τ in t₀..t, traceFactor A B t₀ τ| ≤ 1 / 2`, the nonlinear determinant `(M t).det` agrees with
the linear exponential approximation `(M t₀).det * traceFactor A B t₀ t` up to an explicit
quadratic remainder `2 * |γ| * card n * ((M t₀).det)^2 * traceFactor A B t₀ t *
∫ τ in t₀..t, traceFactor A B t₀ τ`. -/
theorem near_singularity_det_linearization_bound {M A B : ℝ → Matrix n n ℝ} {γ t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hM₀ : (M t₀).det ≠ 0)
    (hM : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) γ) (Icc t₀ t_f) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t_f)
    (hsmall : |γ * (Fintype.card n : ℝ) * (M t₀).det *
      ∫ τ in t₀..t, traceFactor A B t₀ τ| ≤ 1 / 2) :
    |(M t).det - (M t₀).det * traceFactor A B t₀ t| ≤
      2 * |γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t *
        ∫ τ in t₀..t, traceFactor A B t₀ τ := by
  obtain ⟨_, _, hdiv⟩ := bernoulli_det_solution h_tf hA hB hM₀ hM t ht
  set c : ℝ := γ * (Fintype.card n : ℝ) * (M t₀).det
  set J : ℝ := ∫ τ in t₀..t, traceFactor A B t₀ τ
  have hJ_nonneg : 0 ≤ J :=
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ (traceFactor_pos A B t₀ τ).le
  have htf_pos : 0 < traceFactor A B t₀ t := traceFactor_pos A B t₀ t
  have hdenom_lower : (1 / 2 : ℝ) ≤ |1 - c * J| := by
    have htri : 1 - |c * J| ≤ |1 - c * J| := by simpa using abs_sub_abs_le_abs_sub 1 (c * J)
    linarith
  have hdiff_eq : (M t).det - (M t₀).det * traceFactor A B t₀ t =
      ((M t₀).det * traceFactor A B t₀ t * (c * J)) / (1 - c * J) := by
    rw [hdiv]
    field_simp
    ring
  rw [hdiff_eq, abs_div]
  have hinv_le : |1 - c * J|⁻¹ ≤ 2 := by
    have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
    calc
      |1 - c * J|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ hpos_half hdenom_lower
      _ = 2 := by norm_num
  have hnum_abs : |(M t₀).det * traceFactor A B t₀ t * (c * J)| =
      |γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t * J := by
    rw [← sq_abs (M t₀).det]
    simp only [c, abs_mul, Nat.abs_cast, abs_of_pos htf_pos, abs_of_nonneg hJ_nonneg]
    ring
  rw [div_eq_mul_inv, hnum_abs]
  have hcoeff_nonneg :
      0 ≤ |γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t * J := by
    positivity
  calc
    |γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t * J * |1 - c * J|⁻¹
        ≤ (|γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t * J) * 2 :=
          mul_le_mul_of_nonneg_left hinv_le hcoeff_nonneg
    _ = 2 * |γ| * (Fintype.card n : ℝ) * ((M t₀).det) ^ 2 * traceFactor A B t₀ t * J := by ring

/-- **Repulsive feedback global nonsingularity lower bound**: when `γ * (M t₀).det ≤ 0`
(opposite signs between feedback `γ` and initial determinant `(M t₀).det`), the denominator
`1 - γ * card n * (M t₀).det * ∫ τ in t₀..t, traceFactor A B t₀ τ` is at least `1` everywhere on
`[t₀, t_f]`, so `|(M t).det|` stays bounded away from `0` on the entire interval. -/
theorem repulsive_feedback_det_lower_bound {M A B : ℝ → Matrix n n ℝ} {γ t₀ t_f : ℝ}
    (h_tf : t₀ ≤ t_f) (hA : ContinuousOn A (Icc t₀ t_f)) (hB : ContinuousOn B (Icc t₀ t_f))
    (hM₀ : (M t₀).det ≠ 0) (hrep : γ * (M t₀).det ≤ 0)
    (hM : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt M (A t * M t + M t * B t + radialFeedback (M t) γ) (Icc t₀ t_f) t) :
    ∀ t ∈ Icc t₀ t_f,
      0 < |(M t).det| ∧
      1 ≤ 1 - γ * (Fintype.card n : ℝ) * (M t₀).det * ∫ τ in t₀..t, traceFactor A B t₀ τ := by
  intro t ht
  obtain ⟨_, hdenom_ne, hdiv⟩ := bernoulli_det_solution h_tf hA hB hM₀ hM t ht
  have hJ_nonneg : 0 ≤ ∫ τ in t₀..t, traceFactor A B t₀ τ :=
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ (traceFactor_pos A B t₀ τ).le
  have hneg_prod : γ * (Fintype.card n : ℝ) * (M t₀).det * ∫ τ in t₀..t, traceFactor A B t₀ τ ≤
      0 := by
    have h1 : γ * (M t₀).det * ((Fintype.card n : ℝ) * ∫ τ in t₀..t, traceFactor A B t₀ τ) ≤
        0 :=
      mul_nonpos_of_nonpos_of_nonneg hrep (mul_nonneg (Nat.cast_nonneg _) hJ_nonneg)
    linarith
  refine ⟨?_, by linarith⟩
  rw [hdiv, abs_div, abs_mul, abs_of_pos (traceFactor_pos A B t₀ t)]
  exact div_pos (mul_pos (abs_pos.mpr hM₀) (traceFactor_pos A B t₀ t)) (abs_pos.mpr hdenom_ne)

/-- **Finite-time blowup for superlinear positive determinant feedback**: when `Nonempty n`,
`0 < γ`, and `0 < M₀.det`, the autonomous feedback ODE `M'(t) = radialFeedback (M t) γ`
with `M(t₀) = M₀` cannot admit a global differentiable solution on
`[t₀, t₀ + 1 / (γ * card n * M₀.det)]`. -/
theorem nonlinear_feedback_finite_time_blowup [Nonempty n] {γ : ℝ} (hγ : 0 < γ)
    {M₀ : Matrix n n ℝ} (hM₀ : 0 < M₀.det) (t₀ : ℝ) :
    let t_f := t₀ + 1 / (γ * (Fintype.card n : ℝ) * M₀.det)
    ¬ ∃ M : ℝ → Matrix n n ℝ, M t₀ = M₀ ∧
      ∀ t ∈ Icc t₀ t_f, HasDerivWithinAt M (radialFeedback (M t) γ) (Icc t₀ t_f) t := by
  intro t_f ⟨M, hMt₀, hM⟩
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < γ * (Fintype.card n : ℝ) * M₀.det := mul_pos (mul_pos hγ hn_pos) hM₀
  have h_tf : t₀ ≤ t_f := by
    simp only [t_f]
    linarith [div_pos one_pos hc_pos]
  have hM2 : ∀ t ∈ Icc t₀ t_f,
      HasDerivWithinAt M
        ((0 : Matrix n n ℝ) * M t + M t * (0 : Matrix n n ℝ) + radialFeedback (M t) γ)
        (Icc t₀ t_f) t := by
    intro t ht
    simpa only [Matrix.zero_mul, Matrix.mul_zero, zero_add] using hM t ht
  obtain ⟨hmul, _, _⟩ := bernoulli_det_solution h_tf continuousOn_const continuousOn_const
    (by rw [hMt₀]; exact hM₀.ne') hM2 t_f (right_mem_Icc.mpr h_tf)
  have htrace0 : ∀ τ : ℝ, traceFactor (fun _ : ℝ ↦ (0 : Matrix n n ℝ))
      (fun _ : ℝ ↦ (0 : Matrix n n ℝ)) t₀ τ = 1 := by
    intro τ
    rw [traceFactor_apply]
    simp
  simp_rw [htrace0] at hmul
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hMt₀] at hmul
  have hsub : t_f - t₀ = 1 / (γ * (Fintype.card n : ℝ) * M₀.det) := by simp [t_f]
  rw [hsub] at hmul
  have hcancel : γ * (Fintype.card n : ℝ) * M₀.det * (1 / (γ * (Fintype.card n : ℝ) * M₀.det)) =
      1 := by
    field_simp
  rw [hcancel, sub_self, mul_zero] at hmul
  linarith

end BernoulliDeterminantDynamics

section LogarithmicLyapunov

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Logarithmic Lyapunov candidate function `V(t) = |Real.log (M t).det|`. -/
noncomputable def lyapunovDetCandidate (M : ℝ → Matrix n n ℝ) (t : ℝ) : ℝ :=
  |Real.log (M t).det|

/-- Defining formula for `Papers.arxiv_2507_20742.lyapunovDetCandidate`. -/
theorem lyapunovDetCandidate_def (M : ℝ → Matrix n n ℝ) (t : ℝ) :
    lyapunovDetCandidate M t = |Real.log (M t).det| := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.lyapunovDetCandidate`. -/
@[simp, grind =]
theorem lyapunovDetCandidate_apply (M : ℝ → Matrix n n ℝ) (t : ℝ) :
    lyapunovDetCandidate M t = |Real.log (M t).det| := rfl

/-- `lyapunovDetCandidate M t` is everywhere nonnegative. -/
theorem lyapunovDetCandidate_nonneg (M : ℝ → Matrix n n ℝ) (t : ℝ) :
    0 ≤ lyapunovDetCandidate M t :=
  abs_nonneg _

/-- For `0 < (M t).det`, `lyapunovDetCandidate M t = 0` if and only if `(M t).det = 1`. -/
theorem lyapunovDetCandidate_eq_zero_iff {M : ℝ → Matrix n n ℝ} {t : ℝ}
    (hdet : 0 < (M t).det) :
    lyapunovDetCandidate M t = 0 ↔ (M t).det = 1 := by
  rw [lyapunovDetCandidate_apply, abs_eq_zero, Real.log_eq_zero]
  constructor
  · rintro (h | h | h)
    · linarith
    · exact h
    · linarith
  · intro h
    exact Or.inr (Or.inl h)

/-- When `0 < (M t).det` and `HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t`,
the smooth logarithmic potential `t ↦ Real.log (M t).det` has derivative
`(A t + B t).trace + γ * card n * (M t).det`. -/
theorem hasDerivAt_log_det_of_radialFeedback {M A B : ℝ → Matrix n n ℝ} {γ t : ℝ}
    (hdet : 0 < (M t).det)
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    HasDerivAt (fun s ↦ Real.log (M s).det)
      ((A t + B t).trace + γ * (Fintype.card n : ℝ) * (M t).det) t := by
  have hlog := (Real.hasDerivAt_log hdet.ne').comp t (det_evolution_of_radialFeedback hM)
  refine hlog.congr_deriv ?_
  have hne : (M t).det ≠ 0 := hdet.ne'
  field_simp

/-- On the super-unit determinant regime `1 < (M t).det` (where `Real.log (M t).det > 0`),
`lyapunovDetCandidate M` has derivative `+(A t + B t).trace + γ * card n * (M t).det`. -/
theorem hasDerivAt_lyapunovDetCandidate_of_det_gt_one {M A B : ℝ → Matrix n n ℝ} {γ t : ℝ}
    (hdet : 1 < (M t).det)
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    HasDerivAt (lyapunovDetCandidate M)
      ((A t + B t).trace + γ * (Fintype.card n : ℝ) * (M t).det) t := by
  have hpos : 0 < (M t).det := lt_trans zero_lt_one hdet
  have hlog_deriv := hasDerivAt_log_det_of_radialFeedback hpos hM
  have hlog_pos : 0 < Real.log (M t).det := Real.log_pos hdet
  have hev : (fun s ↦ Real.log (M s).det) =ᶠ[𝓝 t] lyapunovDetCandidate M := by
    filter_upwards [hlog_deriv.continuousAt.eventually (lt_mem_nhds hlog_pos)] with s hs
    rw [lyapunovDetCandidate_apply, abs_of_pos hs]
  exact hlog_deriv.congr_of_eventuallyEq hev.symm

/-- On the sub-unit positive determinant regime `0 < (M t).det < 1` (where
`Real.log (M t).det < 0`), `lyapunovDetCandidate M` has derivative
`-((A t + B t).trace + γ * card n * (M t).det)`. -/
theorem hasDerivAt_lyapunovDetCandidate_of_det_lt_one {M A B : ℝ → Matrix n n ℝ} {γ t : ℝ}
    (hpos : 0 < (M t).det) (hlt : (M t).det < 1)
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    HasDerivAt (lyapunovDetCandidate M)
      (-((A t + B t).trace + γ * (Fintype.card n : ℝ) * (M t).det)) t := by
  have hlog_deriv := hasDerivAt_log_det_of_radialFeedback hpos hM
  have hlog_neg : Real.log (M t).det < 0 := Real.log_neg hpos hlt
  have hev : (fun s ↦ -Real.log (M s).det) =ᶠ[𝓝 t] lyapunovDetCandidate M := by
    filter_upwards [hlog_deriv.continuousAt.eventually (gt_mem_nhds hlog_neg)] with s hs
    rw [lyapunovDetCandidate_apply, abs_of_neg hs]
  exact hlog_deriv.neg.congr_of_eventuallyEq hev.symm

/-- At any transverse crossing of the unit-determinant hypersurface where `(M t).det = 1` and
`deriv (fun s ↦ (M s).det) t ≠ 0`, `lyapunovDetCandidate M` fails to be differentiable at `t`.
-/
theorem not_differentiableAt_lyapunovDetCandidate_of_det_eq_one {M : ℝ → Matrix n n ℝ} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) (hdet : (M t).det = 1)
    (hd : deriv (fun s ↦ (M s).det) t ≠ 0) :
    ¬ DifferentiableAt ℝ (lyapunovDetCandidate M) t := by
  rintro ⟨L, hL⟩
  set f : ℝ → ℝ := fun s ↦ Real.log (M s).det
  set g : ℝ → ℝ := lyapunovDetCandidate M
  set c : ℝ := deriv (fun s ↦ (M s).det) t
  set d : ℝ := L 1
  have hdet_deriv_raw :=
    (Matrix.differentiable_det (M t)).hasFDerivAt.comp_hasDerivAt t hM.hasDerivAt
  have hdet_deriv : HasDerivAt (fun s ↦ (M s).det) c t :=
    hdet_deriv_raw.congr_deriv hdet_deriv_raw.deriv.symm
  have hf_deriv : HasDerivAt f c t := by
    have h1 : (M t).det ≠ 0 := by rw [hdet]; exact one_ne_zero
    have hcomp := (Real.hasDerivAt_log h1).comp t hdet_deriv
    refine hcomp.congr_deriv ?_
    rw [hdet, inv_one, one_mul]
  have hg_deriv : HasDerivAt g d t := hL.hasDerivAt
  have hf0 : f t = 0 := by simp [f, hdet]
  have hg0 : g t = 0 := by simp [g, lyapunovDetCandidate_apply, hdet]
  have hc_pos : 0 < |c| / 4 := div_pos (abs_pos.mpr hd) (by norm_num)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hf_deriv) (|c| / 4) hc_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hg_deriv) (|c| / 4) hc_pos
  set h : ℝ := min δ₁ δ₂ / 2
  have hh_pos : 0 < h := half_pos (lt_min hδ₁ hδ₂)
  have hp_mem₁ : t + h ∈ Metric.ball t δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hp_mem₂ : t + h ∈ Metric.ball t δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hm_mem₁ : t - h ∈ Metric.ball t δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hm_mem₂ : t - h ∈ Metric.ball t δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hp₁ := hball₁ hp_mem₁
  have hp₂ := hball₂ hp_mem₂
  have hm₁ := hball₁ hm_mem₁
  have hm₂ := hball₂ hm_mem₂
  simp only [Real.dist_eq, sub_zero, add_sub_cancel_left, sub_sub_cancel_left, hf0, hg0,
    smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos] at hp₁ hp₂ hm₁ hm₂
  have hp₁_raw : h⁻¹ * |f (t + h) - h * c| < |c| / 4 := by
    rwa [abs_of_nonneg (by positivity)] at hp₁
  have hp₂_raw : h⁻¹ * |g (t + h) - h * d| < |c| / 4 := by
    rwa [abs_of_nonneg (by positivity)] at hp₂
  have hm₁_raw : h⁻¹ * |f (t - h) - -h * c| < |c| / 4 := by
    rwa [abs_of_nonneg (by positivity)] at hm₁
  have hm₂_raw : h⁻¹ * |g (t - h) - -h * d| < |c| / 4 := by
    rwa [abs_of_nonneg (by positivity)] at hm₂
  have hp₁' : |f (t + h) - h * c| < h * (|c| / 4) := by
    have := mul_lt_mul_of_pos_left hp₁_raw hh_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at this
  have hp₂' : abs (|f (t + h)| - h * d) < h * (|c| / 4) := by
    have := mul_lt_mul_of_pos_left hp₂_raw hh_pos
    change h * (h⁻¹ * abs (|f (t + h)| - h * d)) < h * (|c| / 4) at this
    rwa [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at this
  have hm₁' : |f (t - h) - (-h) * c| < h * (|c| / 4) := by
    have := mul_lt_mul_of_pos_left hm₁_raw hh_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at this
  have hm₂' : abs (|f (t - h)| - (-h) * d) < h * (|c| / 4) := by
    have := mul_lt_mul_of_pos_left hm₂_raw hh_pos
    change h * (h⁻¹ * abs (|f (t - h)| - (-h) * d)) < h * (|c| / 4) at this
    rwa [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at this
  have habs_p : abs (|f (t + h)| - h * |c|) < h * (|c| / 4) := by
    have htr : abs (|f (t + h)| - |h * c|) ≤ |f (t + h) - h * c| := abs_abs_sub_abs_le _ _
    rw [abs_mul, abs_of_pos hh_pos] at htr
    linarith
  have habs_m : abs (|f (t - h)| - h * |c|) < h * (|c| / 4) := by
    have htr : abs (|f (t - h)| - |(-h) * c|) ≤ |f (t - h) - (-h) * c| := abs_abs_sub_abs_le _ _
    rw [abs_mul, abs_neg, abs_of_pos hh_pos] at htr
    linarith
  have hd_pos : h * |c| / 2 < h * d := by
    have h1 := (abs_lt.mp hp₂').2
    have h2 := (abs_lt.mp habs_p).1
    linarith
  have hd_neg : h * d < -(h * |c| / 2) := by
    have h1 := (abs_lt.mp hm₂').2
    have h2 := (abs_lt.mp habs_m).1
    linarith
  have hpos_hc : 0 < h * |c| / 2 := by positivity
  linarith

/-- **Lyapunov decay criterion for `1 < (M t).det`**: when `1 < (M t).det`, the time derivative
of `lyapunovDetCandidate M` is strictly negative if and only if
`(A t + B t).trace + γ * card n * (M t).det < 0` (for example, when `γ < 0` and
`(A t + B t).trace < -γ * card n * (M t).det`, or when `(A t + B t).trace < 0 < γ` and
`(M t).det < -(A t + B t).trace / (γ * card n)`). -/
theorem lyapunov_decay_of_det_gt_one {M A B : ℝ → Matrix n n ℝ} {γ t : ℝ}
    (hdet : 1 < (M t).det)
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    deriv (lyapunovDetCandidate M) t < 0 ↔
      (A t + B t).trace + γ * (Fintype.card n : ℝ) * (M t).det < 0 := by
  rw [(hasDerivAt_lyapunovDetCandidate_of_det_gt_one hdet hM).deriv]

/-- **Lyapunov decay criterion for `0 < (M t).det < 1`**: when `0 < (M t).det < 1`, the time
derivative of `lyapunovDetCandidate M` is strictly negative if and only if
`0 < (A t + B t).trace + γ * card n * (M t).det`. -/
theorem lyapunov_decay_of_det_lt_one {M A B : ℝ → Matrix n n ℝ} {γ t : ℝ}
    (hpos : 0 < (M t).det) (hlt : (M t).det < 1)
    (hM : HasDerivAt M (A t * M t + M t * B t + radialFeedback (M t) γ) t) :
    deriv (lyapunovDetCandidate M) t < 0 ↔
      0 < (A t + B t).trace + γ * (Fintype.card n : ℝ) * (M t).det := by
  rw [(hasDerivAt_lyapunovDetCandidate_of_det_lt_one hpos hlt hM).deriv]
  exact neg_lt_zero

end LogarithmicLyapunov

end Papers.arxiv_2507_20742

end
