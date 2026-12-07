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

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2510_04582.PolyhedronBarrier

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# The Dikin–Langevin Diffusion SDE and Boundary Inaccessibility

This module formalizes the overdamped Dikin–Langevin stochastic differential equation, its tempered
variants, the first boundary hitting time `T` and inner slack-threshold exhaustion stopping times
`T_ε`, the face slack SDE and normalized geometric Brownian motion coefficients `μ_i` and `ζ_i`,
the localized log-slack Itô formula and stochastic exponential representation, and the main
boundary inaccessibility theorem from *Constrained Dikin–Langevin diffusion for polyhedra*
(`arXiv:2510.04582v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_04582.Polyhedron.dikinLangevinDrift` and
  `Papers.arxiv_2510_04582.Polyhedron.dikinLangevinDiffusion`: drift
  `-C(x) ∇f(x) + ∇ · C(x)` and diffusion `√2 C(x)^{1/2}` of the Dikin–Langevin SDE.
* `Papers.arxiv_2510_04582.Polyhedron.temperedDikinDriftV1`,
  `Papers.arxiv_2510_04582.Polyhedron.temperedDikinDiffusionV1`, and
  `Papers.arxiv_2510_04582.Polyhedron.temperedDikinDriftV2`: inverse-temperature `β` variants
  targeting the constrained Boltzmann distribution `ρ_β`.
* `Papers.arxiv_2510_04582.Polyhedron.slackDrift`,
  `Papers.arxiv_2510_04582.Polyhedron.slackDiffusion`,
  `Papers.arxiv_2510_04582.Polyhedron.slackNormDrift`, and
  `Papers.arxiv_2510_04582.Polyhedron.slackNormDiffusion`: face slack drift and diffusion
  coefficients and their normalized geometric Brownian motion counterparts `μ_i(x)` and `ζ_i(x)`,
  together with the uniform bounds `abs_slackNormDrift_le` and `norm_slackNormDiffusion_sq_le_two`.
* `Papers.arxiv_2510_04582.Polyhedron.slackSublevel`,
  `Papers.arxiv_2510_04582.Polyhedron.boundaryHittingTime`, and
  `Papers.arxiv_2510_04582.Polyhedron.slackHittingTime`: closed slack sublevel sets, the first
  boundary hitting time `T`, and the inner slack-threshold stopping times `T_ε`.
* `Papers.arxiv_2510_04582.Polyhedron.IsDikinLangevinSolution`: localized multi-Brownian Itô
  solution predicate for the Dikin–Langevin SDE on `U°`, with global constructor
  `IsDikinLangevinSolution.of_global_ito`.
* `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_isMultiLocalItoProcess` and
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_log_slack_isMultiLocalItoProcess`:
  stopped face slack SDE and localized Itô formula for `log s_i(X_t)`.
* `Papers.arxiv_2510_04582.Polyhedron.logSlackExponent` and
  `Papers.arxiv_2510_04582.Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_ae_eq_exp`:
  global log-slack exponent process and stopped stochastic exponential identity.
* `Polyhedron.IsDikinLangevinSolution.boundaryHittingTime_eq_top_ae`,
  `Polyhedron.IsDikinLangevinSolution.forall_mem_strictInterior_ae`,
  `Polyhedron.IsDikinLangevinSolution.measure_forall_mem_strictInterior_eq_one`, and
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_boundaryHittingTime_ae_eq`:
  almost-sure non-attainment of the boundary (`T = ∞` a.s. and `ℙ(∀ t ≥ 0, X_t ∈ U°) = 1`).

## Source correspondence

* Section 3.1, Equation `\label{eq:dikin_langevin_sde}` (lines 165–181):
  `Polyhedron.dikinLangevinDrift`, `Polyhedron.dikinLangevinDiffusion`,
  `Polyhedron.boundaryHittingTime`, `Polyhedron.IsDikinLangevinSolution`.
* Section 3.1, Theorem 1 `\label{theorem:invariant_subspace}` (lines 187–193):
  `Polyhedron.IsDikinLangevinSolution.boundaryHittingTime_eq_top_ae`,
  `Polyhedron.IsDikinLangevinSolution.forall_mem_strictInterior_ae`,
  `Polyhedron.IsDikinLangevinSolution.measure_boundaryHittingTime_eq_top`,
  `Polyhedron.IsDikinLangevinSolution.measure_forall_mem_strictInterior_eq_one`.
* Section 3.1, Remark 1, Equations `\label{eq:dikin_langevin_sde_temperature}` and
  `\label{eq:dikin_langevin_sde_temperature_v2}` (lines 198–208):
  `Polyhedron.temperedDikinDriftV1`, `Polyhedron.temperedDikinDiffusionV1`,
  `Polyhedron.temperedDikinDriftV2`, `Polyhedron.temperedDikinDriftV2_eq`,
  `Polyhedron.temperedDikinDriftV1_eq_smul_v2`,
  `Polyhedron.IsDikinLangevinSolution.tempered_forall_mem_strictInterior_ae`.
* Appendix A, Section `\label{sec:proof_theorem_invariant_subspace}`,
  Equation `\label{eq:sde_slack}` and Part 3 (lines 906–961):
  `Polyhedron.slackDrift`, `Polyhedron.slackDiffusion`, `Polyhedron.slackNormDrift`,
  `Polyhedron.slackNormDiffusion`, `Polyhedron.abs_slackNormDrift_le`,
  `Polyhedron.norm_slackNormDiffusion_sq_le_two`,
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_isMultiLocalItoProcess`,
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_log_slack_isMultiLocalItoProcess`,
  `Polyhedron.logSlackExponent`,
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_ae_eq_exp`,
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_boundaryHittingTime_ae_eq`,
  `Polyhedron.IsDikinLangevinSolution.stoppedProcess_slack_boundaryHittingTime_pos_ae`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder Gradient NNReal ENNReal

namespace Papers.arxiv_2510_04582

namespace Polyhedron

variable {d K : ℕ}

/-! ### Section 1: Dikin–Langevin Drift, Diffusion, Tempered Variants, and Slack Coefficients -/

/-- Helper lemma expressing the Euclidean inner product as a vector `dotProduct`. -/
private theorem inner_eq_dotProduct' (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The drift vector `-C(x) ∇f(x) + ∇ · C(x)` of the overdamped Dikin–Langevin diffusion SDE. -/
noncomputable def dikinLangevinDrift (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) + P.dikinDivergence x

/-- Definitional unfolding of `Polyhedron.dikinLangevinDrift`. -/
theorem dikinLangevinDrift_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinLangevinDrift f x =
      -WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) + P.dikinDivergence x := rfl

/-- Coordinate evaluation of `Polyhedron.dikinLangevinDrift`. -/
@[simp, grind =]
theorem dikinLangevinDrift_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    P.dikinLangevinDrift f x p =
      -(P.dikinCovariance x *ᵥ (gradient f x).ofLp) p + P.dikinDivergence x p := rfl

/-- The diffusion matrix `√2 C(x)^{1/2}` of the overdamped Dikin–Langevin diffusion SDE. -/
noncomputable def dikinLangevinDiffusion (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt 2 • P.dikinSqrt x

/-- Definitional unfolding of `Polyhedron.dikinLangevinDiffusion`. -/
theorem dikinLangevinDiffusion_def (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinLangevinDiffusion x = Real.sqrt 2 • P.dikinSqrt x := rfl

/-- Entrywise evaluation of `Polyhedron.dikinLangevinDiffusion`. -/
@[simp, grind =]
theorem dikinLangevinDiffusion_apply (P : Polyhedron d K)
    (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.dikinLangevinDiffusion x p q = Real.sqrt 2 * P.dikinSqrt x p q := rfl

/-- The Dikin–Langevin diffusion matrix `√2 C(x)^{1/2}` is symmetric for every `x ∈ ℝ^d`. -/
theorem isSymm_dikinLangevinDiffusion (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    (P.dikinLangevinDiffusion x).IsSymm := by
  rw [dikinLangevinDiffusion_def]; exact (P.isSymm_dikinSqrt x).smul (Real.sqrt 2)

/-- Squaring the Dikin–Langevin diffusion matrix yields `2 C(x)`. -/
@[simp]
theorem dikinLangevinDiffusion_mul_self (P : Polyhedron d K) (x : EuclideanSpace ℝ (Fin d)) :
    P.dikinLangevinDiffusion x * P.dikinLangevinDiffusion x = (2 : ℝ) • P.dikinCovariance x := by
  rw [dikinLangevinDiffusion_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), P.dikinSqrt_mul_self x]

/-- First tempered Dikin–Langevin drift `-C(x) ∇f(x) + β⁻¹ (∇ · C(x))` at inverse temperature
`β`. -/
noncomputable def temperedDikinDriftV1 (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) + (1 / β) • P.dikinDivergence x

/-- Definitional unfolding of `Polyhedron.temperedDikinDriftV1`. -/
theorem temperedDikinDriftV1_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.temperedDikinDriftV1 f β x =
      -WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp) +
        (1 / β) • P.dikinDivergence x := rfl

/-- Coordinate evaluation of `Polyhedron.temperedDikinDriftV1`. -/
@[simp, grind =]
theorem temperedDikinDriftV1_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    P.temperedDikinDriftV1 f β x p =
      -(P.dikinCovariance x *ᵥ (gradient f x).ofLp) p + (1 / β) * P.dikinDivergence x p := rfl

/-- First tempered Dikin–Langevin diffusion matrix `√(2 / β) C(x)^{1/2}` at inverse temperature
`β`. -/
noncomputable def temperedDikinDiffusionV1 (P : Polyhedron d K)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt (2 / β) • P.dikinSqrt x

/-- Definitional unfolding of `Polyhedron.temperedDikinDiffusionV1`. -/
theorem temperedDikinDiffusionV1_def (P : Polyhedron d K)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.temperedDikinDiffusionV1 β x = Real.sqrt (2 / β) • P.dikinSqrt x := rfl

/-- Entrywise evaluation of `Polyhedron.temperedDikinDiffusionV1`. -/
@[simp, grind =]
theorem temperedDikinDiffusionV1_apply (P : Polyhedron d K)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
    P.temperedDikinDiffusionV1 β x p q = Real.sqrt (2 / β) * P.dikinSqrt x p q := rfl

/-- Squaring `temperedDikinDiffusionV1` for `β > 0` yields `(2 / β) C(x)`. -/
theorem temperedDikinDiffusionV1_mul_self (P : Polyhedron d K) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.temperedDikinDiffusionV1 β x * P.temperedDikinDiffusionV1 β x =
      (2 / β) • P.dikinCovariance x := by
  rw [temperedDikinDiffusionV1_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (div_nonneg zero_le_two hβ.le), P.dikinSqrt_mul_self x]

/-- Second tempered Dikin–Langevin drift `-β C(x) ∇f(x) + ∇ · C(x)` obtained by scaling the
objective potential `f` by `β`. -/
noncomputable def temperedDikinDriftV2 (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  P.dikinLangevinDrift (fun y ↦ β * f y) x

/-- Definitional unfolding of `Polyhedron.temperedDikinDriftV2`. -/
theorem temperedDikinDriftV2_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.temperedDikinDriftV2 f β x = P.dikinLangevinDrift (fun y ↦ β * f y) x := rfl

/-- Pointwise evaluation of `Polyhedron.temperedDikinDriftV2`. -/
@[simp, grind =]
theorem temperedDikinDriftV2_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.temperedDikinDriftV2 f β x = P.dikinLangevinDrift (fun y ↦ β * f y) x := rfl

/-- Helper lemma for the gradient of a scalar-multiplied function `y ↦ β * f y`. -/
private theorem gradient_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ β * f y) x = β • gradient f x := by
  simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv_const_mul hf β)

/-- Explicit expansion `temperedDikinDriftV2 f β x = -β C(x) ∇f(x) + ∇ · C(x)` at any point `x`
where `f` is differentiable. -/
theorem temperedDikinDriftV2_eq (P : Polyhedron d K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    P.temperedDikinDriftV2 f β x =
      -(β • WithLp.toLp 2 (P.dikinCovariance x *ᵥ (gradient f x).ofLp)) +
        P.dikinDivergence x := by
  ext p; simp [dikinLangevinDrift_apply, gradient_const_mul β hf, Matrix.mulVec_smul]

/-- The two tempered Dikin–Langevin drifts are related by the time-rescaling factor `1 / β`:
`temperedDikinDriftV1 f β x = (1 / β) • temperedDikinDriftV2 f β x` when `β ≠ 0`. -/
theorem temperedDikinDriftV1_eq_smul_v2 (P : Polyhedron d K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : β ≠ 0) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    P.temperedDikinDriftV1 f β x = (1 / β) • P.temperedDikinDriftV2 f β x := by
  rw [P.temperedDikinDriftV2_eq β hf]
  ext p
  change -(P.dikinCovariance x *ᵥ (gradient f x).ofLp) p + (1 / β) * P.dikinDivergence x p =
    (1 / β) * (-(β * (P.dikinCovariance x *ᵥ (gradient f x).ofLp) p) + P.dikinDivergence x p)
  have h1 : (1 / β) * -(β * (P.dikinCovariance x *ᵥ (gradient f x).ofLp) p) =
      -(P.dikinCovariance x *ᵥ (gradient f x).ofLp) p := by field_simp [hβ]
  linarith

/-- The drift coefficient `-⟪a_i, -C(x) ∇f(x) + ∇ · C(x)⟫ = a_iᵀ C(x) ∇f(x) - a_iᵀ (∇ · C)(x)`
of the `i`-th face slack process `S_t = s_i(X_t)`. -/
noncomputable def slackDrift (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪P.a i, P.dikinLangevinDrift f x⟫

/-- Definitional unfolding of `Polyhedron.slackDrift`. -/
theorem slackDrift_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackDrift f i x = -⟪P.a i, P.dikinLangevinDrift f x⟫ := rfl

/-- Pointwise evaluation of `Polyhedron.slackDrift`. -/
@[simp, grind =]
theorem slackDrift_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackDrift f i x = -⟪P.a i, P.dikinLangevinDrift f x⟫ := rfl

/-- Expansion of `Polyhedron.slackDrift` as `a_iᵀ C(x) ∇f(x) - ⟪a_i, ∇ · C(x)⟫`. -/
theorem slackDrift_eq (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackDrift f i x =
      dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (gradient f x).ofLp) -
        ⟪P.a i, P.dikinDivergence x⟫ := by
  rw [slackDrift_def, dikinLangevinDrift_def, inner_add_right, inner_neg_right,
    inner_eq_dotProduct' (P.a i)]
  change -(-dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (gradient f x).ofLp) +
    ⟪P.a i, P.dikinDivergence x⟫) = _
  ring

/-- Coordinate sum formula `slackDrift f i x = -∑_p a_{i,p} (dikinLangevinDrift f x)_p`. -/
theorem slackDrift_eq_neg_sum (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackDrift f i x = -∑ p : Fin d, P.a i p * P.dikinLangevinDrift f x p := by
  rw [slackDrift_def, inner_eq_dotProduct', dotProduct]

/-- Order-`s_i(x)` upper bound on the face slack drift on `U°`:
`|slackDrift f i x| ≤ (√M G + 2 K) s_i(x)` whenever `‖∇f(x)‖ ≤ G`. -/
theorem abs_slackDrift_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) (hG : ‖gradient f x‖ ≤ G) (i : Fin K) :
    |P.slackDrift f i x| ≤
      (Real.sqrt P.covarianceUpperBound * G + 2 * (K : ℝ)) * P.slack i x := by
  rw [P.slackDrift_eq f i x]
  have h1 := P.abs_inner_dikinCovariance_grad_le hcomp hx i hG
  have h2 := P.abs_inner_dikinDivergence_le hcomp hx i
  calc
    |dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (gradient f x).ofLp) -
        ⟪P.a i, P.dikinDivergence x⟫|
      ≤ |dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (gradient f x).ofLp)| +
          |⟪P.a i, P.dikinDivergence x⟫| := abs_sub _ _
    _ ≤ P.slack i x * Real.sqrt P.covarianceUpperBound * G + 2 * (K : ℝ) * P.slack i x :=
        add_le_add h1 h2
    _ = (Real.sqrt P.covarianceUpperBound * G + 2 * (K : ℝ)) * P.slack i x := by ring

/-- The diffusion vector `-√2 C(x)^{1/2} a_i ∈ ℝ^d` of the `i`-th face slack process
`S_t = s_i(X_t)`. -/
noncomputable def slackDiffusion (P : Polyhedron d K)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -WithLp.toLp 2 (P.dikinLangevinDiffusion x *ᵥ (P.a i).ofLp)

/-- Definitional unfolding of `Polyhedron.slackDiffusion`. -/
theorem slackDiffusion_def (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackDiffusion i x = -WithLp.toLp 2 (P.dikinLangevinDiffusion x *ᵥ (P.a i).ofLp) := rfl

/-- Coordinate evaluation of `Polyhedron.slackDiffusion`. -/
@[simp, grind =]
theorem slackDiffusion_apply (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    P.slackDiffusion i x k = -(P.dikinLangevinDiffusion x *ᵥ (P.a i).ofLp) k := rfl

/-- By symmetry of `dikinLangevinDiffusion`, the `k`-th coordinate of `slackDiffusion i x` equals
`-∑_p a_{i,p} (dikinLangevinDiffusion x)_{p,k}`. -/
theorem slackDiffusion_eq_neg_sum (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    P.slackDiffusion i x k = -∑ p : Fin d, P.a i p * P.dikinLangevinDiffusion x p k := by
  rw [slackDiffusion_apply, mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsymm : P.dikinLangevinDiffusion x k p = P.dikinLangevinDiffusion x p k :=
    congrFun (congrFun (P.isSymm_dikinLangevinDiffusion x).eq p) k
  rw [hsymm, mul_comm]

/-- Squared Euclidean norm identity `‖slackDiffusion i x‖² = 2 (a_iᵀ C(x) a_i)`. -/
theorem norm_slackDiffusion_sq (P : Polyhedron d K) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    ‖P.slackDiffusion i x‖ ^ 2 =
      2 * dotProduct (P.a i).ofLp (P.dikinCovariance x *ᵥ (P.a i).ofLp) := by
  have h1 : P.slackDiffusion i x =
      -(Real.sqrt 2 • WithLp.toLp 2 (P.dikinSqrt x *ᵥ (P.a i).ofLp)) := by
    ext k; simp [slackDiffusion_apply, dikinLangevinDiffusion_def, smul_mulVec]
  rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), P.norm_dikinSqrt_mulVec_sq x (P.a i)]

/-- Order-`s_i(x)` bound `‖slackDiffusion i x‖ ≤ √2 s_i(x)` on `U°`. -/
theorem norm_slackDiffusion_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (i : Fin K) :
    ‖P.slackDiffusion i x‖ ≤ Real.sqrt 2 * P.slack i x := by
  have h1 : P.slackDiffusion i x =
      -(Real.sqrt 2 • WithLp.toLp 2 (P.dikinSqrt x *ᵥ (P.a i).ofLp)) := by
    ext k; simp [slackDiffusion_apply, dikinLangevinDiffusion_def, smul_mulVec]
  rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_mul_of_nonneg_left (P.norm_dikinSqrt_mulVec_le_slack hcomp hx i)
    (Real.sqrt_nonneg 2)

/-- The normalized geometric Brownian motion drift coefficient
`μ_i(x) = (a_iᵀ C(x) ∇f(x) - a_iᵀ (∇ · C)(x)) / s_i(x)` on `U°`, extended by `0` outside `U°`. -/
noncomputable def slackNormDrift (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ P.strictInterior then P.slackDrift f i x / P.slack i x else 0

/-- Definitional unfolding of `Polyhedron.slackNormDrift`. -/
theorem slackNormDrift_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackNormDrift f i x =
      by classical exact if x ∈ P.strictInterior then P.slackDrift f i x / P.slack i x else 0 :=
  rfl

/-- Evaluation of `Polyhedron.slackNormDrift` on the strict interior `U°`. -/
theorem slackNormDrift_of_mem (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    P.slackNormDrift f i x = P.slackDrift f i x / P.slack i x := by
  classical rw [slackNormDrift_def, ite_eq_left hx]

/-- Evaluation of `Polyhedron.slackNormDrift` outside the strict interior `U°`. -/
theorem slackNormDrift_of_notMem (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ P.strictInterior) :
    P.slackNormDrift f i x = 0 := by
  classical rw [slackNormDrift_def, ite_eq_right hx]

/-- The normalized geometric Brownian motion diffusion vector
`ζ_i(x) = -√2 C(x)^{1/2} a_i / s_i(x) ∈ ℝ^d` on `U°`, extended by `0` outside `U°`. -/
noncomputable def slackNormDiffusion (P : Polyhedron d K)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if x ∈ P.strictInterior then (P.slack i x)⁻¹ • P.slackDiffusion i x else 0

/-- Definitional unfolding of `Polyhedron.slackNormDiffusion`. -/
theorem slackNormDiffusion_def (P : Polyhedron d K)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    P.slackNormDiffusion i x =
      by classical exact if x ∈ P.strictInterior then
        (P.slack i x)⁻¹ • P.slackDiffusion i x else 0 := rfl

/-- Evaluation of `Polyhedron.slackNormDiffusion` on the strict interior `U°`. -/
theorem slackNormDiffusion_of_mem (P : Polyhedron d K)
    (i : Fin K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    P.slackNormDiffusion i x = (P.slack i x)⁻¹ • P.slackDiffusion i x := by
  classical rw [slackNormDiffusion_def, ite_eq_left hx]

/-- Coordinate evaluation of `Polyhedron.slackNormDiffusion` on the strict interior `U°`. -/
theorem slackNormDiffusion_apply_of_mem (P : Polyhedron d K)
    (i : Fin K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) (k : Fin d) :
    P.slackNormDiffusion i x k = (P.slack i x)⁻¹ * P.slackDiffusion i x k := by
  rw [P.slackNormDiffusion_of_mem i hx]; rfl

/-- Evaluation of `Polyhedron.slackNormDiffusion` outside the strict interior `U°`. -/
theorem slackNormDiffusion_of_notMem (P : Polyhedron d K)
    (i : Fin K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ P.strictInterior) :
    P.slackNormDiffusion i x = 0 := by
  classical rw [slackNormDiffusion_def, ite_eq_right hx]

/-- Multiplicative factorization `slackDrift f i x = s_i(x) * μ_i(x)` on `U°`. -/
theorem slackDrift_eq_slack_mul_slackNormDrift (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictInterior) :
    P.slackDrift f i x = P.slack i x * P.slackNormDrift f i x := by
  rw [P.slackNormDrift_of_mem f i hx, mul_div_cancel₀ _ (hx i).ne']

/-- Multiplicative factorization `slackDiffusion i x = s_i(x) • ζ_i(x)` on `U°`. -/
theorem slackDiffusion_eq_slack_smul_slackNormDiffusion (P : Polyhedron d K)
    (i : Fin K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictInterior) :
    P.slackDiffusion i x = P.slack i x • P.slackNormDiffusion i x := by
  rw [P.slackNormDiffusion_of_mem i hx, smul_smul, mul_inv_cancel₀ (hx i).ne', one_smul]

/-- Global uniform bound `|μ_i(x)| ≤ √M G + 2 K` valid for all `x ∈ ℝ^d`. -/
theorem abs_slackNormDrift_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G) (i : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    |P.slackNormDrift f i x| ≤ Real.sqrt P.covarianceUpperBound * G + 2 * (K : ℝ) := by
  by_cases hx : x ∈ P.strictInterior
  · rw [P.slackNormDrift_of_mem f i hx, abs_div, abs_of_pos (hx i), div_le_iff₀ (hx i)]
    exact P.abs_slackDrift_le hcomp hx (hG x hx) i
  · rw [P.slackNormDrift_of_notMem f i hx, abs_zero]; positivity

/-- Global uniform Euclidean norm bound `‖ζ_i(x)‖ ≤ √2` valid for all `x ∈ ℝ^d`. -/
theorem norm_slackNormDiffusion_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    ‖P.slackNormDiffusion i x‖ ≤ Real.sqrt 2 := by
  by_cases hx : x ∈ P.strictInterior
  · rw [P.slackNormDiffusion_of_mem i hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hx i).le),
      inv_mul_le_iff₀ (hx i), mul_comm]
    exact P.norm_slackDiffusion_le hcomp hx i
  · rw [P.slackNormDiffusion_of_notMem i hx, norm_zero]; exact Real.sqrt_nonneg 2

/-- Global uniform squared Euclidean norm bound `‖ζ_i(x)‖² ≤ 2` valid for all `x ∈ ℝ^d`. -/
theorem norm_slackNormDiffusion_sq_le_two (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    ‖P.slackNormDiffusion i x‖ ^ 2 ≤ 2 := by
  calc
    ‖P.slackNormDiffusion i x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (P.norm_slackNormDiffusion_le hcomp i x) 2
    _ = 2 := Real.sq_sqrt (by norm_num)

/-- Global uniform coordinate-sum squared bound `∑_k ζ_{i,k}(x)² ≤ 2` valid for all `x ∈ ℝ^d`. -/
theorem sum_slackNormDiffusion_sq_le_two (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, (P.slackNormDiffusion i x k) ^ 2 ≤ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq]; exact P.norm_slackNormDiffusion_sq_le_two hcomp i x

/-- Global uniform coordinate bound `|ζ_{i,k}(x)| ≤ √2` valid for all `x ∈ ℝ^d` and `k : Fin d`. -/
theorem abs_slackNormDiffusion_coord_le (P : Polyhedron d K) (hcomp : IsCompact P.carrier)
    (i : Fin K) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |P.slackNormDiffusion i x k| ≤ Real.sqrt 2 := by
  have hsq : (P.slackNormDiffusion i x k) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact (Finset.single_le_sum (f := fun j : Fin d ↦ (P.slackNormDiffusion i x j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (P.sum_slackNormDiffusion_sq_le_two hcomp i x)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (Real.sqrt_nonneg 2)] at habs

/-! ### Section 2: Boundary Hitting Time `T` and Inner Slack Exhaustion Stopping Times `T_ε` -/

/-- The closed threshold sublevel set `{x ∈ ℝ^d : ∃ i, s_i(x) ≤ ε}` where at least one face slack
is at most `ε`. -/
def slackSublevel (P : Polyhedron d K) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ i : Fin K, P.slack i x ≤ ε}

/-- Definitional unfolding of `Polyhedron.slackSublevel`. -/
theorem slackSublevel_def (P : Polyhedron d K) (ε : ℝ) :
    P.slackSublevel ε = {x | ∃ i : Fin K, P.slack i x ≤ ε} := rfl

/-- Membership in `Polyhedron.slackSublevel`. -/
@[simp, grind =]
theorem mem_slackSublevel {P : Polyhedron d K} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.slackSublevel ε ↔ ∃ i : Fin K, P.slack i x ≤ ε := Iff.rfl

/-- Monotonicity of `Polyhedron.slackSublevel` in the threshold `ε`. -/
theorem slackSublevel_mono (P : Polyhedron d K) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    P.slackSublevel ε₁ ⊆ P.slackSublevel ε₂ :=
  fun _ ⟨i, hi⟩ ↦ ⟨i, hi.trans h⟩

/-- The slack sublevel set `P.slackSublevel ε` is closed in `ℝ^d` for every `ε ∈ ℝ`. -/
theorem isClosed_slackSublevel (P : Polyhedron d K) (ε : ℝ) :
    IsClosed (P.slackSublevel ε) := by
  have h : P.slackSublevel ε = ⋃ i : Fin K, {x | P.slack i x ≤ ε} := by ext x; simp
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_le (P.continuous_slack i) continuous_const

/-- At threshold `ε = 0`, `P.slackSublevel 0` is the complement `P.strictInteriorᶜ` of the strict
interior `U°`. -/
theorem slackSublevel_zero_eq_compl_strictInterior (P : Polyhedron d K) :
    P.slackSublevel 0 = P.strictInteriorᶜ := by
  ext x; simp [mem_slackSublevel, mem_strictInterior]

/-- The first boundary hitting time `T = inf {t ≥ 0 : X_t ∉ U°}` of a continuous process `X`. -/
noncomputable def boundaryHittingTime (P : Polyhedron d K)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) : WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter X P.strictInteriorᶜ 0 ω

/-- Definitional unfolding of `Polyhedron.boundaryHittingTime`. -/
theorem boundaryHittingTime_def (P : Polyhedron d K)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)) :
    P.boundaryHittingTime X = MeasureTheory.hittingAfter X P.strictInteriorᶜ 0 := rfl

/-- Pointwise evaluation of `Polyhedron.boundaryHittingTime`. -/
@[simp, grind =]
theorem boundaryHittingTime_apply (P : Polyhedron d K)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.boundaryHittingTime X ω = MeasureTheory.hittingAfter X P.strictInteriorᶜ 0 ω := rfl

/-- The inner slack-threshold hitting time `T_ε = inf {t ≥ 0 : ∃ i, s_i(X_t) ≤ ε}`. -/
noncomputable def slackHittingTime (P : Polyhedron d K) (ε : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) : WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter X (P.slackSublevel ε) 0 ω

/-- Definitional unfolding of `Polyhedron.slackHittingTime`. -/
theorem slackHittingTime_def (P : Polyhedron d K) (ε : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)) :
    P.slackHittingTime ε X = MeasureTheory.hittingAfter X (P.slackSublevel ε) 0 := rfl

/-- Pointwise evaluation of `Polyhedron.slackHittingTime`. -/
@[simp, grind =]
theorem slackHittingTime_apply (P : Polyhedron d K) (ε : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.slackHittingTime ε X ω = MeasureTheory.hittingAfter X (P.slackSublevel ε) 0 ω := rfl

/-- At `ε = 0`, the slack hitting time `T_0` coincides with the first boundary hitting time `T`. -/
@[simp]
theorem slackHittingTime_zero_eq_boundaryHittingTime (P : Polyhedron d K)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)) :
    P.slackHittingTime 0 X = P.boundaryHittingTime X := by
  ext ω; simp [slackHittingTime_apply, boundaryHittingTime_apply,
    P.slackSublevel_zero_eq_compl_strictInterior]

/-- Antitonicity of `slackHittingTime`: larger slack thresholds are hit no later than smaller
thresholds. -/
theorem slackHittingTime_anti (P : Polyhedron d K) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.slackHittingTime ε₂ X ω ≤ P.slackHittingTime ε₁ X ω :=
  hittingAfter_anti X 0 (P.slackSublevel_mono h) ω

/-- Monotonicity (antitonicity) of `slackHittingTime` in the threshold `ε`: for `ε₁ ≤ ε₂`,
`P.slackHittingTime ε₂ X ω ≤ P.slackHittingTime ε₁ X ω`. -/
theorem slackHittingTime_mono (P : Polyhedron d K) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.slackHittingTime ε₂ X ω ≤ P.slackHittingTime ε₁ X ω :=
  P.slackHittingTime_anti h X ω

/-- For any `ε ≥ 0`, the inner slack hitting time `T_ε` is bounded above by the boundary hitting
time `T`. -/
theorem slackHittingTime_le_boundaryHittingTime (P : Polyhedron d K) {ε : ℝ} (hε : 0 ≤ ε)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.slackHittingTime ε X ω ≤ P.boundaryHittingTime X ω := by
  rw [← P.slackHittingTime_zero_eq_boundaryHittingTime X]
  exact P.slackHittingTime_anti hε X ω

/-- The boundary hitting time `T` equals `⊤` (`∞`) if and only if the trajectory `t ↦ X_t(ω)`
remains in the strict interior `U°` for all `t ≥ 0`. -/
theorem boundaryHittingTime_eq_top_iff (P : Polyhedron d K)
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : MultiWienerSpace (Fin d)) :
    P.boundaryHittingTime X ω = ⊤ ↔ ∀ t : ℝ≥0, X t ω ∈ P.strictInterior := by
  rw [boundaryHittingTime_apply, hittingAfter_eq_top_iff]; simp

/-- Along a continuous trajectory starting with all face slacks strictly above `ε`, every face
slack remains at least `ε` at all times `t ≤ T_ε`. -/
theorem le_slack_of_le_slackHittingTime (P : Polyhedron d K) {ε : ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ω : MultiWienerSpace (Fin d)} (hc : Continuous (fun t ↦ X t ω))
    (h0 : ∀ j : Fin K, ε < P.slack j (X 0 ω)) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω) (i : Fin K) :
    ε ≤ P.slack i (X t ω) := by
  by_cases ht0 : t = 0
  · rw [ht0]; exact (h0 i).le
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
    by_contra hlt; push Not at hlt
    have hcont_i : Continuous (fun s : ℝ≥0 ↦ P.slack i (X s ω)) := (P.continuous_slack i).comp hc
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.eventually_nhds_iff.mp ((hcont_i.tendsto t).eventually (Iio_mem_nhds hlt))
    let m : ℝ := min (δ / 2) ((t : ℝ) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr ht_pos))
    let v : ℝ≥0 := ((t : ℝ) - m).toNNReal
    have hv_coe : (v : ℝ) = (t : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((t : ℝ) / 2), t.coe_nonneg])
    have hv_dist : dist v t < δ := by
      rw [NNReal.dist_eq, hv_coe, show (t : ℝ) - m - t = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((t : ℝ) / 2)]
    have hv_lt : (v : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith)
    have hv_mem : X v ω ∈ P.slackSublevel ε := ⟨i, (hball hv_dist).le⟩
    exact hv_lt.not_ge (ht.trans (hittingAfter_le_of_mem zero_le hv_mem))

/-- Along a continuous trajectory with `0 < ε < s_j(X_0(ω))` for all `j`, the trajectory remains in
the strict interior `U°` at all times `t ≤ T_ε`. -/
theorem mem_strictInterior_of_le_slackHittingTime (P : Polyhedron d K) {ε : ℝ} (hε : 0 < ε)
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ω : MultiWienerSpace (Fin d)} (hc : Continuous (fun t ↦ X t ω))
    (h0 : ∀ j : Fin K, ε < P.slack j (X 0 ω)) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω) :
    X t ω ∈ P.strictInterior :=
  fun i ↦ lt_of_lt_of_le hε (P.le_slack_of_le_slackHittingTime hc h0 ht i)

/-- Along a continuous trajectory starting at `X_0(ω) ∈ U°`, if the boundary hitting time `T(ω)` is
finite, then `T(ω) = u` for some `u : ℝ≥0` at which `X_u(ω) ∈ ∂U` and
`\mathrm{dist}(X_u(ω), \partial U) = 0`. -/
theorem exists_mem_frontier_and_infDist_zero_of_boundaryHittingTime_ne_top (P : Polyhedron d K)
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ω : MultiWienerSpace (Fin d)} (hc : Continuous (fun t ↦ X t ω))
    (h0 : X 0 ω ∈ P.strictInterior) (hfin : P.boundaryHittingTime X ω ≠ ⊤) :
    ∃ u : ℝ≥0, P.boundaryHittingTime X ω = u ∧
      X u ω ∈ frontier P.carrier ∧ Metric.infDist (X u ω) (frontier P.carrier) = 0 := by
  have hfin0 : P.slackHittingTime 0 X ω ≠ ⊤ := by
    rwa [P.slackHittingTime_zero_eq_boundaryHittingTime X]
  obtain ⟨u, hu_eq, _, hu_mem⟩ := (P.isClosed_slackSublevel 0).exists_hittingAfter_eq hc hfin0
  have hu_le : (u : WithTop ℝ≥0) ≤ P.slackHittingTime 0 X ω := by
    rw [slackHittingTime_apply, hu_eq]
  have hcarr : X u ω ∈ P.carrier := fun i ↦ P.le_slack_of_le_slackHittingTime hc h0 hu_le i
  rcases hu_mem with ⟨i, hi_le⟩
  have hi_eq : P.slack i (X u ω) = 0 := le_antisymm hi_le (hcarr i)
  have hfront : X u ω ∈ frontier P.carrier := by
    rw [P.frontier_carrier_eq ⟨X 0 ω, h0⟩]; exact ⟨hcarr, i, hi_eq⟩
  refine ⟨u, ?_, hfront, Metric.infDist_zero_of_mem hfront⟩
  rw [← P.slackHittingTime_zero_eq_boundaryHittingTime X, slackHittingTime_apply, hu_eq]

/-- Coordinatewise strong predictability of a process `X : ℝ≥0 → MultiWienerSpace (Fin d) →
EuclideanSpace ℝ (Fin d)` implies `Adapted (multiWienerFiltration (Fin d)) X`. -/
private theorem adapted_of_isStronglyPredictable_coord
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ p : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ X t ω p)) :
    Adapted (multiWienerFiltration (Fin d)) X := by
  intro t
  have heq : X t = ∑ p : Fin d, fun ω ↦ X t ω p • EuclideanSpace.single p (1 : ℝ) := by
    ext ω q; simp [Pi.single_apply]
  rw [heq]
  exact (Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
    ((hX p).stronglyAdapted t).smul_const (EuclideanSpace.single p (1 : ℝ))).measurable

/-- For any continuous process `X` whose coordinates are strongly predictable with respect to
`multiWienerFiltration (Fin d)`, the slack hitting time `T_ε` is a stopping time. -/
theorem isStoppingTime_slackHittingTime (P : Polyhedron d K) (ε : ℝ)
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ p : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ X t ω p))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) :
    IsStoppingTime (multiWienerFiltration (Fin d)) (P.slackHittingTime ε X) :=
  (adapted_of_isStronglyPredictable_coord hX).isStoppingTime_hittingAfter_of_isClosed hc
    (P.isClosed_slackSublevel ε) 0

/-- For any continuous process `X` whose coordinates are strongly predictable with respect to
`multiWienerFiltration (Fin d)`, the first boundary hitting time `T` is a stopping time. -/
theorem isStoppingTime_boundaryHittingTime (P : Polyhedron d K)
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ p : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ X t ω p))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) :
    IsStoppingTime (multiWienerFiltration (Fin d)) (P.boundaryHittingTime X) := by
  rw [← P.slackHittingTime_zero_eq_boundaryHittingTime X]
  exact P.isStoppingTime_slackHittingTime 0 hX hc

/-! ### Section 3: Dikin–Langevin Solution Structure, Slack SDE, and Log-Slack Itô Formula -/

/-- A continuous, coordinatewise strongly predictable process `X : ℝ≥0 → MultiWienerSpace (Fin d) →
EuclideanSpace ℝ (Fin d)` starting at `X_0 = x_0` is a localized solution of the Dikin–Langevin SDE
on `U°` if for every inner slack threshold `ε > 0`, the process stopped at `T_ε` satisfies the
multi-Brownian Itô equation with drift `P.dikinLangevinDrift f` and diffusion
`P.dikinLangevinDiffusion`. -/
structure IsDikinLangevinSolution (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Deterministic initial condition `X_0(ω) = x_0`. -/
  init_eq : ∀ ω, X 0 ω = x₀
  /-- Sample-path continuity of `t ↦ X_t(ω)`. -/
  continuous_X : ∀ ω, Continuous (fun t ↦ X t ω)
  /-- Coordinatewise strong predictability of `X`. -/
  isStronglyPredictable_coord :
    ∀ p : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d)) (fun t ω ↦ X t ω p)
  /-- Coordinatewise strong predictability of the composite drift `P.dikinLangevinDrift f (X_t)`. -/
  isStronglyPredictable_drift :
    ∀ p : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.dikinLangevinDrift f (X t ω) p)
  /-- Entrywise strong predictability of the composite diffusion
  `P.dikinLangevinDiffusion (X_t)`. -/
  isStronglyPredictable_diffusion :
    ∀ p k : Fin d, IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.dikinLangevinDiffusion (X t ω) p k)
  /-- Localized Itô SDE satisfied up to every inner slack-threshold stopping time `T_ε`
  (`ε > 0`). -/
  stopped_ito :
    ∀ (ε : ℝ), 0 < ε → ∀ p : Fin d,
      IsMultiLocalItoProcess
        (MeasureTheory.stoppedProcess (fun t ω ↦ X t ω p) (P.slackHittingTime ε X))
        (fun _ ↦ x₀ p)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
          P.dikinLangevinDrift f (X t ω) p else 0)
        (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
          P.dikinLangevinDiffusion (X t ω) p k else 0)

namespace IsDikinLangevinSolution

variable {P : Polyhedron d K} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Any global coordinatewise `IsMultiLocalItoProcess` with initial state `x₀`, continuous sample
paths, drift `P.dikinLangevinDrift f`, and diffusion `P.dikinLangevinDiffusion` satisfies
`P.IsDikinLangevinSolution f x₀ X`. -/
theorem of_global_ito (hinit : ∀ ω, X 0 ω = x₀) (hcont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hito : ∀ p : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω p) (fun _ ↦ x₀ p)
      (fun t ω ↦ P.dikinLangevinDrift f (X t ω) p)
      (fun k t ω ↦ P.dikinLangevinDiffusion (X t ω) p k)) :
    P.IsDikinLangevinSolution f x₀ X where
  init_eq := hinit
  continuous_X := hcont
  isStronglyPredictable_coord := fun p ↦ (hito p).isStronglyPredictable_X
  isStronglyPredictable_drift := fun p ↦ (hito p).isStronglyPredictable_drift
  isStronglyPredictable_diffusion := fun p k ↦
    ((hito p).locallyBrownianIntegrable_diff k).isStronglyPredictable
  stopped_ito := fun ε _ p ↦
    (hito p).stoppedProcess
      (P.isStoppingTime_slackHittingTime ε (fun q ↦ (hito q).isStronglyPredictable_X) hcont)

/-- The slack hitting time `T_ε` of a Dikin–Langevin solution `X` is a stopping time for every
`ε ∈ ℝ`. -/
theorem isStoppingTime_slackHittingTime (hX : P.IsDikinLangevinSolution f x₀ X) (ε : ℝ) :
    IsStoppingTime (multiWienerFiltration (Fin d)) (P.slackHittingTime ε X) :=
  P.isStoppingTime_slackHittingTime ε hX.isStronglyPredictable_coord hX.continuous_X

/-- The boundary hitting time `T` of a Dikin–Langevin solution `X` is a stopping time. -/
theorem isStoppingTime_boundaryHittingTime (hX : P.IsDikinLangevinSolution f x₀ X) :
    IsStoppingTime (multiWienerFiltration (Fin d)) (P.boundaryHittingTime X) :=
  P.isStoppingTime_boundaryHittingTime hX.isStronglyPredictable_coord hX.continuous_X

/-- Each face slack process `(t, ω) ↦ P.slack i (X t ω)` of a Dikin–Langevin solution is strongly
predictable. -/
theorem isStronglyPredictable_slack (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    IsStronglyPredictable (multiWienerFiltration (Fin d)) (fun t ω ↦ P.slack i (X t ω)) := by
  change StronglyMeasurable[(multiWienerFiltration (Fin d)).predictable] _
  have heq : Function.uncurry (fun t (ω : MultiWienerSpace (Fin d)) ↦ P.slack i (X t ω)) =
      (fun _ ↦ P.b i) - ∑ p : Fin d, Function.uncurry (fun t ω ↦ P.a i p * X t ω p) := by
    ext ⟨t, ω⟩; simp [Polyhedron.slack_apply, Polyhedron.inner_eq_dotProduct', dotProduct]
  rw [heq]
  exact stronglyMeasurable_const.sub
    (Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
      (hX.isStronglyPredictable_coord p).const_mul (P.a i p))

/-- The face slack drift process `(t, ω) ↦ P.slackDrift f i (X t ω)` of a Dikin–Langevin solution
is strongly predictable. -/
theorem isStronglyPredictable_slackDrift (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.slackDrift f i (X t ω)) := by
  change StronglyMeasurable[(multiWienerFiltration (Fin d)).predictable] _
  have heq : Function.uncurry (fun t (ω : MultiWienerSpace (Fin d)) ↦ P.slackDrift f i (X t ω)) =
      -∑ p : Fin d, Function.uncurry (fun t ω ↦ P.a i p * P.dikinLangevinDrift f (X t ω) p) := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry, P.slackDrift_eq_neg_sum, Pi.neg_apply, Finset.sum_apply]
  rw [heq]
  exact (Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
    (hX.isStronglyPredictable_drift p).const_mul (P.a i p)).neg

/-- Each coordinate `(t, ω) ↦ P.slackDiffusion i (X t ω) k` of the face slack diffusion of a
Dikin–Langevin solution is strongly predictable. -/
theorem isStronglyPredictable_slackDiffusion (hX : P.IsDikinLangevinSolution f x₀ X)
    (i : Fin K) (k : Fin d) :
    IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.slackDiffusion i (X t ω) k) := by
  change StronglyMeasurable[(multiWienerFiltration (Fin d)).predictable] _
  have heq : Function.uncurry
        (fun t (ω : MultiWienerSpace (Fin d)) ↦ P.slackDiffusion i (X t ω) k) =
      -∑ p : Fin d, Function.uncurry
        (fun t ω ↦ P.a i p * P.dikinLangevinDiffusion (X t ω) p k) := by
    ext ⟨t, ω⟩
    simp only [Function.uncurry, P.slackDiffusion_eq_neg_sum, Pi.neg_apply, Finset.sum_apply]
  rw [heq]
  exact (Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
    (hX.isStronglyPredictable_diffusion p k).const_mul (P.a i p)).neg

/-- The predictable set `{(t, ω) : X_t(ω) ∈ U°}` is measurable in the predictable σ-algebra of
`multiWienerFiltration (Fin d)`. -/
private theorem measurableSet_predictable_mem_strictInterior
    (hX : P.IsDikinLangevinSolution f x₀ X) :
    @MeasurableSet (ℝ≥0 × MultiWienerSpace (Fin d))
      (multiWienerFiltration (Fin d)).predictable
      {q | X q.1 q.2 ∈ P.strictInterior} := by
  let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) :=
    (multiWienerFiltration (Fin d)).predictable
  have heq : {q : ℝ≥0 × MultiWienerSpace (Fin d) | X q.1 q.2 ∈ P.strictInterior} =
      ⋂ j : Fin K, Function.uncurry (fun t ω ↦ P.slack j (X t ω)) ⁻¹' Set.Ioi 0 := by
    ext ⟨t, ω⟩; simp [Polyhedron.mem_strictInterior]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (hX.isStronglyPredictable_slack j).measurable measurableSet_Ioi

/-- The normalized geometric Brownian motion drift process `(t, ω) ↦ P.slackNormDrift f i (X t ω)`
is strongly predictable. -/
theorem isStronglyPredictable_slackNormDrift (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.slackNormDrift f i (X t ω)) := by
  classical
  let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) :=
    (multiWienerFiltration (Fin d)).predictable
  change StronglyMeasurable _
  have heq : Function.uncurry
        (fun t (ω : MultiWienerSpace (Fin d)) ↦ P.slackNormDrift f i (X t ω)) =
      Set.indicator {q | X q.1 q.2 ∈ P.strictInterior}
        (fun q ↦ P.slackDrift f i (X q.1 q.2) / P.slack i (X q.1 q.2)) := by
    ext ⟨t, ω⟩; simp [Polyhedron.slackNormDrift_def, Set.indicator_apply]
  rw [heq]
  exact (((hX.isStronglyPredictable_slackDrift i).measurable.div
    (hX.isStronglyPredictable_slack i).measurable).stronglyMeasurable).indicator
    hX.measurableSet_predictable_mem_strictInterior

/-- Each coordinate `(t, ω) ↦ P.slackNormDiffusion i (X t ω) k` of the normalized geometric
Brownian motion diffusion is strongly predictable. -/
theorem isStronglyPredictable_slackNormDiffusion (hX : P.IsDikinLangevinSolution f x₀ X)
    (i : Fin K) (k : Fin d) :
    IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun t ω ↦ P.slackNormDiffusion i (X t ω) k) := by
  classical
  let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) :=
    (multiWienerFiltration (Fin d)).predictable
  change StronglyMeasurable _
  have heq : Function.uncurry
        (fun t (ω : MultiWienerSpace (Fin d)) ↦ P.slackNormDiffusion i (X t ω) k) =
      Set.indicator {q | X q.1 q.2 ∈ P.strictInterior}
        (fun q ↦ (P.slack i (X q.1 q.2))⁻¹ * P.slackDiffusion i (X q.1 q.2) k) := by
    ext ⟨t, ω⟩
    dsimp only [Function.uncurry]
    by_cases hmem : X t ω ∈ P.strictInterior
    · rw [P.slackNormDiffusion_of_mem i hmem,
        Set.indicator_of_mem (show (t, ω) ∈ {q | X q.1 q.2 ∈ P.strictInterior} from hmem)]
      rfl
    · rw [P.slackNormDiffusion_of_notMem i hmem,
        Set.indicator_of_notMem (show (t, ω) ∉ {q | X q.1 q.2 ∈ P.strictInterior} from hmem)]
      rfl
  rw [heq]
  exact (((hX.isStronglyPredictable_slack i).measurable.inv.mul
    (hX.isStronglyPredictable_slackDiffusion i k).measurable).stronglyMeasurable).indicator
    hX.measurableSet_predictable_mem_strictInterior

/-- Finite sum closure for `IsMultiLocalItoProcess`. -/
private theorem isMultiLocalItoProcess_finset_sum {ι : Type*} (s : Finset ι)
    {Y : ι → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ}
    {Y₀ : ι → MultiWienerSpace (Fin d) → ℝ}
    {a : ι → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ}
    {b : ι → Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ}
    (hY : ∀ p ∈ s, IsMultiLocalItoProcess (Y p) (Y₀ p) (a p) (b p)) :
    IsMultiLocalItoProcess (fun t ω ↦ ∑ p ∈ s, Y p t ω) (fun ω ↦ ∑ p ∈ s, Y₀ p ω)
      (fun t ω ↦ ∑ p ∈ s, a p t ω) (fun k t ω ↦ ∑ p ∈ s, b p k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsMultiLocalItoProcess.const (κ := Fin d) (ξ := fun _ ↦ 0)
      stronglyMeasurable_const
  | insert q s' hq ih =>
    have hadd := (hY q (Finset.mem_insert_self q s')).add
      (ih fun p hp ↦ hY p (Finset.mem_insert_of_mem hp))
    convert hadd using 1 <;> (ext; simp [Finset.sum_insert hq])

/-- **Stopped face slack SDE**: for any Dikin–Langevin solution `X`, any inner threshold `ε > 0`,
and any face `i : Fin K`, the stopped slack process `s_i(X_{t ∧ T_ε})` is an
`IsMultiLocalItoProcess` with initial value `s_i(x_0)`, drift `slackDrift f i (X_t) 1_{t ≤ T_ε}`,
and diffusion `slackDiffusion i (X_t) 1_{t ≤ T_ε}`. -/
theorem stoppedProcess_slack_isMultiLocalItoProcess
    (hX : P.IsDikinLangevinSolution f x₀ X) {ε : ℝ} (hε : 0 < ε) (i : Fin K) :
    IsMultiLocalItoProcess
      (MeasureTheory.stoppedProcess (fun t ω ↦ P.slack i (X t ω)) (P.slackHittingTime ε X))
      (fun _ ↦ P.slack i x₀)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
        P.slackDrift f i (X t ω) else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
        P.slackDiffusion i (X t ω) k else 0) := by
  have hsum := isMultiLocalItoProcess_finset_sum Finset.univ fun p _ ↦
    (hX.stopped_ito ε hε p).smul (P.a i p)
  have hsub := (IsMultiLocalItoProcess.const (κ := Fin d) (ξ := fun _ ↦ P.b i)
    stronglyMeasurable_const).sub hsum
  convert hsub using 1
  · ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · simp only [Pi.sub_apply, stoppedProcess_eq_of_le hle, Polyhedron.slack_apply,
        Polyhedron.inner_eq_dotProduct', dotProduct]
    · have hge := (lt_of_not_ge hle).le
      simp only [Pi.sub_apply, stoppedProcess_eq_of_ge hge, Polyhedron.slack_apply,
        Polyhedron.inner_eq_dotProduct', dotProduct]
  · ext ω
    simp only [Pi.sub_apply, Polyhedron.slack_apply, Polyhedron.inner_eq_dotProduct', dotProduct]
  · ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · simp only [Pi.sub_apply, hle, ↓reduceIte, zero_sub, P.slackDrift_eq_neg_sum]
    · simp only [Pi.sub_apply, hle, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]
  · ext k t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · simp only [hle, ↓reduceIte, zero_sub, P.slackDiffusion_eq_neg_sum]
    · simp only [hle, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]

/-- Along any sample path of a Dikin–Langevin solution starting at `x₀` with `0 < ε < s_j(x₀)` for
all `j`, the stopped slack process `s_i(X_{t ∧ T_ε})` is bounded below by `ε` (and hence strictly
positive) for all `t ≥ 0` and `ω`. -/
theorem le_stoppedProcess_slack (hX : P.IsDikinLangevinSolution f x₀ X) {ε : ℝ}
    (hx₀ : ∀ j : Fin K, ε < P.slack j x₀) (i : Fin K) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) :
    ε ≤ MeasureTheory.stoppedProcess (fun s ω' ↦ P.slack i (X s ω'))
      (P.slackHittingTime ε X) t ω := by
  have h0 : ∀ j : Fin K, ε < P.slack j (X 0 ω) := by rw [hX.init_eq ω]; exact hx₀
  by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
  · rw [stoppedProcess_eq_of_le hle]
    exact P.le_slack_of_le_slackHittingTime (hX.continuous_X ω) h0 hle i
  · have hlt := lt_of_not_ge hle
    obtain ⟨u, hu_eq, _, _⟩ :=
      (P.isClosed_slackSublevel ε).exists_hittingAfter_eq (hX.continuous_X ω) hlt.ne_top
    have hu_eq' : P.slackHittingTime ε X ω = u := hu_eq
    rw [stoppedProcess_eq_of_ge hlt.le,
      show (P.slackHittingTime ε X ω).untopA = u by rw [hu_eq']; rfl]
    exact P.le_slack_of_le_slackHittingTime (hX.continuous_X ω) h0 hu_eq'.symm.le i

/-- Second derivative identity `deriv (deriv Real.log) x = -(x ^ 2)⁻¹` for `x : ℝ`. -/
private theorem deriv_deriv_log (x : ℝ) :
    deriv (deriv Real.log) x = -((x ^ 2)⁻¹) := by
  have h1 : deriv Real.log = Inv.inv := funext Real.deriv_log
  rw [h1, deriv_inv]

/-- **Stopped log-slack Itô formula**: for any Dikin–Langevin solution `X` and any `ε > 0` with
`∀ j, ε < s_j(x_0)`, the stopped log-slack process `log s_i(X_{t ∧ T_ε})` is an
`IsMultiLocalItoProcess` with initial value `log s_i(x_0)`, drift
`(μ_i(X_t) - (1 / 2) ∑_k ζ_{i,k}(X_t)²) 1_{t ≤ T_ε}`, and diffusions
`k ↦ ζ_{i,k}(X_t) 1_{t ≤ T_ε}`. -/
theorem stoppedProcess_log_slack_isMultiLocalItoProcess
    (hX : P.IsDikinLangevinSolution f x₀ X) {ε : ℝ} (hε : 0 < ε)
    (hx₀ : ∀ j : Fin K, ε < P.slack j x₀) (i : Fin K) :
    IsMultiLocalItoProcess
      (MeasureTheory.stoppedProcess (fun t ω ↦ Real.log (P.slack i (X t ω)))
        (P.slackHittingTime ε X))
      (fun _ ↦ Real.log (P.slack i x₀))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
        P.slackNormDrift f i (X t ω) -
          (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X t ω) k) ^ 2 else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω then
        P.slackNormDiffusion i (X t ω) k else 0) := by
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log.mono fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx).of_le le_top
  have hpos : ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t : ℝ≥0,
      MeasureTheory.stoppedProcess (fun s ω' ↦ P.slack i (X s ω'))
        (P.slackHittingTime ε X) t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ↦ lt_of_lt_of_le hε (hX.le_stoppedProcess_slack hx₀ i t ω)
  have hbase := (hX.stoppedProcess_slack_isMultiLocalItoProcess hε i).comp_contDiffOn
    isOpen_Ioi hlog_cd Real.measurable_log hpos
  convert hbase using 1
  · ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]
    · have hge := (lt_of_not_ge hle).le
      rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge]
  · ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · have h0 : ∀ j : Fin K, ε < P.slack j (X 0 ω) := by rw [hX.init_eq ω]; exact hx₀
      have hmem : X t ω ∈ P.strictInterior :=
        P.mem_strictInterior_of_le_slackHittingTime hε (hX.continuous_X ω) h0 hle
      simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle, Real.deriv_log, deriv_deriv_log,
        P.slackNormDrift_of_mem f i hmem, P.slackNormDiffusion_apply_of_mem i hmem,
        mul_pow, ← Finset.mul_sum, div_eq_inv_mul]
      ring
    · simp only [hle, ↓reduceIte, mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  · ext k t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime ε X ω
    · have h0 : ∀ j : Fin K, ε < P.slack j (X 0 ω) := by rw [hX.init_eq ω]; exact hx₀
      have hmem : X t ω ∈ P.strictInterior :=
        P.mem_strictInterior_of_le_slackHittingTime hε (hX.continuous_X ω) h0 hle
      simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle, Real.deriv_log,
        P.slackNormDiffusion_apply_of_mem i hmem]
    · simp only [hle, ↓reduceIte, mul_zero]

end IsDikinLangevinSolution

/-- The global log-slack exponent process
`L^{(i)}_t(ω) = log s_i(x_0) + ∫_{(0, t]} (μ_i(X_r(ω)) - (1 / 2) ∑_k ζ_{i,k}(X_r(ω))²) dr +
  ∑_k ∫_0^t ζ_{i,k}(X_r) dW^{(k)}_r(ω)`. -/
noncomputable def logSlackExponent (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin K) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : ℝ :=
  Real.log (P.slack i x₀) +
    (∫ r in Set.Ioc 0 t,
      (P.slackNormDrift f i (X r ω) -
        (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
    ProbabilityTheory.multiWienerLocalItoIntegral
      (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k) t ω

/-- Definitional unfolding of `Polyhedron.logSlackExponent`. -/
theorem logSlackExponent_def (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    P.logSlackExponent f x₀ X i =
      fun t ω ↦ Real.log (P.slack i x₀) +
        (∫ r in Set.Ioc 0 t,
          (P.slackNormDrift f i (X r ω) -
            (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
        ProbabilityTheory.multiWienerLocalItoIntegral
          (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k) t ω := rfl

/-- Pointwise evaluation of `Polyhedron.logSlackExponent`. -/
@[simp, grind =]
theorem logSlackExponent_apply (P : Polyhedron d K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin K) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    P.logSlackExponent f x₀ X i t ω =
      Real.log (P.slack i x₀) +
        (∫ r in Set.Ioc 0 t,
          (P.slackNormDrift f i (X r ω) -
            (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
        ProbabilityTheory.multiWienerLocalItoIntegral
          (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k) t ω := rfl

namespace IsDikinLangevinSolution

variable {P : Polyhedron d K} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Each normalized slack diffusion coordinate `(r, ω) ↦ ζ_{i,k}(X_r(ω))` is
`BrownianIntegrable` on a compact polyhedron. -/
theorem brownianIntegrable_slackNormDiffusion (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) (k : Fin d) :
    BrownianIntegrable (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d))
      (fun r ω ↦ P.slackNormDiffusion i (X r ω) k) :=
  brownianIntegrable_of_local_bound (hX.isStronglyPredictable_slackNormDiffusion i k)
    fun _ ↦ ⟨Real.sqrt 2, fun r _ ω ↦ P.abs_slackNormDiffusion_coord_le hcomp i (X r ω) k⟩

/-- Each normalized slack diffusion coordinate `(r, ω) ↦ ζ_{i,k}(X_r(ω))` is
`LocallyBrownianIntegrable` on a compact polyhedron. -/
theorem locallyBrownianIntegrable_slackNormDiffusion (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) (k : Fin d) :
    LocallyBrownianIntegrable (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d))
      (fun r ω ↦ P.slackNormDiffusion i (X r ω) k) :=
  (hX.brownianIntegrable_slackNormDiffusion hcomp i k).locallyBrownianIntegrable

/-- Strong predictability of the log-slack drift
`(r, ω) ↦ μ_i(X_r(ω)) - (1 / 2) ∑_k ζ_{i,k}(X_r(ω))²`. -/
private theorem isStronglyPredictable_logSlackDrift
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun r ω' ↦ P.slackNormDrift f i (X r ω') -
        (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω') k) ^ 2) := by
  let ℱ := multiWienerFiltration (Fin d)
  have hsum_pred : IsStronglyPredictable ℱ
      (fun r ω' ↦ ∑ k : Fin d, (P.slackNormDiffusion i (X r ω') k) ^ 2) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun r ω' ↦ ∑ k : Fin d, (P.slackNormDiffusion i (X r ω') k) ^ 2) =
        ∑ k : Fin d, Function.uncurry (fun r ω' ↦ (P.slackNormDiffusion i (X r ω') k) ^ 2) by
      ext ⟨r, ω'⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.isStronglyPredictable_slackNormDiffusion i k).pow 2
  exact (hX.isStronglyPredictable_slackNormDrift i).sub (hsum_pred.const_mul (1 / 2))

/-- The log-slack drift `r ↦ μ_i(X_r(ω)) - (1 / 2) ∑_k ζ_{i,k}(X_r(ω))²` is Lebesgue-integrable on
`(0, T]` for every `T : ℝ≥0` and every `ω` when `U` is compact and `∇f` is bounded on `U°`. -/
theorem integrableOn_logSlackDrift (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G)
    (i : Fin K) (ω : MultiWienerSpace (Fin d)) (T : ℝ≥0) :
    IntegrableOn
      (fun r ↦ P.slackNormDrift f i (X r ω) -
        (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2)
      (Set.Ioc 0 T) nnvolume := by
  rcases hG with ⟨G₀, hG₀⟩
  let G : ℝ := max G₀ 0
  have hG_bd : ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G :=
    fun x hx ↦ (hG₀ x hx).trans (le_max_left G₀ 0)
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let M : ℝ := Real.sqrt P.covarianceUpperBound * G + 2 * (K : ℝ) + 1
  refine (integrable_const M).mono'
    ((((hX.isStronglyPredictable_logSlackDrift i).mono
      (multiWienerFiltration (Fin d)).predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := P.abs_slackNormDrift_le hcomp (le_max_right G₀ 0) hG_bd i (X r ω)
  have h2 := P.sum_slackNormDiffusion_sq_le_two hcomp i (X r ω)
  have h2_nonneg : 0 ≤ ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : |(1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) h2_nonneg)]; linarith
  exact (abs_sub _ _).trans (by dsimp [M]; linarith)

/-- Almost-sure sample-path continuity of the global log-slack exponent process
`t ↦ L^{(i)}_t(ω)` on a compact polyhedron when `∇f` is bounded on `U°`. -/
theorem ae_continuous_logSlackExponent (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G) (i : Fin K) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ P.logSlackExponent f x₀ X i t ω) := by
  filter_upwards [ae_continuous_multiWienerLocalItoIntegral fun k ↦
    hX.locallyBrownianIntegrable_slackNormDiffusion hcomp i k] with ω hcI
  exact (continuous_const.add
    (continuous_integral_Ioc_of_forall_integrable (hX.integrableOn_logSlackDrift hcomp hG i ω))).add
    hcI

/-- The global log-slack exponent process `L^{(i)}` is an `IsMultiLocalItoProcess` on a compact
polyhedron when `∇f` is bounded on `U°`. -/
theorem logSlackExponent_isMultiLocalItoProcess (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G) (i : Fin K) :
    IsMultiLocalItoProcess (P.logSlackExponent f x₀ X i)
      (fun _ ↦ Real.log (P.slack i x₀))
      (fun r ω ↦ P.slackNormDrift f i (X r ω) -
        (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2)
      (fun k r ω ↦ P.slackNormDiffusion i (X r ω) k) := by
  have hdr_pred := hX.isStronglyPredictable_logSlackDrift i
  have h0_pred : IsStronglyPredictable (multiWienerFiltration (Fin d))
      (fun _ _ ↦ Real.log (P.slack i x₀)) := stronglyMeasurable_const
  exact ⟨(h0_pred.add (isStronglyPredictable_integral_Ioc hdr_pred)).add
      (isStronglyPredictable_multiWienerLocalItoIntegral _),
    hX.ae_continuous_logSlackExponent hcomp hG i, hdr_pred,
    .of_forall (hX.integrableOn_logSlackDrift hcomp hG i),
    fun k ↦ hX.locallyBrownianIntegrable_slackNormDiffusion hcomp i k,
    .of_forall fun _ _ ↦ rfl⟩

/-- **Stopped log-slack equivalence**: for any `ε > 0` with `∀ j, ε < s_j(x_0)`, the stopped
log-slack process `log s_i(X_{t ∧ T_ε})` is indistinguishable from the stopped global exponent
`L^{(i)}_{t ∧ T_ε}`. -/
theorem stoppedProcess_log_slack_indist_logSlackExponent (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) (hx₀ : ∀ j : Fin K, ε < P.slack j x₀) (i : Fin K) :
    MeasureTheory.stoppedProcess (fun t ω ↦ Real.log (P.slack i (X t ω)))
      (P.slackHittingTime ε X) ≡ᵐ[multiWienerMeasure (Fin d)]
      MeasureTheory.stoppedProcess (P.logSlackExponent f x₀ X i) (P.slackHittingTime ε X) := by
  have h1 := (hX.stoppedProcess_log_slack_isMultiLocalItoProcess hε hx₀ i).eq_indist
  have h2 := ((hX.logSlackExponent_isMultiLocalItoProcess hcomp hG i).stoppedProcess
    (hX.isStoppingTime_slackHittingTime ε)).eq_indist
  filter_upwards [h1, h2] with ω hω1 hω2 t
  rw [hω1 t, hω2 t]

/-- **Stopped stochastic exponential representation at `T_ε`** (via `logSlackExponent`): for any
`ε > 0` with `∀ j, ε < s_j(x_0)`, `s_i(X_{t ∧ T_ε}) = exp(L^{(i)}_{t ∧ T_ε})` up to
`multiWienerMeasure (Fin d)`-indistinguishability. -/
theorem stoppedProcess_slack_indist_exp_logSlackExponent (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) (hx₀ : ∀ j : Fin K, ε < P.slack j x₀) (i : Fin K) :
    MeasureTheory.stoppedProcess (fun t ω ↦ P.slack i (X t ω))
      (P.slackHittingTime ε X) ≡ᵐ[multiWienerMeasure (Fin d)]
      fun t ω ↦ Real.exp
        (MeasureTheory.stoppedProcess (P.logSlackExponent f x₀ X i)
          (P.slackHittingTime ε X) t ω) := by
  let τ := P.slackHittingTime ε X
  filter_upwards [hX.stoppedProcess_log_slack_indist_logSlackExponent hcomp hG hε hx₀ i]
    with ω hω t
  have hpos : 0 < MeasureTheory.stoppedProcess (fun s ω' ↦ P.slack i (X s ω')) τ t ω :=
    lt_of_lt_of_le hε (hX.le_stoppedProcess_slack hx₀ i t ω)
  have hlog_eq : MeasureTheory.stoppedProcess (fun s ω' ↦ Real.log (P.slack i (X s ω'))) τ t ω =
      Real.log (MeasureTheory.stoppedProcess (fun s ω' ↦ P.slack i (X s ω')) τ t ω) := by
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]
    · have hge := (lt_of_not_ge hle).le
      rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge]
  rw [← Real.exp_log hpos, ← hlog_eq, hω t]

/-- **Stopped stochastic exponential formula at `T_ε`**:
`s_i(X_{t ∧ T_ε}) = s_i(x_0) exp(∫_0^{t ∧ T_ε} (μ_i(X_r) - (1 / 2) ∑_k ζ_{i,k}(X_r)²) dr +
  (∑_k ∫_0^· ζ_{i,k}(X_r) dW^{(k)}_r)_{t ∧ T_ε})` up to indistinguishability. -/
theorem stoppedProcess_slack_ae_eq_exp (hcomp : IsCompact P.carrier)
    (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) (hx₀ : ∀ j : Fin K, ε < P.slack j x₀) (i : Fin K) :
    MeasureTheory.stoppedProcess (fun t ω ↦ P.slack i (X t ω))
      (P.slackHittingTime ε X) ≡ᵐ[multiWienerMeasure (Fin d)]
      fun t ω ↦ P.slack i x₀ * Real.exp
        ((∫ r in Set.Ioc 0
            (MeasureTheory.stoppedProcess (fun s _ ↦ s) (P.slackHittingTime ε X) t ω),
          (P.slackNormDrift f i (X r ω) -
            (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
        MeasureTheory.stoppedProcess
          (ProbabilityTheory.multiWienerLocalItoIntegral
            (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k))
          (P.slackHittingTime ε X) t ω) := by
  let τ := P.slackHittingTime ε X
  have hs0_pos : 0 < P.slack i x₀ := lt_trans hε (hx₀ i)
  filter_upwards [hX.stoppedProcess_slack_indist_exp_logSlackExponent hcomp hG hε hx₀ i]
    with ω hω t
  rw [hω t]
  have hstop_L : MeasureTheory.stoppedProcess (P.logSlackExponent f x₀ X i) τ t ω =
      Real.log (P.slack i x₀) +
        ((∫ r in Set.Ioc 0 (MeasureTheory.stoppedProcess (fun s _ ↦ s) τ t ω),
          (P.slackNormDrift f i (X r ω) -
            (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
        MeasureTheory.stoppedProcess
          (ProbabilityTheory.multiWienerLocalItoIntegral
            (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k)) τ t ω) := by
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [stoppedProcess_eq_of_le hle, logSlackExponent_apply, add_assoc]
    · have hge := (lt_of_not_ge hle).le
      simp only [stoppedProcess_eq_of_ge hge, logSlackExponent_apply, add_assoc]
  rw [hstop_L, Real.exp_add, Real.exp_log hs0_pos]

/-! ### Section 4: Boundary Inaccessibility (`T = ∞` a.s. and `ℙ(∀ t ≥ 0, X_t ∈ U°) = 1`) -/

/-- Helper lemma: on any probability space, an almost-sure event has measure `1`. -/
private theorem measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : ∀ᵐ ω ∂μ, ω ∈ s) :
    μ s = 1 := by
  have hc : μ sᶜ = 0 := mem_ae_iff.mp hs
  have h1 : (1 : ℝ≥0∞) ≤ μ s := by
    simpa [measure_univ, hc] using measure_univ_le_add_compl (μ := μ) (s := s)
  exact le_antisymm prob_le_one h1

/-- **Boundary inaccessibility under a bounded-gradient hypothesis on `U°`**: for any compact
polyhedron `P`, initial state `x₀ ∈ U°`, objective `f` with bounded gradient on `U°`, and
Dikin–Langevin solution `X`, the first boundary hitting time `T` equals `⊤` (`∞`) almost surely. -/
theorem boundaryHittingTime_eq_top_ae_of_bdd_grad (hcomp : IsCompact P.carrier)
    (hx₀ : x₀ ∈ P.strictInterior) (hX : P.IsDikinLangevinSolution f x₀ X)
    (hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), P.boundaryHittingTime X ω = ⊤ := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · exact .of_forall fun ω ↦ (P.boundaryHittingTime_eq_top_iff X ω).mpr fun _ i ↦ hK.elim i
  · let s₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ P.slack j x₀)
    have hs₀_pos : 0 < s₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hx₀ j
    have hs₀_le : ∀ j : Fin K, s₀ ≤ P.slack j x₀ :=
      fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
    let ε (n : ℕ) : ℝ := s₀ / ((n : ℝ) + 2)
    have hε_pos (n : ℕ) : 0 < ε n := div_pos hs₀_pos (by positivity)
    have hε_lt (n : ℕ) (j : Fin K) : ε n < P.slack j x₀ :=
      (div_lt_self hs₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_le (hs₀_le j)
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    filter_upwards [ae_all_iff.mpr fun i : Fin K ↦ hX.ae_continuous_logSlackExponent hcomp hG i,
      ae_all_iff.mpr fun n : ℕ ↦ ae_all_iff.mpr fun i : Fin K ↦
        hX.stoppedProcess_slack_indist_exp_logSlackExponent hcomp hG (hε_pos n) (hε_lt n) i]
      with ω hcL hexp
    by_contra hne_top
    cases hTw : P.boundaryHittingTime X ω with
    | top => exact hne_top hTw
    | coe m =>
      have hmin_i (i : Fin K) :
          ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ≥0) m,
            c ≤ Real.exp (P.logSlackExponent f x₀ X i u ω) := by
        have hcont_exp : Continuous (fun u : ℝ≥0 ↦ Real.exp (P.logSlackExponent f x₀ X i u ω)) :=
          Real.continuous_exp.comp (hcL i)
        obtain ⟨u₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
          (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ m)) hcont_exp.continuousOn
        exact ⟨Real.exp (P.logSlackExponent f x₀ X i u₀ ω), Real.exp_pos _,
          fun u hu ↦ hmin hu⟩
      choose c hc_pos hc_le using hmin_i
      let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc_pos i
      obtain ⟨n, hn⟩ := (hε_tendsto.eventually (Iio_mem_nhds hc_min_pos)).exists
      have hTn_le : P.slackHittingTime (ε n) X ω ≤ (m : WithTop ℝ≥0) :=
        (P.slackHittingTime_le_boundaryHittingTime (hε_pos n).le X ω).trans hTw.le
      obtain ⟨u, hu_eq, _, hu_mem⟩ :=
        (P.isClosed_slackSublevel (ε n)).exists_hittingAfter_eq (hX.continuous_X ω)
          (ne_top_of_le_ne_top WithTop.coe_ne_top hTn_le)
      have hu_eq' : P.slackHittingTime (ε n) X ω = (u : WithTop ℝ≥0) := hu_eq
      have hum : u ≤ m := WithTop.coe_le_coe.mp (hu_eq' ▸ hTn_le)
      rcases hu_mem with ⟨i, hi_le⟩
      have hrep_u := hexp n i u
      rw [stoppedProcess_eq_of_le hu_eq'.symm.le,
        stoppedProcess_eq_of_le hu_eq'.symm.le] at hrep_u
      have hci_le : c_min ≤ P.slack i (X u ω) := by
        rw [hrep_u]
        exact (Finset.inf'_le c (Finset.mem_univ i)).trans
          (hc_le i u ⟨(zero_le : (0 : ℝ≥0) ≤ u), hum⟩)
      have hlt_c : ε n < c_min := hn
      linarith

/-- Continuity of `gradient f` on a compact polyhedron `P.carrier` implies a uniform norm bound on
`gradient f` over the strict interior `P.strictInterior`. -/
private theorem exists_bound_grad_of_continuousOn (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) :
    ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient f x‖ ≤ G := by
  obtain ⟨G, hG⟩ := hcomp.exists_bound_of_continuousOn hf
  exact ⟨G, fun x hx ↦ hG x (P.strictInterior_subset_carrier hx)⟩

/-- **Boundary inaccessibility (`T = ∞` almost surely)**: for any compact polyhedron `P`, initial
state `x₀ ∈ U°`, objective `f` with continuous gradient on `U`, and Dikin–Langevin solution `X`,
the first boundary hitting time `T` equals `⊤` (`∞`) almost surely. -/
theorem boundaryHittingTime_eq_top_ae (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), P.boundaryHittingTime X ω = ⊤ :=
  hX.boundaryHittingTime_eq_top_ae_of_bdd_grad hcomp hx₀
    (exists_bound_grad_of_continuousOn hcomp hf)

/-- **Forward invariance of the strict interior `U°` almost surely**: trajectories of the
Dikin–Langevin SDE started at `x₀ ∈ U°` remain in `U°` for all `t ≥ 0` almost surely. -/
theorem forall_mem_strictInterior_ae (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t : ℝ≥0, X t ω ∈ P.strictInterior := by
  filter_upwards [hX.boundaryHittingTime_eq_top_ae hcomp hf hx₀] with ω hω
  exact (P.boundaryHittingTime_eq_top_iff X ω).mp hω

/-- **Probability-one boundary inaccessibility**: `ℙ(T = ∞) = 1`. -/
theorem measure_boundaryHittingTime_eq_top (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) :
    multiWienerMeasure (Fin d) {ω | P.boundaryHittingTime X ω = ⊤} = 1 :=
  measure_eq_one_of_ae (hX.boundaryHittingTime_eq_top_ae hcomp hf hx₀)

/-- **Probability-one strict interior invariance**:
`ℙ(X_t ∈ U° \text{ for all } t ≥ 0) = 1`. -/
theorem measure_forall_mem_strictInterior_eq_one (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) :
    multiWienerMeasure (Fin d) {ω | ∀ t : ℝ≥0, X t ω ∈ P.strictInterior} = 1 :=
  measure_eq_one_of_ae (hX.forall_mem_strictInterior_ae hcomp hf hx₀)

/-- **Global stochastic exponential identity for every face slack**: for a Dikin–Langevin solution
started at `x₀ ∈ U°`, `s_i(X_t) = exp(L^{(i)}_t)` for all `t ≥ 0` almost surely. -/
theorem slack_indist_exp_logSlackExponent (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    (fun t ω ↦ P.slack i (X t ω)) ≡ᵐ[multiWienerMeasure (Fin d)]
      fun t ω ↦ Real.exp (P.logSlackExponent f x₀ X i t ω) := by
  have hG := exists_bound_grad_of_continuousOn hcomp hf
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · exact hK.elim i
  · let s₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ P.slack j x₀)
    have hs₀_pos : 0 < s₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hx₀ j
    have hs₀_le : ∀ j : Fin K, s₀ ≤ P.slack j x₀ :=
      fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
    let ε' (n : ℕ) : ℝ := s₀ / ((n : ℝ) + 2)
    have hε'_pos (n : ℕ) : 0 < ε' n := div_pos hs₀_pos (by positivity)
    have hε'_lt (n : ℕ) (j : Fin K) : ε' n < P.slack j x₀ :=
      (div_lt_self hs₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_le (hs₀_le j)
    have hε'_tendsto : Tendsto ε' atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    filter_upwards [hX.forall_mem_strictInterior_ae hcomp hf hx₀,
      ae_all_iff.mpr fun n : ℕ ↦
        hX.stoppedProcess_slack_indist_exp_logSlackExponent hcomp hG (hε'_pos n) (hε'_lt n) i]
      with ω hmem hexp t
    have hmin_j (j : Fin K) :
        ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ≥0) t, c ≤ P.slack j (X u ω) := by
      have hcont_j : Continuous (fun u : ℝ≥0 ↦ P.slack j (X u ω)) :=
        (P.continuous_slack j).comp (hX.continuous_X ω)
      obtain ⟨u₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ t)) hcont_j.continuousOn
      exact ⟨P.slack j (X u₀ ω), hmem u₀ j, fun u hu ↦ hmin hu⟩
    choose c hc_pos hc_le using hmin_j
    let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hc_pos j
    obtain ⟨n, hn⟩ := (hε'_tendsto.eventually (Iio_mem_nhds hc_min_pos)).exists
    have htle : (t : WithTop ℝ≥0) ≤ P.slackHittingTime (ε' n) X ω := by
      by_contra hgt
      have hle_t : P.slackHittingTime (ε' n) X ω ≤ (t : WithTop ℝ≥0) := (lt_of_not_ge hgt).le
      obtain ⟨u, hu, hu_mem⟩ :=
        ((P.isClosed_slackSublevel (ε' n)).hittingAfter_le_iff (hX.continuous_X ω)).mp hle_t
      rcases hu_mem with ⟨j, hj_le⟩
      have hcj : c_min ≤ P.slack j (X u ω) :=
        (Finset.inf'_le c (Finset.mem_univ j)).trans (hc_le j u hu)
      have hlt_c : ε' n < c_min := hn
      linarith
    have hrep := hexp n t
    rwa [stoppedProcess_eq_of_le htle, stoppedProcess_eq_of_le htle] at hrep

/-- **Stochastic exponential representation stopped at the boundary hitting time `T`**:
`S_{t ∧ T} = S_0 exp(∫_0^{t ∧ T} (μ_i(X_r) - (1 / 2) ∑_k ζ_{i,k}(X_r)²) dr +
  (∑_k ∫_0^· ζ_{i,k}(X_r) dW^{(k)}_r)_{t ∧ T})` up to indistinguishability. -/
theorem stoppedProcess_slack_boundaryHittingTime_ae_eq (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    MeasureTheory.stoppedProcess (fun t ω ↦ P.slack i (X t ω))
      (P.boundaryHittingTime X) ≡ᵐ[multiWienerMeasure (Fin d)]
      fun t ω ↦ P.slack i x₀ * Real.exp
        ((∫ r in Set.Ioc 0
            (MeasureTheory.stoppedProcess (fun s _ ↦ s) (P.boundaryHittingTime X) t ω),
          (P.slackNormDrift f i (X r ω) -
            (1 / 2 : ℝ) * ∑ k : Fin d, (P.slackNormDiffusion i (X r ω) k) ^ 2) ∂nnvolume) +
        MeasureTheory.stoppedProcess
          (ProbabilityTheory.multiWienerLocalItoIntegral
            (fun k r ω' ↦ P.slackNormDiffusion i (X r ω') k))
          (P.boundaryHittingTime X) t ω) := by
  filter_upwards [hX.boundaryHittingTime_eq_top_ae hcomp hf hx₀,
    hX.slack_indist_exp_logSlackExponent hcomp hf hx₀ i] with ω hT hexp t
  have hle : (t : WithTop ℝ≥0) ≤ P.boundaryHittingTime X ω := by rw [hT]; exact le_top
  simp only [stoppedProcess_eq_of_le hle]
  rw [hexp t, logSlackExponent_apply, add_assoc, Real.exp_add, Real.exp_log (hx₀ i)]

/-- **Almost-sure strict positivity of the stopped face slack `S_{t ∧ T} > 0` for all `t ≥ 0`**. -/
theorem stoppedProcess_slack_boundaryHittingTime_pos_ae (hcomp : IsCompact P.carrier)
    (hf : ContinuousOn (gradient f) P.carrier) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution f x₀ X) (i : Fin K) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t : ℝ≥0,
      0 < MeasureTheory.stoppedProcess (fun s ω' ↦ P.slack i (X s ω'))
        (P.boundaryHittingTime X) t ω := by
  filter_upwards [hX.stoppedProcess_slack_boundaryHittingTime_ae_eq hcomp hf hx₀ i] with ω hω t
  rw [hω t]; exact mul_pos (hx₀ i) (Real.exp_pos _)

/-- **Boundary inaccessibility for the tempered Dikin–Langevin SDE**: for any inverse temperature
`β ∈ ℝ` and any solution `X` of the tempered Dikin–Langevin SDE with potential `β f`, trajectories
started at `x₀ ∈ U°` remain in `U°` for all `t ≥ 0` almost surely. -/
theorem tempered_forall_mem_strictInterior_ae (hcomp : IsCompact P.carrier)
    (hf : DifferentiableOn ℝ f P.carrier) (hgrad : ContinuousOn (gradient f) P.carrier)
    (β : ℝ) (hx₀ : x₀ ∈ P.strictInterior)
    (hX : P.IsDikinLangevinSolution (fun y ↦ β * f y) x₀ X) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t : ℝ≥0, X t ω ∈ P.strictInterior := by
  have hG : ∃ G : ℝ, ∀ x ∈ P.strictInterior, ‖gradient (fun y ↦ β * f y) x‖ ≤ G := by
    obtain ⟨G, hG⟩ := exists_bound_grad_of_continuousOn hcomp hgrad
    refine ⟨|β| * G, fun x hx ↦ ?_⟩
    have hdf : DifferentiableAt ℝ f x :=
      (hf x (P.strictInterior_subset_carrier hx)).differentiableAt
        (P.isOpen_strictInterior.mem_nhds hx |> Filter.mem_of_superset <|
          P.strictInterior_subset_carrier)
    rw [gradient_const_mul β hdf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG x hx) (abs_nonneg β)
  filter_upwards [hX.boundaryHittingTime_eq_top_ae_of_bdd_grad hcomp hx₀ hG] with ω hω
  exact (P.boundaryHittingTime_eq_top_iff X ω).mp hω

end IsDikinLangevinSolution

end Polyhedron

end Papers.arxiv_2510_04582
