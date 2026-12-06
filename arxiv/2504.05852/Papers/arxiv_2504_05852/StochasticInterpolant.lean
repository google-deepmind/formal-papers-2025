module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaj T. Mücke, Benjamin Sanderse,
   "Physics-aware generative models for turbulent fluid flows through energy-consistent
   stochastic interpolants", arXiv:2504.05852 (v1), https://arxiv.org/abs/2504.05852. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoProcess

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Stochastic Interpolants, Schedule Parameterizations, and True Interpolant Dynamics

This module formalizes the stochastic interpolant framework of Section 2.2, the Fourier and
baseline schedule parameterizations of Section 3.2, and the history-conditioned generative SDE of
Section 4.1 in Nikolaj T. Mücke and Benjamin Sanderse, *Physics-aware generative models for
turbulent fluid flows through energy-consistent stochastic interpolants* (`arXiv:2504.05852v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_05852.euclideanWiener`: `EuclideanSpace ℝ (Fin d)` Wiener process with
  Gaussian scaling (`hasLaw_sqrt_mul_stdGaussian`, `hasLaw_sqrt_smul_euclideanStdGaussian`), zero
  mean, and second moment (`integral_norm_sq_euclideanWiener`).
* `Papers.arxiv_2504_05852.IsInterpolantSchedule`, `linearNoiseSchedule`, `quadraticAlpha`,
  `quadraticBeta`, `fourierAlpha`, `fourierBeta`: boundary schedules and Fourier parameterizations.
* `Papers.arxiv_2504_05852.stochasticInterpolant`, `interpolantDrift`: `I_τ(x₀, x₁)` and
  `R_τ(x₀, x₁)` with endpoint laws and coordinate/vector Itô SDE decompositions
  (`isItoProcess_stochasticInterpolant_coord`, `isVectorMultiItoProcess_stochasticInterpolant`).
* `Papers.arxiv_2504_05852.IsGenerativeInterpolantSDE`, `IsHistoryGenerativeSDE`,
  `driftMatchingLoss`, `empiricalDriftMatchingLoss`, `integral_norm_sq_drift_sub_ge_condExp`:
  generative SDEs, drift-matching loss, and conditional-expectation `L²` optimality.

## Source correspondence

* `sections/preliminaries.tex`: Eq. (7) (line 52; `IsGenerativeInterpolantSDE`,
  `linearNoiseSchedule`), Eq. (8) (line 58; `stochasticInterpolant`,
  `IsInterpolantSchedule`, endpoint/joint `HasLaw` theorems), Eq. (9) (line 62;
  `interpolantDrift`, Itô SDE theorems), Eq. (10) (line 68) and Algorithm 1 (lines 101–116;
  `driftMatchingLoss`, `empiricalDriftMatchingLoss`, `integral_norm_sq_drift_sub_ge_condExp`).
* `sections/methodology.tex`: Eq. (15) (line 55) and line 106
  (`fourierAlpha`, `fourierBeta`, `quadraticAlpha`, `quadraticBeta`, boundary theorems).
* `sections/implementation.tex` (lines 14–18, Eq. (20)): `IsHistoryGenerativeSDE`,
  `isHistoryGenerativeSDE_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_05852

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Euclidean Wiener Process, Gaussian Scaling, and Second Moments -/

section EuclideanWiener

variable {d : ℕ} {Ω : Type*}

/-- Euclidean `ℝ^d`-valued process assembled coordinatewise from `W : Fin d → ℝ≥0 → Ω → ℝ`. -/
@[nolint defsWithUnderscore]
def euclideanWiener (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ W i τ ω)

/-- Definitional unfolding of `euclideanWiener`. -/
theorem euclideanWiener_def (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    euclideanWiener W τ ω = WithLp.toLp 2 (fun i ↦ W i τ ω) := by rfl

@[simp, grind =]
theorem euclideanWiener_apply (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) (i : Fin d) :
    (euclideanWiener W τ ω).ofLp i = W i τ ω := by rfl

/-- `euclideanWiener` agrees with `euclideanDisplacedProcess 0 W`. -/
theorem euclideanWiener_eq_displaced_zero (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    euclideanWiener W τ ω = euclideanDisplacedProcess 0 W τ ω := by ext i; simp [euclideanWiener]

/-- Squared Euclidean norm of `euclideanWiener` as the coordinate sum of squares. -/
theorem norm_sq_euclideanWiener (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    ‖euclideanWiener W τ ω‖ ^ 2 = ∑ i : Fin d, (W i τ ω) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

section Measurable

variable [mΩ : MeasurableSpace Ω]

/-- Scaling a standard normal random variable `z ~ N(0, 1)` by `√τ` yields the Brownian marginal
law `N(0, τ)` (`sections/preliminaries.tex`, line 61: `W_τ = √τ z`). -/
theorem hasLaw_sqrt_mul_stdGaussian {P : Measure Ω} {z : Ω → ℝ}
    (hz : HasLaw z (gaussianReal 0 1) P) (τ : ℝ≥0) :
    HasLaw (fun ω ↦ Real.sqrt τ * z ω) (gaussianReal 0 τ) P := by
  have hm : Measurable (fun x : ℝ ↦ Real.sqrt τ * x) := measurable_const.mul measurable_id
  have hY : HasLaw (fun x : ℝ ↦ Real.sqrt τ * x)
      ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt τ * x)) (gaussianReal 0 1) :=
    ⟨hm.aemeasurable, rfl⟩
  have hgauss : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt τ * x) = gaussianReal 0 τ := by
    rw [gaussianReal_map_const_mul]; congr 1
    · ring
    · exact Subtype.ext (by simp [Real.sq_sqrt τ.coe_nonneg])
  simpa [Function.comp_def, hgauss] using hY.comp hz

/-- Almost-sure vanishing of `euclideanWiener` at `τ = 0` for pre-Brownian coordinates. -/
theorem euclideanWiener_zero_ae_eq {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) : euclideanWiener W 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hW i).eval_zero_ae_eq_zero] with ω hω
  ext i; simp [hω i]

/-- `L²(P)` membership of `euclideanWiener W τ` under pre-Brownian coordinates. -/
theorem memLp_euclideanWiener {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (τ : ℝ≥0) : MemLp (euclideanWiener W τ) 2 P :=
  memLp_two_euclidean_iff.mpr fun i ↦ ((hW i).hasLaw_eval τ).hasGaussianLaw.memLp_two

/-- Zero Bochner expectation `E[W_τ] = 0` in `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_euclideanWiener {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (τ : ℝ≥0) : ∫ ω, euclideanWiener W τ ω ∂P = 0 := by
  cases d with
  | zero =>
    have h0 : euclideanWiener W τ = 0 := funext fun ω ↦ Subsingleton.elim _ _
    simp [h0]
  | succ n =>
    have := ((hW 0).hasLaw_eval 0).isProbabilityMeasure
    apply ext_inner_left ℝ; intro v
    have hlin :=
      (innerSL ℝ v).integral_comp_comm ((memLp_euclideanWiener hW τ).integrable one_le_two)
    simp only [innerSL_apply_apply] at hlin
    rw [inner_zero_right, ← hlin]
    have hexp : (fun ω ↦ ⟪v, euclideanWiener W τ ω⟫) =
        fun ω ↦ ∑ i : Fin (n + 1), v.ofLp i * W i τ ω := by
      ext ω; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [hexp, integral_finsetSum Finset.univ fun i _ ↦ ((hW i).integrable_eval τ).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, (hW i).integral_eval τ, mul_zero]

/-- Exact second-moment identity `E[‖W_τ‖₂²] = τ * d` for `d` pre-Brownian coordinates. -/
theorem integral_norm_sq_euclideanWiener {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (τ : ℝ≥0) :
    ∫ ω, ‖euclideanWiener W τ ω‖ ^ 2 ∂P = (τ : ℝ) * (d : ℝ) := by
  rw [integral_norm_sq_euclidean_eq (memLp_euclideanWiener hW τ)]
  have hcoord : ∀ i : Fin d, ∫ ω, (W i τ ω) ^ 2 ∂P = (τ : ℝ) := fun i ↦ by
    have hlaw := (hW i).hasLaw_eval τ
    have := hlaw.isProbabilityMeasure
    have hvar := hlaw.variance_eq
    rw [variance_id_gaussianReal, variance_eq_integral ((hW i).aemeasurable τ),
      (hW i).integral_eval τ] at hvar
    simpa using hvar
  simp_rw [euclideanWiener_apply, hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

/-- Coordinatewise Gaussian scaling of an isotropic standard normal random vector: scaling `z`
with coordinates `N(0, 1)` by `√τ` yields coordinates with law `N(0, τ)`. -/
theorem hasLaw_sqrt_smul_euclideanStdGaussian {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ i : Fin d, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 1) P) (τ : ℝ≥0) :
    ∀ i : Fin d, HasLaw (fun ω ↦ (Real.sqrt τ • z ω).ofLp i) (gaussianReal 0 τ) P :=
  fun i ↦ hasLaw_sqrt_mul_stdGaussian (hz i) τ

end Measurable

end EuclideanWiener

/-! ### 2. Temporal Boundary Schedules and Fourier Parameterization -/

section Schedules

/-- Standing temporal boundary conditions for stochastic interpolant coefficient schedules on
`[0, 1]`: `α 0 = 1`, `β 1 = 1`, `α 1 = 0`, `β 0 = 0`, and `γ 1 = 0`. -/
@[nolint defsWithUnderscore]
def IsInterpolantSchedule (α β γ : ℝ → ℝ) : Prop :=
  α 0 = 1 ∧ β 1 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ γ 1 = 0

@[simp, grind =]
theorem isInterpolantSchedule_iff {α β γ : ℝ → ℝ} :
    IsInterpolantSchedule α β γ ↔ α 0 = 1 ∧ β 1 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ γ 1 = 0 := by rfl

/-- Linear noise schedule `γ_τ = (1 / 10) * (1 - τ)` used in Section 2.2 (`0.1 (1 - τ)`). -/
@[nolint defsWithUnderscore]
def linearNoiseSchedule (τ : ℝ) : ℝ := (1 / 10 : ℝ) * (1 - τ)

/-- Definitional unfolding of `linearNoiseSchedule`. -/
theorem linearNoiseSchedule_def (τ : ℝ) : linearNoiseSchedule τ = (1 / 10 : ℝ) * (1 - τ) := by rfl

@[simp, grind =]
theorem linearNoiseSchedule_zero : linearNoiseSchedule 0 = 1 / 10 := by
  norm_num [linearNoiseSchedule]

@[simp, grind =]
theorem linearNoiseSchedule_one : linearNoiseSchedule 1 = 0 := by
  norm_num [linearNoiseSchedule]

/-- Derivative `-1 / 10` of `linearNoiseSchedule` at every `τ : ℝ`. -/
theorem hasDerivAt_linearNoiseSchedule (τ : ℝ) :
    HasDerivAt linearNoiseSchedule (-1 / 10 : ℝ) τ := by
  unfold linearNoiseSchedule
  exact (((hasDerivAt_id τ).const_sub (1 : ℝ)).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)

/-- Continuity of `linearNoiseSchedule`. -/
theorem continuous_linearNoiseSchedule : Continuous linearNoiseSchedule := by
  unfold linearNoiseSchedule; fun_prop

/-- Baseline linear schedule `α_τ = 1 - τ` from Section 3.2. -/
@[nolint defsWithUnderscore]
def quadraticAlpha (τ : ℝ) : ℝ := 1 - τ

@[simp, grind =]
theorem quadraticAlpha_apply (τ : ℝ) : quadraticAlpha τ = 1 - τ := by rfl

/-- Baseline quadratic schedule `β_τ = τ ^ 2` from Section 3.2. -/
@[nolint defsWithUnderscore]
def quadraticBeta (τ : ℝ) : ℝ := τ ^ 2

@[simp, grind =]
theorem quadraticBeta_apply (τ : ℝ) : quadraticBeta τ = τ ^ 2 := by rfl

/-- Derivative `-1` of `quadraticAlpha`. -/
theorem hasDerivAt_quadraticAlpha (τ : ℝ) : HasDerivAt quadraticAlpha (-1 : ℝ) τ := by
  unfold quadraticAlpha; exact ((hasDerivAt_id τ).const_sub (1 : ℝ)).congr_deriv (by ring)

/-- Derivative `2 * τ` of `quadraticBeta`. -/
theorem hasDerivAt_quadraticBeta (τ : ℝ) : HasDerivAt quadraticBeta (2 * τ) τ := by
  unfold quadraticBeta; exact (hasDerivAt_pow 2 τ).congr_deriv (by ring)

/-- `(quadraticAlpha, quadraticBeta, linearNoiseSchedule)` satisfies `IsInterpolantSchedule`. -/
theorem isInterpolantSchedule_quadratic :
    IsInterpolantSchedule quadraticAlpha quadraticBeta linearNoiseSchedule := by
  simp [IsInterpolantSchedule]

/-- Fourier parameterization `α_τ = cos(π τ / 2) + ∑_{i=1}^{N_α} c_i sin(i π τ)` of Equation (15)
(`sections/methodology.tex`, line 55). -/
@[nolint defsWithUnderscore]
def fourierAlpha (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) : ℝ :=
  Real.cos ((1 / 2 : ℝ) * Real.pi * τ) +
    ∑ i : Fin N, c i * Real.sin (((i : ℕ) + 1 : ℝ) * Real.pi * τ)

/-- Definitional unfolding of `fourierAlpha`. -/
theorem fourierAlpha_def (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    fourierAlpha N c τ = Real.cos ((1 / 2 : ℝ) * Real.pi * τ) +
      ∑ i : Fin N, c i * Real.sin (((i : ℕ) + 1 : ℝ) * Real.pi * τ) := by rfl

/-- Explicit time derivative of `fourierAlpha N c`. -/
@[nolint defsWithUnderscore]
def fourierAlphaDeriv (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * Real.pi) * Real.sin ((1 / 2 : ℝ) * Real.pi * τ) +
    ∑ i : Fin N, c i * (((i : ℕ) + 1 : ℝ) * Real.pi) * Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi * τ)

/-- Definitional unfolding of `fourierAlphaDeriv`. -/
theorem fourierAlphaDeriv_def (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    fourierAlphaDeriv N c τ = -((1 / 2 : ℝ) * Real.pi) * Real.sin ((1 / 2 : ℝ) * Real.pi * τ) +
      ∑ i : Fin N, c i * (((i : ℕ) + 1 : ℝ) * Real.pi) *
        Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi * τ) := by rfl

/-- Fourier parameterization `β_τ = sin(π τ / 2) + ∑_{i=1}^{N_β} c_i sin(i π τ)` of Equation (15)
(`sections/methodology.tex`, line 55). -/
@[nolint defsWithUnderscore]
def fourierBeta (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) : ℝ :=
  Real.sin ((1 / 2 : ℝ) * Real.pi * τ) +
    ∑ i : Fin N, c i * Real.sin (((i : ℕ) + 1 : ℝ) * Real.pi * τ)

/-- Definitional unfolding of `fourierBeta`. -/
theorem fourierBeta_def (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    fourierBeta N c τ = Real.sin ((1 / 2 : ℝ) * Real.pi * τ) +
      ∑ i : Fin N, c i * Real.sin (((i : ℕ) + 1 : ℝ) * Real.pi * τ) := by rfl

/-- Explicit time derivative of `fourierBeta N c`. -/
@[nolint defsWithUnderscore]
def fourierBetaDeriv (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * Real.pi) * Real.cos ((1 / 2 : ℝ) * Real.pi * τ) +
    ∑ i : Fin N, c i * (((i : ℕ) + 1 : ℝ) * Real.pi) * Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi * τ)

/-- Definitional unfolding of `fourierBetaDeriv`. -/
theorem fourierBetaDeriv_def (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    fourierBetaDeriv N c τ = ((1 / 2 : ℝ) * Real.pi) * Real.cos ((1 / 2 : ℝ) * Real.pi * τ) +
      ∑ i : Fin N, c i * (((i : ℕ) + 1 : ℝ) * Real.pi) *
        Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi * τ) := by rfl

private lemma hasDerivAt_fourier_sine_sum (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, c i * Real.sin (((i : ℕ) + 1 : ℝ) * Real.pi * t))
      (∑ i : Fin N, c i * (((i : ℕ) + 1 : ℝ) * Real.pi) *
        Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi * τ)) τ :=
  HasDerivAt.fun_sum fun i _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (((i : ℕ) + 1 : ℝ) * Real.pi) * t)
        (((i : ℕ) + 1 : ℝ) * Real.pi) τ :=
      ((hasDerivAt_id τ).const_mul (((i : ℕ) + 1 : ℝ) * Real.pi)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin _).comp τ hlin).const_mul (c i)).congr_deriv (by ring)

/-- Exact `HasDerivAt` law for `fourierAlpha N c`. -/
theorem hasDerivAt_fourierAlpha (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    HasDerivAt (fourierAlpha N c) (fourierAlphaDeriv N c τ) τ := by
  unfold fourierAlpha fourierAlphaDeriv
  have hlin : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.pi) * t) ((1 / 2 : ℝ) * Real.pi) τ :=
    ((hasDerivAt_id τ).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv (by ring)
  exact (((Real.hasDerivAt_cos _).comp τ hlin).congr_deriv (by ring)).add
    (hasDerivAt_fourier_sine_sum N c τ)

/-- Exact `HasDerivAt` law for `fourierBeta N c`. -/
theorem hasDerivAt_fourierBeta (N : ℕ) (c : Fin N → ℝ) (τ : ℝ) :
    HasDerivAt (fourierBeta N c) (fourierBetaDeriv N c τ) τ := by
  unfold fourierBeta fourierBetaDeriv
  have hlin : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.pi) * t) ((1 / 2 : ℝ) * Real.pi) τ :=
    ((hasDerivAt_id τ).const_mul ((1 / 2 : ℝ) * Real.pi)).congr_deriv (by ring)
  exact (((Real.hasDerivAt_sin _).comp τ hlin).congr_deriv (by ring)).add
    (hasDerivAt_fourier_sine_sum N c τ)

/-- Continuity of `fourierAlphaDeriv N c`. -/
theorem continuous_fourierAlphaDeriv (N : ℕ) (c : Fin N → ℝ) :
    Continuous (fourierAlphaDeriv N c) := by unfold fourierAlphaDeriv; fun_prop

/-- Continuity of `fourierBetaDeriv N c`. -/
theorem continuous_fourierBetaDeriv (N : ℕ) (c : Fin N → ℝ) :
    Continuous (fourierBetaDeriv N c) := by unfold fourierBetaDeriv; fun_prop

/-- For every Fourier truncation order `(Nα, Nβ)` and coefficient vectors `(cα, cβ)`, the Fourier
parameterization `(fourierAlpha Nα cα, fourierBeta Nβ cβ, γ)` satisfies the temporal boundary
conditions whenever `γ 1 = 0`. -/
theorem isInterpolantSchedule_fourier (Nα Nβ : ℕ) (cα : Fin Nα → ℝ) (cβ : Fin Nβ → ℝ)
    {γ : ℝ → ℝ} (hγ : γ 1 = 0) :
    IsInterpolantSchedule (fourierAlpha Nα cα) (fourierBeta Nβ cβ) γ := by
  have hsin_int : ∀ k : ℕ, Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := fun k ↦ by
    rw [show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (k + 1)
  have hpi2 : (1 / 2 : ℝ) * Real.pi * 1 = Real.pi / 2 := by ring
  refine ⟨by simp [fourierAlpha], ?_, ?_, by simp [fourierBeta], hγ⟩
  · unfold fourierBeta; rw [hpi2, Real.sin_pi_div_two]; simp [mul_one, hsin_int]
  · unfold fourierAlpha; rw [hpi2, Real.cos_pi_div_two]; simp [mul_one, hsin_int]

end Schedules

/-! ### 3. Stochastic Interpolant, Endpoint Laws, and True Interpolant Itô SDE -/

section InterpolantAndSDE

variable {d : ℕ} {Ω : Type*}

/-- Stochastic interpolant `I_τ(x₀, x₁) = α_τ • x₀ + β_τ • x₁ + γ_τ • W_τ` in
`EuclideanSpace ℝ (Fin d)` (Equation (8), `sections/preliminaries.tex`, line 58). -/
@[nolint defsWithUnderscore]
def stochasticInterpolant (α β γ : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  α τ • x₀ ω + β τ • x₁ ω + γ τ • euclideanWiener W τ ω

/-- Definitional unfolding of `stochasticInterpolant`. -/
theorem stochasticInterpolant_def (α β γ : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    stochasticInterpolant α β γ x₀ x₁ W τ ω =
      α τ • x₀ ω + β τ • x₁ ω + γ τ • euclideanWiener W τ ω := by rfl

@[simp, grind =]
theorem stochasticInterpolant_apply (α β γ : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) (i : Fin d) :
    (stochasticInterpolant α β γ x₀ x₁ W τ ω).ofLp i =
      α τ * (x₀ ω).ofLp i + β τ * (x₁ ω).ofLp i + γ τ * W i τ ω := by rfl

/-- Target drift process `R_τ(x₀, x₁) = α'_τ • x₀ + β'_τ • x₁ + γ'_τ • W_τ` in
`EuclideanSpace ℝ (Fin d)` (Equation (9), `sections/preliminaries.tex`, line 62). -/
@[nolint defsWithUnderscore]
def interpolantDrift (α' β' γ' : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  α' τ • x₀ ω + β' τ • x₁ ω + γ' τ • euclideanWiener W τ ω

/-- Definitional unfolding of `interpolantDrift`. -/
theorem interpolantDrift_def (α' β' γ' : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) :
    interpolantDrift α' β' γ' x₀ x₁ W τ ω =
      α' τ • x₀ ω + β' τ • x₁ ω + γ' τ • euclideanWiener W τ ω := by rfl

@[simp, grind =]
theorem interpolantDrift_apply (α' β' γ' : ℝ → ℝ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (ω : Ω) (i : Fin d) :
    (interpolantDrift α' β' γ' x₀ x₁ W τ ω).ofLp i =
      α' τ * (x₀ ω).ofLp i + β' τ * (x₁ ω).ofLp i + γ' τ * W i τ ω := by rfl

/-- Under `IsInterpolantSchedule α β γ`, `I_1(x₀, x₁) = x₁` identically for every sample `ω`. -/
theorem stochasticInterpolant_one_eq {α β γ : ℝ → ℝ}
    (hsch : IsInterpolantSchedule α β γ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stochasticInterpolant α β γ x₀ x₁ W 1 ω = x₁ ω := by
  simp [stochasticInterpolant, hsch.2.1, hsch.2.2.1, hsch.2.2.2.2]

section Measurable

variable [mΩ : MeasurableSpace Ω]

/-- Under `IsInterpolantSchedule α β γ` and pre-Brownian coordinates, `I_0(x₀, x₁) = x₀` `P`-a.s.
(note `γ 0` need not vanish since `W_0 = 0` `P`-a.s.). -/
theorem stochasticInterpolant_zero_ae_eq {P : Measure Ω} {α β γ : ℝ → ℝ}
    (hsch : IsInterpolantSchedule α β γ) (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d))
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P) :
    stochasticInterpolant α β γ x₀ x₁ W 0 =ᵐ[P] x₀ := by
  filter_upwards [euclideanWiener_zero_ae_eq hW] with ω hW0
  simp [stochasticInterpolant, hsch.1, hsch.2.2.2.1, hW0]

/-- Marginal law preservation at `τ = 0`: `I_0(x₀, x₁)` has the exact distribution `μ₀` of `x₀`. -/
theorem hasLaw_stochasticInterpolant_zero {P : Measure Ω}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} {α β γ : ℝ → ℝ}
    (hsch : IsInterpolantSchedule α β γ) {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : HasLaw x₀ μ₀ P) {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P) :
    HasLaw (stochasticInterpolant α β γ x₀ x₁ W 0) μ₀ P :=
  hx₀.congr (stochasticInterpolant_zero_ae_eq hsch x₀ x₁ hW)

/-- Marginal law preservation at `τ = 1`: `I_1(x₀, x₁)` has the exact distribution `μ₁` of `x₁`. -/
theorem hasLaw_stochasticInterpolant_one {P : Measure Ω}
    {μ₁ : Measure (EuclideanSpace ℝ (Fin d))} {α β γ : ℝ → ℝ}
    (hsch : IsInterpolantSchedule α β γ) (x₀ : Ω → EuclideanSpace ℝ (Fin d))
    {x₁ : Ω → EuclideanSpace ℝ (Fin d)} (hx₁ : HasLaw x₁ μ₁ P) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    HasLaw (stochasticInterpolant α β γ x₀ x₁ W 1) μ₁ P := by
  rwa [show stochasticInterpolant α β γ x₀ x₁ W 1 = x₁ from
    funext (stochasticInterpolant_one_eq hsch x₀ x₁ W)]

/-- Joint conditional-pair law preservation at `τ = 1`: `(x₀, I_1(x₀, x₁))` has the exact joint
distribution `μ₀₁` of `(x₀, x₁)` (so conditioned on `x₀`, `I_1(x₀, x₁) ~ p(x₁ | x₀)`). -/
theorem hasLaw_pair_stochasticInterpolant_one {P : Measure Ω}
    {μ₀₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {α β γ : ℝ → ℝ}
    (hsch : IsInterpolantSchedule α β γ) {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀₁ : HasLaw (fun ω ↦ (x₀ ω, x₁ ω)) μ₀₁ P) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    HasLaw (fun ω ↦ (x₀ ω, stochasticInterpolant α β γ x₀ x₁ W 1 ω)) μ₀₁ P := by
  rwa [show (fun ω ↦ (x₀ ω, stochasticInterpolant α β γ x₀ x₁ W 1 ω)) = fun ω ↦ (x₀ ω, x₁ ω) from
    funext fun ω ↦ congrArg (x₀ ω, ·) (stochasticInterpolant_one_eq hsch x₀ x₁ W ω)]

private lemma isStronglyPredictable_det {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ → ℝ} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) :=
  (hg.measurable.comp (NNReal.continuous_coe.measurable.comp
    ℱ.measurable_fst_predictable)).stronglyMeasurable

private lemma brownianIntegrable_det {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {g : ℝ → ℝ} (hg : Continuous g) :
    BrownianIntegrable ℱ P (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := by
  have hp := isStronglyPredictable_det (ℱ := ℱ) hg
  refine ⟨hp, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) T))
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable C ?_
  have ht : ∀ᵐ (t : ℝ≥0) ∂timeMeasure T, (t : ℝ) ∈ Icc (0 : ℝ) T := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp'
  exact hC (p.1 : ℝ) hp'

private lemma integral_Ioc_nnvolume_eq_sub {f f' : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf' : Continuous f') (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f' s ∂nnvolume = f t - f 0 := by
  have htm : nnvolume.restrict (Ioc 0 t) = timeMeasure t := by rw [timeMeasure_def, nnvolume_def]
  have h1 : ∫ s in Ioc 0 t, f' s ∂nnvolume = ∫ s in Ioc (0 : ℝ) t, f' s := by
    rw [htm, integral_timeMeasure_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
  rw [h1, ← intervalIntegral.integral_of_le t.coe_nonneg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hf'.intervalIntegrable 0 t)

private lemma isItoProcess_const_mul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c hX.locallyBrownianIntegrable_diff]
    with ω heq hmul t
  have hm : hW.localItoIntegral (fun s ω' ↦ c * σ s ω') t ω =
      c * hW.localItoIntegral σ t ω := hmul t
  rw [heq t, integral_const_mul, hm]; ring

private lemma isItoProcess_det {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g g' : ℝ → ℝ} (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg' : Continuous g') :
    IsItoProcess ℱ W P (fun t _ ↦ g t) (fun t _ ↦ g' t) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  refine ⟨hW, hc, isStronglyPredictable_det hg_cont,
    .of_forall fun _ ↦ hg_cont.comp NNReal.continuous_coe, isStronglyPredictable_det hg',
    .of_forall fun _ T ↦ (hg'.comp NNReal.continuous_coe).integrableOn_Ioc,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [integral_Ioc_nnvolume_eq_sub hg hg' t, h0 t]

private lemma isItoProcess_sq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ (X t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2) (fun t ω ↦ 2 * X t ω * σ t ω) := by
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
  convert hX.comp_contDiff hF using 1
  · ext t ω; rw [hd2, hd1]; ring
  · ext t ω; rw [hd1]

private lemma isItoProcess_mul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + μ₁ t ω * X₂ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + σ₁ t ω * X₂ t ω) := by
  have hpol := isItoProcess_const_mul ((isItoProcess_sq (h₁.add h₂)).add
    (isItoProcess_const_mul ((isItoProcess_sq h₁).add (isItoProcess_sq h₂)) (-1))) (1 / 2)
  convert hpol using 1 <;> (ext t ω; simp only [Pi.add_apply]; ring)

private lemma isItoProcess_det_mul_init {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsItoProcess ℱ W P (fun t ω ↦ g t * ξ ω) (fun t ω ↦ g' t * ξ ω) 0 := by
  convert isItoProcess_mul (isItoProcess_det hW hc hg hg') (IsItoProcess.const hW hc hξ)
    using 1 <;> (ext t ω; simp)

private lemma isItoProcess_det_mul_brownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {γ γ' : ℝ → ℝ} (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ') :
    IsItoProcess ℱ W P (fun t ω ↦ γ t * W t ω) (fun t ω ↦ γ' t * W t ω) (fun t _ ↦ γ t) := by
  have hWp := hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hcW
  convert isItoProcess_mul (isItoProcess_det hW (.of_forall hcW) hγ hγ')
    (IsItoProcess.of_brownian hW (.of_forall hcW) hWp) using 1 <;> (ext t ω; simp)

/-- **True interpolant coordinate Itô SDE** (`sections/preliminaries.tex`, Equation (9)): for
`C¹` coefficient schedules `(α, β, γ)` with continuous derivatives
`(α', β', γ')`, `ℱ 0`-strongly measurable endpoints `(x₀, x₁)`, and samplewise continuous filtered
coordinate Brownian motion `W i`, coordinate `i` of `stochasticInterpolant α β γ x₀ x₁ W` is a
continuous Brownian Itô process with drift `(interpolantDrift α' β' γ' x₀ x₁ W · ·).ofLp i` and
deterministic diffusion `γ`. -/
theorem isItoProcess_stochasticInterpolant_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {i : Fin d}
    (hWi : IsFilteredPreBrownianReal ℱ (W i) P) (hcWi : ∀ ω, Continuous (fun t ↦ W i t ω))
    {α α' β β' γ γ' : ℝ → ℝ}
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β')
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₁ : StronglyMeasurable[ℱ 0] x₁) :
    IsItoProcess ℱ (W i) P
      (fun τ ω ↦ (stochasticInterpolant α β γ x₀ x₁ W τ ω).ofLp i)
      (fun τ ω ↦ (interpolantDrift α' β' γ' x₀ x₁ W τ ω).ofLp i) (fun τ _ ↦ γ τ) := by
  have h1 := isItoProcess_det_mul_init hWi (.of_forall hcWi) hα hα'
    ((stronglyMeasurable_euclidean_iff.mp hx₀) i)
  have h2 := isItoProcess_det_mul_init hWi (.of_forall hcWi) hβ hβ'
    ((stronglyMeasurable_euclidean_iff.mp hx₁) i)
  have h3 := isItoProcess_det_mul_brownian hWi hcWi hγ hγ'
  convert (h1.add h2).add h3 using 1 <;>
    (ext τ ω; simp [stochasticInterpolant_apply, interpolantDrift_apply])

private lemma brownianIntegrable_det_mul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : ℝ → ℝ} (hg : Continuous g) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ g t * H t ω) := by
  have hp : IsStronglyPredictable ℱ (fun t ω ↦ g t * H t ω) :=
    (isStronglyPredictable_det hg).mul hH.isStronglyPredictable
  refine ⟨hp, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) T))
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hHT : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp T
  refine (hHT.const_mul (max C 0)).mono (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  have ht : ∀ᵐ (t : ℝ≥0) ∂timeMeasure T, (t : ℝ) ∈ Icc (0 : ℝ) T := by
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp'
  have hp_mem : (p.1 : ℝ) ∈ Icc (0 : ℝ) T := hp'
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hC (p.1 : ℝ) hp_mem).trans (le_max_left C 0)) (abs_nonneg _)

/-- **`L²` Brownian Itô SDE for each coordinate of `stochasticInterpolant`**: when `x₀, x₁ ∈ L²(P)`
are `ℱ 0`-strongly measurable and `IsInterpolantSchedule α β γ` holds, coordinate `i` of
`stochasticInterpolant α β γ x₀ x₁ W` satisfies `IsBrownianItoProcess` from initial value
`ω ↦ (x₀ ω).ofLp i` with drift `(interpolantDrift α' β' γ' x₀ x₁ W · ·).ofLp i` and diffusion
`γ`. -/
theorem isBrownianItoProcess_stochasticInterpolant_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {i : Fin d}
    (hWi : IsFilteredPreBrownianReal ℱ (W i) P) (hcWi : ∀ ω, Continuous (fun t ↦ W i t ω))
    {α α' β β' γ γ' : ℝ → ℝ} (hsch : IsInterpolantSchedule α β γ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β')
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    IsBrownianItoProcess hWi (fun ω ↦ (x₀ ω).ofLp i)
      (fun τ ω ↦ (interpolantDrift α' β' γ' x₀ x₁ W τ ω).ofLp i) (fun τ _ ↦ γ τ)
      (fun τ ω ↦ (stochasticInterpolant α β γ x₀ x₁ W τ ω).ofLp i) := by
  have := (hWi.hasLaw_eval 0).isProbabilityMeasure
  have hito := isItoProcess_stochasticInterpolant_coord hWi hcWi hα hα' hβ hβ' hγ hγ' hx₀ hx₁
  have hx₀i := (stronglyMeasurable_euclidean_iff.mp hx₀) i
  have hx₁i := (stronglyMeasurable_euclidean_iff.mp hx₁) i
  have hx₀i₂ := (memLp_two_euclidean_iff.mp hx₀₂) i
  have hx₁i₂ := (memLp_two_euclidean_iff.mp hx₁₂) i
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hWp : IsStronglyPredictable ℱ (W i) :=
    hWi.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hcWi
  have hb : BrownianIntegrable ℱ P (fun τ ω ↦ (interpolantDrift α' β' γ' x₀ x₁ W τ ω).ofLp i) :=
    ((brownianIntegrable_det_mul hα'
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨hx₀i, hx₀i₂⟩)).add
      (brownianIntegrable_det_mul hβ'
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨hx₁i, hx₁i₂⟩))).add
      (brownianIntegrable_det_mul hγ' (hWi.brownianIntegrable_self hWp))
  have hσ : BrownianIntegrable ℱ P (fun (τ : ℝ≥0) (_ : Ω) ↦ γ τ) := brownianIntegrable_det hγ_cont
  rw [isBrownianItoProcess_iff]
  refine ⟨hx₀i, hx₀i₂, hb, hσ, hito.stronglyAdapted_X, hito.ae_continuous_X, fun t ↦ ?_⟩
  filter_upwards [hito.eq_indist, hWi.eval_zero_ae_eq_zero,
    (hWi.localItoIntegral_eq_itoIntegral_indist (.of_forall hcWi) hσ).ae_eq_eval t]
    with ω heq hW0 hloc
  have h0 : (stochasticInterpolant α β γ x₀ x₁ W 0 ω).ofLp i = (x₀ ω).ofLp i := by
    simp [stochasticInterpolant_apply, hsch.1, hsch.2.2.2.1, hW0]
  have htm : ∫ s, (interpolantDrift α' β' γ' x₀ x₁ W s ω).ofLp i ∂timeMeasure t =
      ∫ s in Ioc 0 t, (interpolantDrift α' β' γ' x₀ x₁ W s ω).ofLp i ∂nnvolume := by
    rw [timeMeasure_def, nnvolume_def]
  rw [heq t, h0, htm, hloc]

/-- **Vector multi-Brownian Itô SDE for `stochasticInterpolant`**: on
`EuclideanSpace ℝ (Fin d)`, `stochasticInterpolant α β γ x₀ x₁ W` is an `IsVectorMultiItoProcess`
starting at `x₀` with drift `interpolantDrift α' β' γ' x₀ x₁ W` and diagonal noise `γ_τ I_d`. -/
theorem isVectorMultiItoProcess_stochasticInterpolant {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (hcW : ∀ k : Fin d, ∀ ω, Continuous (fun t ↦ W k t ω))
    {α α' β β' γ γ' : ℝ → ℝ} (hsch : IsInterpolantSchedule α β γ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : Continuous α')
    (hβ : ∀ s, HasDerivAt β (β' s) s) (hβ' : Continuous β')
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)} [IsProbabilityMeasure P]
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀₂ : MemLp x₀ 2 P)
    (hx₁ : StronglyMeasurable[ℱ 0] x₁) (hx₁₂ : MemLp x₁ 2 P) :
    IsVectorMultiItoProcess ℱ W P hW (stochasticInterpolant α β γ x₀ x₁ W) x₀
      (interpolantDrift α' β' γ' x₀ x₁ W) (fun k τ _ ↦ γ τ • EuclideanSpace.single k (1 : ℝ)) := by
  intro i
  have hito := isItoProcess_stochasticInterpolant_coord (hW i) (hcW i) hα hα' hβ hβ' hγ hγ' hx₀ hx₁
  have hb := isBrownianItoProcess_stochasticInterpolant_coord (hW i) (hcW i) hsch
    hα hα' hβ hβ' hγ hγ' hx₀ hx₀₂ hx₁ hx₁₂
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hdiff_bi : ∀ k : Fin d, BrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ (γ s • EuclideanSpace.single k (1 : ℝ)).ofLp i) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa [EuclideanSpace.single] using brownianIntegrable_det hγ_cont
    · have hz : (fun (s : ℝ≥0) (_ : Ω) ↦ (γ s • EuclideanSpace.single k (1 : ℝ)).ofLp i) = 0 := by
        ext s _; simp [EuclideanSpace.single, Ne.symm hki]
      rw [hz]
      exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  rw [isMultiItoProcess_iff]
  refine ⟨hb.stronglyMeasurable_init, hb.memLp_init, hito.isStronglyPredictable_X,
    hb.ae_continuous, fun t ↦ hb.memLp (.of_forall (hcW i)) t,
    hb.brownianIntegrable_drift, hdiff_bi, fun t ↦ ?_⟩
  have hzero_off : ∀ k : Fin d, k ≠ i →
      (hW k).itoIntegral (fun s (_ : Ω) ↦ (γ s • EuclideanSpace.single k (1 : ℝ)).ofLp i) t
        =ᵐ[P] 0 := fun k hki ↦ by
    have hz : (fun (s : ℝ≥0) (_ : Ω) ↦ (γ s • EuclideanSpace.single k (1 : ℝ)).ofLp i) = 0 := by
      ext s _; simp [EuclideanSpace.single, Ne.symm hki]
    rw [hz]; exact ((hW k).itoIntegral_zero_indist (.of_forall (hcW k))).ae_eq_eval t
  filter_upwards [hb.ae_eq_decomp t,
    ae_all_iff.mpr fun k : {k : Fin d // k ≠ i} ↦ hzero_off k.1 k.2] with ω hdecomp hoff
  have htm : ∫ s, (interpolantDrift α' β' γ' x₀ x₁ W s ω).ofLp i ∂timeMeasure t =
      ∫ s in Ioc 0 t, (interpolantDrift α' β' γ' x₀ x₁ W s ω).ofLp i ∂nnvolume := by
    rw [timeMeasure_def, nnvolume_def]
  have hsum : (∑ k : Fin d,
      (hW k).itoIntegral (fun s _ ↦ (γ s • EuclideanSpace.single k (1 : ℝ)).ofLp i) t ω) =
      (hW i).itoIntegral (fun s _ ↦ γ s) t ω := by
    rw [Finset.sum_eq_single i]
    · congr; ext s _; simp [EuclideanSpace.single]
    · exact fun k _ hki ↦ hoff ⟨k, hki⟩
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdecomp, htm, hsum]

end Measurable

end InterpolantAndSDE

/-! ### 4. Generative SDE, History Conditioning, and Drift-Matching Loss -/

section GenerativeSDEAndDriftLoss

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Strong `L²` solution predicate for the generative stochastic interpolant SDE
`dX_τ = b(X_τ, x₀, τ) dτ + γ_τ dW_τ` with `X_0 = x₀`
(`sections/preliminaries.tex`, line 52, Equation (7)). -/
@[nolint defsWithUnderscore]
def IsGenerativeInterpolantSDE (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X x₀
    (fun τ ω ↦ b (X τ ω) (x₀ ω) τ) (fun k τ _ ↦ γ τ • EuclideanSpace.single k (1 : ℝ))

@[simp, grind =]
theorem isGenerativeInterpolantSDE_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsGenerativeInterpolantSDE ℱ W P hW b γ x₀ X ↔
      IsVectorMultiItoProcess ℱ W P hW X x₀ (fun τ ω ↦ b (X τ ω) (x₀ ω) τ)
        (fun k τ _ ↦ γ τ • EuclideanSpace.single k (1 : ℝ)) := by rfl

/-- History-conditioned generative SDE `dX_τ = b(X_τ, u^{n-l:n}, τ) dτ + γ_τ dW_τ` with initial
condition `X_0 = u^n` (`sections/implementation.tex`, lines 14–18, Equation (20)). -/
@[nolint defsWithUnderscore]
def IsHistoryGenerativeSDE {l : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → (Fin (l + 1) → EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (uHist : Fin (l + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X (uHist (Fin.last l))
    (fun τ ω ↦ b (X τ ω) (fun j ↦ uHist j ω) τ) (fun k τ _ ↦ γ τ • EuclideanSpace.single k (1 : ℝ))

@[simp, grind =]
theorem isHistoryGenerativeSDE_iff {l : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : EuclideanSpace ℝ (Fin d) → (Fin (l + 1) → EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} {uHist : Fin (l + 1) → Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsHistoryGenerativeSDE ℱ W P hW b γ uHist X ↔
      IsVectorMultiItoProcess ℱ W P hW X (uHist (Fin.last l))
        (fun τ ω ↦ b (X τ ω) (fun j ↦ uHist j ω) τ)
        (fun k τ _ ↦ γ τ • EuclideanSpace.single k (1 : ℝ)) := by rfl

/-- Zero-lag history conditioning (`l = 0`) reduces `IsHistoryGenerativeSDE` to
`IsGenerativeInterpolantSDE`. -/
theorem isHistoryGenerativeSDE_zero_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsHistoryGenerativeSDE (l := 0) ℱ W P hW (fun x h τ ↦ b x (h 0) τ) γ (fun _ ↦ x₀) X ↔
      IsGenerativeInterpolantSDE ℱ W P hW b γ x₀ X := by rfl

/-- Continuous-time drift-matching objective
`L(b) = ∫_0^1 E[‖b(I_τ(x₀, x₁), x₀, τ) - R_τ(x₀, x₁)‖₂²] dτ`
(`sections/preliminaries.tex`, line 68, Equation (10)). -/
@[nolint defsWithUnderscore]
def driftMatchingLoss (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ ω,
    ‖b (stochasticInterpolant α β γ x₀ x₁ W τ.toNNReal ω) (x₀ ω) τ -
      interpolantDrift α' β' γ' x₀ x₁ W τ.toNNReal ω‖ ^ 2 ∂P

/-- Definitional unfolding of `driftMatchingLoss`. -/
theorem driftMatchingLoss_def (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    driftMatchingLoss P α α' β β' γ γ' x₀ x₁ W b = ∫ τ in (0 : ℝ)..1, ∫ ω,
      ‖b (stochasticInterpolant α β γ x₀ x₁ W τ.toNNReal ω) (x₀ ω) τ -
        interpolantDrift α' β' γ' x₀ x₁ W τ.toNNReal ω‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of `driftMatchingLoss`. -/
theorem driftMatchingLoss_nonneg (P : Measure Ω) (α α' β β' γ γ' : ℝ → ℝ)
    (x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ driftMatchingLoss P α α' β β' γ γ' x₀ x₁ W b :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Empirical Monte Carlo drift-matching loss over `N` training/time/noise samples
(`sections/preliminaries.tex`, Algorithm 1). -/
@[nolint defsWithUnderscore]
def empiricalDriftMatchingLoss {N : ℕ} (α α' β β' γ γ' : ℝ → ℝ)
    (x₀s x₁s zs : Fin N → EuclideanSpace ℝ (Fin d)) (τs : Fin N → ℝ≥0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N,
    let wj := Real.sqrt (τs j) • zs j
    ‖b (α (τs j) • x₀s j + β (τs j) • x₁s j + γ (τs j) • wj) (x₀s j) (τs j) -
      (α' (τs j) • x₀s j + β' (τs j) • x₁s j + γ' (τs j) • wj)‖ ^ 2

/-- Definitional unfolding of `empiricalDriftMatchingLoss`. -/
theorem empiricalDriftMatchingLoss_def {N : ℕ} (α α' β β' γ γ' : ℝ → ℝ)
    (x₀s x₁s zs : Fin N → EuclideanSpace ℝ (Fin d)) (τs : Fin N → ℝ≥0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    empiricalDriftMatchingLoss α α' β β' γ γ' x₀s x₁s zs τs b = (1 / (N : ℝ)) * ∑ j : Fin N,
      let wj := Real.sqrt (τs j) • zs j
      ‖b (α (τs j) • x₀s j + β (τs j) • x₁s j + γ (τs j) • wj) (x₀s j) (τs j) -
        (α' (τs j) • x₀s j + β' (τs j) • x₁s j + γ' (τs j) • wj)‖ ^ 2 := by rfl

/-- Nonnegativity of `empiricalDriftMatchingLoss`. -/
theorem empiricalDriftMatchingLoss_nonneg {N : ℕ} (α α' β β' γ γ' : ℝ → ℝ)
    (x₀s x₁s zs : Fin N → EuclideanSpace ℝ (Fin d)) (τs : Fin N → ℝ≥0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalDriftMatchingLoss α α' β β' γ γ' x₀s x₁s zs τs b :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Conditional-expectation `L²` optimality of drift matching**: for any sub-σ-algebra `m ≤ mΩ`
(such as `σ(I_τ(x₀, x₁), x₀)`), any `m`-strongly measurable `L²(P)` predictor `V : Ω → ℝ^d`, and
any target `R ∈ L²(P)`, the conditional expectation `P[R | m]` minimizes `E[‖V - R‖₂²]`. -/
theorem integral_norm_sq_drift_sub_ge_condExp {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {V R : Ω → EuclideanSpace ℝ (Fin d)}
    (hV_m : StronglyMeasurable[m] V) (hV₂ : MemLp V 2 P) (hR₂ : MemLp R 2 P) :
    ∫ ω, ‖P[R | m] ω - R ω‖ ^ 2 ∂P ≤ ∫ ω, ‖V ω - R ω‖ ^ 2 ∂P := by
  have hcond_lp : MemLp (P[R | m]) 2 P := hR₂.condExp (m := m) one_le_two
  rw [integral_norm_sq_euclidean_eq (f := fun ω ↦ P[R | m] ω - R ω) (hcond_lp.sub hR₂),
    integral_norm_sq_euclidean_eq (f := fun ω ↦ V ω - R ω) (hV₂.sub hR₂)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let clm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hclm_ce : (fun ω ↦ (P[R | m] ω).ofLp i) =ᵐ[P] P[fun ω ↦ (R ω).ofLp i | m] :=
    (ContinuousLinearMap.comp_condExp_comm (m := m) (hR₂.integrable one_le_two) clm).mono
      fun _ hω ↦ hω
  have hRi₂ := (memLp_two_euclidean_iff.mp hR₂) i
  have hVi₂ := (memLp_two_euclidean_iff.mp hV₂) i
  have hVi_m := (stronglyMeasurable_euclidean_iff.mp hV_m) i
  let Z : Ω → ℝ := (fun ω ↦ (R ω).ofLp i) - fun ω ↦ (V ω).ofLp i
  have hZ₂ : MemLp Z 2 P := hRi₂.sub hVi₂
  have hV_ce : P[fun ω ↦ (V ω).ofLp i | m] = fun ω ↦ (V ω).ofLp i :=
    condExp_of_stronglyMeasurable (μ := P) (m₀ := mΩ) hm hVi_m (hVi₂.integrable one_le_two)
  have hZ_ce : P[Z | m] =ᵐ[P] fun ω ↦ P[fun ω' ↦ (R ω').ofLp i | m] ω - (V ω).ofLp i := by
    filter_upwards [MeasureTheory.condExp_sub (m₀ := mΩ) (hRi₂.integrable one_le_two)
      (hVi₂.integrable one_le_two) m] with ω hsub
    have hs : P[Z | m] ω =
        P[fun ω' ↦ (R ω').ofLp i | m] ω - P[fun ω' ↦ (V ω').ofLp i | m] ω := hsub
    rw [hs, hV_ce]
  have hLHS : (fun ω ↦ ((P[R | m] ω - R ω).ofLp i) ^ 2) =ᵐ[P] fun ω ↦ (Z ω - P[Z | m] ω) ^ 2 := by
    filter_upwards [hclm_ce, hZ_ce] with ω h1 h2
    simp only [WithLp.ofLp_sub, Z, Pi.sub_apply]; rw [h1, h2]; ring
  have hRHS : (fun ω ↦ ((V ω - R ω).ofLp i) ^ 2) = fun ω ↦ (Z ω) ^ 2 := by
    ext ω; simp only [WithLp.ofLp_sub, Z, Pi.sub_apply]; ring
  rw [integral_congr_ae hLHS, hRHS]
  exact MeasureTheory.integral_sq_sub_condExp_le (mΩ := mΩ) hm hZ₂

end GenerativeSDEAndDriftLoss

end Papers.arxiv_2504_05852
