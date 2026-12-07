module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Niklas Boers,
   "Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data",
   arXiv:2507.09652 (v1), https://arxiv.org/abs/2507.09652. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# General Setup and Valid Prediction Time

Formalization of the general dynamical systems setup, equispaced observation grid, asymptotic and
empirical trajectory mean and standard deviation, Valid Prediction Time
($\mathsf{VPT}_\varepsilon$), translation and scale invariance, Lyapunov time conversion, and
exponential error-growth threshold scaling for `arXiv:2507.09652v2` (*"Machine-Precision Prediction
of Low-Dimensional Chaotic Systems from Noise-Free Data"* by Christof Schötz and Niklas Boers),
proved under standard Lean axioms.

## Main declarations

- **Autonomous ODE, propagator, and observation grid**:
  - `Papers.arxiv_2507_09652.IsOdeSolution`,
    `Papers.arxiv_2507_09652.IsOdeSolution.continuous`,
    `Papers.arxiv_2507_09652.IsOdeSolution.shift`,
    `Papers.arxiv_2507_09652.isOdeSolution_flowOfLipschitz`,
    `Papers.arxiv_2507_09652.eq_flowOfLipschitz_of_isOdeSolution`,
    `Papers.arxiv_2507_09652.flowOfLipschitz_propagator_step`.
  - `Papers.arxiv_2507_09652.obsTime`,
    `Papers.arxiv_2507_09652.obsTime_last`,
    `Papers.arxiv_2507_09652.obsTime_nonpos`,
    `Papers.arxiv_2507_09652.obsTime_succ_sub`,
    `Papers.arxiv_2507_09652.obsTime_flowOfLipschitz_step`.
  - `Papers.arxiv_2507_09652.sequentialTestState`,
    `Papers.arxiv_2507_09652.sequentialTestState_zero`.
- **Asymptotic trajectory mean and variance**:
  - `Papers.arxiv_2507_09652.HasTrajectoryMean`,
    `Papers.arxiv_2507_09652.HasTrajectoryMean.unique`,
    `Papers.arxiv_2507_09652.HasTrajectoryMean.add_const`,
    `Papers.arxiv_2507_09652.HasTrajectoryMean.smul`,
    `Papers.arxiv_2507_09652.HasTrajectoryVariance`,
    `Papers.arxiv_2507_09652.HasTrajectoryVariance.nonneg`,
    `Papers.arxiv_2507_09652.HasTrajectoryVariance.tendsto_sqrt`,
    `Papers.arxiv_2507_09652.HasTrajectoryVariance.add_const`,
    `Papers.arxiv_2507_09652.HasTrajectoryVariance.smul`.
- **Empirical mean, variance, and standard deviation**:
  - `Papers.arxiv_2507_09652.empiricalMean`,
    `Papers.arxiv_2507_09652.empiricalVar`,
    `Papers.arxiv_2507_09652.empiricalStd`,
    `Papers.arxiv_2507_09652.empiricalMean_add_const`,
    `Papers.arxiv_2507_09652.empiricalStd_add_const`,
    `Papers.arxiv_2507_09652.empiricalMean_smul`,
    `Papers.arxiv_2507_09652.empiricalStd_smul`.
- **Valid Prediction Time ($\mathsf{VPT}_\varepsilon$) and invariance**:
  - `Papers.arxiv_2507_09652.validPredictionSteps`,
    `Papers.arxiv_2507_09652.validPredictionSteps_eq_filter_div`,
    `Papers.arxiv_2507_09652.validPredictionTime`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime`,
    `Papers.arxiv_2507_09652.validPredictionSteps_eq_iff`,
    `Papers.arxiv_2507_09652.validPredictionTime_add_const`,
    `Papers.arxiv_2507_09652.validPredictionTime_empiricalStd_add_const`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_empiricalStd_add_const`,
    `Papers.arxiv_2507_09652.validPredictionTime_trajectoryStd_add_const`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_trajectoryStd_add_const`,
    `Papers.arxiv_2507_09652.validPredictionTime_smul`,
    `Papers.arxiv_2507_09652.validPredictionTime_empiricalStd_smul`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_empiricalStd_smul`,
    `Papers.arxiv_2507_09652.validPredictionTime_trajectoryStd_smul`,
    `Papers.arxiv_2507_09652.seqValidPredictionTime_trajectoryStd_smul`.
- **Lyapunov time and exponential error-growth threshold scaling**:
  - `Papers.arxiv_2507_09652.toLyapunovTime`,
    `Papers.arxiv_2507_09652.continuousVPT`,
    `Papers.arxiv_2507_09652.exp_error_le_iff_le_continuousVPT`,
    `Papers.arxiv_2507_09652.exp_error_le_iff_le_continuousVPT_div`,
    `Papers.arxiv_2507_09652.continuousVPT_threshold_shift`,
    `Papers.arxiv_2507_09652.continuousVPT_div_ten`.

## Source correspondence

- `arXiv:2507.09652v2` (`sec_setup.tex`):
  - Autonomous ODE $\dot u(t) = f(u(t))$ on $\mathbb{R}^d$, shift invariance, existence and
    uniqueness for globally Lipschitz vector fields, and memoryless propagator property
    $u(t + \Delta t) = \Phi_{\Delta t}(u(t))$: `IsOdeSolution`,
    `IsOdeSolution.shift`, `isOdeSolution_flowOfLipschitz`, `eq_flowOfLipschitz_of_isOdeSolution`,
    `flowOfLipschitz_propagator_step`.
  - Equispaced observation grid $t_i = (i - n)\,\Delta t$ ($i = 1, \dots, n$) ending at $t_n = 0$,
    and sequential test states $z_j = u(j\,\Delta t)$: `obsTime`, `obsTime_last`, `obsTime_nonpos`,
    `obsTime_succ_sub`, `sequentialTestState`, `sequentialTestState_zero`.
  - Asymptotic mean $\mu = \lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T u(t)\,\mathrm{d}t$ and
    standard deviation
    $\sigma = \sqrt{\lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T \|u(t) - \mu\|_2^2\,\mathrm{d}t}$:
    `HasTrajectoryMean`, `HasTrajectoryVariance`, `HasTrajectoryVariance.tendsto_sqrt`.
  - Empirical mean $\bar\mu$ and empirical standard deviation $\bar\sigma$: `empiricalMean`,
    `empiricalVar`, `empiricalStd`.
  - Valid Prediction Time $\mathsf{VPT}_\varepsilon$ and its translation and scale invariance:
    `validPredictionSteps`, `validPredictionSteps_eq_filter_div`, `validPredictionTime`,
    `seqValidPredictionTime`, `validPredictionSteps_eq_iff`, `validPredictionTime_add_const`,
    `validPredictionTime_empiricalStd_add_const`, `validPredictionTime_trajectoryStd_add_const`,
    `validPredictionTime_smul`, `validPredictionTime_empiricalStd_smul`,
    `validPredictionTime_trajectoryStd_smul`.
  - Logarithmic threshold-shift identity
    $\mathsf{VPT}_{\varepsilon_2} =
      \mathsf{VPT}_{\varepsilon_1} + \log(\varepsilon_2 / \varepsilon_1)$:
    `continuousVPT_threshold_shift`.
- `arXiv:2507.09652v2` (`sec_app_lyapunov.tex`):
  - Conversion of system time to Lyapunov time via multiplication by the largest Lyapunov exponent:
    `toLyapunovTime`.
- `arXiv:2507.09652v2` (`sec_app_vpt.tex`, `\label{app:sec:vptref}` and `sec_intro.tex`):
  - Analytical VPT estimate $\mathsf{VPT}_\varepsilon = \log(\varepsilon \sigma / \varepsilon_0)$
    and $\log(10)$ gain from tenfold error reduction: `continuousVPT`,
    `exp_error_le_iff_le_continuousVPT`, `exp_error_le_iff_le_continuousVPT_div`,
    `continuousVPT_div_ten`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

open Filter MeasureTheory Topology

/-! ### Autonomous ODE, Propagator, and Observation Grid -/

/-- Predicate asserting that `u : ℝ → EuclideanSpace ℝ (Fin d)` is a global solution to the
autonomous ordinary differential equation $\dot u(t) = f(u(t))$. -/
def IsOdeSolution {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ, HasDerivAt u (f (u t)) t

/-- Definitional characterization of `IsOdeSolution`. -/
theorem isOdeSolution_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsOdeSolution f u ↔ ∀ t : ℝ, HasDerivAt u (f (u t)) t := by
  rfl

/-- Simp characterization of `IsOdeSolution`. -/
@[simp, grind =]
theorem isOdeSolution_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsOdeSolution f u ↔ ∀ t : ℝ, HasDerivAt u (f (u t)) t := by
  rfl

/-- Every global solution of $\dot u(t) = f(u(t))$ is continuous on $\mathbb{R}$. -/
theorem IsOdeSolution.continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsOdeSolution f u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt

/-- Time-translation invariance of autonomous ODE solutions: if `u` solves $\dot u = f(u)$,
then `t ↦ u (t + t₀)` also solves $\dot u = f(u)$ for any $t_0 \in \mathbb{R}$. -/
theorem IsOdeSolution.shift {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsOdeSolution f u) (t₀ : ℝ) :
    IsOdeSolution f (fun t ↦ u (t + t₀)) := by
  intro t
  have hadd : HasDerivAt (fun s : ℝ ↦ s + t₀) 1 t := by
    simpa using (hasDerivAt_id t).add_const t₀
  have hcomp := (hu (t + t₀)).scomp t hadd
  rw [one_smul] at hcomp
  exact hcomp

/-- Every orbit of `TauCeti.flowOfLipschitz` solves the autonomous ODE $\dot u = f(u)$. -/
theorem isOdeSolution_flowOfLipschitz {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    IsOdeSolution f (fun t ↦ TauCeti.flowOfLipschitz f hf t u₀) :=
  fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hf u₀ t

/-- Uniqueness for globally Lipschitz autonomous ODEs: every solution `u` agrees with the
orbit of `TauCeti.flowOfLipschitz` through `u 0`. -/
theorem eq_flowOfLipschitz_of_isOdeSolution {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsOdeSolution f u) (t : ℝ) :
    u t = TauCeti.flowOfLipschitz f hf t (u 0) :=
  TauCeti.eq_flowOfLipschitz hf hu t

/-- Memoryless propagator identity $u(t + \Delta t) = \Phi_{\Delta t}(u(t))$ for any global
solution `u` of a globally Lipschitz autonomous ODE, showing that both sequential and random test
trajectories evolve under the same state-to-state propagator `TauCeti.flowOfLipschitz f hf dt`. -/
theorem flowOfLipschitz_propagator_step {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsOdeSolution f u) (t dt : ℝ) :
    u (t + dt) = TauCeti.flowOfLipschitz f hf dt (u t) := by
  have hshift := eq_flowOfLipschitz_of_isOdeSolution hf (hu.shift t) dt
  simpa [add_comm] using hshift

/-- Equispaced observation time $t_i = (i + 1 - n)\,\Delta t$ for $0$-based index
`i : Fin n` (corresponding to $1$-based index $i + 1 \in \{1, \dots, n\}$) and step size
`dt`. -/
def obsTime (n : ℕ) (dt : ℝ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1 - (n : ℝ)) * dt

/-- Definitional formula for `obsTime`. -/
theorem obsTime_def (n : ℕ) (dt : ℝ) :
    obsTime n dt = fun i ↦ ((i.1 : ℝ) + 1 - (n : ℝ)) * dt := by rfl

/-- Evaluation lemma for `obsTime`. -/
@[simp, grind =]
theorem obsTime_apply (n : ℕ) (dt : ℝ) (i : Fin n) :
    obsTime n dt i = ((i.1 : ℝ) + 1 - (n : ℝ)) * dt := by rfl

/-- The final observation time in a nonempty window of length `m + 1` is `0`. -/
theorem obsTime_last (m : ℕ) (dt : ℝ) :
    obsTime (m + 1) dt (Fin.last m) = 0 := by
  simp [obsTime_apply]

/-- All observation times are nonpositive when the step size `dt` is nonnegative. -/
theorem obsTime_nonpos {n : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) (i : Fin n) :
    obsTime n dt i ≤ 0 := by
  rw [obsTime_apply]
  have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) hdt

/-- Consecutive equispaced observation times differ by `dt`. -/
theorem obsTime_succ_sub (m : ℕ) (dt : ℝ) (i : Fin m) :
    obsTime (m + 1) dt i.succ - obsTime (m + 1) dt i.castSucc = dt := by
  simp only [obsTime_apply, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Consecutive equispaced observations `y i = u (obsTime (m + 1) dt i)` along a global
solution `u` of a globally Lipschitz autonomous ODE evolve under the single-step propagator
`TauCeti.flowOfLipschitz f hf dt`. -/
theorem obsTime_flowOfLipschitz_step {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : NNReal} (hf : LipschitzWith K f)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsOdeSolution f u)
    (dt : ℝ) (i : Fin m) :
    u (obsTime (m + 1) dt i.succ) =
      TauCeti.flowOfLipschitz f hf dt (u (obsTime (m + 1) dt i.castSucc)) := by
  have hdt : obsTime (m + 1) dt i.succ = obsTime (m + 1) dt i.castSucc + dt := by
    linarith [obsTime_succ_sub m dt i]
  rw [hdt, flowOfLipschitz_propagator_step hf hu]

/-- Sequential test state $z_j = u(j\,\Delta t)$ along trajectory `u` with step size `dt`. -/
def sequentialTestState {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  u ((j : ℝ) * dt)

/-- Definitional formula for `sequentialTestState`. -/
theorem sequentialTestState_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) :
    sequentialTestState u dt = fun (j : ℕ) ↦ u ((j : ℝ) * dt) := by rfl

/-- Evaluation lemma for `sequentialTestState`. -/
@[simp, grind =]
theorem sequentialTestState_apply {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (j : ℕ) :
    sequentialTestState u dt j = u ((j : ℝ) * dt) := by rfl

/-- The initial sequential test state at step `0` is `u 0`, agreeing with the final observation
$y_n = u(t_n) = u(0)$. -/
theorem sequentialTestState_zero {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (dt : ℝ) :
    sequentialTestState u dt 0 = u 0 := by
  simp [sequentialTestState_apply]

/-! ### Asymptotic Trajectory Mean and Variance -/

/-- Predicate asserting that `u : ℝ → EuclideanSpace ℝ (Fin d)` is locally interval-integrable on
all symmetric intervals `[-T, T]` (`0 < T`) and has asymptotic time-average mean
$\mu = \lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T u(t)\,\mathrm{d}t$. -/
def HasTrajectoryMean {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ T : ℝ, 0 < T → IntervalIntegrable u volume (-T) T) ∧
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u t) atTop (𝓝 μ)

/-- Definitional characterization of `HasTrajectoryMean`. -/
theorem hasTrajectoryMean_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    HasTrajectoryMean u μ ↔
      (∀ T : ℝ, 0 < T → IntervalIntegrable u volume (-T) T) ∧
        Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u t) atTop (𝓝 μ) := by rfl

/-- Simp characterization of `HasTrajectoryMean`. -/
@[simp, grind =]
theorem hasTrajectoryMean_iff {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} :
    HasTrajectoryMean u μ ↔
      (∀ T : ℝ, 0 < T → IntervalIntegrable u volume (-T) T) ∧
        Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u t) atTop (𝓝 μ) := by rfl

/-- Uniqueness of the asymptotic trajectory mean. -/
theorem HasTrajectoryMean.unique {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : HasTrajectoryMean u μ₁) (h₂ : HasTrajectoryMean u μ₂) : μ₁ = μ₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Translation equivariance of `HasTrajectoryMean`. -/
theorem HasTrajectoryMean.add_const {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hu : HasTrajectoryMean u μ) (c : EuclideanSpace ℝ (Fin d)) :
    HasTrajectoryMean (fun t ↦ u t + c) (μ + c) := by
  refine ⟨fun T hT ↦ (hu.1 T hT).add intervalIntegrable_const, ?_⟩
  have heq : (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, (u t + c)) =ᶠ[atTop]
      fun T : ℝ ↦ ((2 * T)⁻¹ • ∫ t in (-T)..T, u t) + c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_add (hu.1 T hT) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_add, smul_smul,
      inv_mul_cancel₀ (mul_pos two_pos hT).ne', one_smul]
  exact (hu.2.add tendsto_const_nhds).congr' heq.symm

/-- Scalar homogeneity of `HasTrajectoryMean`. -/
theorem HasTrajectoryMean.smul {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hu : HasTrajectoryMean u μ) (α : ℝ) :
    HasTrajectoryMean (fun t ↦ α • u t) (α • μ) := by
  refine ⟨fun T hT ↦ (hu.1 T hT).smul α, ?_⟩
  have hlim : Tendsto (fun T : ℝ ↦ α • ((2 * T)⁻¹ • ∫ t in (-T)..T, u t)) atTop (𝓝 (α • μ)) :=
    hu.2.const_smul α
  refine hlim.congr fun T ↦ ?_
  rw [intervalIntegral.integral_smul, smul_comm]

/-- Predicate asserting that `u` has asymptotic trajectory mean `μ` and asymptotic variance
$v = \lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T \|u(t) - \mu\|_2^2\,\mathrm{d}t$, whose square
root $\sigma = \sqrt{v}$ is the system standard deviation. -/
def HasTrajectoryVariance {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (v : ℝ) : Prop :=
  HasTrajectoryMean u μ ∧
    (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t ↦ ‖u t - μ‖ ^ 2) volume (-T) T) ∧
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖u t - μ‖ ^ 2) atTop (𝓝 v)

/-- Definitional characterization of `HasTrajectoryVariance`. -/
theorem hasTrajectoryVariance_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    HasTrajectoryVariance u μ v ↔
      HasTrajectoryMean u μ ∧
        (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t ↦ ‖u t - μ‖ ^ 2) volume (-T) T) ∧
        Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖u t - μ‖ ^ 2) atTop (𝓝 v) := by rfl

/-- Simp characterization of `HasTrajectoryVariance`. -/
@[simp, grind =]
theorem hasTrajectoryVariance_iff {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v : ℝ} :
    HasTrajectoryVariance u μ v ↔
      HasTrajectoryMean u μ ∧
        (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t ↦ ‖u t - μ‖ ^ 2) volume (-T) T) ∧
        Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖u t - μ‖ ^ 2) atTop (𝓝 v) := by rfl

/-- The asymptotic trajectory variance is nonnegative. -/
theorem HasTrajectoryVariance.nonneg {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hv : HasTrajectoryVariance u μ v) : 0 ≤ v := by
  refine ge_of_tendsto hv.2.2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two hT.le))
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ ↦ sq_nonneg _)

/-- Convergence of the finite-horizon root-mean-square deviation to $\sigma = \sqrt{v}$. -/
theorem HasTrajectoryVariance.tendsto_sqrt {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hv : HasTrajectoryVariance u μ v) :
    Tendsto (fun T : ℝ ↦ Real.sqrt ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖u t - μ‖ ^ 2))
      atTop (𝓝 (Real.sqrt v)) :=
  (Real.continuous_sqrt.continuousAt.tendsto).comp hv.2.2

/-- Translation invariance of `HasTrajectoryVariance`. -/
theorem HasTrajectoryVariance.add_const {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hv : HasTrajectoryVariance u μ v) (c : EuclideanSpace ℝ (Fin d)) :
    HasTrajectoryVariance (fun t ↦ u t + c) (μ + c) v := by
  refine ⟨hv.1.add_const c, ?_, ?_⟩
  · intro T hT
    simpa only [add_sub_add_right_eq_sub] using hv.2.1 T hT
  · simpa only [add_sub_add_right_eq_sub] using hv.2.2

/-- Quadratic scaling of `HasTrajectoryVariance` under scalar multiplication. -/
theorem HasTrajectoryVariance.smul {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hv : HasTrajectoryVariance u μ v) (α : ℝ) :
    HasTrajectoryVariance (fun t ↦ α • u t) (α • μ) (α ^ 2 * v) := by
  have hnorm : ∀ t : ℝ, ‖α • u t - α • μ‖ ^ 2 = α ^ 2 * ‖u t - μ‖ ^ 2 := fun t ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hv.1.smul α, fun T hT ↦ ?_, ?_⟩
  · simp_rw [hnorm]
    exact (hv.2.1 T hT).const_mul (α ^ 2)
  · have hlim :
        Tendsto (fun T : ℝ ↦ α ^ 2 * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖u t - μ‖ ^ 2))
          atTop (𝓝 (α ^ 2 * v)) :=
      hv.2.2.const_mul (α ^ 2)
    refine hlim.congr fun T ↦ ?_
    simp_rw [hnorm, intervalIntegral.integral_const_mul]
    ring

/-! ### Empirical Mean, Variance, and Standard Deviation -/

/-- Empirical mean $\bar\mu = \frac{1}{\ell} \sum_{j=1}^\ell z_j$ of a finite sample
`z : Fin ℓ → EuclideanSpace ℝ (Fin d)`. -/
public noncomputable abbrev empiricalMean {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.finiteMean ℝ z

/-- Definitional formula for `empiricalMean`. -/
theorem empiricalMean_def {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalMean z = ((ℓ : ℝ)⁻¹) • ∑ j : Fin ℓ, z j := by
  have h := TauCeti.finiteMean_eq_inv_smul_sum (R := ℝ) z
  rwa [Fintype.card_fin] at h

/-- Empirical variance $\frac{1}{\ell} \sum_{j=1}^\ell \|z_j - \bar\mu\|_2^2$ of a finite
sample `z : Fin ℓ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalVar {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, ‖z j - empiricalMean z‖ ^ 2

/-- Definitional formula for `empiricalVar`. -/
theorem empiricalVar_def {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalVar z = (ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, ‖z j - empiricalMean z‖ ^ 2 := by rfl

/-- Empirical standard deviation
$\bar\sigma = \sqrt{\frac{1}{\ell} \sum_{j=1}^\ell \|z_j - \bar\mu\|_2^2}$ of a finite sample
`z : Fin ℓ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalStd {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (empiricalVar z)

/-- Definitional formula for `empiricalStd`. -/
theorem empiricalStd_def {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalStd z = Real.sqrt (empiricalVar z) := by rfl

/-- Nonnegativity of `empiricalVar`. -/
theorem empiricalVar_nonneg {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalVar z := by
  rw [empiricalVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ℓ))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `empiricalStd`. -/
theorem empiricalStd_nonneg {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalStd z :=
  Real.sqrt_nonneg (empiricalVar z)

/-- Squaring `empiricalStd` recovers `empiricalVar`. -/
theorem empiricalStd_sq {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalStd z ^ 2 = empiricalVar z :=
  Real.sq_sqrt (empiricalVar_nonneg z)

/-- Translation equivariance of `empiricalMean` for nonempty samples (`0 < ℓ`). -/
theorem empiricalMean_add_const {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fun j ↦ z j + c) = empiricalMean z + c := by
  have : Nonempty (Fin ℓ) := Fin.pos_iff_nonempty.mp hℓ
  simpa only [sub_neg_eq_add] using TauCeti.finiteMean_sub_const (R := ℝ) z (-c)

/-- Translation invariance of `empiricalVar`. -/
theorem empiricalVar_add_const {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    empiricalVar (fun j ↦ z j + c) = empiricalVar z := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [empiricalVar_def]
  · simp only [empiricalVar_def, empiricalMean_add_const hℓ z c, add_sub_add_right_eq_sub]

/-- Translation invariance of `empiricalStd`. -/
theorem empiricalStd_add_const {d ℓ : ℕ}
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    empiricalStd (fun j ↦ z j + c) = empiricalStd z := by
  rw [empiricalStd_def, empiricalVar_add_const z c, ← empiricalStd_def]

/-- Homogeneity of `empiricalMean` under scalar multiplication. -/
theorem empiricalMean_smul {d ℓ : ℕ} (α : ℝ)
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fun j ↦ α • z j) = α • empiricalMean z := by
  rw [empiricalMean_def, empiricalMean_def, ← Finset.smul_sum, smul_comm]

/-- Quadratic scaling of `empiricalVar` under scalar multiplication. -/
theorem empiricalVar_smul {d ℓ : ℕ} (α : ℝ)
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalVar (fun j ↦ α • z j) = α ^ 2 * empiricalVar z := by
  simp only [empiricalVar_def, empiricalMean_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- Positive homogeneity of `empiricalStd` under scalar multiplication. -/
theorem empiricalStd_smul {d ℓ : ℕ} (α : ℝ)
    (z : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
    empiricalStd (fun j ↦ α • z j) = |α| * empiricalStd z := by
  rw [empiricalStd_def, empiricalVar_smul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs,
    ← empiricalStd_def]

/-! ### Valid Prediction Time -/

/-- Maximum number of initial steps $J \in \{0, \dots, m\}$ such that all forecast errors
$\|z_j - \hat z_j\|_2$ for $j < J$ remain bounded by $\varepsilon \sigma$ (avoiding division-by-zero
totalization when $\sigma = 0$, and coinciding with $\|z_j - \hat z_j\|_2 / \sigma \le \varepsilon$
whenever $0 < \sigma$). -/
noncomputable def validPredictionSteps {d m : ℕ} (σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) : ℕ :=
  ((Finset.range (m + 1)).filter
    fun J ↦ ∀ j : Fin m, j.1 < J → ‖z j - zHat j‖ ≤ ε * σ).sup id

/-- Definitional formula for `validPredictionSteps`. -/
theorem validPredictionSteps_def {d m : ℕ} (σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionSteps σ ε z zHat =
      ((Finset.range (m + 1)).filter
        fun J ↦ ∀ j : Fin m, j.1 < J → ‖z j - zHat j‖ ≤ ε * σ).sup id := by rfl

/-- For `0 < σ`, `validPredictionSteps` coincides with maximizing $J \in \{0, \dots, m\}$
under the normalized Euclidean error condition $\|z_j - \hat z_j\|_2 / \sigma \le \varepsilon$. -/
theorem validPredictionSteps_eq_filter_div {d m : ℕ} {σ : ℝ} (hσ : 0 < σ) (ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionSteps σ ε z zHat =
      ((Finset.range (m + 1)).filter
        fun J ↦ ∀ j : Fin m, j.1 < J → ‖z j - zHat j‖ / σ ≤ ε).sup id := by
  simp only [validPredictionSteps_def, div_le_iff₀ hσ]

/-- Valid prediction time $\mathsf{VPT}_\varepsilon(z, \hat z) = \Delta t \cdot J^\star$,
where $J^\star$ is `validPredictionSteps σ ε z zHat`. -/
noncomputable def validPredictionTime {d m : ℕ} (dt σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  dt * (validPredictionSteps σ ε z zHat : ℝ)

/-- Definitional formula for `validPredictionTime`. -/
theorem validPredictionTime_def {d m : ℕ} (dt σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt σ ε z zHat =
      dt * (validPredictionSteps σ ε z zHat : ℝ) := by rfl

/-- Valid prediction time evaluated on sequential trajectories `z, zHat : ℕ → ...` over
horizon steps `1, ..., m`. -/
noncomputable def seqValidPredictionTime {d : ℕ} (dt σ ε : ℝ) (m : ℕ)
    (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  validPredictionTime dt σ ε
    (fun k : Fin m ↦ z (k.1 + 1)) (fun k : Fin m ↦ zHat (k.1 + 1))

/-- Definitional formula for `seqValidPredictionTime`. -/
theorem seqValidPredictionTime_def {d : ℕ} (dt σ ε : ℝ) (m : ℕ)
    (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt σ ε m z zHat =
      validPredictionTime dt σ ε
        (fun k : Fin m ↦ z (k.1 + 1)) (fun k : Fin m ↦ zHat (k.1 + 1)) := by rfl

/-- `validPredictionSteps` never exceeds the forecast horizon `m`. -/
theorem validPredictionSteps_le {d m : ℕ} (σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionSteps σ ε z zHat ≤ m := by
  rw [validPredictionSteps_def]
  refine Finset.sup_le fun J hJ ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hJ
  simp only [id_eq]
  omega

/-- Every step `j` strictly before `validPredictionSteps σ ε z zHat` satisfies the scaled
error bound `‖z j - zHat j‖ ≤ ε * σ`. -/
theorem norm_sub_le_of_lt_validPredictionSteps {d m : ℕ} {σ ε : ℝ}
    {z zHat : Fin m → EuclideanSpace ℝ (Fin d)} {j : Fin m}
    (hj : j.1 < validPredictionSteps σ ε z zHat) :
    ‖z j - zHat j‖ ≤ ε * σ := by
  by_contra hnot
  have hle : validPredictionSteps σ ε z zHat ≤ j.1 := by
    rw [validPredictionSteps_def]
    refine Finset.sup_le fun J hJ ↦ ?_
    rw [Finset.mem_filter] at hJ
    simp only [id_eq]
    by_contra hjlt
    exact hnot (hJ.2 j (by omega))
  omega

/-- For `0 < σ`, every step `j` strictly before `validPredictionSteps σ ε z zHat` satisfies
the normalized error bound `‖z j - zHat j‖ / σ ≤ ε`. -/
theorem norm_sub_div_le_of_lt_validPredictionSteps {d m : ℕ} {σ ε : ℝ}
    (hσ : 0 < σ) {z zHat : Fin m → EuclideanSpace ℝ (Fin d)} {j : Fin m}
    (hj : j.1 < validPredictionSteps σ ε z zHat) :
    ‖z j - zHat j‖ / σ ≤ ε :=
  (div_le_iff₀ hσ).mpr (norm_sub_le_of_lt_validPredictionSteps hj)

/-- Exact prefix and first-exit characterization of `validPredictionSteps`:
`validPredictionSteps σ ε z zHat = J` if and only if `J ≤ m`, all indices `j < J` satisfy
`‖z j - zHat j‖ ≤ ε * σ`, and if `J < m`, the error at index `J` strictly exceeds `ε * σ`. -/
theorem validPredictionSteps_eq_iff {d m : ℕ} (σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) (J : ℕ) :
    validPredictionSteps σ ε z zHat = J ↔
      J ≤ m ∧
        (∀ j : Fin m, j.1 < J → ‖z j - zHat j‖ ≤ ε * σ) ∧
        (∀ hJm : J < m, ε * σ < ‖z ⟨J, hJm⟩ - zHat ⟨J, hJm⟩‖) := by
  constructor
  · rintro rfl
    refine ⟨validPredictionSteps_le σ ε z zHat,
      fun j hj ↦ norm_sub_le_of_lt_validPredictionSteps hj, fun hJm ↦ ?_⟩
    by_contra hle
    have hnot := not_lt.mp hle
    have hmem : validPredictionSteps σ ε z zHat + 1 ∈ (Finset.range (m + 1)).filter
        fun K ↦ ∀ j : Fin m, j.1 < K → ‖z j - zHat j‖ ≤ ε * σ := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact norm_sub_le_of_lt_validPredictionSteps hjlt
      · have hjfin : j = ⟨validPredictionSteps σ ε z zHat, hJm⟩ := Fin.ext hjeq
        simpa [hjfin] using hnot
    have hsup : validPredictionSteps σ ε z zHat + 1 ≤ validPredictionSteps σ ε z zHat := by
      rw [validPredictionSteps_def]
      exact Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨hJm, hpref, hexit⟩
    have hmem : J ∈ (Finset.range (m + 1)).filter
        fun K ↦ ∀ j : Fin m, j.1 < K → ‖z j - zHat j‖ ≤ ε * σ := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpref⟩
    have hle : J ≤ validPredictionSteps σ ε z zHat := by
      rw [validPredictionSteps_def]
      exact Finset.le_sup (f := id) hmem
    have hge : validPredictionSteps σ ε z zHat ≤ J := by
      rcases Nat.eq_or_lt_of_le hJm with rfl | hlt
      · exact validPredictionSteps_le σ ε z zHat
      · by_contra hgt
        have hlt' : J < validPredictionSteps σ ε z zHat := by omega
        have hbd := norm_sub_le_of_lt_validPredictionSteps (j := ⟨J, hlt⟩) hlt'
        exact (not_le_of_gt (hexit hlt)) hbd
    exact le_antisymm hge hle

/-- An exact forecast (`zHat = z`) achieves the maximum valid prediction time `dt * m`
whenever `0 ≤ ε` and `0 ≤ σ`. -/
theorem validPredictionTime_self {d m : ℕ} (dt σ ε : ℝ)
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt σ ε z z = dt * m := by
  have hsteps : validPredictionSteps σ ε z z = m := by
    refine le_antisymm (validPredictionSteps_le σ ε z z) ?_
    rw [validPredictionSteps_def]
    refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_self m, fun j _ ↦ ?_⟩
    simpa using mul_nonneg hε hσ
  rw [validPredictionTime_def, hsteps]

/-- Monotonicity of `validPredictionTime` with respect to the error threshold `ε` when
`0 ≤ dt` and `0 ≤ σ`. -/
theorem validPredictionTime_mono_threshold {d m : ℕ} {dt σ ε₁ ε₂ : ℝ}
    (hdt : 0 ≤ dt) (hσ : 0 ≤ σ) (hε : ε₁ ≤ ε₂)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt σ ε₁ z zHat ≤ validPredictionTime dt σ ε₂ z zHat := by
  have hsteps : validPredictionSteps σ ε₁ z zHat ≤ validPredictionSteps σ ε₂ z zHat := by
    rw [validPredictionSteps_def, validPredictionSteps_def]
    refine Finset.sup_le fun J hJ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hJ
    refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hJ.1, fun j hj ↦ (hJ.2 j hj).trans (mul_le_mul_of_nonneg_right hε hσ)⟩
  rw [validPredictionTime_def, validPredictionTime_def]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsteps) hdt

/-- Translation invariance of `validPredictionTime` for a fixed scale `σ`. -/
theorem validPredictionTime_add_const {d m : ℕ} (dt σ ε : ℝ)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt σ ε (fun j ↦ z j + c) (fun j ↦ zHat j + c) =
      validPredictionTime dt σ ε z zHat := by
  simp only [validPredictionTime_def, validPredictionSteps_def, add_sub_add_right_eq_sub]

/-- Translation invariance of `validPredictionTime` when the scale is given by `empiricalStd`. -/
theorem validPredictionTime_empiricalStd_add_const {d m ℓ : ℕ} (dt ε : ℝ)
    (w : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt (empiricalStd (fun j ↦ w j + c)) ε
      (fun j ↦ z j + c) (fun j ↦ zHat j + c) =
      validPredictionTime dt (empiricalStd w) ε z zHat := by
  rw [empiricalStd_add_const w c, validPredictionTime_add_const]

/-- Translation invariance of `validPredictionTime` when the scale is $\sigma = \sqrt{v}$ for an
asymptotic trajectory variance `HasTrajectoryVariance u μ v` and its shift `u + c`. -/
theorem validPredictionTime_trajectoryStd_add_const {d m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ c : EuclideanSpace ℝ (Fin d)} {v₁ v₂ : ℝ}
    (hv₁ : HasTrajectoryVariance u μ v₁)
    (hv₂ : HasTrajectoryVariance (fun t ↦ u t + c) (μ + c) v₂)
    (dt ε : ℝ) (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt (Real.sqrt v₂) ε (fun j ↦ z j + c) (fun j ↦ zHat j + c) =
      validPredictionTime dt (Real.sqrt v₁) ε z zHat := by
  have hveq : v₂ = v₁ := tendsto_nhds_unique hv₂.2.2 (hv₁.add_const c).2.2
  rw [hveq, validPredictionTime_add_const]

/-- Scale invariance of `validPredictionTime` under nonzero scalar rescaling `α ≠ 0`. -/
theorem validPredictionTime_smul {d m : ℕ} (dt σ ε α : ℝ) (hα : α ≠ 0)
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt (|α| * σ) ε (fun j ↦ α • z j) (fun j ↦ α • zHat j) =
      validPredictionTime dt σ ε z zHat := by
  have hpos : 0 < |α| := abs_pos.mpr hα
  have hiff : ∀ j : Fin m, ‖α • z j - α • zHat j‖ ≤ ε * (|α| * σ) ↔
      ‖z j - zHat j‖ ≤ ε * σ := fun j ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hmul : ε * (|α| * σ) = |α| * (ε * σ) := by ring
    rw [hmul]
    exact mul_le_mul_iff_right₀ hpos
  simp only [validPredictionTime_def, validPredictionSteps_def, hiff]

/-- Scale invariance of `validPredictionTime` under nonzero scalar rescaling `α ≠ 0` when
the scale is given by `empiricalStd`. -/
theorem validPredictionTime_empiricalStd_smul {d m ℓ : ℕ} (dt ε α : ℝ) (hα : α ≠ 0)
    (w : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt (empiricalStd (fun j ↦ α • w j)) ε
      (fun j ↦ α • z j) (fun j ↦ α • zHat j) =
      validPredictionTime dt (empiricalStd w) ε z zHat := by
  rw [empiricalStd_smul, validPredictionTime_smul dt (empiricalStd w) ε α hα z zHat]

/-- Scale invariance of `validPredictionTime` under nonzero scalar rescaling `α ≠ 0` when the
scale is $\sigma = \sqrt{v}$ for an asymptotic trajectory variance `HasTrajectoryVariance u μ v`. -/
theorem validPredictionTime_trajectoryStd_smul {d m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v₁ v₂ α : ℝ}
    (hα : α ≠ 0)
    (hv₁ : HasTrajectoryVariance u μ v₁)
    (hv₂ : HasTrajectoryVariance (fun t ↦ α • u t) (α • μ) v₂)
    (dt ε : ℝ) (z zHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    validPredictionTime dt (Real.sqrt v₂) ε (fun j ↦ α • z j) (fun j ↦ α • zHat j) =
      validPredictionTime dt (Real.sqrt v₁) ε z zHat := by
  have hveq : v₂ = α ^ 2 * v₁ := tendsto_nhds_unique hv₂.2.2 (hv₁.smul α).2.2
  rw [hveq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs,
    validPredictionTime_smul dt (Real.sqrt v₁) ε α hα z zHat]

/-- Translation invariance of `seqValidPredictionTime` when the scale is given by
`empiricalStd`. -/
theorem seqValidPredictionTime_empiricalStd_add_const {d ℓ : ℕ} (dt ε : ℝ) (m : ℕ)
    (w : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt (empiricalStd (fun j ↦ w j + c)) ε m
      (fun j ↦ z j + c) (fun j ↦ zHat j + c) =
      seqValidPredictionTime dt (empiricalStd w) ε m z zHat := by
  rw [seqValidPredictionTime_def, seqValidPredictionTime_def,
    validPredictionTime_empiricalStd_add_const]

/-- Scale invariance of `seqValidPredictionTime` under nonzero scalar rescaling `α ≠ 0` when
the scale is given by `empiricalStd`. -/
theorem seqValidPredictionTime_empiricalStd_smul {d ℓ : ℕ} (dt ε α : ℝ) (hα : α ≠ 0) (m : ℕ)
    (w : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt (empiricalStd (fun j ↦ α • w j)) ε m
      (fun j ↦ α • z j) (fun j ↦ α • zHat j) =
      seqValidPredictionTime dt (empiricalStd w) ε m z zHat := by
  rw [seqValidPredictionTime_def, seqValidPredictionTime_def,
    validPredictionTime_empiricalStd_smul dt ε α hα]

/-- Translation invariance of `seqValidPredictionTime` when the scale is $\sigma = \sqrt{v}$ for
an asymptotic trajectory variance `HasTrajectoryVariance u μ v` and its shift `u + c`. -/
theorem seqValidPredictionTime_trajectoryStd_add_const {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ c : EuclideanSpace ℝ (Fin d)} {v₁ v₂ : ℝ}
    (hv₁ : HasTrajectoryVariance u μ v₁)
    (hv₂ : HasTrajectoryVariance (fun t ↦ u t + c) (μ + c) v₂)
    (dt ε : ℝ) (m : ℕ) (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt (Real.sqrt v₂) ε m (fun j ↦ z j + c) (fun j ↦ zHat j + c) =
      seqValidPredictionTime dt (Real.sqrt v₁) ε m z zHat := by
  rw [seqValidPredictionTime_def, seqValidPredictionTime_def,
    validPredictionTime_trajectoryStd_add_const hv₁ hv₂]

/-- Scale invariance of `seqValidPredictionTime` under nonzero scalar rescaling `α ≠ 0` when the
scale is $\sigma = \sqrt{v}$ for an asymptotic trajectory variance `HasTrajectoryVariance u μ v`. -/
theorem seqValidPredictionTime_trajectoryStd_smul {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)} {v₁ v₂ α : ℝ}
    (hα : α ≠ 0)
    (hv₁ : HasTrajectoryVariance u μ v₁)
    (hv₂ : HasTrajectoryVariance (fun t ↦ α • u t) (α • μ) v₂)
    (dt ε : ℝ) (m : ℕ) (z zHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt (Real.sqrt v₂) ε m (fun j ↦ α • z j) (fun j ↦ α • zHat j) =
      seqValidPredictionTime dt (Real.sqrt v₁) ε m z zHat := by
  rw [seqValidPredictionTime_def, seqValidPredictionTime_def,
    validPredictionTime_trajectoryStd_smul hα hv₁ hv₂]

/-! ### Lyapunov Time and Exponential Error-Growth Threshold Scaling -/

/-- Conversion of system time `t` to units of Lyapunov time via multiplication by the largest
Lyapunov exponent `lam`. -/
def toLyapunovTime (lam t : ℝ) : ℝ :=
  lam * t

/-- Definitional formula for `toLyapunovTime`. -/
theorem toLyapunovTime_def (lam : ℝ) :
    toLyapunovTime lam = fun t ↦ lam * t := by rfl

/-- Evaluation lemma for `toLyapunovTime`. -/
@[simp, grind =]
theorem toLyapunovTime_apply (lam t : ℝ) :
    toLyapunovTime lam t = lam * t := by rfl

/-- Continuous valid prediction time estimate $\log(\varepsilon \sigma / \varepsilon_0)$ (in
Lyapunov time units) under exponential error growth $\varepsilon_0 \mathrm{e}^{\lambda t}$. -/
noncomputable def continuousVPT (σ ε ε₀ : ℝ) : ℝ :=
  Real.log (ε * σ / ε₀)

/-- Definitional formula for `continuousVPT`. -/
theorem continuousVPT_def (σ ε ε₀ : ℝ) :
    continuousVPT σ ε ε₀ = Real.log (ε * σ / ε₀) := by rfl

/-- Equivalence between the exponential error bound
$\varepsilon_0 \mathrm{e}^{\lambda t} \le \varepsilon \sigma$ and the continuous valid
prediction time bound $\lambda t \le \log(\varepsilon \sigma / \varepsilon_0)$ for positive
`σ`, `ε`, and `ε₀`. -/
theorem exp_error_le_iff_le_continuousVPT {σ ε ε₀ : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε₀ : 0 < ε₀) (lam t : ℝ) :
    ε₀ * Real.exp (toLyapunovTime lam t) ≤ ε * σ ↔
      toLyapunovTime lam t ≤ continuousVPT σ ε ε₀ := by
  rw [toLyapunovTime_apply, continuousVPT_def,
    Real.le_log_iff_exp_le (div_pos (mul_pos hε hσ) hε₀), le_div_iff₀' hε₀]

/-- Time-horizon equivalence for exponential error growth: for positive `lam`, `σ`, `ε`, and
`ε₀`, $\varepsilon_0 \mathrm{e}^{\lambda t} \le \varepsilon \sigma$ holds if and only if
$t \le \log(\varepsilon \sigma / \varepsilon_0) / \lambda$. -/
theorem exp_error_le_iff_le_continuousVPT_div {lam σ ε ε₀ : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hε : 0 < ε) (hε₀ : 0 < ε₀) (t : ℝ) :
    ε₀ * Real.exp (lam * t) ≤ ε * σ ↔ t ≤ continuousVPT σ ε ε₀ / lam := by
  have h := exp_error_le_iff_le_continuousVPT hσ hε hε₀ lam t
  rw [toLyapunovTime_apply] at h
  rw [h, le_div_iff₀' hlam]

/-- Threshold-shift identity for continuous valid prediction time:
$\mathsf{VPT}_{\varepsilon_2} = \mathsf{VPT}_{\varepsilon_1} + \log(\varepsilon_2 / \varepsilon_1)$
for positive `σ`, `ε₀`, `ε₁`, and `ε₂` (covering $\varepsilon_1, \varepsilon_2 \in (0, 1]$). -/
theorem continuousVPT_threshold_shift {σ ε₀ ε₁ ε₂ : ℝ}
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    continuousVPT σ ε₂ ε₀ = continuousVPT σ ε₁ ε₀ + Real.log (ε₂ / ε₁) := by
  have h1 : ε₁ * σ / ε₀ ≠ 0 := (div_pos (mul_pos hε₁ hσ) hε₀).ne'
  have h2 : ε₂ / ε₁ ≠ 0 := (div_pos hε₂ hε₁).ne'
  have hmul : (ε₁ * σ / ε₀) * (ε₂ / ε₁) = ε₂ * σ / ε₀ := by
    field_simp [hε₁.ne']
  rw [continuousVPT_def, continuousVPT_def, ← Real.log_mul h1 h2, hmul]

/-- A tenfold reduction in initial error ($\varepsilon_0 \mapsto \varepsilon_0 / 10$) increases
`continuousVPT` additively by $\log(10)$. -/
theorem continuousVPT_div_ten {σ ε ε₀ : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε₀ : 0 < ε₀) :
    continuousVPT σ ε (ε₀ / 10) = continuousVPT σ ε ε₀ + Real.log 10 := by
  have h1 : ε * σ / ε₀ ≠ 0 := (div_pos (mul_pos hε hσ) hε₀).ne'
  have hmul : (ε * σ / ε₀) * 10 = ε * σ / (ε₀ / 10) := by
    field_simp [hε₀.ne']
  rw [continuousVPT_def, continuousVPT_def, ← Real.log_mul h1 (by norm_num), hmul]

end Papers.arxiv_2507_09652

end
