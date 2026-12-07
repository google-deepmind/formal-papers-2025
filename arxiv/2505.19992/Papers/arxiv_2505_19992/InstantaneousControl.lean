module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2505_19992.VlasovBGKModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Instantaneous Particle Feedback Control via Augmented Lagrangian and Cell Averaging

Formalization of Section 3 (`\label{sec:control}`) from Albi, Dimarco, Ferrarese, and Pareschi
(`arXiv:2505.19992v2`):

1. **Modified explicit scheme and scaled collision velocities**: particle updates
   `\eqref{eq:explicit_scheme}`, ensemble means `particleMean`, and scaled stochastic jump
   velocities `\eqref{eq:v_collisions_scaled}`.
2. **Discrete cost functional and Proposition 1 (`\label{prop:istctrl}`)**: discrete tracking
   functional `J^{h,N}` (`\eqref{eq:J_discr}`), hyperbolic/diffusive parameter scaling
   `\eqref{eq:scaling_new}`, quadratic equivalence with `Dynamics.separableQuadObjective` for
   `L²(μ)` random states, strict positivity of the denominator `γ + P[S_x + S_v]`, closed-form
   projected feedback law `particleFeedbackControl` (`\eqref{eq:L2_control_new}`),
   augmented-Lagrangian KKT optimality `IsParticleControlKKT` (`\eqref{eq:Lagr_system}`), global
   optimality and uniqueness over `[-M, M]^N`, and worst-case specialization (`\eqref{eq:R_max}`).
3. **Continuous-time limit `h → 0`**: convergence `tendsto_particleFeedbackControl_zero` to
   `continuousParticleFeedbackControl` (`\eqref{eq:L2_control_continuos_new}`), allowing
   state-dependent target profiles `\hat{y}(t, z)`.
4. **Coarse-grained spatial cell interpolation (`\eqref{eq:L2_control_interp}`)**: box
   preservation `[-M, M]` and sub-optimality of cell-averaged piecewise-constant fields.

## Main declarations

* `Papers.«arxiv-2505.19992».explicitPosX`, `Papers.«arxiv-2505.19992».explicitPosY`,
  `Papers.«arxiv-2505.19992».explicitVelX`, `Papers.«arxiv-2505.19992».explicitVelY`,
  `Papers.«arxiv-2505.19992».scaledCollisionVelX`, `Papers.«arxiv-2505.19992».scaledCollisionVelY`,
  `Papers.«arxiv-2505.19992».particleMean`
* `Papers.«arxiv-2505.19992».discreteParticleCost`,
  `Papers.«arxiv-2505.19992».discreteCostFunctional`,
  `Papers.«arxiv-2505.19992».scaledDiscreteCostFunctional`
* `Papers.«arxiv-2505.19992».particleRx`, `Papers.«arxiv-2505.19992».particleRv`,
  `Papers.«arxiv-2505.19992».particleSx`, `Papers.«arxiv-2505.19992».particleSv`,
  `Papers.«arxiv-2505.19992».particleFeedbackControl`,
  `Papers.«arxiv-2505.19992».IsParticleControlKKT`,
  `Papers.«arxiv-2505.19992».isParticleControlKKT_iff`,
  `Papers.«arxiv-2505.19992».isMinOn_scaledDiscreteCostFunctional_iff`
* `Papers.«arxiv-2505.19992».continuousParticleFeedbackControl`,
  `Papers.«arxiv-2505.19992».tendsto_particleFeedbackControl_zero`
* `Papers.«arxiv-2505.19992».cellInterpolatedControl`,
  `Papers.«arxiv-2505.19992».cellInterpolatedControl_mem_Icc`,
  `Papers.«arxiv-2505.19992».cellInterpolatedControl_suboptimal`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\label{sec:control}` (`\eqref{eq:control_pb_discretized}`–`\eqref{eq:L2_control_interp}`),
  specifically Proposition `\label{prop:istctrl}`.
-/

public section

namespace Papers.arxiv_2505_19992

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

local notation "Ed2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Modified explicit dynamics and scaled collision velocities -/

section ModifiedExplicitDynamics

/-- Explicit `x`-position update `x_m^{n+1} = x_m^n + h * v_{x_m}^{n+1}`. -/
def explicitPosX (xOld h vxNew : ℝ) : ℝ := xOld + h * vxNew

/-- Explicit `y`-position update `y_m^{n+1} = y_m^n + h * v_{y_m}^{n+1}`. -/
def explicitPosY (yOld h vyNew : ℝ) : ℝ := yOld + h * vyNew

/-- Modified explicit `x`-velocity update `v_{x_m}^{n+1} = v_{x_m}^* + h * v_{y_m}^* * B + h * E_x`.
-/
def explicitVelX (vxStar vyStar Ex h B : ℝ) : ℝ := vxStar + h * vyStar * B + h * Ex

/-- Modified explicit `y`-velocity update `v_{y_m}^{n+1} = v_{y_m}^* - h * v_{x_m}^* * B + h * E_y`.
-/
def explicitVelY (vxStar vyStar Ey h B : ℝ) : ℝ := vyStar - h * vxStar * B + h * Ey

lemma explicitPosX_def (xOld h vxNew : ℝ) : explicitPosX xOld h vxNew = xOld + h * vxNew := by rfl
lemma explicitPosY_def (yOld h vyNew : ℝ) : explicitPosY yOld h vyNew = yOld + h * vyNew := by rfl
lemma explicitVelX_def (vxStar vyStar Ex h B : ℝ) :
    explicitVelX vxStar vyStar Ex h B = vxStar + h * vyStar * B + h * Ex := by rfl
lemma explicitVelY_def (vxStar vyStar Ey h B : ℝ) :
    explicitVelY vxStar vyStar Ey h B = vyStar - h * vxStar * B + h * Ey := by rfl

/-- Vector-form equivalence connecting `(explicitVelX, explicitVelY)` with
`vStar + h • (E + orthogonalCrossB vStar B)`. -/
theorem explicitVel_eq_vector (vStar E : Ed2) (h B : ℝ) :
    (WithLp.toLp 2 ![explicitVelX (vStar 0) (vStar 1) (E 0) h B,
      explicitVelY (vStar 0) (vStar 1) (E 1) h B] : Ed2) =
      vStar + h • (E + orthogonalCrossB vStar B) := by
  ext i
  fin_cases i <;> simp [explicitVelX_def, explicitVelY_def, orthogonalCrossB_zero_comp,
    orthogonalCrossB_one_comp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Scaled post-collision `x`-velocity under `ν → ν / h`, with jump indicator
`θ = if η < exp (-ν) then 1 else 0`. -/
noncomputable def scaledCollisionVelX (vx Ux ξx T ν η : ℝ) : ℝ :=
  let θ : ℝ := if η < Real.exp (-ν) then 1 else 0
  θ * vx + (1 - θ) * (Ux + ξx * Real.sqrt T)

/-- Scaled post-collision `y`-velocity under `ν → ν / h`, with jump indicator
`θ = if η < exp (-ν) then 1 else 0`. -/
noncomputable def scaledCollisionVelY (vy Uy ξy T ν η : ℝ) : ℝ :=
  let θ : ℝ := if η < Real.exp (-ν) then 1 else 0
  θ * vy + (1 - θ) * (Uy + ξy * Real.sqrt T)

lemma scaledCollisionVelX_def (vx Ux ξx T ν η : ℝ) :
    scaledCollisionVelX vx Ux ξx T ν η =
      (if η < Real.exp (-ν) then 1 else 0) * vx +
        (1 - if η < Real.exp (-ν) then 1 else 0) * (Ux + ξx * Real.sqrt T) := by rfl

lemma scaledCollisionVelY_def (vy Uy ξy T ν η : ℝ) :
    scaledCollisionVelY vy Uy ξy T ν η =
      (if η < Real.exp (-ν) then 1 else 0) * vy +
        (1 - if η < Real.exp (-ν) then 1 else 0) * (Uy + ξy * Real.sqrt T) := by rfl

/-- Empirical arithmetic mean `(1 / N) ∑ m, q m` across an `N`-particle ensemble. -/
noncomputable def particleMean {N : ℕ} (q : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ m : Fin N, q m

lemma particleMean_def {N : ℕ} (q : Fin N → ℝ) :
    particleMean q = (N : ℝ)⁻¹ * ∑ m : Fin N, q m := by rfl

/-- Ensemble mean `particleMean` preserves `MemLp · p μ` across `N` random particle trajectories. -/
theorem memLp_particleMean {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz} {N : ℕ}
    {p : ℝ≥0∞} {q : Fin N → Ωz → ℝ} (hq : ∀ m, MemLp (q m) p μ) :
    MemLp (fun z ↦ particleMean (fun m ↦ q m z)) p μ := by
  have hsum : MemLp (fun z ↦ ∑ m : Fin N, q m z) p μ :=
    memLp_finsetSum Finset.univ fun m _ ↦ hq m
  simpa [particleMean_def] using hsum.const_mul (N : ℝ)⁻¹

end ModifiedExplicitDynamics

/-! ### 2. Discrete objective functional and algebraic decomposition -/

section DiscreteObjective

/-- Single-particle running cost contribution before the time-step multiplier `h` and control
penalty `(h * γ / 2) * B^2`. -/
noncomputable def discreteParticleCost (αx βx αv βv yHat yBar vyBar h yOld vxStar vyStar Ey B : ℝ) :
    ℝ :=
  let vyNew := explicitVelY vxStar vyStar Ey h B
  let yNew := explicitPosY yOld h vyNew
  (αx / 2) * (yNew - yHat) ^ 2 + (βx / 2) * (yNew - yBar) ^ 2 +
    (αv / 2) * vyNew ^ 2 + (βv / 2) * (vyNew - vyBar) ^ 2

lemma discreteParticleCost_def (αx βx αv βv yHat yBar vyBar h yOld vxStar vyStar Ey B : ℝ) :
    discreteParticleCost αx βx αv βv yHat yBar vyBar h yOld vxStar vyStar Ey B =
      (αx / 2) * (explicitPosY yOld h (explicitVelY vxStar vyStar Ey h B) - yHat) ^ 2 +
        (βx / 2) * (explicitPosY yOld h (explicitVelY vxStar vyStar Ey h B) - yBar) ^ 2 +
        (αv / 2) * explicitVelY vxStar vyStar Ey h B ^ 2 +
        (βv / 2) * (explicitVelY vxStar vyStar Ey h B - vyBar) ^ 2 := by rfl

/-- Discrete robust control objective `J^{h,N}(B)` under statistical operator `statOperator μ`,
allowing a `z`-dependent target profile `yHat : Ωz → ℝ`. -/
noncomputable def discreteCostFunctional {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (αx βx αv βv γ h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) : ℝ :=
  h * statOperator μ (fun z ↦ ∑ m : Fin N,
    discreteParticleCost αx βx αv βv (yHat z) (yBar z) (vyBar z) h
      (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m)) +
    (h * γ / 2) * statOperator μ (fun _ ↦ ∑ m : Fin N, B m ^ 2)

lemma discreteCostFunctional_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (αx βx αv βv γ h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) :
    discreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar B =
      h * statOperator μ (fun z ↦ ∑ m : Fin N,
        discreteParticleCost αx βx αv βv (yHat z) (yBar z) (vyBar z) h
          (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m)) +
        (h * γ / 2) * statOperator μ (fun _ ↦ ∑ m : Fin N, B m ^ 2) := by rfl

/-- Rescaled discrete objective obtained under the hyperbolic/penalty scaling
`α_x → α_x / h`, `β_x → β_x / h`, `γ → γ * h`. -/
noncomputable def scaledDiscreteCostFunctional {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (αx βx αv βv γ h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) : ℝ :=
  discreteCostFunctional μ (αx / h) (βx / h) αv βv (γ * h) h
    yOld vxStar vyStar Ey yHat yBar vyBar B

lemma scaledDiscreteCostFunctional_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (αx βx αv βv γ h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) :
    scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar B =
      discreteCostFunctional μ (αx / h) (βx / h) αv βv (γ * h) h
        yOld vxStar vyStar Ey yHat yBar vyBar B := by rfl

/-- Linear position-tracking numerator term `R_x^{m,n}(z)`. -/
def particleRx (αx βx yHat yBar h yOld vxStar vyStar Ey : ℝ) : ℝ :=
  αx * (yOld + h * (vyStar + h * Ey) - yHat) * vxStar +
    βx * (yOld + h * (vyStar + h * Ey) - yBar) * vxStar

/-- Linear velocity-tracking numerator term `R_v^{m,n}(z)`. -/
def particleRv (αv βv vyBar h vxStar vyStar Ey : ℝ) : ℝ :=
  αv * (vyStar + h * Ey) * vxStar + βv * (vyStar + h * Ey - vyBar) * vxStar

/-- Quadratic position-tracking denominator term `S_x^{m,n}(z) = (α_x + β_x) * (h * v_{x_m}^*)^2`.
-/
def particleSx (αx βx h vxStar : ℝ) : ℝ :=
  (αx + βx) * (h * vxStar) ^ 2

/-- Quadratic velocity-tracking denominator term `S_v^{m,n}(z) = (α_v + β_v) * h * (v_{x_m}^*)^2`.
-/
def particleSv (αv βv h vxStar : ℝ) : ℝ :=
  (αv + βv) * h * vxStar ^ 2

lemma particleRx_def (αx βx yHat yBar h yOld vxStar vyStar Ey : ℝ) :
    particleRx αx βx yHat yBar h yOld vxStar vyStar Ey =
      αx * (yOld + h * (vyStar + h * Ey) - yHat) * vxStar +
        βx * (yOld + h * (vyStar + h * Ey) - yBar) * vxStar := by rfl

lemma particleRv_def (αv βv vyBar h vxStar vyStar Ey : ℝ) :
    particleRv αv βv vyBar h vxStar vyStar Ey =
      αv * (vyStar + h * Ey) * vxStar + βv * (vyStar + h * Ey - vyBar) * vxStar := by rfl

lemma particleSx_def (αx βx h vxStar : ℝ) :
    particleSx αx βx h vxStar = (αx + βx) * (h * vxStar) ^ 2 := by rfl

lemma particleSv_def (αv βv h vxStar : ℝ) :
    particleSv αv βv h vxStar = (αv + βv) * h * vxStar ^ 2 := by rfl

lemma particleSx_nonneg {αx βx : ℝ} (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (h vxStar : ℝ) :
    0 ≤ particleSx αx βx h vxStar :=
  mul_nonneg (add_nonneg hαx hβx) (sq_nonneg _)

lemma particleSv_nonneg {αv βv h : ℝ} (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 ≤ h) (vxStar : ℝ) :
    0 ≤ particleSv αv βv h vxStar :=
  mul_nonneg (mul_nonneg (add_nonneg hαv hβv) hh) (sq_nonneg _)

/-- Control-independent constant term in the rescaled particle cost (`h ≠ 0`). -/
noncomputable def particleConstTerm (αx βx αv βv yHat yBar vyBar h yOld vyStar Ey : ℝ) : ℝ :=
  (αx / 2) * (yOld + h * (vyStar + h * Ey) - yHat) ^ 2 +
    (βx / 2) * (yOld + h * (vyStar + h * Ey) - yBar) ^ 2 +
    h * ((αv / 2) * (vyStar + h * Ey) ^ 2 + (βv / 2) * (vyStar + h * Ey - vyBar) ^ 2)

lemma particleConstTerm_def (αx βx αv βv yHat yBar vyBar h yOld vyStar Ey : ℝ) :
    particleConstTerm αx βx αv βv yHat yBar vyBar h yOld vyStar Ey =
      (αx / 2) * (yOld + h * (vyStar + h * Ey) - yHat) ^ 2 +
        (βx / 2) * (yOld + h * (vyStar + h * Ey) - yBar) ^ 2 +
        h * ((αv / 2) * (vyStar + h * Ey) ^ 2 + (βv / 2) * (vyStar + h * Ey - vyBar) ^ 2) := by
  rfl

/-- Exact algebraic quadratic identity for one particle term under `(α_x, β_x, γ) ↦
(α_x / h, β_x / h, γ * h)` when `h ≠ 0`. -/
theorem scaled_particle_cost_eq_quad (αx βx αv βv yHat yBar vyBar γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (yOld vxStar vyStar Ey B : ℝ) :
    h * discreteParticleCost (αx / h) (βx / h) αv βv yHat yBar vyBar h yOld vxStar vyStar Ey B +
        (h * (γ * h) / 2) * B ^ 2 =
      ((h ^ 2 / 2) * (γ + particleSx αx βx h vxStar + particleSv αv βv h vxStar) * B ^ 2 -
          h ^ 2 * (particleRx αx βx yHat yBar h yOld vxStar vyStar Ey +
            particleRv αv βv vyBar h vxStar vyStar Ey) * B) +
        particleConstTerm αx βx αv βv yHat yBar vyBar h yOld vyStar Ey := by
  rw [discreteParticleCost_def, explicitPosY_def, explicitVelY_def, particleSx_def, particleSv_def,
    particleRx_def, particleRv_def, particleConstTerm_def]
  field_simp [hh]
  ring

end DiscreteObjective

/-! ### 3. KKT optimality and box minimization -/

section ParticleFeedbackOptimality

/-- Denominator `γ + P[S_x^{m,n} + S_v^{m,n}]` of the discrete particle feedback control law. -/
noncomputable def particleDenominator {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (γ αx βx αv βv h : ℝ) (vxStar : Fin N → Ωz → ℝ) (m : Fin N) : ℝ :=
  γ + statOperator μ (fun z ↦ particleSx αx βx h (vxStar m z) + particleSv αv βv h (vxStar m z))

lemma particleDenominator_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (γ αx βx αv βv h : ℝ) (vxStar : Fin N → Ωz → ℝ) (m : Fin N) :
    particleDenominator μ γ αx βx αv βv h vxStar m =
      γ + statOperator μ
        (fun z ↦ particleSx αx βx h (vxStar m z) + particleSv αv βv h (vxStar m z)) := by rfl

/-- Strict positivity of `particleDenominator` whenever `0 < γ` and weights/timestep are
nonnegative. -/
theorem particleDenominator_pos {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} {γ αx βx αv βv h : ℝ} (hγ : 0 < γ) (hαx : 0 ≤ αx) (hβx : 0 ≤ βx)
    (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 ≤ h) (vxStar : Fin N → Ωz → ℝ) (m : Fin N) :
    0 < particleDenominator μ γ αx βx αv βv h vxStar m := by
  rw [particleDenominator_def]
  have hS : 0 ≤ statOperator μ
      (fun z ↦ particleSx αx βx h (vxStar m z) + particleSv αv βv h (vxStar m z)) :=
    statOperator_nonneg μ fun z ↦
      add_nonneg (particleSx_nonneg hαx hβx h _) (particleSv_nonneg hαv hβv hh _)
  linarith

/-- Closed-form instantaneous particle feedback control `B_m` projected onto `[-M, M]`. -/
noncomputable def particleFeedbackControl {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) : ℝ :=
  let num := statOperator μ (fun z ↦
    particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
      particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z))
  let den := particleDenominator μ γ αx βx αv βv h vxStar m
  (Set.projIcc (-M) M (by linarith) (num / den) : ℝ)

lemma particleFeedbackControl_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) :
    particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m =
      (Set.projIcc (-M) M (by linarith)
        (statOperator μ (fun z ↦
          particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
            particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)) /
          particleDenominator μ γ αx βx αv βv h vxStar m) : ℝ) := by rfl

/-- Admissibility: `particleFeedbackControl` always belongs to `[-M, M]`. -/
theorem particleFeedbackControl_mem_Icc {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) :
    particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m ∈
      Icc (-M) M :=
  (Set.projIcc (-M) M (by linarith) _).property

/-- Exact bridge between `particleFeedbackControl` and `Dynamics.separableQuadMinimizer`. -/
theorem particleFeedbackControl_eq_separableQuadMinimizer {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv : ℝ)
    {h : ℝ} (hh : h ≠ 0) (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) :
    particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar =
      Dynamics.separableQuadMinimizer (l := fun _ : Fin N ↦ -M) (u := fun _ : Fin N ↦ M)
        (fun _ ↦ by linarith)
        (fun m ↦ (h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar m)
        (fun m ↦ h ^ 2 * statOperator μ (fun z ↦
          particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
            particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z))) := by
  funext m
  rw [particleFeedbackControl_def, Dynamics.separableQuadMinimizer_apply,
    Dynamics.quadControlMinimizer_apply]
  congr 2
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp [hh2]

private lemma integrable_particleSx_add_Sv {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    (αx βx αv βv h : ℝ) {vx : Ωz → ℝ} (hvx : MemLp vx 2 μ) :
    Integrable (fun z ↦ particleSx αx βx h (vx z) + particleSv αv βv h (vx z)) μ := by
  have heq : (fun z ↦ particleSx αx βx h (vx z) + particleSv αv βv h (vx z)) =
      fun z ↦ ((αx + βx) * h ^ 2 + (αv + βv) * h) * vx z ^ 2 := by
    funext z; rw [particleSx_def, particleSv_def]; ring
  rw [heq]
  exact hvx.integrable_sq.const_mul _

private lemma integrable_particleRx_add_Rv {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    (αx βx αv βv h : ℝ) {yOld vxStar vyStar Ey yHat yBar vyBar : Ωz → ℝ}
    (hyOld : MemLp yOld 2 μ) (hvx : MemLp vxStar 2 μ) (hvy : MemLp vyStar 2 μ)
    (hEy : MemLp Ey 2 μ) (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ)
    (hvyBar : MemLp vyBar 2 μ) :
    Integrable (fun z ↦
      particleRx αx βx (yHat z) (yBar z) h (yOld z) (vxStar z) (vyStar z) (Ey z) +
        particleRv αv βv (vyBar z) h (vxStar z) (vyStar z) (Ey z)) μ := by
  have hvStep : MemLp (fun z ↦ vyStar z + h * Ey z) 2 μ := hvy.add (hEy.const_mul h)
  have hyStep : MemLp (fun z ↦ yOld z + h * (vyStar z + h * Ey z)) 2 μ :=
    hyOld.add (hvStep.const_mul h)
  have hlin : MemLp (fun z ↦
      (αx * (yOld z + h * (vyStar z + h * Ey z) - yHat z) +
        βx * (yOld z + h * (vyStar z + h * Ey z) - yBar z)) +
      (αv * (vyStar z + h * Ey z) +
        βv * (vyStar z + h * Ey z - vyBar z))) 2 μ :=
    (((hyStep.sub hyHat).const_mul αx).add ((hyStep.sub hyBar).const_mul βx)).add
      ((hvStep.const_mul αv).add ((hvStep.sub hvyBar).const_mul βv))
  have hmul : Integrable (fun z ↦
      ((αx * (yOld z + h * (vyStar z + h * Ey z) - yHat z) +
          βx * (yOld z + h * (vyStar z + h * Ey z) - yBar z)) +
        (αv * (vyStar z + h * Ey z) +
          βv * (vyStar z + h * Ey z - vyBar z))) * vxStar z) μ :=
    hlin.integrable_mul hvx
  refine hmul.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [particleRx_def, particleRv_def]
  ring

private lemma integrable_particleConstTerm {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz}
    (αx βx αv βv h : ℝ) {yOld vyStar Ey yHat yBar vyBar : Ωz → ℝ}
    (hyOld : MemLp yOld 2 μ) (hvy : MemLp vyStar 2 μ) (hEy : MemLp Ey 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ) :
    Integrable (fun z ↦
      particleConstTerm αx βx αv βv (yHat z) (yBar z) (vyBar z) h
        (yOld z) (vyStar z) (Ey z)) μ := by
  have hvStep : MemLp (fun z ↦ vyStar z + h * Ey z) 2 μ := hvy.add (hEy.const_mul h)
  have hyStep : MemLp (fun z ↦ yOld z + h * (vyStar z + h * Ey z)) 2 μ :=
    hyOld.add (hvStep.const_mul h)
  have h1 : Integrable (fun z ↦ (αx / 2) * (yOld z + h * (vyStar z + h * Ey z) - yHat z) ^ 2) μ :=
    (hyStep.sub hyHat).integrable_sq.const_mul (αx / 2)
  have h2 : Integrable (fun z ↦ (βx / 2) * (yOld z + h * (vyStar z + h * Ey z) - yBar z) ^ 2) μ :=
    (hyStep.sub hyBar).integrable_sq.const_mul (βx / 2)
  have h3 : Integrable (fun z ↦ (αv / 2) * (vyStar z + h * Ey z) ^ 2) μ :=
    hvStep.integrable_sq.const_mul (αv / 2)
  have h4 : Integrable (fun z ↦ (βv / 2) * (vyStar z + h * Ey z - vyBar z) ^ 2) μ :=
    (hvStep.sub hvyBar).integrable_sq.const_mul (βv / 2)
  refine ((h1.add h2).add ((h3.add h4).const_mul h)).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply, particleConstTerm_def]

/-- Exact identification of `scaledDiscreteCostFunctional` with `Dynamics.separableQuadObjective`
for `L²(μ)` random particle states when `μ` is a probability measure and `h ≠ 0`. -/
theorem scaledDiscreteCostFunctional_eq_separableQuadObjective {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {N : ℕ}
    (αx βx αv βv γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (hyOld : ∀ m, MemLp (yOld m) 2 μ) (hvx : ∀ m, MemLp (vxStar m) 2 μ)
    (hvy : ∀ m, MemLp (vyStar m) 2 μ) (hEy : ∀ m, MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ)
    (B : Fin N → ℝ) :
    scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar B =
      Dynamics.separableQuadObjective
        (fun m ↦ (h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar m)
        (fun m ↦ h ^ 2 * statOperator μ (fun z ↦
          particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
            particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)))
        (∑ m : Fin N, statOperator μ (fun z ↦
          particleConstTerm αx βx αv βv (yHat z) (yBar z) (vyBar z) h
            (yOld m z) (vyStar m z) (Ey m z)))
        B := by
  let S_f : Fin N → Ωz → ℝ := fun m z ↦
    particleSx αx βx h (vxStar m z) + particleSv αv βv h (vxStar m z)
  let R_f : Fin N → Ωz → ℝ := fun m z ↦
    particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
      particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)
  let C_f : Fin N → Ωz → ℝ := fun m z ↦
    particleConstTerm αx βx αv βv (yHat z) (yBar z) (vyBar z) h
      (yOld m z) (vyStar m z) (Ey m z)
  have hint_S : ∀ m, Integrable (S_f m) μ :=
    fun m ↦ integrable_particleSx_add_Sv αx βx αv βv h (hvx m)
  have hint_R : ∀ m, Integrable (R_f m) μ :=
    fun m ↦ integrable_particleRx_add_Rv αx βx αv βv h (hyOld m) (hvx m) (hvy m) (hEy m)
      hyHat hyBar hvyBar
  have hint_C : ∀ m, Integrable (C_f m) μ :=
    fun m ↦ integrable_particleConstTerm αx βx αv βv h (hyOld m) (hvy m) (hEy m)
      hyHat hyBar hvyBar
  have hint_m : ∀ m : Fin N, Integrable (fun z ↦
      h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
        (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
        (h * (γ * h) / 2) * B m ^ 2) μ := by
    intro m
    have heq : (fun z ↦
        h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
          (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
          (h * (γ * h) / 2) * B m ^ 2) =
        fun z ↦ ((h ^ 2 / 2 * B m ^ 2) * γ + (h ^ 2 / 2 * B m ^ 2) * S_f m z -
          (h ^ 2 * B m) * R_f m z) + C_f m z := by
      funext z
      rw [scaled_particle_cost_eq_quad αx βx αv βv (yHat z) (yBar z) (vyBar z) γ hh]
      dsimp only [S_f, R_f, C_f]; ring
    rw [heq]
    exact (((integrable_const _).add ((hint_S m).const_mul _)).sub
      ((hint_R m).const_mul _)).add (hint_C m)
  have hpt : (fun z ↦ h * (∑ m : Fin N,
      discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
        (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m))) =
      fun z ↦ ∑ m : Fin N, h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z)
        (yBar z) (vyBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) := by
    funext z; rw [Finset.mul_sum]
  have hint_cost : ∀ m : Fin N, Integrable (fun z ↦
      h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
        (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m)) μ := by
    intro m
    have hsub : (fun z ↦
        h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
          (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m)) =
        fun z ↦ (h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
          (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
          (h * (γ * h) / 2) * B m ^ 2) - (h * (γ * h) / 2) * B m ^ 2 := by
      funext z; ring
    rw [hsub]
    exact (hint_m m).sub (integrable_const _)
  rw [scaledDiscreteCostFunctional_def, discreteCostFunctional_def, statOperator_def,
    statOperator_def, integral_const, probReal_univ, one_smul,
    ← integral_const_mul, hpt, integral_finsetSum _ (fun m _ ↦ hint_cost m)]
  have hsum_add :
      (∑ m : Fin N, ∫ z, h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z)
        (yBar z) (vyBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) ∂μ) +
        (h * (γ * h) / 2) * ∑ m : Fin N, B m ^ 2 =
      ∑ m : Fin N, ∫ z, (h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z)
        (yBar z) (vyBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
        (h * (γ * h) / 2) * B m ^ 2) ∂μ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_add (hint_cost m) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsum_add]
  have hterm : ∀ m : Fin N,
      (∫ z, (h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
        (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
        (h * (γ * h) / 2) * B m ^ 2) ∂μ) =
      ((h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar m * B m ^ 2 -
        h ^ 2 * statOperator μ (R_f m) * B m) + statOperator μ (C_f m) := by
    intro m
    have hS : Integrable (S_f m) μ := hint_S m
    have hR : Integrable (R_f m) μ := hint_R m
    have hC : Integrable (C_f m) μ := hint_C m
    have heq : (fun z ↦
        h * discreteParticleCost (αx / h) (βx / h) αv βv (yHat z) (yBar z) (vyBar z) h
          (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) (B m) +
          (h * (γ * h) / 2) * B m ^ 2) =
        fun z ↦ ((h ^ 2 / 2 * B m ^ 2) * γ + (h ^ 2 / 2 * B m ^ 2) * S_f m z -
          (h ^ 2 * B m) * R_f m z) + C_f m z := by
      funext z
      rw [scaled_particle_cost_eq_quad αx βx αv βv (yHat z) (yBar z) (vyBar z) γ hh]
      dsimp only [S_f, R_f, C_f]; ring
    have h_add : Integrable (fun z ↦ (h ^ 2 / 2 * B m ^ 2) * γ +
        (h ^ 2 / 2 * B m ^ 2) * S_f m z) μ := (integrable_const _).add (hS.const_mul _)
    have h_sub : Integrable (fun z ↦ ((h ^ 2 / 2 * B m ^ 2) * γ +
        (h ^ 2 / 2 * B m ^ 2) * S_f m z) - (h ^ 2 * B m) * R_f m z) μ :=
      h_add.sub (hR.const_mul _)
    rw [heq, integral_add h_sub hC, integral_sub h_add (hR.const_mul _),
      integral_add (integrable_const _) (hS.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      particleDenominator_def, ← statOperator_def, ← statOperator_def, ← statOperator_def]
    dsimp only [S_f, R_f, C_f]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Dynamics.separableQuadObjective_apply]
  dsimp only [R_f, C_f]

/-- **Global optimality and uniqueness of instantaneous particle feedback control**: for `0 < γ`,
`0 < h`, `0 ≤ M`, `αx, βx, αv, βv ≥ 0`, any probability measure `μ`, and `L²(μ)` random particle
states, the unique global minimizer of `scaledDiscreteCostFunctional` over `[-M, M]^N` is
`particleFeedbackControl`. -/
theorem isMinOn_scaledDiscreteCostFunctional_iff {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {N : ℕ} {M γ αx βx αv βv h : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv)
    (hh : 0 < h) {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (hyOld : ∀ m, MemLp (yOld m) 2 μ) (hvx : ∀ m, MemLp (vxStar m) 2 μ)
    (hvy : ∀ m, MemLp (vyStar m) 2 μ) (hEy : ∀ m, MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ)
    {B : Fin N → ℝ} (hB_adm : B ∈ {w : Fin N → ℝ | ∀ m, w m ∈ Icc (-M) M}) :
    IsMinOn (scaledDiscreteCostFunctional μ αx βx αv βv γ h
        yOld vxStar vyStar Ey yHat yBar vyBar)
        {w : Fin N → ℝ | ∀ m, w m ∈ Icc (-M) M} B ↔
      B = particleFeedbackControl μ M hM γ αx βx αv βv h
        yOld vxStar vyStar Ey yHat yBar vyBar := by
  have hfun : scaledDiscreteCostFunctional μ αx βx αv βv γ h
        yOld vxStar vyStar Ey yHat yBar vyBar =
      Dynamics.separableQuadObjective
        (fun m ↦ (h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar m)
        (fun m ↦ h ^ 2 * statOperator μ (fun z ↦
          particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
            particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)))
        (∑ m : Fin N, statOperator μ (fun z ↦
          particleConstTerm αx βx αv βv (yHat z) (yBar z) (vyBar z) h
            (yOld m z) (vyStar m z) (Ey m z))) :=
    funext fun w ↦ scaledDiscreteCostFunctional_eq_separableQuadObjective μ αx βx αv βv γ
      hh.ne' hyOld hvx hvy hEy hyHat hyBar hvyBar w
  have hpos : ∀ m : Fin N, 0 < (h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar m :=
    fun m ↦ mul_pos (div_pos (pow_pos hh 2) zero_lt_two)
      (particleDenominator_pos μ hγ hαx hβx hαv hβv hh.le vxStar m)
  rw [hfun, particleFeedbackControl_eq_separableQuadMinimizer μ M hM γ αx βx αv βv hh.ne'
    yOld vxStar vyStar Ey yHat yBar vyBar]
  exact Dynamics.isMinOn_separableQuadObjective_iff (l := fun _ ↦ -M) (u := fun _ ↦ M)
    (fun _ ↦ by linarith) hpos _ hB_adm

/-- Partial derivative of `scaledDiscreteCostFunctional` wrt coordinate `m` of `B` for `L²(μ)`
random particle states. -/
theorem hasDerivAt_scaledDiscreteCostFunctional_coord {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {N : ℕ} (αx βx αv βv γ : ℝ)
    {h : ℝ} (hh : h ≠ 0) {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (hyOld : ∀ m, MemLp (yOld m) 2 μ) (hvx : ∀ m, MemLp (vxStar m) 2 μ)
    (hvy : ∀ m, MemLp (vyStar m) 2 μ) (hEy : ∀ m, MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ)
    (B : Fin N → ℝ) (m : Fin N) :
    HasDerivAt
      (fun t ↦ scaledDiscreteCostFunctional μ αx βx αv βv γ h
        yOld vxStar vyStar Ey yHat yBar vyBar (Function.update B m t))
      (h ^ 2 * (particleDenominator μ γ αx βx αv βv h vxStar m * B m -
        statOperator μ (fun z ↦
          particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
            particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z))))
      (B m) := by
  classical
  let qB := fun i : Fin N ↦ (h ^ 2 / 2) * particleDenominator μ γ αx βx αv βv h vxStar i
  let qA := fun i : Fin N ↦ h ^ 2 * statOperator μ (fun z ↦
    particleRx αx βx (yHat z) (yBar z) h (yOld i z) (vxStar i z) (vyStar i z) (Ey i z) +
      particleRv αv βv (vyBar z) h (vxStar i z) (vyStar i z) (Ey i z))
  let qC := ∑ i : Fin N, statOperator μ (fun z ↦
    particleConstTerm αx βx αv βv (yHat z) (yBar z) (vyBar z) h
      (yOld i z) (vyStar i z) (Ey i z))
  have hfun : (fun t ↦ scaledDiscreteCostFunctional μ αx βx αv βv γ h
      yOld vxStar vyStar Ey yHat yBar vyBar (Function.update B m t)) =
      Dynamics.quadControlObjective (qB m) (qA m)
        ((∑ i ∈ Finset.univ.erase m, (qB i * B i ^ 2 - qA i * B i)) + qC) := by
    funext t
    rw [Dynamics.quadControlObjective_apply,
      scaledDiscreteCostFunctional_eq_separableQuadObjective μ αx βx αv βv γ hh
      hyOld hvx hvy hEy hyHat hyBar hvyBar, Dynamics.separableQuadObjective_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase m,
        (qB i * Function.update B m t i ^ 2 - qA i * Function.update B m t i) =
        ∑ i ∈ Finset.univ.erase m, (qB i * B i ^ 2 - qA i * B i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest]; ring
  rw [hfun]
  have hd := Dynamics.hasDerivAt_quadControlObjective (qB m) (qA m)
    ((∑ i ∈ Finset.univ.erase m, (qB i * B i ^ 2 - qA i * B i)) + qC) (B m)
  convert hd using 1
  simp only [qB, qA]; ring

/-- **Augmented-Lagrangian KKT optimality system**: at each particle `m`, `|B m| ≤ M` and there
exists a multiplier `λ_m ≥ 0` satisfying complementary slackness across lower saturation
(`B m = -M`), strict interior (`|B m| < M`, `λ_m = 0`), and upper saturation (`B m = M`). -/
def IsParticleControlKKT {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (M γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) : Prop :=
  ∀ m : Fin N, B m ∈ Icc (-M) M ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    let d := h ^ 2 * (particleDenominator μ γ αx βx αv βv h vxStar m * B m -
      statOperator μ (fun z ↦
        particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
          particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)))
    ((B m = -M ∧ d - lam = 0) ∨ (B m ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
      (B m = M ∧ d + lam = 0))

lemma isParticleControlKKT_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} (M γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) :
    IsParticleControlKKT μ M γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar B =
      (∀ m : Fin N, B m ∈ Icc (-M) M ∧ ∃ lam : ℝ, 0 ≤ lam ∧
        let d := h ^ 2 * (particleDenominator μ γ αx βx αv βv h vxStar m * B m -
          statOperator μ (fun z ↦
            particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
              particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)))
        ((B m = -M ∧ d - lam = 0) ∨ (B m ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
          (B m = M ∧ d + lam = 0))) := by rfl

/-- **KKT equivalence for particle feedback control**: for `0 < M`, `0 < γ`, `0 < h`, and
`αx, βx, αv, βv ≥ 0`, `IsParticleControlKKT` characterizes `particleFeedbackControl` uniquely. -/
theorem isParticleControlKKT_iff {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    {N : ℕ} {M γ αx βx αv βv h : ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 < h)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (B : Fin N → ℝ) :
    IsParticleControlKKT μ M γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar B ↔
      B = particleFeedbackControl μ M hM.le γ αx βx αv βv h
        yOld vxStar vyStar Ey yHat yBar vyBar := by
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  constructor
  · intro hkkt
    funext m
    obtain ⟨_, lam, hlam, hcases⟩ := hkkt m
    set den := particleDenominator μ γ αx βx αv βv h vxStar m
    set num := statOperator μ (fun z ↦
      particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
        particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z))
    have hden : 0 < den := particleDenominator_pos μ hγ hαx hβx hαv hβv hh.le vxStar m
    rw [particleFeedbackControl_def]
    change B m = (Set.projIcc (-M) M (by linarith) (num / den) : ℝ)
    rcases hcases with ⟨hBm, hd⟩ | ⟨hIoo, _, hd⟩ | ⟨hBm, hd⟩
    · have hle : num / den ≤ -M := by
        have h1 : 0 ≤ den * (-M) - num := by
          have hd' : 0 ≤ h ^ 2 * (den * (-M) - num) := by
            rw [hBm] at hd
            change h ^ 2 * (den * (-M) - num) - lam = 0 at hd
            linarith
          exact (mul_nonneg_iff_of_pos_left hh2).mp hd'
        exact (div_le_iff₀ hden).mpr (by linarith)
      rw [hBm, Set.projIcc_of_le_left (by linarith) hle]
    · have hd' : h ^ 2 * (den * B m - num) = 0 := hd
      have hd0 : den * B m - num = 0 := (mul_eq_zero.mp hd').resolve_left hh2.ne'
      have hBm : B m = num / den := by field_simp [hden.ne']; linarith
      rw [hBm]
      have hnum_mem : num / den ∈ Icc (-M) M := by
        rw [← hBm]; exact Set.Ioo_subset_Icc_self hIoo
      rw [Set.projIcc_of_mem (by linarith) hnum_mem]
    · have hge : M ≤ num / den := by
        have h1 : den * M - num ≤ 0 := by
          have hd' : h ^ 2 * (den * M - num) ≤ 0 := by
            rw [hBm] at hd
            change h ^ 2 * (den * M - num) + lam = 0 at hd
            linarith
          by_contra hlt
          push Not at hlt
          linarith [mul_pos hh2 hlt]
        exact (le_div_iff₀ hden).mpr (by linarith)
      rw [hBm, Set.projIcc_of_right_le (by linarith) hge]
  · rintro rfl m
    refine ⟨particleFeedbackControl_mem_Icc μ M hM.le γ αx βx αv βv h
      yOld vxStar vyStar Ey yHat yBar vyBar m, ?_⟩
    set den := particleDenominator μ γ αx βx αv βv h vxStar m
    set num := statOperator μ (fun z ↦
      particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
        particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z))
    have hden : 0 < den := particleDenominator_pos μ hγ hαx hβx hαv hβv hh.le vxStar m
    rw [particleFeedbackControl_def]
    change ∃ lam : ℝ, 0 ≤ lam ∧
      let d := h ^ 2 * (den * (Set.projIcc (-M) M (by linarith) (num / den) : ℝ) - num)
      (((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) = -M ∧ d - lam = 0) ∨
        ((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) ∈ Ioo (-M) M ∧ lam = 0 ∧ d = 0) ∨
        ((Set.projIcc (-M) M (by linarith) (num / den) : ℝ) = M ∧ d + lam = 0))
    by_cases hle : num / den ≤ -M
    · rw [Set.projIcc_of_le_left (by linarith) hle]
      have hnum : 0 ≤ den * (-M) - num := by
        have hmul : num ≤ -M * den := (div_le_iff₀ hden).mp hle
        linarith
      exact ⟨h ^ 2 * (den * (-M) - num), mul_nonneg hh2.le hnum, Or.inl ⟨rfl, by ring⟩⟩
    · by_cases hge : M ≤ num / den
      · rw [Set.projIcc_of_right_le (by linarith) hge]
        have hnum : 0 ≤ num - den * M := by
          have hmul : M * den ≤ num := (le_div_iff₀ hden).mp hge
          linarith
        exact ⟨h ^ 2 * (num - den * M), mul_nonneg hh2.le hnum,
          Or.inr (Or.inr ⟨rfl, by ring⟩)⟩
      · have hIoo : num / den ∈ Ioo (-M) M := ⟨not_le.mp hle, not_le.mp hge⟩
        rw [Set.projIcc_of_mem (by linarith) (Set.Ioo_subset_Icc_self hIoo)]
        exact ⟨0, le_rfl, Or.inr (Or.inl ⟨hIoo, rfl, by field_simp [hden.ne']; ring⟩)⟩

/-- Worst-case specialization: evaluating `particleFeedbackControl` at `Measure.dirac z₀`
simplifies directly to pointwise evaluation at `z₀`. -/
theorem particleFeedbackControl_worstCase {Ωz : Type*} [MeasurableSpace Ωz]
    [MeasurableSingletonClass Ωz] {N : ℕ} (z₀ : Ωz) (M : ℝ) (hM : 0 ≤ M)
    (γ αx βx αv βv h : ℝ)
    (yOld vxStar vyStar Ey : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) :
    particleFeedbackControl (Measure.dirac z₀) M hM γ αx βx αv βv h
        yOld vxStar vyStar Ey yHat yBar vyBar m =
      (Set.projIcc (-M) M (by linarith)
        ((particleRx αx βx (yHat z₀) (yBar z₀) h (yOld m z₀) (vxStar m z₀) (vyStar m z₀) (Ey m z₀) +
            particleRv αv βv (vyBar z₀) h (vxStar m z₀) (vyStar m z₀) (Ey m z₀)) /
          (γ + (particleSx αx βx h (vxStar m z₀) + particleSv αv βv h (vxStar m z₀)))) : ℝ) := by
  simp [particleFeedbackControl_def, particleDenominator_def, statOperator_def]

end ParticleFeedbackOptimality

/-! ### 4. Continuous-time limit `h → 0` -/

section ContinuousTimeLimit

/-- Continuous-time `h → 0` position numerator `R_x^m(t, z)`. -/
def continuousParticleRx (αx βx yHat yBar y vxStar : ℝ) : ℝ :=
  (αx * (y - yHat) + βx * (y - yBar)) * vxStar

/-- Continuous-time `h → 0` velocity numerator `R_v^m(t, z)`. -/
def continuousParticleRv (αv βv vyBar vxStar vyStar : ℝ) : ℝ :=
  (αv * vyStar + βv * (vyStar - vyBar)) * vxStar

lemma continuousParticleRx_def (αx βx yHat yBar y vxStar : ℝ) :
    continuousParticleRx αx βx yHat yBar y vxStar =
      (αx * (y - yHat) + βx * (y - yBar)) * vxStar := by rfl

lemma continuousParticleRv_def (αv βv vyBar vxStar vyStar : ℝ) :
    continuousParticleRv αv βv vyBar vxStar vyStar =
      (αv * vyStar + βv * (vyStar - vyBar)) * vxStar := by rfl

/-- Continuous-time feedback control `B_m(t)` obtained in the limit `h → 0`. -/
noncomputable def continuousParticleFeedbackControl {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv : ℝ)
    (y vxStar vyStar : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) : ℝ :=
  (Set.projIcc (-M) M (by linarith)
    (γ⁻¹ * statOperator μ (fun z ↦
      continuousParticleRx αx βx (yHat z) (yBar z) (y m z) (vxStar m z) +
        continuousParticleRv αv βv (vyBar z) (vxStar m z) (vyStar m z))) : ℝ)

lemma continuousParticleFeedbackControl_def {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv : ℝ)
    (y vxStar vyStar : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) :
    continuousParticleFeedbackControl μ M hM γ αx βx αv βv y vxStar vyStar yHat yBar vyBar m =
      (Set.projIcc (-M) M (by linarith)
        (γ⁻¹ * statOperator μ (fun z ↦
          continuousParticleRx αx βx (yHat z) (yBar z) (y m z) (vxStar m z) +
            continuousParticleRv αv βv (vyBar z) (vxStar m z) (vyStar m z))) : ℝ) := by rfl

/-- Admissibility of `continuousParticleFeedbackControl` in `[-M, M]`. -/
theorem continuousParticleFeedbackControl_mem_Icc {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {N : ℕ} (M : ℝ) (hM : 0 ≤ M) (γ αx βx αv βv : ℝ)
    (y vxStar vyStar : Fin N → Ωz → ℝ) (yHat yBar vyBar : Ωz → ℝ) (m : Fin N) :
    continuousParticleFeedbackControl μ M hM γ αx βx αv βv y vxStar vyStar yHat yBar vyBar m ∈
      Icc (-M) M :=
  (Set.projIcc (-M) M (by linarith) _).property

private lemma particleRx_add_Rv_poly_h (αx βx αv βv yHat yBar vyBar h yOld vxStar vyStar Ey : ℝ) :
    particleRx αx βx yHat yBar h yOld vxStar vyStar Ey +
        particleRv αv βv vyBar h vxStar vyStar Ey =
      (continuousParticleRx αx βx yHat yBar yOld vxStar +
          continuousParticleRv αv βv vyBar vxStar vyStar) +
        h * ((αx + βx) * (vyStar * vxStar) + (αv + βv) * (Ey * vxStar)) +
        h ^ 2 * ((αx + βx) * (Ey * vxStar)) := by
  rw [particleRx_def, particleRv_def, continuousParticleRx_def, continuousParticleRv_def]
  ring

private lemma particleSx_add_Sv_poly_h (αx βx αv βv h vxStar : ℝ) :
    particleSx αx βx h vxStar + particleSv αv βv h vxStar =
      h * ((αv + βv) * vxStar ^ 2) + h ^ 2 * ((αx + βx) * vxStar ^ 2) := by
  rw [particleSx_def, particleSv_def]
  ring

/-- **Continuous-time limit `h → 0`**: for `0 < γ` and `L²(μ)` random particle states on a
probability space, `particleFeedbackControl` converges to `continuousParticleFeedbackControl`
as `h → 0`. -/
theorem tendsto_particleFeedbackControl_zero {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) {N : ℕ} (M : ℝ) (hM : 0 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (αx βx αv βv : ℝ) {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (m : Fin N)
    (hyOld : MemLp (yOld m) 2 μ) (hvx : MemLp (vxStar m) 2 μ)
    (hvy : MemLp (vyStar m) 2 μ) (hEy : MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ) :
    Tendsto (fun h : ℝ ↦
        particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m)
      (𝓝 0)
      (𝓝 (continuousParticleFeedbackControl μ M hM γ αx βx αv βv
        yOld vxStar vyStar yHat yBar vyBar m)) := by
  let f0 : Ωz → ℝ := fun z ↦
    continuousParticleRx αx βx (yHat z) (yBar z) (yOld m z) (vxStar m z) +
      continuousParticleRv αv βv (vyBar z) (vxStar m z) (vyStar m z)
  let f1 : Ωz → ℝ := fun z ↦
    (αx + βx) * (vyStar m z * vxStar m z) + (αv + βv) * (Ey m z * vxStar m z)
  let f2 : Ωz → ℝ := fun z ↦ Ey m z * vxStar m z
  have hint0 : Integrable f0 μ := by
    have hlin : MemLp (fun z ↦
        (αx * (yOld m z - yHat z) + βx * (yOld m z - yBar z)) +
          (αv * vyStar m z + βv * (vyStar m z - vyBar z))) 2 μ :=
      (((hyOld.sub hyHat).const_mul αx).add ((hyOld.sub hyBar).const_mul βx)).add
        ((hvy.const_mul αv).add ((hvy.sub hvyBar).const_mul βv))
    refine (hlin.integrable_mul hvx).congr (ae_of_all _ fun z ↦ ?_)
    simp only [f0, Pi.mul_apply, continuousParticleRx_def, continuousParticleRv_def]
    ring
  have hint1 : Integrable f1 μ :=
    ((hvy.integrable_mul hvx).const_mul (αx + βx)).add
      ((hEy.integrable_mul hvx).const_mul (αv + βv))
  have hint2 : Integrable f2 μ := hEy.integrable_mul hvx
  have hint3 : Integrable (fun z ↦ vxStar m z ^ 2) μ := hvx.integrable_sq
  let c0 : ℝ := statOperator μ f0
  let c1 : ℝ := statOperator μ f1
  let c2 : ℝ := (αx + βx) * statOperator μ f2
  let d1 : ℝ := (αv + βv) * statOperator μ (fun z ↦ vxStar m z ^ 2)
  let d2 : ℝ := (αx + βx) * statOperator μ (fun z ↦ vxStar m z ^ 2)
  have hnum_eq : ∀ h : ℝ,
      statOperator μ (fun z ↦
        particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
          particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)) =
      c0 + h * c1 + h ^ 2 * c2 := by
    intro h
    have hfun : (fun z ↦
        particleRx αx βx (yHat z) (yBar z) h (yOld m z) (vxStar m z) (vyStar m z) (Ey m z) +
          particleRv αv βv (vyBar z) h (vxStar m z) (vyStar m z) (Ey m z)) =
        fun z ↦ (f0 z + h * f1 z) + (h ^ 2 * (αx + βx)) * f2 z := by
      funext z
      dsimp only [f0, f1, f2]
      rw [particleRx_add_Rv_poly_h]; ring
    have hf01 : Integrable (fun z ↦ f0 z + h * f1 z) μ := hint0.add (hint1.const_mul h)
    rw [statOperator_def, hfun,
      integral_add hf01 (hint2.const_mul (h ^ 2 * (αx + βx))),
      integral_add hint0 (hint1.const_mul h), integral_const_mul, integral_const_mul]
    simp only [c0, c1, c2, statOperator_def]
    ring
  have hden_eq : ∀ h : ℝ,
      particleDenominator μ γ αx βx αv βv h vxStar m = γ + h * d1 + h ^ 2 * d2 := by
    intro h
    have hfun : (fun z ↦ particleSx αx βx h (vxStar m z) + particleSv αv βv h (vxStar m z)) =
        fun z ↦ (h * (αv + βv)) * (vxStar m z ^ 2) + (h ^ 2 * (αx + βx)) * (vxStar m z ^ 2) := by
      funext z; rw [particleSx_add_Sv_poly_h]; ring
    rw [particleDenominator_def, statOperator_def, hfun,
      integral_add (hint3.const_mul _) (hint3.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [d1, d2, statOperator_def]
    ring
  have hfn : (fun h : ℝ ↦
      particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar m) =
      fun h ↦ (Set.projIcc (-M) M (by linarith)
        ((c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2)) : ℝ) := by
    funext h
    rw [particleFeedbackControl_def, hnum_eq h, hden_eq h]
  rw [hfn, continuousParticleFeedbackControl_def]
  have ht_ratio : Tendsto (fun h : ℝ ↦ (c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2))
      (𝓝 0) (𝓝 (γ⁻¹ * c0)) := by
    have hcont_n : Continuous (fun h : ℝ ↦ c0 + h * c1 + h ^ 2 * c2) := by fun_prop
    have hcont_d : Continuous (fun h : ℝ ↦ γ + h * d1 + h ^ 2 * d2) := by fun_prop
    have hlim : Tendsto (fun h : ℝ ↦ (c0 + h * c1 + h ^ 2 * c2) / (γ + h * d1 + h ^ 2 * d2))
        (𝓝 0) (𝓝 ((c0 + 0 * c1 + (0 : ℝ) ^ 2 * c2) / (γ + 0 * d1 + (0 : ℝ) ^ 2 * d2))) :=
      Tendsto.div hcont_n.continuousAt.tendsto hcont_d.continuousAt.tendsto (by simpa using hγ.ne')
    simpa [div_eq_inv_mul, mul_comm] using hlim
  have hproj : Continuous (fun t : ℝ ↦ (Set.projIcc (-M) M (by linarith) t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  exact (hproj.continuousAt.tendsto).comp ht_ratio

end ContinuousTimeLimit

/-! ### 5. Spatial cell averaging -/

section SpatialCellAveraging

/-- Coarse-grained cell-constant magnetic control obtained by weighted averaging of particle
controls `B_N m` within each spatial cell `C_k`. -/
noncomputable def cellInterpolatedControl {N Nc : ℕ} (cellOf : Fin N → Fin Nc) (ω B_N : Fin N → ℝ)
    (k : Fin Nc) : ℝ :=
  let W := ∑ m : Fin N, if cellOf m = k then ω m else 0
  if W = 0 then 0 else (∑ m : Fin N, if cellOf m = k then ω m * B_N m else 0) / W

lemma cellInterpolatedControl_def {N Nc : ℕ} (cellOf : Fin N → Fin Nc) (ω B_N : Fin N → ℝ)
    (k : Fin Nc) :
    cellInterpolatedControl cellOf ω B_N k =
      let W := ∑ m : Fin N, if cellOf m = k then ω m else 0
      if W = 0 then 0 else (∑ m : Fin N, if cellOf m = k then ω m * B_N m else 0) / W := by rfl

/-- Admissibility preservation: convex averaging of particle controls in `[-M, M]` produces
piecewise-constant cell controls in `[-M, M]`. -/
theorem cellInterpolatedControl_mem_Icc {N Nc : ℕ} (cellOf : Fin N → Fin Nc)
    {ω B_N : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M) (hω : ∀ m, 0 ≤ ω m)
    (hB : ∀ m, B_N m ∈ Icc (-M) M) (k : Fin Nc) :
    cellInterpolatedControl cellOf ω B_N k ∈ Icc (-M) M := by
  rw [cellInterpolatedControl_def]
  set W := ∑ m : Fin N, if cellOf m = k then ω m else 0
  by_cases hW : W = 0
  · simp [hW, hM]
  · simp only [hW, ↓reduceIte]
    have hW_pos : 0 < W := lt_of_le_of_ne
      (Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hω m; exact le_rfl]) (Ne.symm hW)
    have hlo : -M * W ≤ ∑ m : Fin N, if cellOf m = k then ω m * B_N m else 0 := by
      have hterm : ∀ m : Fin N, (if cellOf m = k then -M * ω m else (0 : ℝ)) ≤
          (if cellOf m = k then ω m * B_N m else 0) := fun m ↦ by
        split_ifs
        · nlinarith [hω m, (hB m).1]
        · exact le_rfl
      calc -M * W = ∑ m : Fin N, (if cellOf m = k then -M * ω m else (0 : ℝ)) := by
            simp only [W, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
        _ ≤ ∑ m : Fin N, (if cellOf m = k then ω m * B_N m else (0 : ℝ)) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
    have hhi : ∑ m : Fin N, (if cellOf m = k then ω m * B_N m else (0 : ℝ)) ≤ M * W := by
      have hterm : ∀ m : Fin N, (if cellOf m = k then ω m * B_N m else (0 : ℝ)) ≤
          (if cellOf m = k then M * ω m else 0) := fun m ↦ by
        split_ifs
        · nlinarith [hω m, (hB m).2]
        · exact le_rfl
      calc ∑ m : Fin N, (if cellOf m = k then ω m * B_N m else (0 : ℝ))
          ≤ ∑ m : Fin N, (if cellOf m = k then M * ω m else (0 : ℝ)) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
        _ = M * W := by
            simp only [W, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    exact ⟨(le_div_iff₀ hW_pos).mpr hlo, (div_le_iff₀ hW_pos).mpr hhi⟩

/-- **Sub-optimality of coarse-grained cell control**: lifting any admissible cell-wise averaged
control to particles yields cost at least that of `particleFeedbackControl`. -/
theorem cellInterpolatedControl_suboptimal {Ωz : Type*} [MeasurableSpace Ωz]
    (μ : Measure Ωz) [IsProbabilityMeasure μ] {N Nc : ℕ} (cellOf : Fin N → Fin Nc)
    {M γ αx βx αv βv h : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (hαx : 0 ≤ αx) (hβx : 0 ≤ βx) (hαv : 0 ≤ αv) (hβv : 0 ≤ βv) (hh : 0 < h)
    {ω B_N : Fin N → ℝ} (hω : ∀ m, 0 ≤ ω m) (hB : ∀ m, B_N m ∈ Icc (-M) M)
    {yOld vxStar vyStar Ey : Fin N → Ωz → ℝ} {yHat yBar vyBar : Ωz → ℝ}
    (hyOld : ∀ m, MemLp (yOld m) 2 μ) (hvx : ∀ m, MemLp (vxStar m) 2 μ)
    (hvy : ∀ m, MemLp (vyStar m) 2 μ) (hEy : ∀ m, MemLp (Ey m) 2 μ)
    (hyHat : MemLp yHat 2 μ) (hyBar : MemLp yBar 2 μ) (hvyBar : MemLp vyBar 2 μ) :
    scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar
        (particleFeedbackControl μ M hM γ αx βx αv βv h yOld vxStar vyStar Ey yHat yBar vyBar) ≤
      scaledDiscreteCostFunctional μ αx βx αv βv γ h yOld vxStar vyStar Ey yHat yBar vyBar
        (fun m ↦ cellInterpolatedControl cellOf ω B_N (cellOf m)) := by
  have hmin := (isMinOn_scaledDiscreteCostFunctional_iff μ hM hγ hαx hβx hαv hβv hh
    hyOld hvx hvy hEy hyHat hyBar hvyBar
    (fun m ↦ particleFeedbackControl_mem_Icc μ M hM γ αx βx αv βv h
      yOld vxStar vyStar Ey yHat yBar vyBar m)).mpr rfl
  exact isMinOn_iff.mp hmin _
    (fun m ↦ cellInterpolatedControl_mem_Icc cellOf hM hω hB (cellOf m))

end SpatialCellAveraging

end Papers.arxiv_2505_19992
