module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2502_00248.Defs
public import Papers.arxiv_2502_00248.OneStepPredictive
public import Papers.arxiv_2502_00248.RegionOfAttraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euler-Discretized Inverted Pendulum System

Concrete nonlinear control example for the discrete-time Euler-discretized inverted pendulum on
$\mathbb{R}^2$, together with verification of all standing assumptions (stabilizability of the
pointwise Jacobian linearization, uniform linearization residual bound on the operating box
$\mathcal{X} = [-5, 5] \times [-5, 5]$, Euclidean Lipschitz continuity of the drift and input
maps, steady-state admissibility of references in $\mathcal{R} = [-1, 1]$ including the origin
equilibrium, recursive feasibility at the origin equilibrium, and an explicit non-vacuous
`NeuralNetwork.ANN` closed-loop trajectory). All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00248.invertedPendulumSystem`: discrete-time Euler-discretized inverted
  pendulum affine nonlinear system with gravity parameter $g$ and sampling period $\Delta T$.
- `Papers.arxiv_2502_00248.𝒳_pendulum` (`𝒳_pendulum_def`) and
  `Papers.arxiv_2502_00248.ℛ_pendulum` (`ℛ_pendulum_def`): operating state box
  $[-5, 5] \times [-5, 5]$ and admissible reference interval $[-1, 1]$.
- `Papers.arxiv_2502_00248.differentiableAt_invertedPendulumSystem` and
  `Papers.arxiv_2502_00248.jacobianAt_invertedPendulumSystem`: Fréchet differentiability and
  explicit formula for the pointwise Jacobian matrix $A^\dagger$ of the inverted pendulum drift map.
- `Papers.arxiv_2502_00248.isLinearizationStabilizable_invertedPendulumSystem`: pointwise
  stabilizability of $(A^\dagger, B^\dagger)$ whenever $\Delta T \neq 0$ via deadbeat feedback.
- `Papers.arxiv_2502_00248.hasLinearizationErrorBound_invertedPendulumSystem`: explicit uniform
  bound on $\Vert f(x) - A^\dagger x \Vert$ over `𝒳_pendulum`.
- `Papers.arxiv_2502_00248.hasLipschitzDynamics_invertedPendulumSystem`: Lipschitz continuity
  of the drift and input matrix maps on `𝒳_pendulum`.
- `Papers.arxiv_2502_00248.isSteadyStateAdmissible_invertedPendulumSystem_origin`,
  `Papers.arxiv_2502_00248.isSteadyStateAdmissible_invertedPendulumSystem_of_mem`,
  `Papers.arxiv_2502_00248.invertedPendulumSystem_joint_standing_assumptions`, and
  `Papers.arxiv_2502_00248.invertedPendulumSystem_recursive_feasibility_origin`: steady-state
  admissibility, joint standing-assumption satisfaction, and recursive feasibility at $r = 0$.
- `Papers.arxiv_2502_00248.pendulumBenchmarkANN` and
  `Papers.arxiv_2502_00248.pendulumBenchmarkANN_origin_in_regionOfAttraction`: concrete
  6-hidden-layer `[3, 8, 32, 64, 64, 32, 16, 5]` feedforward `NeuralNetwork.ANN` architecture
  whose upright equilibrium lies in the region of attraction of `invertedPendulumSystem`.

## Source correspondence

- `main.tex:718-734` (Eqs. (30), (32)):
  `invertedPendulumSystem`, `𝒳_pendulum`, `ℛ_pendulum`, `differentiableAt_invertedPendulumSystem`,
  `jacobianAt_invertedPendulumSystem`, `isLinearizationStabilizable_invertedPendulumSystem`,
  `hasLinearizationErrorBound_invertedPendulumSystem`,
  `hasLipschitzDynamics_invertedPendulumSystem`.
- `main.tex:721, 737, 745`: `isSteadyStateAdmissible_invertedPendulumSystem_of_mem`,
  `isSteadyStateAdmissible_invertedPendulumSystem_origin`,
  `invertedPendulumSystem_joint_standing_assumptions`,
  `invertedPendulumSystem_recursive_feasibility_origin`, `pendulumBenchmarkANN`,
  `pendulumBenchmarkANN_origin_in_regionOfAttraction`.
-/

namespace Papers.arxiv_2502_00248

open scoped Matrix

public section

/-- Operating state region $\mathcal{X} = [-5, 5] \times [-5, 5] \subseteq \mathbb{R}^2$ for the
inverted pendulum system. -/
def 𝒳_pendulum : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | |x 0| ≤ 5 ∧ |x 1| ≤ 5}

/-- Definitional equation for `𝒳_pendulum`. -/
theorem 𝒳_pendulum_def :
    𝒳_pendulum = {x : Fin 2 → ℝ | |x 0| ≤ 5 ∧ |x 1| ≤ 5} := by
  rw [𝒳_pendulum]

/-- Membership characterization for `𝒳_pendulum`. -/
@[simp]
theorem mem_𝒳_pendulum_iff (x : Fin 2 → ℝ) :
    x ∈ 𝒳_pendulum ↔ |x 0| ≤ 5 ∧ |x 1| ≤ 5 := by
  rw [𝒳_pendulum]
  rfl

/-- Reference region $\mathcal{R} = [-1, 1] \subseteq \mathbb{R}^1$ for the inverted pendulum
angle output. -/
def ℛ_pendulum : Set (Fin 1 → ℝ) :=
  {r : Fin 1 → ℝ | |r 0| ≤ 1}

/-- Definitional equation for `ℛ_pendulum`. -/
theorem ℛ_pendulum_def :
    ℛ_pendulum = {r : Fin 1 → ℝ | |r 0| ≤ 1} := by
  rw [ℛ_pendulum]

/-- Membership characterization for `ℛ_pendulum`. -/
@[simp]
theorem mem_ℛ_pendulum_iff (r : Fin 1 → ℝ) :
    r ∈ ℛ_pendulum ↔ |r 0| ≤ 1 := by
  rw [ℛ_pendulum]
  rfl

/-- Discrete-time Euler-discretized inverted pendulum system on $\mathbb{R}^2$ with gravitational
acceleration parameter `g` and sampling period `ΔT`:
$$x_1(t + 1) = x_1(t) + \Delta T \, x_2(t), \qquad
  x_2(t + 1) = x_2(t) + \Delta T \, g \sin(x_1(t)) + \Delta T \, u_1(t),$$
with angular position output $y_1(t) = x_1(t)$ (normalized mass $m = 1$ and length $L = 1$). -/
noncomputable def invertedPendulumSystem (g ΔT : ℝ) : AffineNonlinearSystem 2 1 1 where
  f x := ![x 0 + ΔT * x 1, x 1 + ΔT * g * Real.sin (x 0)]
  g _ := Matrix.of fun i _ ↦ if i = 0 then 0 else ΔT
  h x _ := fun _ ↦ x 0

/-- Unapplied drift vector field of `invertedPendulumSystem`. -/
theorem invertedPendulumSystem_f (g ΔT : ℝ) :
    (invertedPendulumSystem g ΔT).f =
      fun x ↦ ![x 0 + ΔT * x 1, x 1 + ΔT * g * Real.sin (x 0)] := by
  rw [invertedPendulumSystem]

/-- Drift evaluation equation for `invertedPendulumSystem`. -/
@[simp]
theorem invertedPendulumSystem_f_apply (g ΔT : ℝ) (x : Fin 2 → ℝ) :
    (invertedPendulumSystem g ΔT).f x =
      ![x 0 + ΔT * x 1, x 1 + ΔT * g * Real.sin (x 0)] := by
  rw [invertedPendulumSystem]

/-- Unapplied control input matrix field of `invertedPendulumSystem`. -/
theorem invertedPendulumSystem_g (g ΔT : ℝ) :
    (invertedPendulumSystem g ΔT).g =
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else ΔT := by
  rw [invertedPendulumSystem]

/-- Control input matrix evaluation equation for `invertedPendulumSystem`. -/
@[simp]
theorem invertedPendulumSystem_g_apply (g ΔT : ℝ) (x : Fin 2 → ℝ) :
    (invertedPendulumSystem g ΔT).g x =
      Matrix.of fun i _ ↦ if i = 0 then 0 else ΔT := by
  rw [invertedPendulumSystem]

/-- Unapplied output map of `invertedPendulumSystem`. -/
theorem invertedPendulumSystem_h (g ΔT : ℝ) :
    (invertedPendulumSystem g ΔT).h = fun x _ _ ↦ x 0 := by
  rw [invertedPendulumSystem]

/-- Output map evaluation equation for `invertedPendulumSystem`. -/
@[simp]
theorem invertedPendulumSystem_h_apply (g ΔT : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (invertedPendulumSystem g ΔT).h x u = fun _ ↦ x 0 := by
  rw [invertedPendulumSystem]

private theorem abs_apply_le_euclidNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ euclidNorm x := by
  rw [euclidNorm_apply, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

private theorem euclidNorm_fin2_le_add_abs (x : Fin 2 → ℝ) :
    euclidNorm x ≤ |x 0| + |x 1| := by
  rw [euclidNorm_apply, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 x) 0‖ = |x 0| := Real.norm_eq_abs (x 0)
  have h1 : ‖(WithLp.toLp 2 x) 1‖ = |x 1| := Real.norm_eq_abs (x 1)
  rw [h0, h1]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

private theorem hasFDerivAt_invertedPendulumSystem (g ΔT : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (invertedPendulumSystem g ΔT).f
      (ContinuousLinearMap.pi (fun i : Fin 2 ↦
        (if i = 0 then
          ContinuousLinearMap.proj (0 : Fin 2) + ΔT • ContinuousLinearMap.proj (1 : Fin 2)
        else
          ContinuousLinearMap.proj (1 : Fin 2) +
            (ΔT * g) • (Real.cos (x 0) • ContinuousLinearMap.proj (0 : Fin 2)) :
          (Fin 2 → ℝ) →L[ℝ] ℝ)))
      x := by
  let P₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let P₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := P₀ + ΔT • P₁
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := P₁ + (ΔT * g) • (Real.cos (x 0) • P₀)
  let φ' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ if i = 0 then L₀ else L₁
  have hproj0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) P₀ x :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hproj1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) P₁ x :=
    hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hL₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + ΔT * y 1) L₀ x :=
    hproj0.add (hproj1.const_mul ΔT)
  have hsin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sin (y 0)) (Real.cos (x 0) • P₀) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (x 0)) hproj0
  have hL₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 + ΔT * g * Real.sin (y 0)) L₁ x :=
    hproj1.add (hsin.const_mul (ΔT * g))
  have hf_eq :
      (invertedPendulumSystem g ΔT).f =
        fun y i ↦ if i = 0 then y 0 + ΔT * y 1 else y 1 + ΔT * g * Real.sin (y 0) := by
    ext y i
    fin_cases i <;> simp
  rw [hf_eq]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [φ', L₀, P₀, P₁] using hL₀
  · simpa [φ', L₁, P₀, P₁] using hL₁

/-- Differentiability of the Euler-discretized inverted pendulum drift map at every state
$x \in \mathbb{R}^2$. -/
theorem differentiableAt_invertedPendulumSystem (g ΔT : ℝ) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (invertedPendulumSystem g ΔT).f x :=
  (hasFDerivAt_invertedPendulumSystem g ΔT x).differentiableAt

/-- Explicit Jacobian matrix
$$A^\dagger = \begin{bmatrix} 1 & \Delta T \\ \Delta T g \cos(x_1) & 1 \end{bmatrix}$$
of the Euler-discretized inverted pendulum drift map at any state $x \in \mathbb{R}^2$. -/
theorem jacobianAt_invertedPendulumSystem (g ΔT : ℝ) (x : Fin 2 → ℝ) :
    (invertedPendulumSystem g ΔT).jacobianAt x =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else ΔT)
        else (if j = 0 then ΔT * g * Real.cos (x 0) else 1) := by
  have hfderiv := hasFDerivAt_invertedPendulumSystem g ΔT x
  rw [AffineNonlinearSystem.jacobianAt_apply, hfderiv.fderiv]
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_assoc, mul_comm]

/-- For every nonzero sampling period $\Delta T \neq 0$ and every operating region
$\mathcal{X} \subseteq \mathbb{R}^2$, the pointwise linearization $(A^\dagger, B^\dagger)$ of
`invertedPendulumSystem g ΔT` is stabilizable throughout $\mathcal{X}$. -/
theorem isLinearizationStabilizable_invertedPendulumSystem (g ΔT : ℝ) (hΔT : ΔT ≠ 0)
    (𝒳 : Set (Fin 2 → ℝ)) :
    IsLinearizationStabilizable (invertedPendulumSystem g ΔT) 𝒳 := by
  rw [isLinearizationStabilizable_iff]
  intro x _hx
  refine ⟨differentiableAt_invertedPendulumSystem g ΔT x, ?_⟩
  rw [Matrix.isStabilizable_iff]
  let K : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then g * Real.cos (x 0) + 1 / ΔT ^ 2 else 2 / ΔT
  refine ⟨K, IsNilpotent.isSchurStable ⟨2, ?_⟩⟩
  rw [jacobianAt_invertedPendulumSystem, AffineNonlinearSystem.inputMatrixAt_apply,
    invertedPendulumSystem_g_apply, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, K] <;>
    field_simp [hΔT] <;>
    ring

/-- The Euler-discretized inverted pendulum satisfies a uniform linearization residual bound
$\Vert f(x) - A^\dagger x \Vert \le 6 \lvert \Delta T \, g \rvert$ throughout the operating box
`𝒳_pendulum`. -/
theorem hasLinearizationErrorBound_invertedPendulumSystem (g ΔT : ℝ) :
    HasLinearizationErrorBound (invertedPendulumSystem g ΔT) 𝒳_pendulum (6 * |ΔT * g|) := by
  rw [hasLinearizationErrorBound_iff]
  refine ⟨by positivity, fun x _ ↦ differentiableAt_invertedPendulumSystem g ΔT x, fun x hx ↦ ?_⟩
  rw [mem_𝒳_pendulum_iff] at hx
  set r : Fin 2 → ℝ :=
    (invertedPendulumSystem g ΔT).f x - (invertedPendulumSystem g ΔT).jacobianAt x *ᵥ x
  have hr_eq :
      r = ![x 0 + ΔT * x 1, x 1 + ΔT * g * Real.sin (x 0)] -
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 1 else ΔT)
          else (if j = 0 then ΔT * g * Real.cos (x 0) else 1)) *ᵥ x := by
    simp only [r, invertedPendulumSystem_f_apply, jacobianAt_invertedPendulumSystem]
  have hr0 : r 0 = 0 := by
    rw [hr_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr1 : r 1 = ΔT * g * (Real.sin (x 0) - Real.cos (x 0) * x 0) := by
    rw [hr_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have htrig : |Real.sin (x 0) - Real.cos (x 0) * x 0| ≤ 6 := by
    have hsin : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
    have hcos : |Real.cos (x 0) * x 0| ≤ 5 := by
      rw [abs_mul]
      nlinarith [Real.abs_cos_le_one (x 0), abs_nonneg (x 0), hx.1]
    calc
      |Real.sin (x 0) - Real.cos (x 0) * x 0|
          ≤ |Real.sin (x 0)| + |Real.cos (x 0) * x 0| := abs_sub _ _
      _ ≤ 1 + 5 := add_le_add hsin hcos
      _ = 6 := by norm_num
  calc
    euclidNorm r ≤ |r 0| + |r 1| := euclidNorm_fin2_le_add_abs r
    _ = |ΔT * g| * |Real.sin (x 0) - Real.cos (x 0) * x 0| := by
        rw [hr0, hr1, abs_zero, zero_add, abs_mul]
    _ ≤ |ΔT * g| * 6 := mul_le_mul_of_nonneg_left htrig (abs_nonneg _)
    _ = 6 * |ΔT * g| := mul_comm _ _

/-- The Euler-discretized inverted pendulum has Euclidean Lipschitz drift and input matrix maps
on `𝒳_pendulum` with constants $\mu_f = 1 + \lvert \Delta T \rvert + \lvert \Delta T \, g \rvert$
and $\mu_g = 0$. -/
theorem hasLipschitzDynamics_invertedPendulumSystem (g ΔT : ℝ) :
    HasLipschitzDynamics (invertedPendulumSystem g ΔT) 𝒳_pendulum
      (1 + |ΔT| + |ΔT * g|) 0 := by
  rw [hasLipschitzDynamics_iff]
  refine ⟨by positivity, le_rfl, ?_, ?_⟩
  · intro x₁ _hx₁ x₂ _hx₂
    let w : Fin 2 → ℝ :=
      ![ΔT * (x₁ 1 - x₂ 1), ΔT * g * (Real.sin (x₁ 0) - Real.sin (x₂ 0))]
    have hdecomp :
        (invertedPendulumSystem g ΔT).f x₁ - (invertedPendulumSystem g ΔT).f x₂ =
          (x₁ - x₂) + w := by
      ext i
      fin_cases i <;> simp [w] <;> ring
    have hw : euclidNorm w ≤ (|ΔT| + |ΔT * g|) * euclidNorm (x₁ - x₂) := by
      have hd0 : |x₁ 0 - x₂ 0| ≤ euclidNorm (x₁ - x₂) :=
        abs_apply_le_euclidNorm (x₁ - x₂) 0
      have hd1 : |x₁ 1 - x₂ 1| ≤ euclidNorm (x₁ - x₂) :=
        abs_apply_le_euclidNorm (x₁ - x₂) 1
      have hsin : |Real.sin (x₁ 0) - Real.sin (x₂ 0)| ≤ euclidNorm (x₁ - x₂) :=
        (Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)).trans hd0
      calc
        euclidNorm w ≤ |w 0| + |w 1| := euclidNorm_fin2_le_add_abs w
        _ = |ΔT| * |x₁ 1 - x₂ 1| + |ΔT * g| * |Real.sin (x₁ 0) - Real.sin (x₂ 0)| := by
            simp [w, abs_mul]
        _ ≤ |ΔT| * euclidNorm (x₁ - x₂) + |ΔT * g| * euclidNorm (x₁ - x₂) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hd1 (abs_nonneg ΔT))
              (mul_le_mul_of_nonneg_left hsin (abs_nonneg (ΔT * g)))
        _ = (|ΔT| + |ΔT * g|) * euclidNorm (x₁ - x₂) := by ring
    calc
      euclidNorm ((invertedPendulumSystem g ΔT).f x₁ - (invertedPendulumSystem g ΔT).f x₂)
          = euclidNorm ((x₁ - x₂) + w) := by rw [hdecomp]
      _ ≤ euclidNorm (x₁ - x₂) + euclidNorm w := euclidNorm_add_le (x₁ - x₂) w
      _ ≤ euclidNorm (x₁ - x₂) + (|ΔT| + |ΔT * g|) * euclidNorm (x₁ - x₂) :=
          add_le_add_right hw _
      _ = (1 + |ΔT| + |ΔT * g|) * euclidNorm (x₁ - x₂) := by ring
  · intro x₁ _hx₁ x₂ _hx₂
    simp

/-- Every reference angle $r \in \mathcal{R} = [-1, 1]$ is steady-state admissible for
`invertedPendulumSystem g ΔT` on `𝒳_pendulum` with equilibrium state $\bar{x}_r = [r_1, 0]^\top$
and gravity-compensating steady torque $\bar{u}_r = -g \sin(r_1)$. -/
theorem isSteadyStateAdmissible_invertedPendulumSystem_of_mem (g ΔT : ℝ)
    {r : Fin 1 → ℝ} (hr : r ∈ ℛ_pendulum) :
    IsSteadyStateAdmissible (invertedPendulumSystem g ΔT) 𝒳_pendulum
      r ![r 0, 0] (fun _ ↦ -g * Real.sin (r 0)) := by
  rw [mem_ℛ_pendulum_iff] at hr
  rw [isSteadyStateAdmissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_𝒳_pendulum_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]
    exact ⟨hr.trans (by norm_num), by norm_num⟩
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
      ring
  · ext i
    fin_cases i
    simp

/-- The upright equilibrium $(\bar{x}_0, \bar{u}_0) = (0, 0)$ is steady-state admissible for the
zero reference $r = 0$ in `invertedPendulumSystem g ΔT` on `𝒳_pendulum`. -/
theorem isSteadyStateAdmissible_invertedPendulumSystem_origin (g ΔT : ℝ) :
    IsSteadyStateAdmissible (invertedPendulumSystem g ΔT) 𝒳_pendulum 0 0 0 := by
  rw [isSteadyStateAdmissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_𝒳_pendulum_iff]
    simp
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i
    simp

/-- Joint intended-domain non-vacuity witness: the discrete-time inverted pendulum
`invertedPendulumSystem g ΔT` with $\Delta T \neq 0$ on $\mathcal{X} = [-5, 5]^2$ and upright
reference $r = 0$, $(\bar{x}_0, \bar{u}_0) = (0, 0)$ simultaneously satisfies all three standing
assumptions (`IsLinearizationStabilizable`, `HasLinearizationErrorBound`,
`HasLipschitzDynamics`) and steady-state admissibility (`IsSteadyStateAdmissible`). -/
theorem invertedPendulumSystem_joint_standing_assumptions {g ΔT : ℝ} (hΔT : ΔT ≠ 0) :
    IsLinearizationStabilizable (invertedPendulumSystem g ΔT) 𝒳_pendulum ∧
      HasLinearizationErrorBound (invertedPendulumSystem g ΔT) 𝒳_pendulum (6 * |ΔT * g|) ∧
      HasLipschitzDynamics (invertedPendulumSystem g ΔT) 𝒳_pendulum
        (1 + |ΔT| + |ΔT * g|) 0 ∧
      IsSteadyStateAdmissible (invertedPendulumSystem g ΔT) 𝒳_pendulum 0 0 0 :=
  ⟨isLinearizationStabilizable_invertedPendulumSystem g ΔT hΔT 𝒳_pendulum,
    hasLinearizationErrorBound_invertedPendulumSystem g ΔT,
    hasLipschitzDynamics_invertedPendulumSystem g ΔT,
    isSteadyStateAdmissible_invertedPendulumSystem_origin g ΔT⟩

/-- Recursive feasibility of the one-step-ahead predictive control optimization problem for
`invertedPendulumSystem g ΔT` at the upright origin equilibrium $\bar{x}_0 = 0$ along any
trajectory remaining inside `𝒳_pendulum` whenever $\Delta T \neq 0$. -/
theorem invertedPendulumSystem_recursive_feasibility_origin {g ΔT : ℝ} (hΔT : ΔT ≠ 0)
    (θ : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
    (htraj : ∀ t : ℕ, (invertedPendulumSystem g ΔT).trajectory x₀ u t ∈ 𝒳_pendulum)
    (t : ℕ) :
    ∃ (u_t : Fin 1 → ℝ) (P_t : Matrix (Fin 2) (Fin 2) ℝ),
      IsOneStepFeasible
        ((invertedPendulumSystem g ΔT).jacobianAt
          ((invertedPendulumSystem g ΔT).trajectory x₀ u t))
        ((invertedPendulumSystem g ΔT).inputMatrixAt
          ((invertedPendulumSystem g ΔT).trajectory x₀ u t))
        0 θ ((invertedPendulumSystem g ΔT).trajectory x₀ u t) u_t P_t :=
  recursive_feasibility_zero_equilibrium (invertedPendulumSystem g ΔT) 𝒳_pendulum
    (isLinearizationStabilizable_invertedPendulumSystem g ΔT hΔT 𝒳_pendulum)
    0 rfl θ x₀ u htraj t

/-- Concrete 6-hidden-layer feedforward `NeuralNetwork.ANN` matching the simulation architecture
with hidden dimensions $[8, 32, 64, 64, 32, 16]$, input dimension $2 + 1 = 3$, output dimension
$1 + 2 \cdot 2 = 5$, and zero weights and biases. -/
def pendulumBenchmarkANN : NeuralNetwork.ANN :=
  ⟨3, 5,
    NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 3 8)
      (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 8 32)
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 32 64)
          (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 64 64)
            (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 64 32)
              (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 32 16)
                (NeuralNetwork.ANNChain.single
                  (⟨0, 0⟩ : NeuralNetwork.AffineLayer 16 5)))))))⟩

/-- Dimension tuple `[3, 8, 32, 64, 64, 32, 16, 5]` and positive-dimension property of
`pendulumBenchmarkANN`. -/
theorem pendulumBenchmarkANN_dims :
    pendulumBenchmarkANN.dims = [3, 8, 32, 64, 64, 32, 16, 5] ∧
      pendulumBenchmarkANN.HasPosDims := by
  have hdims : pendulumBenchmarkANN.dims = [3, 8, 32, 64, 64, 32, 16, 5] := by
    simp [pendulumBenchmarkANN]
  refine ⟨hdims, ?_⟩
  rw [NeuralNetwork.ANN.hasPosDims_def, hdims]
  simp

/-- Non-vacuous `NeuralNetwork.ANN` closed-loop witness on the inverted pendulum: the upright
origin `0` is a fixed point of `annClosedLoopStep` with `pendulumBenchmarkANN` and belongs to
`regionOfAttraction` inside `𝒳_pendulum` for every scalar activation `a : ℝ → ℝ`. -/
theorem pendulumBenchmarkANN_origin_in_regionOfAttraction (g ΔT : ℝ) (a : ℝ → ℝ)
    (hin : pendulumBenchmarkANN.inDim = 2 + 1 := by rfl)
    (hout : pendulumBenchmarkANN.outDim = 1 + 2 * 2 := by rfl) :
    annClosedLoopStep (invertedPendulumSystem g ΔT) pendulumBenchmarkANN a hin hout 0 0 = 0 ∧
      (0 : Fin 2 → ℝ) ∈
        regionOfAttraction
          (annClosedLoopStep (invertedPendulumSystem g ΔT) pendulumBenchmarkANN a hin hout 0)
          𝒳_pendulum := by
  have hzero : ∀ {m n : ℕ} (x : Fin m → ℝ),
      (⟨0, 0⟩ : NeuralNetwork.AffineLayer m n).eval x = 0 := by
    intro m n x
    ext i
    rw [NeuralNetwork.AffineLayer.eval_def]
    simp
  have hreal : ∀ x : Fin 3 → ℝ, pendulumBenchmarkANN.realize a x = 0 := by
    intro x
    change
      (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 3 8)
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 8 32)
          (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 32 64)
            (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 64 64)
              (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 64 32)
                (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 32 16)
                  (NeuralNetwork.ANNChain.single
                    (⟨0, 0⟩ : NeuralNetwork.AffineLayer 16 5)))))))).realize a x = 0
    simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single, hzero]
  have hctrl :
      annControlInput pendulumBenchmarkANN a hin hout 0 0 = 0 := by
    ext i
    rw [annControlInput_apply, NeuralNetwork.ANN.realizeAt_apply]
    have hx := congr_fun (hreal (NeuralNetwork.castVec hin (Fin.append 0 0)))
      (Fin.cast hout.symm (Fin.castAdd (2 * 2) i))
    exact hx
  have hfix :
      annClosedLoopStep (invertedPendulumSystem g ΔT) pendulumBenchmarkANN a hin hout 0 0 = 0 := by
    rw [annClosedLoopStep_apply, hctrl, AffineNonlinearSystem.step_apply]
    ext i
    fin_cases i <;> simp
  have hmem0 : (0 : Fin 2 → ℝ) ∈ 𝒳_pendulum := by
    rw [mem_𝒳_pendulum_iff]
    simp
  exact ⟨hfix, equilibrium_mem_regionOfAttraction hmem0 hfix⟩

attribute [nolint defsWithUnderscore]
  𝒳_pendulum ℛ_pendulum invertedPendulumSystem pendulumBenchmarkANN

end

end Papers.arxiv_2502_00248
