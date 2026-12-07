module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09857.HermiteRungeKutta

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Topology.Instances.Matrix

/-!
# Discrete Adjoint Method, Sensitivity Cancellation, and Multi-Column Gate Gradients

Discrete objective functionals, implicit-explicit one-step forward trajectory constraints, discrete
Lagrangian multipliers, backward adjoint equations, algebraic summation-by-parts sensitivity
cancellation, exact parameter-gradient computation via the discrete adjoint method, implicit
forward/adjoint rollout solvability and automatic trajectory differentiability, specialization to
Hermite Runge–Kutta operators, and multi-column gate-design extensions with exact Fréchet gradients
for trace infidelity, generalized infidelity, and guard-subspace leakage stages.

## Main declarations
* `dotProductCLM`, `IsForwardStepTrajectory`, `discreteCost`, `discreteCostWithParam`,
  `discreteLagrangian`, `IsAdjointStepTrajectory`, `gradientAccumulation`: Euclidean gradient
  linear form, forward constraint, discrete objectives, discrete Lagrangian, backward adjoint
  system, and gradient accumulation functional.
* `discrete_adjoint_before_cancellation`, `hasDerivAt_discreteCost_of_hasDerivAt`,
  `hasDerivAt_discreteCost_eq_gradientAccumulation`,
  `hasDerivAt_coord_discreteCost_eq_gradientAccumulation`,
  `hasDerivAt_discreteCostWithParam_eq_add_gradientAccumulation`: before-cancellation sensitivity
  identity and exact discrete adjoint gradient theorems (1D slice, coordinate partial derivative,
  and explicit parameter dependence).
* `forwardStepRollout`, `adjointStepRollout`, `hasDerivAt_matrix_inv`,
  `hasDerivAt_forwardStepRollout`, `hasDerivAt_rolloutDiscreteCost_eq_gradientAccumulation`,
  `hermiteForwardRollout`, `hermiteAdjointRollout`,
  `hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation`: unique implicit forward/adjoint rollouts,
  automatic differentiability without trajectory-derivative assumptions, and Hermite Runge–Kutta
  specialization.
* `colDotProductCLM`, `gateDiscreteCost`, `gateForwardRollout`, `gateAdjointRollout`,
  `hasDerivAt_gateDiscreteCost_eq_sum_gradientAccumulation`, `realColsToComplexMatrix`,
  `traceFidelityGrad`, `traceInfidelityGrad`, `generalizedInfidelityGrad`, `guardStageSingleGrad`,
  `guardStageGrad`: multi-column gate-design discrete adjoint and exact `HasFDerivAt` gradients for
  `traceInfidelity`, `generalizedInfidelity`, and column-decoupled guard-penalty stages.

## Source correspondence
Corresponds to Section 3.4 Part I (lines 473–655) of
`arXiv:2505.09857` (`revised_manuscript.tex`):
* Eqs. (19)–(23): `dotProductCLM`, `IsForwardStepTrajectory`, `discreteCost`,
  `discreteCostWithParam`, `hasDerivAt_discreteCostWithParam_direct`, `discreteLagrangian`,
  `discreteLagrangian_eq_terminal_add_sum`, `discreteLagrangian_eq_discreteCost`,
  `hasDerivAt_discreteLagrangian`.
* Theorem 1, Eqs. (24)–(27): `IsAdjointStepTrajectory`,
  `isAdjointStepTrajectory_last`, `isAdjointStepTrajectory_of_lt`, `gradientAccumulation`,
  `discrete_adjoint_before_cancellation`, `sum_dotProduct_eq_gradientAccumulation`,
  `hasDerivAt_discreteCost_of_hasDerivAt`, `hasDerivAt_discreteCost_eq_gradientAccumulation`,
  `hasDerivAt_coord_discreteCost_eq_gradientAccumulation`,
  `hasDerivAt_discreteCostWithParam_eq_add_gradientAccumulation`.
* Algorithm 2 (forward evolution, adjoint evolution, and gradient accumulation):
  `forwardStepRollout`, `isForwardStepTrajectory_iff_eq_forwardStepRollout`,
  `existsUnique_isForwardStepTrajectory`, `adjointStepRollout`,
  `isAdjointStepTrajectory_iff_eq_adjointStepRollout`, `existsUnique_isAdjointStepTrajectory`,
  `hasDerivAt_matrix_inv`, `hasDerivAt_forwardStepRollout`,
  `hasDerivAt_rolloutDiscreteCost_eq_gradientAccumulation`, `hermiteForwardRollout`,
  `hermiteAdjointRollout`, `hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation`.
* Remark 2 (lines 652–654, gate-design extension, terminal infidelity coupling, and stagewise guard
  decoupling): `colDotProductCLM`, `gateDiscreteCost`, `gateForwardRollout`, `gateAdjointRollout`,
  `hasDerivAt_gateDiscreteCost_eq_sum_gradientAccumulation`,
  `hasDerivAt_gateRolloutCost_eq_sum_gradientAccumulation`, `realColsToComplexMatrix`,
  `traceFidelityGrad`, `hasFDerivAt_traceFidelity_realCols`, `traceInfidelityGrad`,
  `hasFDerivAt_traceInfidelity_realCols`, `generalizedInfidelityGrad`,
  `hasFDerivAt_generalizedInfidelity_realCols`, `guardStageSingleGrad`, `guardStageGrad`,
  `re_frobInner_guard_realCols_eq_sum`, `hasFDerivAt_guardStageSingle`,
  `hasFDerivAt_guardStage_realCols`.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_09857

/-! ### 1. Discrete Objective, Forward Constraint, Lagrangian, and Adjoint Equations -/
section DiscreteLagrangianAndAdjoint

/-- Continuous linear functional `v ↦ v ⬝ᵥ g` on `α → ℝ` representing the Euclidean gradient
row vector `gᵀ`. -/
def dotProductCLM {α : Type*} [Fintype α] (g : α → ℝ) : (α → ℝ) →L[ℝ] ℝ where
  toFun v := v ⬝ᵥ g
  map_add' u v := add_dotProduct u v g
  map_smul' r v := by simp [smul_dotProduct]
  cont := continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const

/-- Definitional expansion of `dotProductCLM` on a vector `v`. -/
theorem dotProductCLM_def {α : Type*} [Fintype α] (g v : α → ℝ) :
    dotProductCLM g v = v ⬝ᵥ g := by rfl
@[simp, grind =] theorem dotProductCLM_apply {α : Type*} [Fintype α] (g v : α → ℝ) :
    dotProductCLM g v = v ⬝ᵥ g := by rfl
@[simp] theorem dotProductCLM_zero {α : Type*} [Fintype α] :
    dotProductCLM (0 : α → ℝ) = 0 := by ext v; simp
/-- Additivity of `dotProductCLM` in the gradient vector. -/
theorem dotProductCLM_add {α : Type*} [Fintype α] (g₁ g₂ : α → ℝ) :
    dotProductCLM (g₁ + g₂) = dotProductCLM g₁ + dotProductCLM g₂ := by
  ext v; simp [dotProduct_add]
/-- Subtraction compatibility of `dotProductCLM` in the gradient vector. -/
theorem dotProductCLM_sub {α : Type*} [Fintype α] (g₁ g₂ : α → ℝ) :
    dotProductCLM (g₁ - g₂) = dotProductCLM g₁ - dotProductCLM g₂ := by
  ext v; simp [dotProduct_sub]
/-- Negation compatibility of `dotProductCLM` in the gradient vector. -/
theorem dotProductCLM_neg {α : Type*} [Fintype α] (g : α → ℝ) :
    dotProductCLM (-g) = -dotProductCLM g := by ext v; simp
/-- Scalar multiplication compatibility of `dotProductCLM` in the gradient vector. -/
theorem dotProductCLM_smul {α : Type*} [Fintype α] (c : ℝ) (g : α → ℝ) :
    dotProductCLM (c • g) = c • dotProductCLM g := by ext v; simp [dotProduct_smul]

/-- Forward one-step trajectory constraint: initial condition `w 0 = w₀` and implicit-explicit
recurrence `w_{n+1} - L_{n+1,q} w_{n+1} = w_n + R_{n,p} w_n` for `n = 0, ..., N_T - 1`, where
`L n` represents `L_{n+1,q}` and `R n` represents `R_{n,p}`. -/
def IsForwardStepTrajectory {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) (w : Fin (N_T + 1) → (α → ℝ)) : Prop :=
  w 0 = w₀ ∧ ∀ n : Fin N_T, w n.succ - L n *ᵥ w n.succ = w n.castSucc + R n *ᵥ w n.castSucc
/-- Definitional expansion of `IsForwardStepTrajectory`. -/
theorem isForwardStepTrajectory_def {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) (w : Fin (N_T + 1) → (α → ℝ)) :
    IsForwardStepTrajectory N_T L R w₀ w =
      (w 0 = w₀ ∧ ∀ n : Fin N_T,
        w n.succ - L n *ᵥ w n.succ = w n.castSucc + R n *ᵥ w n.castSucc) := by rfl
@[grind =] theorem isForwardStepTrajectory_iff {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) (w : Fin (N_T + 1) → (α → ℝ)) :
    IsForwardStepTrajectory N_T L R w₀ w ↔
      w 0 = w₀ ∧ ∀ n : Fin N_T,
        w n.succ - L n *ᵥ w n.succ = w n.castSucc + R n *ᵥ w n.castSucc := by exact Iff.rfl
/-- Initial-state projection of `IsForwardStepTrajectory`. -/
theorem IsForwardStepTrajectory.init {α : Type*} [Fintype α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → (α → ℝ)}
    (hw : IsForwardStepTrajectory N_T L R w₀ w) : w 0 = w₀ := hw.1
/-- Stepwise recurrence projection of `IsForwardStepTrajectory`. -/
theorem IsForwardStepTrajectory.step {α : Type*} [Fintype α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → (α → ℝ)}
    (hw : IsForwardStepTrajectory N_T L R w₀ w) (n : Fin N_T) :
    w n.succ - L n *ᵥ w n.succ = w n.castSucc + R n *ᵥ w n.castSucc := hw.2 n
/-- Matrix-factored step identity `(1 - L n) *ᵥ w n.succ = (1 + R n) *ᵥ w n.castSucc` along a
forward trajectory. -/
theorem IsForwardStepTrajectory.one_sub_mulVec {α : Type*} [Fintype α] [DecidableEq α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → (α → ℝ)}
    (hw : IsForwardStepTrajectory N_T L R w₀ w) (n : Fin N_T) :
    (1 - L n) *ᵥ w n.succ = (1 + R n) *ᵥ w n.castSucc := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hw.step n]

/-- Discrete objective functional `J = ∑_{n=0}^{N_T} j_n(w_n)` depending on control parameters
implicitly through the discrete state trajectory `w`. -/
def discreteCost {α : Type*} (N_T : ℕ) (j : Fin (N_T + 1) → (α → ℝ) → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) : ℝ :=
  ∑ n : Fin (N_T + 1), j n (w n)
/-- Definitional expansion of `discreteCost`. -/
theorem discreteCost_def {α : Type*} (N_T : ℕ) (j : Fin (N_T + 1) → (α → ℝ) → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) :
    discreteCost N_T j w = ∑ n : Fin (N_T + 1), j n (w n) := by rfl

/-- Discrete objective functional `J(θ) = ∑_{n=0}^{N_T} j_n(w_n, θ)` with explicit parameter
dependence. -/
def discreteCostWithParam {α P : Type*} (N_T : ℕ) (j : Fin (N_T + 1) → (α → ℝ) → P → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (θ : P) : ℝ :=
  ∑ n : Fin (N_T + 1), j n (w n) θ
/-- Definitional expansion of `discreteCostWithParam`. -/
theorem discreteCostWithParam_def {α P : Type*} (N_T : ℕ) (j : Fin (N_T + 1) → (α → ℝ) → P → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (θ : P) :
    discreteCostWithParam N_T j w θ = ∑ n : Fin (N_T + 1), j n (w n) θ := by rfl
/-- When stage objectives ignore `θ`, `discreteCostWithParam` reduces to `discreteCost`. -/
theorem discreteCostWithParam_const {α P : Type*} (N_T : ℕ)
    (j : Fin (N_T + 1) → (α → ℝ) → ℝ) (w : Fin (N_T + 1) → (α → ℝ)) (θ : P) :
    discreteCostWithParam N_T (fun n x _ ↦ j n x) w θ = discreteCost N_T j w := by rfl

/-- Direct sensitivity expansion of `discreteCostWithParam` along a parameter curve `θ : ℝ → P`,
decomposing `dJ/ds` into explicit stagewise parameter derivatives and state-sensitivity inner
products. -/
theorem hasDerivAt_discreteCostWithParam_direct {α P : Type*} [Fintype α] (N_T : ℕ)
    {j : Fin (N_T + 1) → (α → ℝ) → P → ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw : Fin (N_T + 1) → (α → ℝ)} {θ : ℝ → P} {dj_param : Fin (N_T + 1) → ℝ}
    {grad_j : Fin (N_T + 1) → (α → ℝ)} {s₀ : ℝ}
    (hj : ∀ m : Fin (N_T + 1),
      HasDerivAt (fun s ↦ j m (w m s) (θ s)) (dj_param m + dw m ⬝ᵥ grad_j m) s₀) :
    HasDerivAt (fun s ↦ discreteCostWithParam N_T j (fun m ↦ w m s) (θ s))
      (∑ m : Fin (N_T + 1), (dj_param m + dw m ⬝ᵥ grad_j m)) s₀ := by
  unfold discreteCostWithParam; exact HasDerivAt.fun_sum fun m _ ↦ hj m

/-- Discrete Lagrangian functional augmenting `discreteCost` with Lagrange multipliers `lam n`
(representing `λ_{n+1}` for `n = 0, ..., N_T - 1`) paired against the forward step residuals. -/
def discreteLagrangian {α : Type*} [Fintype α] (N_T : ℕ)
    (j : Fin (N_T + 1) → (α → ℝ) → ℝ) (L R : Fin N_T → Matrix α α ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) : ℝ :=
  discreteCost N_T j w +
    ∑ n : Fin N_T, (w n.succ - L n *ᵥ w n.succ - w n.castSucc - R n *ᵥ w n.castSucc) ⬝ᵥ lam n
/-- Definitional expansion of `discreteLagrangian`. -/
theorem discreteLagrangian_def {α : Type*} [Fintype α] (N_T : ℕ)
    (j : Fin (N_T + 1) → (α → ℝ) → ℝ) (L R : Fin N_T → Matrix α α ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    discreteLagrangian N_T j L R w lam = discreteCost N_T j w +
      ∑ n : Fin N_T,
        (w n.succ - L n *ᵥ w n.succ - w n.castSucc - R n *ᵥ w n.castSucc) ⬝ᵥ lam n := by rfl
/-- Terminal-stage splitting of `discreteLagrangian`. -/
theorem discreteLagrangian_eq_terminal_add_sum {α : Type*} [Fintype α] (N_T : ℕ)
    (j : Fin (N_T + 1) → (α → ℝ) → ℝ) (L R : Fin N_T → Matrix α α ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    discreteLagrangian N_T j L R w lam =
      j (Fin.last N_T) (w (Fin.last N_T)) +
        ∑ n : Fin N_T, (j n.castSucc (w n.castSucc) +
          (w n.succ - L n *ᵥ w n.succ - w n.castSucc - R n *ᵥ w n.castSucc) ⬝ᵥ lam n) := by
  rw [discreteLagrangian_def, discreteCost_def, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring
/-- Along any trajectory satisfying `IsForwardStepTrajectory N_T L R w₀ w`, the discrete Lagrangian
equals `discreteCost N_T j w` for every multiplier sequence `lam`. -/
theorem discreteLagrangian_eq_discreteCost {α : Type*} [Fintype α] {N_T : ℕ}
    (j : Fin (N_T + 1) → (α → ℝ) → ℝ) {L R : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ}
    {w : Fin (N_T + 1) → (α → ℝ)} (hw : IsForwardStepTrajectory N_T L R w₀ w)
    (lam : Fin N_T → (α → ℝ)) :
    discreteLagrangian N_T j L R w lam = discreteCost N_T j w := by
  rw [discreteLagrangian_def, Finset.sum_eq_zero, add_zero]
  intro n _
  have hres : w n.succ - L n *ᵥ w n.succ - w n.castSucc - R n *ᵥ w n.castSucc = 0 := by
    rw [hw.step n]; abel
  rw [hres, zero_dotProduct]

/-- Backward discrete adjoint trajectory, where `lam n` represents `λ_{n+1}` for
`n = 0, ..., N_T - 1`: at the terminal step `n.val + 1 = N_T`,
`λ_{N_T} - L_{N_T,q}ᵀ λ_{N_T} = -∇j_{N_T}`, and for `n.val + 1 < N_T`
(`m = n.val + 1 ∈ {1, ..., N_T - 1}`),
`λ_m - L_{m,q}ᵀ λ_m = λ_{m+1} + R_{m,p}ᵀ λ_{m+1} - ∇j_m`. -/
def IsAdjointStepTrajectory {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ))
    (lam : Fin N_T → (α → ℝ)) : Prop :=
  ∀ n : Fin N_T,
    if h : n.val + 1 < N_T then
      lam n - (L n)ᵀ *ᵥ lam n =
        lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩ - grad_j n.succ
    else
      lam n - (L n)ᵀ *ᵥ lam n = -grad_j n.succ
/-- Definitional expansion of `IsAdjointStepTrajectory`. -/
theorem isAdjointStepTrajectory_def {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ))
    (lam : Fin N_T → (α → ℝ)) :
    IsAdjointStepTrajectory N_T L R grad_j lam = ∀ n : Fin N_T,
      if h : n.val + 1 < N_T then
        lam n - (L n)ᵀ *ᵥ lam n =
          lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩ - grad_j n.succ
      else
        lam n - (L n)ᵀ *ᵥ lam n = -grad_j n.succ := by rfl
@[grind =] theorem isAdjointStepTrajectory_iff {α : Type*} [Fintype α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ))
    (lam : Fin N_T → (α → ℝ)) :
    IsAdjointStepTrajectory N_T L R grad_j lam ↔ ∀ n : Fin N_T,
      if h : n.val + 1 < N_T then
        lam n - (L n)ᵀ *ᵥ lam n =
          lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩ - grad_j n.succ
      else
        lam n - (L n)ᵀ *ᵥ lam n = -grad_j n.succ := by exact Iff.rfl
/-- Interior backward adjoint step equation at `n : Fin N_T` with `n.val + 1 < N_T`. -/
theorem isAdjointStepTrajectory_of_lt {α : Type*} [Fintype α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {grad_j : Fin (N_T + 1) → (α → ℝ)}
    {lam : Fin N_T → (α → ℝ)} (hlam : IsAdjointStepTrajectory N_T L R grad_j lam)
    {n : Fin N_T} (hn : n.val + 1 < N_T) :
    lam n - (L n)ᵀ *ᵥ lam n =
      lam ⟨n.val + 1, hn⟩ + (R ⟨n.val + 1, hn⟩)ᵀ *ᵥ lam ⟨n.val + 1, hn⟩ - grad_j n.succ := by
  simpa [hn] using hlam n
/-- Terminal adjoint step condition at `n : Fin N_T` with `n.val + 1 = N_T`. -/
theorem isAdjointStepTrajectory_of_val_succ_eq {α : Type*} [Fintype α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {grad_j : Fin (N_T + 1) → (α → ℝ)}
    {lam : Fin N_T → (α → ℝ)} (hlam : IsAdjointStepTrajectory N_T L R grad_j lam)
    {n : Fin N_T} (hn : n.val + 1 = N_T) :
    lam n - (L n)ᵀ *ᵥ lam n = -grad_j (Fin.last N_T) := by
  have hnot : ¬ (n.val + 1 < N_T) := by omega
  have hlast : n.succ = Fin.last N_T := Fin.ext (by simp [hn])
  simpa [hnot, hlast] using hlam n
/-- Terminal adjoint step condition at `Fin.last m` on `m + 1` timesteps. -/
theorem isAdjointStepTrajectory_last {α : Type*} [Fintype α] {m : ℕ}
    {L R : Fin (m + 1) → Matrix α α ℝ} {grad_j : Fin (m + 2) → (α → ℝ)}
    {lam : Fin (m + 1) → (α → ℝ)} (hlam : IsAdjointStepTrajectory (m + 1) L R grad_j lam) :
    lam (Fin.last m) - (L (Fin.last m))ᵀ *ᵥ lam (Fin.last m) = -grad_j (Fin.last (m + 1)) :=
  isAdjointStepTrajectory_of_val_succ_eq hlam (by simp)

/-- Discrete adjoint gradient accumulation functional
`-∑_{n=0}^{N_T - 1} ⟨(∂L_{n+1,q}/∂θ_k) w_{n+1} + (∂R_{n,p}/∂θ_k) w_n, λ_{n+1}⟩`. -/
def gradientAccumulation {α : Type*} [Fintype α] (N_T : ℕ)
    (dL dR : Fin N_T → Matrix α α ℝ) (w : Fin (N_T + 1) → (α → ℝ))
    (lam : Fin N_T → (α → ℝ)) : ℝ :=
  -∑ n : Fin N_T, (dL n *ᵥ w n.succ + dR n *ᵥ w n.castSucc) ⬝ᵥ lam n
/-- Definitional expansion of `gradientAccumulation`. -/
theorem gradientAccumulation_def {α : Type*} [Fintype α] (N_T : ℕ)
    (dL dR : Fin N_T → Matrix α α ℝ) (w : Fin (N_T + 1) → (α → ℝ))
    (lam : Fin N_T → (α → ℝ)) :
    gradientAccumulation N_T dL dR w lam =
      -∑ n : Fin N_T, (dL n *ᵥ w n.succ + dR n *ᵥ w n.castSucc) ⬝ᵥ lam n := by rfl
@[simp] theorem gradientAccumulation_zero_steps {α : Type*} [Fintype α]
    (dL dR : Fin 0 → Matrix α α ℝ) (w : Fin 1 → (α → ℝ)) (lam : Fin 0 → (α → ℝ)) :
    gradientAccumulation 0 dL dR w lam = 0 := by simp [gradientAccumulation_def]
@[simp] theorem gradientAccumulation_zero_deriv {α : Type*} [Fintype α] (N_T : ℕ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    gradientAccumulation N_T 0 0 w lam = 0 := by simp [gradientAccumulation_def]
end DiscreteLagrangianAndAdjoint

/-! ### 2. Before-Cancellation Summation-by-Parts Identity and Discrete Adjoint Theorem -/
section DiscreteAdjointTheorem
private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (x y : α → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
private lemma sum_castSucc_dotProduct_eq_sum_succ {α : Type*} [Fintype α] (N_T : ℕ)
    {dw : Fin (N_T + 1) → (α → ℝ)} (hdw0 : dw 0 = 0) (f : Fin N_T → (α → ℝ)) :
    ∑ n : Fin N_T, dw n.castSucc ⬝ᵥ f n =
      ∑ k : Fin N_T, dw k.succ ⬝ᵥ (if h : k.val + 1 < N_T then f ⟨k.val + 1, h⟩ else 0) := by
  rcases N_T with _ | m
  · simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : dw (0 : Fin (m + 1)).castSucc ⬝ᵥ f 0 = 0 := by
      rw [Fin.castSucc_zero, hdw0, zero_dotProduct]
    have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
    rw [h0, zero_add]
    simp only [hlast, ↓reduceDIte, dotProduct_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
    have hidx : (⟨j.castSucc.val + 1, hj⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp)
    have hcast : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
    rw [dite_eq_left_of_eq_true (eq_true hj), hidx, hcast]
/-- Exact algebraic summation-by-parts identity before adjoint cancellation: when `dw 0 = 0` and
`dw` satisfies the differentiated forward constraint at every timestep, the objective sensitivity
sum rewrites into adjoint-residual inner products paired with `dw_{n+1}` plus
`gradientAccumulation`. -/
theorem discrete_adjoint_before_cancellation {α : Type*} [Fintype α] (N_T : ℕ)
    (L R dL dR : Fin N_T → Matrix α α ℝ) (w dw : Fin (N_T + 1) → (α → ℝ))
    (grad_j : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ))
    (hdw0 : dw 0 = 0)
    (hdw_step : ∀ n : Fin N_T,
      dw n.succ - L n *ᵥ dw n.succ - dw n.castSucc - R n *ᵥ dw n.castSucc -
        dL n *ᵥ w n.succ - dR n *ᵥ w n.castSucc = 0) :
    ∑ m : Fin (N_T + 1), dw m ⬝ᵥ grad_j m =
      (∑ n : Fin N_T, dw n.succ ⬝ᵥ
        (grad_j n.succ + lam n - (L n)ᵀ *ᵥ lam n -
          if h : n.val + 1 < N_T then
            lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩
          else 0)) +
      gradientAccumulation N_T dL dR w lam := by
  have hzero_sum : ∑ n : Fin N_T,
      (dw n.succ - L n *ᵥ dw n.succ - dw n.castSucc - R n *ᵥ dw n.castSucc -
        dL n *ᵥ w n.succ - dR n *ᵥ w n.castSucc) ⬝ᵥ lam n = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hdw_step n, zero_dotProduct]
  have hexpand : ∀ n : Fin N_T,
      (dw n.succ - L n *ᵥ dw n.succ - dw n.castSucc - R n *ᵥ dw n.castSucc -
        dL n *ᵥ w n.succ - dR n *ᵥ w n.castSucc) ⬝ᵥ lam n =
      dw n.succ ⬝ᵥ (lam n - (L n)ᵀ *ᵥ lam n) -
        dw n.castSucc ⬝ᵥ (lam n + (R n)ᵀ *ᵥ lam n) -
        (dL n *ᵥ w n.succ + dR n *ᵥ w n.castSucc) ⬝ᵥ lam n := fun n ↦ by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, add_dotProduct,
      mulVec_dotProduct_eq_dotProduct_transpose_mulVec]
    ring
  simp_rw [hexpand] at hzero_sum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_castSucc_dotProduct_eq_sum_succ N_T hdw0 (fun n ↦ lam n + (R n)ᵀ *ᵥ lam n)] at hzero_sum
  have hcost : ∑ m : Fin (N_T + 1), dw m ⬝ᵥ grad_j m =
      ∑ n : Fin N_T, dw n.succ ⬝ᵥ grad_j n.succ := by
    rw [Fin.sum_univ_succ, hdw0, zero_dotProduct, zero_add]
  have hcomb : ∑ n : Fin N_T, dw n.succ ⬝ᵥ
      (grad_j n.succ + lam n - (L n)ᵀ *ᵥ lam n -
        if h : n.val + 1 < N_T then
          lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩
        else 0) =
      (∑ n : Fin N_T, dw n.succ ⬝ᵥ grad_j n.succ) +
        (∑ n : Fin N_T, dw n.succ ⬝ᵥ (lam n - (L n)ᵀ *ᵥ lam n)) -
        ∑ n : Fin N_T, dw n.succ ⬝ᵥ
          (if h : n.val + 1 < N_T then
            lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩
          else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [dotProduct_sub, dotProduct_add]; ring
  rw [hcost, hcomb, gradientAccumulation_def]
  linarith
/-- Pointwise vanishing of the before-cancellation sensitivity multiplier when `lam` satisfies
`IsAdjointStepTrajectory`. -/
theorem IsAdjointStepTrajectory.cancel_residual {α : Type*} [Fintype α] {N_T : ℕ}
    {L R : Fin N_T → Matrix α α ℝ} {grad_j : Fin (N_T + 1) → (α → ℝ)}
    {lam : Fin N_T → (α → ℝ)} (hlam : IsAdjointStepTrajectory N_T L R grad_j lam)
    (n : Fin N_T) :
    grad_j n.succ + lam n - (L n)ᵀ *ᵥ lam n -
      (if h : n.val + 1 < N_T then
        lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩
      else 0) = 0 := by
  have hn := hlam n
  split_ifs at hn ⊢ with h <;> ext a <;> have ha := congr_fun hn a <;> dsimp at ha ⊢ <;> linarith
/-- Algebraic cancellation corollary: when `dw 0 = 0`, `dw` satisfies the differentiated forward
constraint, and `lam` satisfies `IsAdjointStepTrajectory`, `∑ m, dw m ⬝ᵥ grad_j m` equals
`gradientAccumulation N_T dL dR w lam`. -/
theorem sum_dotProduct_eq_gradientAccumulation {α : Type*} [Fintype α] (N_T : ℕ)
    {L R dL dR : Fin N_T → Matrix α α ℝ} {w dw : Fin (N_T + 1) → (α → ℝ)}
    {grad_j : Fin (N_T + 1) → (α → ℝ)} {lam : Fin N_T → (α → ℝ)}
    (hdw0 : dw 0 = 0)
    (hdw_step : ∀ n : Fin N_T,
      dw n.succ - L n *ᵥ dw n.succ - dw n.castSucc - R n *ᵥ dw n.castSucc -
        dL n *ᵥ w n.succ - dR n *ᵥ w n.castSucc = 0)
    (hlam : IsAdjointStepTrajectory N_T L R grad_j lam) :
    ∑ m : Fin (N_T + 1), dw m ⬝ᵥ grad_j m = gradientAccumulation N_T dL dR w lam := by
  rw [discrete_adjoint_before_cancellation N_T L R dL dR w dw grad_j lam hdw0 hdw_step]
  have h0 : ∑ n : Fin N_T, dw n.succ ⬝ᵥ
      (grad_j n.succ + lam n - (L n)ᵀ *ᵥ lam n -
        if h : n.val + 1 < N_T then
          lam ⟨n.val + 1, h⟩ + (R ⟨n.val + 1, h⟩)ᵀ *ᵥ lam ⟨n.val + 1, h⟩
        else 0) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hlam.cancel_residual n, dotProduct_zero]
  rw [h0, zero_add]

private def realMatrixProjCLM (α β : Type*) (a : α) (b : β) : Matrix α β ℝ →L[ℝ] ℝ where
  toFun M := M a b
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := continuous_id.matrix_elem a b
private def realMatrixOfCLM (α β : Type*) : (α → β → ℝ) →L[ℝ] Matrix α β ℝ where
  toFun := Matrix.of
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  cont := continuous_id.matrixOf
/-- Entrywise characterization of `HasDerivAt` for real matrices under the Frobenius norm. -/
theorem hasDerivAt_realMatrix_iff {α β : Type*} [Finite α] [Finite β]
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {s₀ : ℝ} :
    HasDerivAt M M' s₀ ↔ ∀ a b, HasDerivAt (fun s ↦ M s a b) (M' a b) s₀ := by
  cases nonempty_fintype α; cases nonempty_fintype β
  exact ⟨fun h a b ↦ (realMatrixProjCLM α β a b).hasFDerivAt.comp_hasDerivAt s₀ h,
    fun h ↦ (realMatrixOfCLM α β).hasFDerivAt.comp_hasDerivAt s₀
      (hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ h a b)⟩
/-- Product rule for matrix-vector multiplication `s ↦ M s *ᵥ v s`. -/
theorem hasDerivAt_mulVec {α β : Type*} [Finite α] [Fintype β]
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {v : ℝ → (β → ℝ)} {v' : β → ℝ} {s₀ : ℝ}
    (hM : HasDerivAt M M' s₀) (hv : HasDerivAt v v' s₀) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v s₀ + M s₀ *ᵥ v') s₀ := by
  have hMe := hasDerivAt_realMatrix_iff.mp hM
  have hve := hasDerivAt_pi.mp hv
  rw [hasDerivAt_pi]; intro a
  have hsum : HasDerivAt (fun s ↦ ∑ b : β, M s a b * v s b)
      (∑ b : β, (M' a b * v s₀ b + M s₀ a b * v' b)) s₀ :=
    HasDerivAt.fun_sum fun b _ ↦ (hMe a b).mul (hve b)
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum
/-- Differentiated Lagrangian formula along any smooth family of trajectories with `s`-independent
multipliers `lam`. -/
theorem hasDerivAt_discreteLagrangian {α : Type*} [Fintype α] (N_T : ℕ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} {L R : Fin N_T → ℝ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw : Fin (N_T + 1) → (α → ℝ)} {dj : Fin (N_T + 1) → ℝ}
    (lam : Fin N_T → (α → ℝ)) {s₀ : ℝ}
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasDerivAt (fun s ↦ j m (w m s)) (dj m) s₀) :
    HasDerivAt
      (fun s ↦ discreteLagrangian N_T j (fun n ↦ L n s) (fun n ↦ R n s) (fun m ↦ w m s) lam)
      ((∑ m : Fin (N_T + 1), dj m) + ∑ n : Fin N_T,
        (dw n.succ - (dL n *ᵥ w n.succ s₀ + L n s₀ *ᵥ dw n.succ) -
          dw n.castSucc - (dR n *ᵥ w n.castSucc s₀ + R n s₀ *ᵥ dw n.castSucc)) ⬝ᵥ lam n) s₀ := by
  unfold discreteLagrangian discreteCost
  refine (HasDerivAt.fun_sum fun m _ ↦ hj m).add (HasDerivAt.fun_sum fun n _ ↦ ?_)
  have hres := (((hw n.succ).sub (hasDerivAt_mulVec (hL n) (hw n.succ))).sub (hw n.castSucc)).sub
    (hasDerivAt_mulVec (hR n) (hw n.castSucc))
  exact (dotProductCLM (lam n)).hasFDerivAt.comp_hasDerivAt s₀ hres

private lemma deriv_forwardConstraint_of_eventually {α : Type*} [Fintype α] (N_T : ℕ)
    {L R : Fin N_T → ℝ → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ}
    {w : Fin (N_T + 1) → ℝ → (α → ℝ)} {dw : Fin (N_T + 1) → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ᶠ s in nhds s₀,
      IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ (fun m ↦ w m s))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀) :
    dw 0 = 0 ∧ ∀ n : Fin N_T,
      dw n.succ - L n s₀ *ᵥ dw n.succ - dw n.castSucc - R n s₀ *ᵥ dw n.castSucc -
        dL n *ᵥ w n.succ s₀ - dR n *ᵥ w n.castSucc s₀ = 0 := by
  refine ⟨?_, fun n ↦ ?_⟩
  · have h0_ev : w 0 =ᶠ[nhds s₀] fun _ ↦ w₀ := hfw.mono fun _ hs ↦ hs.1
    exact (hw 0).unique ((hasDerivAt_const s₀ w₀).congr_of_eventuallyEq h0_ev)
  · have hstep_ev : (fun s ↦ w n.succ s - L n s *ᵥ w n.succ s) =ᶠ[nhds s₀]
        fun s ↦ w n.castSucc s + R n s *ᵥ w n.castSucc s :=
      hfw.mono fun _ hs ↦ hs.2 n
    have hlhs : HasDerivAt (fun s ↦ w n.succ s - L n s *ᵥ w n.succ s)
        (dw n.succ - (dL n *ᵥ w n.succ s₀ + L n s₀ *ᵥ dw n.succ)) s₀ :=
      (hw n.succ).sub (hasDerivAt_mulVec (hL n) (hw n.succ))
    have hrhs : HasDerivAt (fun s ↦ w n.castSucc s + R n s *ᵥ w n.castSucc s)
        (dw n.castSucc + (dR n *ᵥ w n.castSucc s₀ + R n s₀ *ᵥ dw n.castSucc)) s₀ :=
      (hw n.castSucc).add (hasDerivAt_mulVec (hR n) (hw n.castSucc))
    have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hstep_ev)
    ext a; have ha := congr_fun heq a; dsimp at ha ⊢; linarith

/-- Local chain-rule form of the discrete adjoint gradient theorem: if `IsForwardStepTrajectory`
holds on a neighborhood of `s₀`, then `s ↦ discreteCost N_T j (fun m ↦ w m s)` has derivative
`gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam` at `s₀`. -/
theorem hasDerivAt_discreteCost_of_eventually {α : Type*} [Fintype α] (N_T : ℕ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} {L R : Fin N_T → ℝ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw grad_j : Fin (N_T + 1) → (α → ℝ)} {lam : Fin N_T → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ᶠ s in nhds s₀,
      IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ (fun m ↦ w m s))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasDerivAt (fun s ↦ j m (w m s)) (dw m ⬝ᵥ grad_j m) s₀)
    (hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j lam) :
    HasDerivAt (fun s ↦ discreteCost N_T j (fun m ↦ w m s))
      (gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam) s₀ := by
  obtain ⟨hdw0, hdw_step⟩ := deriv_forwardConstraint_of_eventually N_T hfw hL hR hw
  have hsum : HasDerivAt (fun s ↦ discreteCost N_T j (fun m ↦ w m s))
      (∑ m : Fin (N_T + 1), dw m ⬝ᵥ grad_j m) s₀ := by
    unfold discreteCost; exact HasDerivAt.fun_sum fun m _ ↦ hj m
  have heq := sum_dotProduct_eq_gradientAccumulation N_T (dL := dL) (dR := dR)
    (w := fun m ↦ w m s₀) hdw0 hdw_step hlam
  rwa [heq] at hsum

/-- **Discrete Adjoint Gradient Theorem (Chain-Rule Form)**: for a 1D parameter slice `s : ℝ`
along which `w` satisfies `IsForwardStepTrajectory` from fixed initial state `w₀` and `lam`
satisfies `IsAdjointStepTrajectory` at `s₀`, the exact derivative of `discreteCost` at `s₀` equals
`gradientAccumulation`. -/
theorem hasDerivAt_discreteCost_of_hasDerivAt {α : Type*} [Fintype α] (N_T : ℕ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} {L R : Fin N_T → ℝ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw grad_j : Fin (N_T + 1) → (α → ℝ)} {lam : Fin N_T → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ s, IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ (fun m ↦ w m s))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasDerivAt (fun s ↦ j m (w m s)) (dw m ⬝ᵥ grad_j m) s₀)
    (hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j lam) :
    HasDerivAt (fun s ↦ discreteCost N_T j (fun m ↦ w m s))
      (gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam) s₀ :=
  hasDerivAt_discreteCost_of_eventually N_T (Filter.Eventually.of_forall hfw) hL hR hw hj hlam

/-- **Discrete Adjoint Gradient Theorem (Fréchet Trajectory Form)**: when each stage objective
`j m` has Fréchet derivative `dotProductCLM (grad_j m)` at `w m s₀` and `lam` satisfies
`IsAdjointStepTrajectory` at `s₀`, the derivative of `discreteCost` at `s₀` equals
`gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam`. -/
theorem hasDerivAt_discreteCost_eq_gradientAccumulation {α : Type*} [Fintype α] (N_T : ℕ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} {L R : Fin N_T → ℝ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw grad_j : Fin (N_T + 1) → (α → ℝ)} {lam : Fin N_T → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ s, IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ (fun m ↦ w m s))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m)) (w m s₀))
    (hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j lam) :
    HasDerivAt (fun s ↦ discreteCost N_T j (fun m ↦ w m s))
      (gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam) s₀ :=
  hasDerivAt_discreteCost_of_hasDerivAt N_T hfw hL hR hw
    (fun m ↦ (hj m).comp_hasDerivAt s₀ (hw m)) hlam

/-- **Coordinate Partial-Derivative Discrete Adjoint Theorem**: for a parameter vector `θ : P → ℝ`
and coordinate `k : P`, differentiating `discreteCost` along `s ↦ Function.update θ k s` at `θ k`
yields `gradientAccumulation` evaluated at `θ`. -/
theorem hasDerivAt_coord_discreteCost_eq_gradientAccumulation {α P : Type*} [Fintype α]
    [DecidableEq P] (N_T : ℕ) {j : Fin (N_T + 1) → (α → ℝ) → ℝ}
    {L R : Fin N_T → (P → ℝ) → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ}
    {w : Fin (N_T + 1) → (P → ℝ) → (α → ℝ)} {dw grad_j : Fin (N_T + 1) → (α → ℝ)}
    {lam : Fin N_T → (α → ℝ)} (θ : P → ℝ) (k : P)
    (hfw : ∀ θ', IsForwardStepTrajectory N_T (fun n ↦ L n θ') (fun n ↦ R n θ') w₀ (fun m ↦ w m θ'))
    (hL : ∀ n : Fin N_T, HasDerivAt (fun s ↦ L n (Function.update θ k s)) (dL n) (θ k))
    (hR : ∀ n : Fin N_T, HasDerivAt (fun s ↦ R n (Function.update θ k s)) (dR n) (θ k))
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (fun s ↦ w m (Function.update θ k s)) (dw m) (θ k))
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m)) (w m θ))
    (hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n θ) (fun n ↦ R n θ) grad_j lam) :
    HasDerivAt (fun s ↦ discreteCost N_T j (fun m ↦ w m (Function.update θ k s)))
      (gradientAccumulation N_T dL dR (fun m ↦ w m θ) lam) (θ k) := by
  have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  simpa only [hupd] using hasDerivAt_discreteCost_eq_gradientAccumulation N_T
    (fun s ↦ hfw (Function.update θ k s)) hL hR hw
    (fun m ↦ by rw [hupd]; exact hj m)
    (by rw [hupd]; exact hlam)

/-- Explicit-parameter discrete adjoint extension: when `j m` also depends explicitly on `θ s` with
stagewise partial parameter derivative `dj_param m`, `dJ/ds` equals `(∑ m, dj_param m)` plus
`gradientAccumulation`. -/
theorem hasDerivAt_discreteCostWithParam_eq_add_gradientAccumulation {α P : Type*} [Fintype α]
    (N_T : ℕ) {j : Fin (N_T + 1) → (α → ℝ) → P → ℝ} {L R : Fin N_T → ℝ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} {w₀ : α → ℝ} {w : Fin (N_T + 1) → ℝ → (α → ℝ)}
    {dw grad_j : Fin (N_T + 1) → (α → ℝ)} {θ : ℝ → P} {dj_param : Fin (N_T + 1) → ℝ}
    {lam : Fin N_T → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ᶠ s in nhds s₀,
      IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ (fun m ↦ w m s))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hw : ∀ m : Fin (N_T + 1), HasDerivAt (w m) (dw m) s₀)
    (hj : ∀ m : Fin (N_T + 1),
      HasDerivAt (fun s ↦ j m (w m s) (θ s)) (dj_param m + dw m ⬝ᵥ grad_j m) s₀)
    (hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j lam) :
    HasDerivAt (fun s ↦ discreteCostWithParam N_T j (fun m ↦ w m s) (θ s))
      ((∑ m : Fin (N_T + 1), dj_param m) +
        gradientAccumulation N_T dL dR (fun m ↦ w m s₀) lam) s₀ := by
  obtain ⟨hdw0, hdw_step⟩ := deriv_forwardConstraint_of_eventually N_T hfw hL hR hw
  have hdir := hasDerivAt_discreteCostWithParam_direct N_T hj
  have heq := sum_dotProduct_eq_gradientAccumulation N_T (dL := dL) (dR := dR)
    (w := fun m ↦ w m s₀) hdw0 hdw_step hlam
  rwa [Finset.sum_add_distrib, heq] at hdir
end DiscreteAdjointTheorem

/-! ### 3. Implicit Forward and Adjoint Rollouts and Automatic Trajectory Differentiability -/
section ImplicitRollout

/-- Canonical forward rollout trajectory solving `(1 - L n) *ᵥ w_{n+1} = (1 + R n) *ᵥ w_n`
sequentially from `w 0 = w₀`. -/
def forwardStepRollout {α : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) (m : Fin (N_T + 1)) : α → ℝ :=
  Nat.recOn m.val w₀ fun k wPrev ↦
    if hk : k < N_T then
      let n : Fin N_T := ⟨k, hk⟩
      (1 - L n)⁻¹ *ᵥ ((1 + R n) *ᵥ wPrev)
    else 0
@[simp, grind =] theorem forwardStepRollout_zero {α : Type*} [Fintype α] [DecidableEq α]
    (N_T : ℕ) (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) :
    forwardStepRollout N_T L R w₀ 0 = w₀ := by rfl
@[simp, grind =] theorem forwardStepRollout_succ {α : Type*} [Fintype α] [DecidableEq α]
    {N_T : ℕ} (L R : Fin N_T → Matrix α α ℝ) (w₀ : α → ℝ) (n : Fin N_T) :
    forwardStepRollout N_T L R w₀ n.succ =
      (1 - L n)⁻¹ *ᵥ ((1 + R n) *ᵥ forwardStepRollout N_T L R w₀ n.castSucc) := by
  change (if hk : n.val < N_T then
      (1 - L ⟨n.val, hk⟩)⁻¹ *ᵥ ((1 + R ⟨n.val, hk⟩) *ᵥ _) else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true n.isLt)]
  rfl
private lemma mulVec_nonsing_inv_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) (x y : α → ℝ) :
    M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
/-- Uniqueness and characterization of `forwardStepRollout`: when `1 - L n` is invertible at every
step, `w` satisfies `IsForwardStepTrajectory` iff `w = forwardStepRollout N_T L R w₀`. -/
theorem isForwardStepTrajectory_iff_eq_forwardStepRollout {α : Type*} [Fintype α] [DecidableEq α]
    (N_T : ℕ) {L R : Fin N_T → Matrix α α ℝ} (hL : ∀ n : Fin N_T, IsUnit (1 - L n))
    (w₀ : α → ℝ) (w : Fin (N_T + 1) → (α → ℝ)) :
    IsForwardStepTrajectory N_T L R w₀ w ↔ w = forwardStepRollout N_T L R w₀ := by
  refine ⟨fun hw ↦ funext fun m ↦ ?_, fun heq ↦ ?_⟩
  · induction m using Fin.induction with
    | zero => rw [hw.init, forwardStepRollout_zero]
    | succ n ih =>
      have hstep := hw.one_sub_mulVec n
      rw [mulVec_nonsing_inv_eq_iff (hL n), ih] at hstep
      rw [hstep, forwardStepRollout_succ]
  · subst heq
    refine ⟨forwardStepRollout_zero N_T L R w₀, fun n ↦ ?_⟩
    have hstep := forwardStepRollout_succ L R w₀ n
    rw [← mulVec_nonsing_inv_eq_iff (hL n)] at hstep
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hstep
    exact hstep
/-- When `1 - L n` is invertible at every step, there exists a unique forward trajectory satisfying
`IsForwardStepTrajectory`. -/
theorem existsUnique_isForwardStepTrajectory {α : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    {L R : Fin N_T → Matrix α α ℝ} (hL : ∀ n : Fin N_T, IsUnit (1 - L n)) (w₀ : α → ℝ) :
    ∃! w : Fin (N_T + 1) → (α → ℝ), IsForwardStepTrajectory N_T L R w₀ w :=
  ⟨forwardStepRollout N_T L R w₀,
    (isForwardStepTrajectory_iff_eq_forwardStepRollout N_T hL w₀ _).mpr rfl,
    fun _ hw ↦ (isForwardStepTrajectory_iff_eq_forwardStepRollout N_T hL w₀ _).mp hw⟩

/-- Canonical backward adjoint rollout solving `(1 - (L n)ᵀ) *ᵥ λ_{n+1} = rhs` backward from
`n = N_T - 1` down to `n = 0`. -/
def adjointStepRollout {α : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ)) (n : Fin N_T) : α → ℝ :=
  Nat.recOn (N_T - 1 - n.val)
    (if h : 0 < N_T then
      let idx : Fin N_T := ⟨N_T - 1, Nat.sub_lt h one_pos⟩
      (1 - (L idx)ᵀ)⁻¹ *ᵥ (-grad_j idx.succ)
    else 0)
    fun k lamNext ↦
      if h : k + 1 < N_T then
        let idx : Fin N_T := ⟨N_T - 1 - (k + 1), by omega⟩
        let nextIdx : Fin N_T := ⟨N_T - 1 - k, by omega⟩
        (1 - (L idx)ᵀ)⁻¹ *ᵥ (lamNext + (R nextIdx)ᵀ *ᵥ lamNext - grad_j idx.succ)
      else 0
private lemma adjointStepRollout_eq_of_val_succ_eq {α : Type*} [Fintype α] [DecidableEq α]
    {N_T : ℕ} (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ))
    {n : Fin N_T} (hn : n.val + 1 = N_T) :
    adjointStepRollout N_T L R grad_j n = (1 - (L n)ᵀ)⁻¹ *ᵥ (-grad_j n.succ) := by
  have hk : N_T - 1 - n.val = 0 := by omega
  have hpos : 0 < N_T := by omega
  have hidx : (⟨N_T - 1, Nat.sub_lt hpos one_pos⟩ : Fin N_T) = n := Fin.ext (by dsimp; omega)
  dsimp [adjointStepRollout]
  rw [hk]
  change (if h : 0 < N_T then
      let idx : Fin N_T := ⟨N_T - 1, Nat.sub_lt h one_pos⟩
      (1 - (L idx)ᵀ)⁻¹ *ᵥ (-grad_j idx.succ) else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  simp only [hidx]
private lemma adjointStepRollout_eq_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {N_T : ℕ} (L R : Fin N_T → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ))
    {n : Fin N_T} (hn : n.val + 1 < N_T) :
    adjointStepRollout N_T L R grad_j n =
      (1 - (L n)ᵀ)⁻¹ *ᵥ
        (adjointStepRollout N_T L R grad_j ⟨n.val + 1, hn⟩ +
          (R ⟨n.val + 1, hn⟩)ᵀ *ᵥ adjointStepRollout N_T L R grad_j ⟨n.val + 1, hn⟩ -
          grad_j n.succ) := by
  have hk : N_T - 1 - n.val = (N_T - 1 - (n.val + 1)) + 1 := by omega
  have hlt' : (N_T - 1 - (n.val + 1)) + 1 < N_T := by omega
  have hidx : (⟨N_T - 1 - ((N_T - 1 - (n.val + 1)) + 1), by omega⟩ : Fin N_T) = n :=
    Fin.ext (by dsimp; omega)
  have hnext : (⟨N_T - 1 - (N_T - 1 - (n.val + 1)), by omega⟩ : Fin N_T) = ⟨n.val + 1, hn⟩ :=
    Fin.ext (by dsimp; omega)
  dsimp [adjointStepRollout]
  rw [hk]
  change (if h : (N_T - 1 - (n.val + 1)) + 1 < N_T then _ else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hlt')]
  simp only [hidx, hnext]
  have hsucc : (⟨N_T - 1 - ((N_T - 1 - (n.val + 1)) + 1) + 1, by omega⟩ : Fin (N_T + 1)) =
      n.succ := Fin.ext (by dsimp; omega)
  rw [hsucc]
/-- Uniqueness and characterization of `adjointStepRollout`: when `1 - L n` is invertible at every
step, `lam` satisfies `IsAdjointStepTrajectory` iff `lam = adjointStepRollout N_T L R grad_j`. -/
theorem isAdjointStepTrajectory_iff_eq_adjointStepRollout {α : Type*} [Fintype α] [DecidableEq α]
    (N_T : ℕ) {L R : Fin N_T → Matrix α α ℝ} (hL : ∀ n : Fin N_T, IsUnit (1 - L n))
    (grad_j : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    IsAdjointStepTrajectory N_T L R grad_j lam ↔ lam = adjointStepRollout N_T L R grad_j := by
  have hLT : ∀ n : Fin N_T, IsUnit (1 - (L n)ᵀ) := fun n ↦ by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub]
    exact (Matrix.isUnit_transpose _).mpr (hL n)
  have hsub : ∀ (M : Matrix α α ℝ) (v : α → ℝ), (1 - M) *ᵥ v = v - M *ᵥ v := fun M v ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  refine ⟨fun hlam ↦ funext fun n ↦ ?_, fun heq ↦ ?_⟩
  · have hback : ∀ k (hk : k < N_T) (m : Fin N_T), N_T - 1 - m.val = k →
        lam m = adjointStepRollout N_T L R grad_j m := by
      intro k; induction k with
      | zero =>
        intro hk m hm
        have hm_eq : m.val + 1 = N_T := by omega
        have heq1 := isAdjointStepTrajectory_of_val_succ_eq hlam hm_eq
        have hlast : m.succ = Fin.last N_T := Fin.ext (by simp [hm_eq])
        rw [← hlast, ← hsub (L m)ᵀ (lam m), mulVec_nonsing_inv_eq_iff (hLT m)] at heq1
        rw [heq1, adjointStepRollout_eq_of_val_succ_eq L R grad_j hm_eq]
      | succ k ih =>
        intro hk m hm
        have hlt : m.val + 1 < N_T := by omega
        have hm1 : N_T - 1 - (⟨m.val + 1, hlt⟩ : Fin N_T).val = k := by dsimp; omega
        have ih1 := ih (by omega) ⟨m.val + 1, hlt⟩ hm1
        have heq1 := isAdjointStepTrajectory_of_lt hlam hlt
        rw [← hsub (L m)ᵀ (lam m), mulVec_nonsing_inv_eq_iff (hLT m), ih1] at heq1
        rw [heq1, adjointStepRollout_eq_of_lt L R grad_j hlt]
    exact hback (N_T - 1 - n.val) (by omega) n rfl
  · subst heq
    intro n
    by_cases hlt : n.val + 1 < N_T
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hroll := adjointStepRollout_eq_of_lt L R grad_j hlt
      rw [← mulVec_nonsing_inv_eq_iff (hLT n), Matrix.sub_mulVec, Matrix.one_mulVec] at hroll
      exact hroll
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hsucc : n.val + 1 = N_T := by omega
      have hroll := adjointStepRollout_eq_of_val_succ_eq L R grad_j hsucc
      rw [← mulVec_nonsing_inv_eq_iff (hLT n), Matrix.sub_mulVec, Matrix.one_mulVec] at hroll
      exact hroll
/-- When `1 - L n` is invertible at every step, there exists a unique backward adjoint sequence
satisfying `IsAdjointStepTrajectory`. -/
theorem existsUnique_isAdjointStepTrajectory {α : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    {L R : Fin N_T → Matrix α α ℝ} (hL : ∀ n : Fin N_T, IsUnit (1 - L n))
    (grad_j : Fin (N_T + 1) → (α → ℝ)) :
    ∃! lam : Fin N_T → (α → ℝ), IsAdjointStepTrajectory N_T L R grad_j lam :=
  ⟨adjointStepRollout N_T L R grad_j,
    (isAdjointStepTrajectory_iff_eq_adjointStepRollout N_T hL grad_j _).mpr rfl,
    fun _ hlam ↦ (isAdjointStepTrajectory_iff_eq_adjointStepRollout N_T hL grad_j _).mp hlam⟩

private lemma hasDerivAt_det {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {s₀ : ℝ} (hM : HasDerivAt M M' s₀) :
    DifferentiableAt ℝ (fun s ↦ (M s).det) s₀ := by
  have hMe : ∀ a b, DifferentiableAt ℝ (fun s ↦ M s a b) s₀ := fun a b ↦
    ((hasDerivAt_realMatrix_iff.mp hM) a b).differentiableAt
  have hdet_eq : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, M s (σ i) i :=
    funext fun s ↦ Matrix.det_apply' (M s)
  rw [hdet_eq]
  refine DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦ hMe (σ i) i).const_mul _
private lemma differentiableAt_adjugate {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {s₀ : ℝ} (hM : HasDerivAt M M' s₀) :
    DifferentiableAt ℝ (fun s ↦ (M s).adjugate) s₀ := by
  have hMe : ∀ a b, DifferentiableAt ℝ (fun s ↦ M s a b) s₀ := fun a b ↦
    ((hasDerivAt_realMatrix_iff.mp hM) a b).differentiableAt
  have hadj_diff : ∀ i j : α, DifferentiableAt ℝ (fun s ↦ (M s).adjugate i j) s₀ := fun i j ↦ by
    have heq : (fun s ↦ (M s).adjugate i j) =
        fun s ↦ ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : α, ((M s).updateRow j (Pi.single i 1)) (σ k) k := by
      ext s; rw [Matrix.adjugate_apply, Matrix.det_apply']
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦
      (DifferentiableAt.fun_finsetProd fun k _ ↦ ?_).const_mul _
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact hMe (σ k) k
  exact (realMatrixOfCLM α α).differentiableAt.comp s₀
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hadj_diff i j)
private lemma hasDerivAt_matrix_mul {α β γ : Type*} [Finite α] [Fintype β] [Finite γ]
    {A : ℝ → Matrix α β ℝ} {A' : Matrix α β ℝ} {B : ℝ → Matrix β γ ℝ} {B' : Matrix β γ ℝ}
    {s₀ : ℝ} (hA : HasDerivAt A A' s₀) (hB : HasDerivAt B B' s₀) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B s₀ + A s₀ * B') s₀ := by
  rw [hasDerivAt_realMatrix_iff]
  have hAe := hasDerivAt_realMatrix_iff.mp hA
  have hBe := hasDerivAt_realMatrix_iff.mp hB
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : β, A s i k * B s k j)
      (∑ k : β, (A' i k * B s₀ k j + A s₀ i k * B' k j)) s₀ :=
    HasDerivAt.fun_sum fun k _ ↦ (hAe i k).mul (hBe k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum
/-- Derivative of matrix inversion `s ↦ (M s)⁻¹` at any point `s₀` where `M s₀` is invertible:
`d/ds (M(s)⁻¹) = -M(s₀)⁻¹ * M'(s₀) * M(s₀)⁻¹`. -/
theorem hasDerivAt_matrix_inv {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {s₀ : ℝ}
    (hM : HasDerivAt M M' s₀) (hunit : IsUnit (M s₀)) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M s₀)⁻¹ * M' * (M s₀)⁻¹)) s₀ := by
  have hdet0 : (M s₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (M s₀)).mp hunit).ne_zero
  have hdet_diff := hasDerivAt_det hM
  have hadj_diff := differentiableAt_adjugate hM
  have hdet_ev : ∀ᶠ s in nhds s₀, (M s).det ≠ 0 :=
    hdet_diff.continuousAt.eventually_ne hdet0
  have hinv_diff : DifferentiableAt ℝ (fun s ↦ (M s)⁻¹) s₀ := by
    have hdet_inv : DifferentiableAt ℝ (fun s ↦ ((M s).det)⁻¹) s₀ := hdet_diff.inv hdet0
    have hprod : DifferentiableAt ℝ (fun s ↦ ((M s).det)⁻¹ • (M s).adjugate) s₀ :=
      hdet_inv.smul hadj_diff
    refine hprod.congr_of_eventuallyEq (hdet_ev.mono fun s hs ↦ ?_)
    dsimp only; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv'_d : HasDerivAt (fun s ↦ (M s)⁻¹) (deriv (fun s ↦ (M s)⁻¹) s₀) s₀ :=
    hinv_diff.hasDerivAt
  have hmul := hasDerivAt_matrix_mul hM hinv'_d
  have hconst_ev : (fun s ↦ M s * (M s)⁻¹) =ᶠ[nhds s₀] fun _ ↦ (1 : Matrix α α ℝ) :=
    hdet_ev.mono fun s hs ↦ Matrix.mul_nonsing_inv (M s) (isUnit_iff_ne_zero.mpr hs)
  have hzero : M' * (M s₀)⁻¹ + M s₀ * deriv (fun s ↦ (M s)⁻¹) s₀ = 0 :=
    hmul.unique ((hasDerivAt_const s₀ (1 : Matrix α α ℝ)).congr_of_eventuallyEq hconst_ev)
  have hdet_s0 : IsUnit (M s₀).det := isUnit_iff_ne_zero.mpr hdet0
  have hinv'_eq : deriv (fun s ↦ (M s)⁻¹) s₀ = -((M s₀)⁻¹ * M' * (M s₀)⁻¹) := by
    have h1 : M s₀ * deriv (fun s ↦ (M s)⁻¹) s₀ = -(M' * (M s₀)⁻¹) :=
      eq_neg_of_add_eq_zero_right hzero
    calc deriv (fun s ↦ (M s)⁻¹) s₀
        = ((M s₀)⁻¹ * M s₀) * deriv (fun s ↦ (M s)⁻¹) s₀ := by
          rw [Matrix.nonsing_inv_mul _ hdet_s0, Matrix.one_mul]
      _ = (M s₀)⁻¹ * (M s₀ * deriv (fun s ↦ (M s)⁻¹) s₀) := by rw [Matrix.mul_assoc]
      _ = (M s₀)⁻¹ * (-(M' * (M s₀)⁻¹)) := by rw [h1]
      _ = -((M s₀)⁻¹ * M' * (M s₀)⁻¹) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
  rwa [hinv'_eq] at hinv'_d
/-- Automatic local invertibility and differentiability of `forwardStepRollout` at `s₀`: if
`L n` and `R n` are differentiable at `s₀` and `1 - L n s₀` is invertible for all `n`, then
`forwardStepRollout` satisfies `IsForwardStepTrajectory` on an open neighborhood of `s₀` and is
automatically differentiable (`DifferentiableAt ℝ`) at every step `m : Fin (N_T + 1)`. -/
theorem hasDerivAt_forwardStepRollout {α : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    {L R : Fin N_T → ℝ → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} (w₀ : α → ℝ) {s₀ : ℝ}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - L n s₀))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀) :
    (∀ᶠ s in nhds s₀,
      IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀
        (fun m ↦ forwardStepRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ m)) ∧
    ∀ m : Fin (N_T + 1),
      DifferentiableAt ℝ
        (fun s ↦ forwardStepRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ m) s₀ := by
  have hunit_ev : ∀ n : Fin N_T, ∀ᶠ s in nhds s₀, IsUnit (1 - L n s) := fun n ↦ by
    have hdet0 : (1 - L n s₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hL_unit n)).ne_zero
    have hdet_d := hasDerivAt_det ((hasDerivAt_const s₀ (1 : Matrix α α ℝ)).sub (hL n))
    exact (hdet_d.continuousAt.eventually_ne hdet0).mono fun s hs ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  have hall_ev : ∀ᶠ s in nhds s₀, ∀ n : Fin N_T, IsUnit (1 - L n s) :=
    Filter.eventually_all.mpr hunit_ev
  refine ⟨hall_ev.mono fun s hs ↦
    (isForwardStepTrajectory_iff_eq_forwardStepRollout N_T hs w₀ _).mpr rfl, fun m ↦ ?_⟩
  induction m using Fin.induction with
  | zero => simpa only [forwardStepRollout_zero] using differentiableAt_const w₀
  | succ n ih =>
    have hinv : HasDerivAt (fun s ↦ (1 - L n s)⁻¹) _ s₀ :=
      hasDerivAt_matrix_inv ((hasDerivAt_const s₀ (1 : Matrix α α ℝ)).sub (hL n)) (hL_unit n)
    have hrhs : DifferentiableAt ℝ
        (fun s ↦ (1 + R n s) *ᵥ
          forwardStepRollout N_T (fun k ↦ L k s) (fun k ↦ R k s) w₀ n.castSucc) s₀ :=
      (hasDerivAt_mulVec ((hasDerivAt_const s₀ (1 : Matrix α α ℝ)).add (hR n))
        ih.hasDerivAt).differentiableAt
    simpa only [forwardStepRollout_succ] using
      (hasDerivAt_mulVec hinv hrhs.hasDerivAt).differentiableAt
/-- **Unconditional Rollout Discrete Adjoint Theorem**: given only differentiability of `(L, R)` at
`s₀`, invertibility of `1 - L n s₀`, and Fréchet stage derivatives `grad_j m` of `j m` at the
forward rollout state, the exact derivative of the implicitly defined discrete objective equals
`gradientAccumulation` against `adjointStepRollout`, with zero trajectory-derivative hypotheses
required from the caller. -/
theorem hasDerivAt_rolloutDiscreteCost_eq_gradientAccumulation {α : Type*} [Fintype α]
    [DecidableEq α] (N_T : ℕ) {j : Fin (N_T + 1) → (α → ℝ) → ℝ}
    {L R : Fin N_T → ℝ → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} (w₀ : α → ℝ)
    {grad_j : Fin (N_T + 1) → (α → ℝ)} {s₀ : ℝ}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - L n s₀))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m))
      (forwardStepRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) w₀ m)) :
    let w := fun s m ↦ forwardStepRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ m
    let lam := adjointStepRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j
    HasDerivAt (fun s ↦ discreteCost N_T j (w s))
      (gradientAccumulation N_T dL dR (w s₀) lam) s₀ := by
  dsimp only
  obtain ⟨hfw_ev, hw_diff⟩ := hasDerivAt_forwardStepRollout N_T w₀ hL_unit hL hR
  have hlam : IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j
      (adjointStepRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_j) :=
    (isAdjointStepTrajectory_iff_eq_adjointStepRollout N_T hL_unit grad_j _).mpr rfl
  have heq : ∀ m : Fin (N_T + 1),
      HasDerivAt (fun s ↦ j m (forwardStepRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ m))
        ((deriv (fun s ↦ forwardStepRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) w₀ m) s₀) ⬝ᵥ
          grad_j m) s₀ := fun m ↦ by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (hj m).comp_hasDerivAt s₀ (hw_diff m).hasDerivAt
  exact hasDerivAt_discreteCost_of_eventually N_T hfw_ev hL hR
    (fun m ↦ (hw_diff m).hasDerivAt) heq hlam

/-- Hermite Runge–Kutta `(p, q)` forward rollout trajectory using `hermiteLeftOp` and
`hermiteRightOp` on a uniform grid of `N_T` steps of size `Δt`. -/
def hermiteForwardRollout {α : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
    (A_deriv : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (w₀ : α → ℝ) : Fin (N_T + 1) → (α → ℝ) :=
  forwardStepRollout N_T
    (fun n ↦ hermiteLeftOp p q Δt (A_deriv n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_deriv n.castSucc)) w₀
/-- Definitional expansion of `hermiteForwardRollout`. -/
theorem hermiteForwardRollout_def {α : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
    (A_deriv : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (w₀ : α → ℝ) :
    hermiteForwardRollout p q N_T Δt A_deriv w₀ =
      forwardStepRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt (A_deriv n.succ))
        (fun n ↦ hermiteRightOp p q Δt (A_deriv n.castSucc)) w₀ := by rfl
/-- Hermite Runge–Kutta `(p, q)` backward adjoint rollout using `hermiteLeftOp` and
`hermiteRightOp`. -/
def hermiteAdjointRollout {α : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
    (A_deriv : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ)) :
    Fin N_T → (α → ℝ) :=
  adjointStepRollout N_T
    (fun n ↦ hermiteLeftOp p q Δt (A_deriv n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_deriv n.castSucc)) grad_j
/-- Definitional expansion of `hermiteAdjointRollout`. -/
theorem hermiteAdjointRollout_def {α : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
    (A_deriv : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (grad_j : Fin (N_T + 1) → (α → ℝ)) :
    hermiteAdjointRollout p q N_T Δt A_deriv grad_j =
      adjointStepRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt (A_deriv n.succ))
        (fun n ↦ hermiteRightOp p q Δt (A_deriv n.castSucc)) grad_j := by rfl
/-- Hermite Runge–Kutta specialization of the discrete adjoint theorem: given parameter derivatives
`dL n` and `dR n` of `hermiteLeftOp` and `hermiteRightOp` at `s₀`, invertibility of
`1 - hermiteLeftOp p q Δt (A_deriv n.succ s₀)`, and stagewise Fréchet gradients `grad_j m`, the
parameter derivative of
`discreteCost N_T j (hermiteForwardRollout p q N_T Δt (fun m ↦ A_deriv m s) w₀)`
equals `gradientAccumulation N_T dL dR (hermiteForwardRollout ...) (hermiteAdjointRollout ...)`.
-/
theorem hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation {α : Type*} [Fintype α]
    [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ}
    {A_deriv : Fin (N_T + 1) → ℝ → ℕ → Matrix α α ℝ}
    {dL dR : Fin N_T → Matrix α α ℝ} (w₀ : α → ℝ)
    {grad_j : Fin (N_T + 1) → (α → ℝ)} {s₀ : ℝ}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt (A_deriv n.succ s₀)))
    (hL : ∀ n : Fin N_T, HasDerivAt (fun s ↦ hermiteLeftOp p q Δt (A_deriv n.succ s)) (dL n) s₀)
    (hR : ∀ n : Fin N_T,
      HasDerivAt (fun s ↦ hermiteRightOp p q Δt (A_deriv n.castSucc s)) (dR n) s₀)
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m))
      (hermiteForwardRollout p q N_T Δt (fun k ↦ A_deriv k s₀) w₀ m)) :
    HasDerivAt
      (fun s ↦ discreteCost N_T j (hermiteForwardRollout p q N_T Δt (fun k ↦ A_deriv k s) w₀))
      (gradientAccumulation N_T dL dR
        (hermiteForwardRollout p q N_T Δt (fun k ↦ A_deriv k s₀) w₀)
        (hermiteAdjointRollout p q N_T Δt (fun k ↦ A_deriv k s₀) grad_j)) s₀ :=
  hasDerivAt_rolloutDiscreteCost_eq_gradientAccumulation N_T w₀ hL_unit hL hR hj
end ImplicitRollout

/-! ### 4. Multi-Column Gate Extension, Trace/Generalized Infidelity, and Guard Gradients -/
section MultiColumnGateAdjoint

/-- Continuous linear functional `V ↦ ∑ c : κ, V c ⬝ᵥ G c` representing the Euclidean gradient
pairing on a multi-column state matrix `V : κ → (α → ℝ)` with `E = Fintype.card κ` columns. -/
def colDotProductCLM {α κ : Type*} [Fintype α] [Fintype κ] (G : κ → (α → ℝ)) :
    (κ → (α → ℝ)) →L[ℝ] ℝ where
  toFun V := ∑ c : κ, V c ⬝ᵥ G c
  map_add' U V := by simp only [Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]
  map_smul' r V := by
    simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
  cont := continuous_finsetSum _ fun c _ ↦
    (dotProductCLM (G c)).continuous.comp (continuous_apply c)
/-- Definitional expansion of `colDotProductCLM`. -/
theorem colDotProductCLM_def {α κ : Type*} [Fintype α] [Fintype κ] (G V : κ → (α → ℝ)) :
    colDotProductCLM G V = ∑ c : κ, V c ⬝ᵥ G c := by rfl
@[simp, grind =] theorem colDotProductCLM_apply {α κ : Type*} [Fintype α] [Fintype κ]
    (G V : κ → (α → ℝ)) : colDotProductCLM G V = ∑ c : κ, V c ⬝ᵥ G c := by rfl

/-- Multi-column gate discrete objective functional `J_gate(W) = ∑_{m=0}^{N_T} J_m(W_m)` where
each `W_m : κ → (α → ℝ)` stores the `E` real-valued state vectors at timestep `m`. -/
def gateDiscreteCost {α κ : Type*} (N_T : ℕ) (J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ)
    (W : Fin (N_T + 1) → κ → (α → ℝ)) : ℝ :=
  ∑ m : Fin (N_T + 1), J m (W m)
/-- Definitional expansion of `gateDiscreteCost`. -/
theorem gateDiscreteCost_def {α κ : Type*} (N_T : ℕ) (J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ)
    (W : Fin (N_T + 1) → κ → (α → ℝ)) :
    gateDiscreteCost N_T J W = ∑ m : Fin (N_T + 1), J m (W m) := by rfl
/-- Multi-column forward rollout evolving each initial column `W₀ c` independently under `(L, R)`.
-/
def gateForwardRollout {α κ : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (W₀ : κ → (α → ℝ)) (m : Fin (N_T + 1)) (c : κ) : α → ℝ :=
  forwardStepRollout N_T L R (W₀ c) m
/-- Definitional expansion of `gateForwardRollout`. -/
theorem gateForwardRollout_def {α κ : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (W₀ : κ → (α → ℝ)) (m : Fin (N_T + 1)) (c : κ) :
    gateForwardRollout N_T L R W₀ m c = forwardStepRollout N_T L R (W₀ c) m := by rfl
/-- Multi-column backward adjoint rollout solving the adjoint trajectory independently for each
column `c : κ` with stagewise partial gradients `fun m ↦ grad_J m c`. -/
def gateAdjointRollout {α κ : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_J : Fin (N_T + 1) → κ → (α → ℝ))
    (n : Fin N_T) (c : κ) : α → ℝ :=
  adjointStepRollout N_T L R (fun m ↦ grad_J m c) n
/-- Definitional expansion of `gateAdjointRollout`. -/
theorem gateAdjointRollout_def {α κ : Type*} [Fintype α] [DecidableEq α] (N_T : ℕ)
    (L R : Fin N_T → Matrix α α ℝ) (grad_J : Fin (N_T + 1) → κ → (α → ℝ))
    (n : Fin N_T) (c : κ) :
    gateAdjointRollout N_T L R grad_J n c =
      adjointStepRollout N_T L R (fun m ↦ grad_J m c) n := by rfl

/-- **Multi-Column Gate-Design Discrete Adjoint Theorem (Trajectory Form)**: when each column
`c : κ` of `W` evolves independently under `IsForwardStepTrajectory` from `W₀ c`, each column
`fun n ↦ Lam n c` solves `IsAdjointStepTrajectory` for `fun m ↦ grad_J m c`, and `J m` has Fréchet
derivative `colDotProductCLM (grad_J m)` at `W m s₀`, the total parameter derivative equals
`∑ c : κ, gradientAccumulation N_T dL dR (fun m ↦ W m s₀ c) (fun n ↦ Lam n c)`. -/
theorem hasDerivAt_gateDiscreteCost_eq_sum_gradientAccumulation {α κ : Type*} [Fintype α]
    [Fintype κ] (N_T : ℕ) {J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ}
    {L R : Fin N_T → ℝ → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} {W₀ : κ → (α → ℝ)}
    {W : Fin (N_T + 1) → ℝ → κ → (α → ℝ)} {dW grad_J : Fin (N_T + 1) → κ → (α → ℝ)}
    {Lam : Fin N_T → κ → (α → ℝ)} {s₀ : ℝ}
    (hfw : ∀ c : κ, ∀ᶠ s in nhds s₀,
      IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) (W₀ c) (fun m ↦ W m s c))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hW : ∀ m : Fin (N_T + 1), HasDerivAt (W m) (dW m) s₀)
    (hJ : ∀ m : Fin (N_T + 1), HasFDerivAt (J m) (colDotProductCLM (grad_J m)) (W m s₀))
    (hLam : ∀ c : κ, IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀)
      (fun m ↦ grad_J m c) (fun n ↦ Lam n c)) :
    HasDerivAt (fun s ↦ gateDiscreteCost N_T J (fun m ↦ W m s))
      (∑ c : κ, gradientAccumulation N_T dL dR (fun m ↦ W m s₀ c) (fun n ↦ Lam n c)) s₀ := by
  have hcost : HasDerivAt (fun s ↦ gateDiscreteCost N_T J (fun m ↦ W m s))
      (∑ m : Fin (N_T + 1), ∑ c : κ, dW m c ⬝ᵥ grad_J m c) s₀ := by
    unfold gateDiscreteCost; exact HasDerivAt.fun_sum fun m _ ↦ (hJ m).comp_hasDerivAt s₀ (hW m)
  have hcol : ∀ c : κ,
      ∑ m : Fin (N_T + 1), dW m c ⬝ᵥ grad_J m c =
        gradientAccumulation N_T dL dR (fun m ↦ W m s₀ c) (fun n ↦ Lam n c) := fun c ↦ by
    have hwc : ∀ m : Fin (N_T + 1), HasDerivAt (fun s ↦ W m s c) (dW m c) s₀ := fun m ↦
      (hasDerivAt_pi.mp (hW m)) c
    obtain ⟨hdw0, hdw_step⟩ := deriv_forwardConstraint_of_eventually N_T (hfw c) hL hR hwc
    exact sum_dotProduct_eq_gradientAccumulation N_T (dL := dL) (dR := dR)
      (w := fun m ↦ W m s₀ c) hdw0 hdw_step (hLam c)
  rw [Finset.sum_comm] at hcost; simp_rw [hcol] at hcost; exact hcost

/-- **Multi-Column Gate-Design Discrete Adjoint Theorem (Unconditional Rollout Form)**: for the
multi-column gate rollout `gateForwardRollout` under invertible `1 - L n s₀`, the parameter
derivative of `gateDiscreteCost` equals `∑ c : κ, gradientAccumulation` against
`gateAdjointRollout` with zero trajectory-derivative assumptions. -/
theorem hasDerivAt_gateRolloutCost_eq_sum_gradientAccumulation {α κ : Type*} [Fintype α]
    [DecidableEq α] [Fintype κ] (N_T : ℕ) {J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ}
    {L R : Fin N_T → ℝ → Matrix α α ℝ} {dL dR : Fin N_T → Matrix α α ℝ} (W₀ : κ → (α → ℝ))
    {grad_J : Fin (N_T + 1) → κ → (α → ℝ)} {s₀ : ℝ}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - L n s₀))
    (hL : ∀ n : Fin N_T, HasDerivAt (L n) (dL n) s₀)
    (hR : ∀ n : Fin N_T, HasDerivAt (R n) (dR n) s₀)
    (hJ : ∀ m : Fin (N_T + 1), HasFDerivAt (J m) (colDotProductCLM (grad_J m))
      (gateForwardRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) W₀ m)) :
    let W := fun s m ↦ gateForwardRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) W₀ m
    let Lam := gateAdjointRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_J
    HasDerivAt (fun s ↦ gateDiscreteCost N_T J (W s))
      (∑ c : κ, gradientAccumulation N_T dL dR (fun m ↦ W s₀ m c) (fun n ↦ Lam n c)) s₀ := by
  dsimp only
  have hroll : ∀ c : κ,
      (∀ᶠ s in nhds s₀,
        IsForwardStepTrajectory N_T (fun n ↦ L n s) (fun n ↦ R n s) (W₀ c)
          (fun m ↦ gateForwardRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) W₀ m c)) ∧
      ∀ m : Fin (N_T + 1),
        DifferentiableAt ℝ
          (fun s ↦ gateForwardRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) W₀ m c) s₀ :=
    fun c ↦ hasDerivAt_forwardStepRollout N_T (W₀ c) hL_unit hL hR
  have hW_diff : ∀ m : Fin (N_T + 1),
      DifferentiableAt ℝ
        (fun s ↦ gateForwardRollout N_T (fun n ↦ L n s) (fun n ↦ R n s) W₀ m) s₀ := fun m ↦
    differentiableAt_pi.mpr fun c ↦ (hroll c).2 m
  have hLam : ∀ c : κ,
      IsAdjointStepTrajectory N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) (fun m ↦ grad_J m c)
        (fun n ↦ gateAdjointRollout N_T (fun n ↦ L n s₀) (fun n ↦ R n s₀) grad_J n c) :=
    fun c ↦ (isAdjointStepTrajectory_iff_eq_adjointStepRollout N_T hL_unit
      (fun m ↦ grad_J m c) _).mpr rfl
  exact hasDerivAt_gateDiscreteCost_eq_sum_gradientAccumulation N_T
    (fun c ↦ (hroll c).1) hL hR (fun m ↦ (hW_diff m).hasDerivAt) hJ hLam

/-- Real-linear isomorphism assembling `κ` real stacked state columns `W : κ → (ι ⊕ ι → ℝ)`
into a complex `ι × κ` gate matrix `U` via `(complexToRealVec ι).symm`. -/
def realColsToComplexMatrix (ι κ : Type*) : (κ → (ι ⊕ ι → ℝ)) ≃ₗ[ℝ] Matrix ι κ ℂ where
  toFun W := Matrix.of fun i j ↦ (complexToRealVec ι).symm (W j) i
  map_add' U V := by ext i j; apply Complex.ext <;> simp
  map_smul' r V := by ext i j; apply Complex.ext <;> simp [Complex.real_smul]
  invFun U j := complexToRealVec ι (fun i ↦ U i j)
  left_inv W := by ext j (i | i) <;> simp
  right_inv U := by ext i j; simp
/-- Definitional expansion of `realColsToComplexMatrix`. -/
theorem realColsToComplexMatrix_def (ι κ : Type*) (W : κ → (ι ⊕ ι → ℝ)) :
    realColsToComplexMatrix ι κ W =
      Matrix.of fun i j ↦ (complexToRealVec ι).symm (W j) i := by rfl
@[simp, grind =] theorem realColsToComplexMatrix_apply (ι κ : Type*) (W : κ → (ι ⊕ ι → ℝ))
    (i : ι) (j : κ) :
    realColsToComplexMatrix ι κ W i j = ⟨W j (Sum.inl i), W j (Sum.inr i)⟩ := by
  simp [realColsToComplexMatrix_def]
@[simp, grind =] theorem realColsToComplexMatrix_symm_apply_inl (ι κ : Type*) (U : Matrix ι κ ℂ)
    (j : κ) (i : ι) :
    (realColsToComplexMatrix ι κ).symm U j (Sum.inl i) = (U i j).re := by
  simp [realColsToComplexMatrix]
@[simp, grind =] theorem realColsToComplexMatrix_symm_apply_inr (ι κ : Type*) (U : Matrix ι κ ℂ)
    (j : κ) (i : ι) :
    (realColsToComplexMatrix ι κ).symm U j (Sum.inr i) = (U i j).im := by
  simp [realColsToComplexMatrix]

private lemma frobInner_realCols_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    let X : ℝ := ∑ j : κ, ∑ i : ι,
      ((U_target i j).re * W j (Sum.inl i) + (U_target i j).im * W j (Sum.inr i))
    let Y : ℝ := ∑ j : κ, ∑ i : ι,
      ((U_target i j).re * W j (Sum.inr i) - (U_target i j).im * W j (Sum.inl i))
    frobInner U_target (realColsToComplexMatrix ι κ W) = (X : ℂ) + Complex.I * (Y : ℂ) := by
  dsimp only; rw [frobInner_eq_sum, Finset.sum_comm]; apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.star_def,
      Complex.conj_re, Complex.conj_im, realColsToComplexMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.star_def,
      Complex.conj_re, Complex.conj_im, realColsToComplexMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private lemma frobNormSq_realCols_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : κ → (ι ⊕ ι → ℝ)) :
    frobNormSq (realColsToComplexMatrix ι κ W) = ∑ j : κ, ∑ a : ι ⊕ ι, (W j a) ^ 2 := by
  rw [frobNormSq_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_apply, sq]

/-- Exact columnwise gradient `∇_W ℱ(U(W), U_target)` of trace fidelity with respect to the real
column matrix `W : κ → (ι ⊕ ι → ℝ)`. -/
def traceFidelityGrad {ι κ : Type*} [Fintype ι] [Fintype κ] (U_target : Matrix ι κ ℂ)
    (W : κ → (ι ⊕ ι → ℝ)) : κ → (ι ⊕ ι → ℝ) :=
  let U := realColsToComplexMatrix ι κ W
  let z := frobInner U_target U
  let scale : ℂ := ((2 / ((Fintype.card κ : ℝ) ^ 2) : ℝ) : ℂ) * z
  (realColsToComplexMatrix ι κ).symm (scale • U_target)
/-- Definitional expansion of `traceFidelityGrad`. -/
theorem traceFidelityGrad_def {ι κ : Type*} [Fintype ι] [Fintype κ] (U_target : Matrix ι κ ℂ)
    (W : κ → (ι ⊕ ι → ℝ)) :
    traceFidelityGrad U_target W =
      (realColsToComplexMatrix ι κ).symm
        ((((2 / ((Fintype.card κ : ℝ) ^ 2) : ℝ) : ℂ) *
          frobInner U_target (realColsToComplexMatrix ι κ W)) • U_target) := by rfl

private lemma hasFDerivAt_re_frobInner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    let gradRe : κ → (ι ⊕ ι → ℝ) := (realColsToComplexMatrix ι κ).symm U_target
    HasFDerivAt (fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).re)
      (colDotProductCLM gradRe) W := by
  dsimp only
  have hl : (fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).re) =
      ⇑(colDotProductCLM ((realColsToComplexMatrix ι κ).symm U_target)) := by
    ext V; rw [frobInner_realCols_eq_sum]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, colDotProductCLM_apply,
      dotProduct, Fintype.sum_sum_type, realColsToComplexMatrix_symm_apply_inl,
      realColsToComplexMatrix_symm_apply_inr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hl]; exact (colDotProductCLM _).hasFDerivAt
private lemma hasFDerivAt_im_frobInner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    let gradIm : κ → (ι ⊕ ι → ℝ) := (realColsToComplexMatrix ι κ).symm (Complex.I • U_target)
    HasFDerivAt (fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).im)
      (colDotProductCLM gradIm) W := by
  dsimp only
  have hl : (fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).im) =
      ⇑(colDotProductCLM ((realColsToComplexMatrix ι κ).symm (Complex.I • U_target))) := by
    ext V; rw [frobInner_realCols_eq_sum]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, colDotProductCLM_apply, dotProduct,
      Fintype.sum_sum_type, realColsToComplexMatrix_symm_apply_inl,
      realColsToComplexMatrix_symm_apply_inr, Matrix.smul_apply, smul_eq_mul, Complex.mul_re]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hl]; exact (colDotProductCLM _).hasFDerivAt
private lemma colDotProductCLM_add {α κ : Type*} [Fintype α] [Fintype κ] (G₁ G₂ : κ → (α → ℝ)) :
    colDotProductCLM (G₁ + G₂) = colDotProductCLM G₁ + colDotProductCLM G₂ := by
  ext V; simp only [colDotProductCLM_apply, add_apply, Pi.add_apply,
    dotProduct_add, Finset.sum_add_distrib]
private lemma colDotProductCLM_neg {α κ : Type*} [Fintype α] [Fintype κ] (G : κ → (α → ℝ)) :
    colDotProductCLM (-G) = -colDotProductCLM G := by
  ext V; simp only [colDotProductCLM_apply, neg_apply, Pi.neg_apply,
    dotProduct_neg, Finset.sum_neg_distrib]
private lemma colDotProductCLM_smul {α κ : Type*} [Fintype α] [Fintype κ] (c : ℝ)
    (G : κ → (α → ℝ)) : colDotProductCLM (c • G) = c • colDotProductCLM G := by
  ext V
  simp only [colDotProductCLM_apply, smul_apply, Pi.smul_apply,
    dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
/-- Exact Fréchet derivative of `W ↦ traceFidelity (realColsToComplexMatrix ι κ W) U_target`:
`HasFDerivAt ... (colDotProductCLM (traceFidelityGrad U_target W)) W`. -/
theorem hasFDerivAt_traceFidelity_realCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (fun V ↦ traceFidelity (realColsToComplexMatrix ι κ V) U_target)
      (colDotProductCLM (traceFidelityGrad U_target W)) W := by
  let X : (κ → (ι ⊕ ι → ℝ)) → ℝ := fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).re
  let Y : (κ → (ι ⊕ ι → ℝ)) → ℝ := fun V ↦ (frobInner U_target (realColsToComplexMatrix ι κ V)).im
  have hfn : (fun V ↦ traceFidelity (realColsToComplexMatrix ι κ V) U_target) =
      fun V ↦ (1 / ((Fintype.card κ : ℝ) ^ 2)) • (X V ^ 2 + Y V ^ 2) := by
    ext V
    rw [traceFidelity_def, ← star_frobInner U_target (realColsToComplexMatrix ι κ V),
      Complex.star_def, Complex.normSq_conj, Complex.normSq_apply, smul_eq_mul,
      div_eq_inv_mul, one_div]
    ring
  have hX := hasFDerivAt_re_frobInner U_target W
  have hY := hasFDerivAt_im_frobInner U_target W
  have hX2 : HasFDerivAt (fun V ↦ X V ^ 2)
      ((2 * X W) • colDotProductCLM ((realColsToComplexMatrix ι κ).symm U_target)) W := by
    simpa [mul_comm, nsmul_eq_mul] using hX.pow 2
  have hY2 : HasFDerivAt (fun V ↦ Y V ^ 2)
      ((2 * Y W) • colDotProductCLM
        ((realColsToComplexMatrix ι κ).symm (Complex.I • U_target))) W := by
    simpa [mul_comm, nsmul_eq_mul] using hY.pow 2
  have hsq := (hX2.add hY2).const_smul (1 / ((Fintype.card κ : ℝ) ^ 2))
  change HasFDerivAt (fun V ↦ (1 / ((Fintype.card κ : ℝ) ^ 2)) • (X V ^ 2 + Y V ^ 2)) _ W at hsq
  rw [← hfn] at hsq
  refine hsq.congr_fderiv ?_
  rw [traceFidelityGrad_def, ← colDotProductCLM_smul, ← colDotProductCLM_smul,
    ← colDotProductCLM_add, ← colDotProductCLM_smul]
  congr 1
  ext j (i | i) <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, realColsToComplexMatrix_symm_apply_inl,
      realColsToComplexMatrix_symm_apply_inr, Matrix.smul_apply, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, sub_zero, Complex.ofReal_re,
      Complex.ofReal_im, X, Y] <;> ring

/-- Exact columnwise gradient `∇_W ℐ(U(W), U_target) = -∇_W ℱ(U(W), U_target)` of trace
infidelity with respect to `W : κ → (ι ⊕ ι → ℝ)`. -/
def traceInfidelityGrad {ι κ : Type*} [Fintype ι] [Fintype κ] (U_target : Matrix ι κ ℂ)
    (W : κ → (ι ⊕ ι → ℝ)) : κ → (ι ⊕ ι → ℝ) :=
  -traceFidelityGrad U_target W
/-- Definitional expansion of `traceInfidelityGrad`. -/
theorem traceInfidelityGrad_def {ι κ : Type*} [Fintype ι] [Fintype κ] (U_target : Matrix ι κ ℂ)
    (W : κ → (ι ⊕ ι → ℝ)) : traceInfidelityGrad U_target W = -traceFidelityGrad U_target W := by rfl
/-- Exact Fréchet derivative of `W ↦ traceInfidelity (realColsToComplexMatrix ι κ W) U_target`. -/
theorem hasFDerivAt_traceInfidelity_realCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (fun V ↦ traceInfidelity (realColsToComplexMatrix ι κ V) U_target)
      (colDotProductCLM (traceInfidelityGrad U_target W)) W := by
  have hfn : (fun V ↦ traceInfidelity (realColsToComplexMatrix ι κ V) U_target) =
      fun V ↦ 1 - traceFidelity (realColsToComplexMatrix ι κ V) U_target :=
    funext fun V ↦ traceInfidelity_def _ _
  rw [hfn, traceInfidelityGrad_def, colDotProductCLM_neg]
  exact (hasFDerivAt_traceFidelity_realCols U_target W).const_sub 1

/-- Exact columnwise gradient `∇_W ℐ_G(U(W), U_target) = (2 / E) W - ∇_W ℱ(U(W), U_target)` of
generalized infidelity with respect to `W : κ → (ι ⊕ ι → ℝ)`. -/
def generalizedInfidelityGrad {ι κ : Type*} [Fintype ι] [Fintype κ] (U_target : Matrix ι κ ℂ)
    (W : κ → (ι ⊕ ι → ℝ)) : κ → (ι ⊕ ι → ℝ) :=
  (2 / (Fintype.card κ : ℝ)) • W - traceFidelityGrad U_target W
/-- Definitional expansion of `generalizedInfidelityGrad`. -/
theorem generalizedInfidelityGrad_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    generalizedInfidelityGrad U_target W =
      (2 / (Fintype.card κ : ℝ)) • W - traceFidelityGrad U_target W := by rfl
private lemma hasFDerivAt_frobNormSq_realCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (fun V ↦ frobNormSq (realColsToComplexMatrix ι κ V))
      (colDotProductCLM ((2 : ℝ) • W)) W := by
  have hsum_fn : (fun V ↦ frobNormSq (realColsToComplexMatrix ι κ V)) =
      fun V ↦ ∑ j : κ, ∑ a : ι ⊕ ι, (V j a) ^ 2 :=
    funext fun V ↦ frobNormSq_realCols_eq_sum V
  rw [hsum_fn]
  have hderiv : HasFDerivAt (fun V : κ → (ι ⊕ ι → ℝ) ↦ ∑ j : κ, ∑ a : ι ⊕ ι, (V j a) ^ 2)
      (∑ j : κ, ∑ a : ι ⊕ ι, (2 * W j a) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (ι ⊕ ι → ℝ)) j))) W := by
    refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun a _ ↦ ?_
    have hcoord : HasFDerivAt (fun V : κ → (ι ⊕ ι → ℝ) ↦ V j a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (ι ⊕ ι → ℝ)) j)) W :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (ι ⊕ ι → ℝ)) j)).hasFDerivAt
    simpa [mul_comm, nsmul_eq_mul] using hcoord.pow 2
  refine hderiv.congr_fderiv ?_; ext V
  simp [colDotProductCLM_apply, dotProduct, mul_comm]
/-- Exact Fréchet derivative of
`W ↦ generalizedInfidelity (realColsToComplexMatrix ι κ W) U_target`. -/
theorem hasFDerivAt_generalizedInfidelity_realCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_target : Matrix ι κ ℂ) (W : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (fun V ↦ generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target)
      (colDotProductCLM (generalizedInfidelityGrad U_target W)) W := by
  have hfn : (fun V ↦ generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target) =
      fun V ↦ (1 / (Fintype.card κ : ℝ)) • frobNormSq (realColsToComplexMatrix ι κ V) -
        traceFidelity (realColsToComplexMatrix ι κ V) U_target := by
    ext V; simp [generalizedInfidelity_def, div_eq_inv_mul]
  rw [hfn, generalizedInfidelityGrad_def]
  have h1 := (hasFDerivAt_frobNormSq_realCols W).const_smul (1 / (Fintype.card κ : ℝ))
  change HasFDerivAt (fun V ↦ (1 / (Fintype.card κ : ℝ)) •
      frobNormSq (realColsToComplexMatrix ι κ V)) _ W at h1
  have h2 := hasFDerivAt_traceFidelity_realCols U_target W
  refine (h1.sub h2).congr_fderiv ?_
  rw [sub_eq_add_neg, ← colDotProductCLM_smul, ← colDotProductCLM_neg, ← colDotProductCLM_add,
    smul_smul, one_div_mul_eq_div, ← sub_eq_add_neg]

/-- Real gradient of a single-column guard-penalty stage
`v ↦ (star ((complexToRealVec ι).symm v) ⬝ᵥ (W_guard *ᵥ (complexToRealVec ι).symm v)).re`,
given by `(W_guard + W_guardᴴ) *ᵥ ψ` (which reduces to `2 W_guard *ᵥ ψ` for Hermitian `W_guard`).
-/
def guardStageSingleGrad {ι : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (v : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  let ψ := (complexToRealVec ι).symm v
  complexToRealVec ι ((W_guard + W_guardᴴ) *ᵥ ψ)
/-- Definitional expansion of `guardStageSingleGrad`. -/
theorem guardStageSingleGrad_def {ι : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (v : ι ⊕ ι → ℝ) :
    guardStageSingleGrad W_guard v =
      complexToRealVec ι ((W_guard + W_guardᴴ) *ᵥ (complexToRealVec ι).symm v) := by rfl
/-- When `W_guard` is Hermitian, `guardStageSingleGrad W_guard v` equals
`2 • complexToRealVec ι (W_guard *ᵥ ψ)`. -/
theorem guardStageSingleGrad_of_isHermitian {ι : Type*} [Fintype ι] {W_guard : Matrix ι ι ℂ}
    (hW : W_guard.IsHermitian) (v : ι ⊕ ι → ℝ) :
    guardStageSingleGrad W_guard v =
      (2 : ℝ) • complexToRealVec ι (W_guard *ᵥ (complexToRealVec ι).symm v) := by
  rw [guardStageSingleGrad_def, hW.eq, ← two_smul ℂ W_guard, Matrix.smul_mulVec,
    show (2 : ℂ) • (W_guard *ᵥ (complexToRealVec ι).symm v) =
      (2 : ℝ) • (W_guard *ᵥ (complexToRealVec ι).symm v) by
      ext i; simp [Complex.real_smul, two_mul], map_smul]
/-- Columnwise guard-penalty stage gradient `c ↦ guardStageSingleGrad W_guard (V c)`, decoupling
completely across columns `c : κ`. -/
def guardStageGrad {ι κ : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (V : κ → (ι ⊕ ι → ℝ)) (c : κ) : ι ⊕ ι → ℝ :=
  guardStageSingleGrad W_guard (V c)
/-- Definitional expansion of `guardStageGrad`. -/
theorem guardStageGrad_def {ι κ : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (V : κ → (ι ⊕ ι → ℝ)) (c : κ) :
    guardStageGrad W_guard V c = guardStageSingleGrad W_guard (V c) := by rfl
/-- Columnwise decoupling identity for a discrete guard-penalty stage:
`Re ⟨U, W_guard U⟩_F = ∑ c : κ, Re (ψ_cᴴ (W_guard ψ_c))`. -/
theorem re_frobInner_guard_realCols_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W_guard : Matrix ι ι ℂ) (V : κ → (ι ⊕ ι → ℝ)) :
    (frobInner (realColsToComplexMatrix ι κ V)
      (W_guard * realColsToComplexMatrix ι κ V)).re =
      ∑ c : κ,
        (star ((complexToRealVec ι).symm (V c)) ⬝ᵥ
          (W_guard *ᵥ (complexToRealVec ι).symm (V c))).re := by
  rw [frobInner_eq_sum, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
    realColsToComplexMatrix_apply, complexToRealVec_symm_apply]
private lemma guard_bilinear_eq_sum {ι : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (u₁ u₂ : ι ⊕ ι → ℝ) :
    (star ((complexToRealVec ι).symm u₁) ⬝ᵥ
      (W_guard *ᵥ (complexToRealVec ι).symm u₂)).re =
    ∑ i : ι, ∑ j : ι,
      ((W_guard i j).re * (u₁ (Sum.inl i) * u₂ (Sum.inl j) + u₁ (Sum.inr i) * u₂ (Sum.inr j)) +
       (W_guard i j).im * (u₁ (Sum.inr i) * u₂ (Sum.inl j) - u₁ (Sum.inl i) * u₂ (Sum.inr j))) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im,
    complexToRealVec_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma guard_symm_pairing {ι : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (u₁ u₂ : ι ⊕ ι → ℝ) :
    (star ((complexToRealVec ι).symm u₁) ⬝ᵥ
      (W_guard *ᵥ (complexToRealVec ι).symm u₂)).re +
    (star ((complexToRealVec ι).symm u₂) ⬝ᵥ
      (W_guard *ᵥ (complexToRealVec ι).symm u₁)).re =
    u₂ ⬝ᵥ guardStageSingleGrad W_guard u₁ := by
  rw [guard_bilinear_eq_sum W_guard u₁ u₂, guard_bilinear_eq_sum W_guard u₂ u₁]
  have hrhs : u₂ ⬝ᵥ guardStageSingleGrad W_guard u₁ =
      ∑ i : ι, ∑ j : ι,
        ((u₂ (Sum.inl i) * ((W_guard i j + star (W_guard j i)).re * u₁ (Sum.inl j) -
          (W_guard i j + star (W_guard j i)).im * u₁ (Sum.inr j))) +
         (u₂ (Sum.inr i) * ((W_guard i j + star (W_guard j i)).re * u₁ (Sum.inr j) +
          (W_guard i j + star (W_guard j i)).im * u₁ (Sum.inl j)))) := by
    simp only [guardStageSingleGrad_def, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      complexToRealVec_apply_inl, complexToRealVec_apply_inr, Matrix.mulVec, Matrix.add_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      complexToRealVec_symm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hrhs]
  have hswap :
      (∑ i : ι, ∑ j : ι,
        ((W_guard i j).re * (u₁ (Sum.inl i) * u₂ (Sum.inl j) + u₁ (Sum.inr i) * u₂ (Sum.inr j)) +
         (W_guard i j).im * (u₁ (Sum.inr i) * u₂ (Sum.inl j) - u₁ (Sum.inl i) * u₂ (Sum.inr j)))) =
      ∑ i : ι, ∑ j : ι,
        ((W_guard j i).re * (u₁ (Sum.inl j) * u₂ (Sum.inl i) + u₁ (Sum.inr j) * u₂ (Sum.inr i)) +
         (W_guard j i).im * (u₁ (Sum.inr j) * u₂ (Sum.inl i) - u₁ (Sum.inl j) * u₂ (Sum.inr i))) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
/-- Exact Fréchet derivative of a single-column discrete guard-penalty stage
`v ↦ (star ((complexToRealVec ι).symm v) ⬝ᵥ (W_guard *ᵥ (complexToRealVec ι).symm v)).re`. -/
theorem hasFDerivAt_guardStageSingle {ι : Type*} [Fintype ι] (W_guard : Matrix ι ι ℂ)
    (v : ι ⊕ ι → ℝ) :
    HasFDerivAt
      (fun u : ι ⊕ ι → ℝ ↦
        (star ((complexToRealVec ι).symm u) ⬝ᵥ
          (W_guard *ᵥ (complexToRealVec ι).symm u)).re)
      (dotProductCLM (guardStageSingleGrad W_guard v)) v := by
  have hq_eq : (fun u : ι ⊕ ι → ℝ ↦
        (star ((complexToRealVec ι).symm u) ⬝ᵥ
          (W_guard *ᵥ (complexToRealVec ι).symm u)).re) =
      fun u ↦ ∑ i : ι, ∑ j : ι,
        ((W_guard i j).re * (u (Sum.inl i) * u (Sum.inl j) + u (Sum.inr i) * u (Sum.inr j)) +
         (W_guard i j).im * (u (Sum.inr i) * u (Sum.inl j) - u (Sum.inl i) * u (Sum.inr j))) :=
    funext fun u ↦ guard_bilinear_eq_sum W_guard u u
  rw [hq_eq]
  let p : ι ⊕ ι → (ι ⊕ ι → ℝ) →L[ℝ] ℝ := fun a ↦ ContinuousLinearMap.proj a
  have hp : ∀ a : ι ⊕ ι, HasFDerivAt (fun u : ι ⊕ ι → ℝ ↦ u a) (p a) v := fun a ↦
    (p a).hasFDerivAt
  have hsum : HasFDerivAt
      (fun u : ι ⊕ ι → ℝ ↦ ∑ i : ι, ∑ j : ι,
        ((W_guard i j).re * (u (Sum.inl i) * u (Sum.inl j) + u (Sum.inr i) * u (Sum.inr j)) +
         (W_guard i j).im * (u (Sum.inr i) * u (Sum.inl j) - u (Sum.inl i) * u (Sum.inr j))))
      (∑ i : ι, ∑ j : ι,
        (((W_guard i j).re •
          (((v (Sum.inl i) • p (Sum.inl j) + v (Sum.inl j) • p (Sum.inl i)) +
            (v (Sum.inr i) • p (Sum.inr j) + v (Sum.inr j) • p (Sum.inr i))))) +
         ((W_guard i j).im •
          (((v (Sum.inr i) • p (Sum.inl j) + v (Sum.inl j) • p (Sum.inr i)) -
            (v (Sum.inl i) • p (Sum.inr j) + v (Sum.inr j) • p (Sum.inl i))))))) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have h1 := ((hp (Sum.inl i)).mul (hp (Sum.inl j))).add
      ((hp (Sum.inr i)).mul (hp (Sum.inr j)))
    have h2 := ((hp (Sum.inr i)).mul (hp (Sum.inl j))).sub
      ((hp (Sum.inl i)).mul (hp (Sum.inr j)))
    exact (h1.const_smul (W_guard i j).re).add (h2.const_smul (W_guard i j).im)
  refine hsum.congr_fderiv ?_
  ext u
  have hpair := guard_symm_pairing W_guard v u
  rw [guard_bilinear_eq_sum W_guard v u, guard_bilinear_eq_sum W_guard u v] at hpair
  rw [dotProductCLM_apply, ← hpair]
  simp only [sum_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, p, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Exact Fréchet derivative of the multi-column discrete guard-penalty stage
`V ↦ (frobInner (realColsToComplexMatrix ι κ V) (W_guard * realColsToComplexMatrix ι κ V)).re`,
with column-decoupled stage gradient `guardStageGrad`. -/
theorem hasFDerivAt_guardStage_realCols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W_guard : Matrix ι ι ℂ) (V : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt
      (fun U ↦ (frobInner (realColsToComplexMatrix ι κ U)
        (W_guard * realColsToComplexMatrix ι κ U)).re)
      (colDotProductCLM (guardStageGrad W_guard V)) V := by
  have hfn : (fun U ↦ (frobInner (realColsToComplexMatrix ι κ U)
        (W_guard * realColsToComplexMatrix ι κ U)).re) =
      fun U ↦ ∑ c : κ,
        (star ((complexToRealVec ι).symm (U c)) ⬝ᵥ
          (W_guard *ᵥ (complexToRealVec ι).symm (U c))).re :=
    funext fun U ↦ re_frobInner_guard_realCols_eq_sum W_guard U
  rw [hfn]
  have hsum : HasFDerivAt
      (fun U : κ → (ι ⊕ ι → ℝ) ↦ ∑ c : κ,
        (star ((complexToRealVec ι).symm (U c)) ⬝ᵥ
          (W_guard *ᵥ (complexToRealVec ι).symm (U c))).re)
      (∑ c : κ, (dotProductCLM (guardStageSingleGrad W_guard (V c))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (ι ⊕ ι → ℝ)) c)) V := by
    refine HasFDerivAt.fun_sum fun c _ ↦ ?_
    exact (hasFDerivAt_guardStageSingle W_guard (V c)).comp V
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ (ι ⊕ ι → ℝ)) c).hasFDerivAt
  refine hsum.congr_fderiv ?_
  ext U; simp [colDotProductCLM_apply, guardStageGrad_def]

end MultiColumnGateAdjoint

end Papers.arxiv_2505_09857
