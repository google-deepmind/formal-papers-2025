
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Kotarsky, Philipp Birken, "A time
   adaptive multirate Quasi-Newton waveform iteration for coupled problems", arXiv:2502.03265,
   https://arxiv.org/abs/2502.03265. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03265.TimeGrid
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Waveform Iterations, Time-Adaptive Quasi-Newton Acceleration, and Controllers

Formalizes the continuous and discrete Gauss–Seidel waveform iterations of Section 2
(`waveformIterations.tex`), the fixed-grid and time-adaptive
Quasi-Newton waveform relaxation (QNWR) algorithms of Section 3.1–3.2
(`QuasiNewton.tex`), and the step-size controllers and material
parameters of Sections 4–5 (`heatTestCase.tex`, `FSITestCase.tex`) for `arXiv:2502.03265`.

## Main declarations

- `Papers.arxiv_2502_03265.CoupledODESystem`,
  `Papers.arxiv_2502_03265.CoupledODESystem.IsSolution`,
  `Papers.arxiv_2502_03265.CoupledODESystem.IsGaussSeidelStep`,
  `Papers.arxiv_2502_03265.CoupledODESystem.isSolution_iff_gaussSeidel_fixedPoint`:
  continuous coupled ODEs and fixed-point characterization of Gauss–Seidel waveform iteration.
- `Papers.arxiv_2502_03265.fixedGridWROperatorWith`,
  `Papers.arxiv_2502_03265.fixedGridWROperator`,
  `Papers.arxiv_2502_03265.wrResidual`,
  `Papers.arxiv_2502_03265.wrModifiedResidual`,
  `Papers.arxiv_2502_03265.wrResidual_eq_neg_wrModifiedResidual`:
  discrete fixed-grid Poincaré–Steklov waveform iteration (both for a general
  `ContinuousGridInterpolator` and specialized to piecewise linear interpolation), residual,
  modified residual, and their sign-flipped relation `r(x) = -\tilde{r}(H(x))`.
- `Papers.arxiv_2502_03265.fixedGridQNWRStep`,
  `Papers.arxiv_2502_03265.taQNWROperatorWith`,
  `Papers.arxiv_2502_03265.taQNWRStepWith`,
  `Papers.arxiv_2502_03265.taQNWROperatorWith_eq_fixedGrid_of_constant_grids`,
  `Papers.arxiv_2502_03265.taQNWRStepWith_eq_fixedGrid_of_constant_grids`,
  `Papers.arxiv_2502_03265.taQNWROperator`,
  `Papers.arxiv_2502_03265.taQNWRStep`,
  `Papers.arxiv_2502_03265.taQNWROperator_eq_fixedGrid_of_constant_grids`,
  `Papers.arxiv_2502_03265.taQNWRStep_eq_fixedGrid_of_constant_grids`:
  fixed-grid QNWR, time-adaptive QNWR on an auxiliary fixed time grid `\mathcal{T}_{QN}` (for
  any `ContinuousGridInterpolator` as well as piecewise linear interpolation), and exact
  reduction to fixed-grid QNWR when both sub-solvers use constant time grids and
  `\mathcal{T}_{QN} = \mathcal{T}_2`.
- `Papers.arxiv_2502_03265.cflMatchedStepSize`,
  `Papers.arxiv_2502_03265.piStepSizeController`,
  `Papers.arxiv_2502_03265.deadBeatStepSizeController`,
  `Papers.arxiv_2502_03265.lameFirstParam`,
  `Papers.arxiv_2502_03265.lameShearModulus`:
  CFL-matched time-step formula, PI and dead-beat adaptive time-step controllers, and linear
  elasticity Lamé parameters from the numerical test sections.

## Source correspondence

- Coupled ODEs & Gauss–Seidel waveform iteration (`waveformIterations.tex`, lines 4–14):
  `CoupledODESystem`, `CoupledODESystem.IsSolution`, `CoupledODESystem.IsGaussSeidelStep`,
  `CoupledODESystem.isSolution_iff_gaussSeidel_fixedPoint`.
- Interface-coupled PDE waveform iterations & relaxation (`waveformIterations.tex`, lines 57–89):
  `continuousPoincareSteklovStep`, `fixedGridWROperatorWith`, `fixedGridWROperator`,
  `taRelaxationStepWith`, `taRelaxationStep`.
- Fixed-grid & time-adaptive QNWR (`QuasiNewton.tex`, lines 5–80): `wrResidual`,
  `wrModifiedResidual`, `wrResidual_eq_neg_wrModifiedResidual`, `fixedGridQNWRStep`,
  `taQNWROperatorWith`, `taQNWRStepWith`, `taQNWROperatorWith_eq_fixedGrid_of_constant_grids`,
  `taQNWRStepWith_eq_fixedGrid_of_constant_grids`, `taQNWROperator`, `taQNWRStep`,
  `taQNWROperator_eq_fixedGrid_of_constant_grids`, `taQNWRStep_eq_fixedGrid_of_constant_grids`.
- CFL step sizes, PI / dead-beat controllers, and Lamé parameters (`heatTestCase.tex`,
  lines 49–61; `FSITestCase.tex`, lines 30–36): `cflMatchedStepSize`, `piStepSizeController`,
  `deadBeatStepSizeController`, `lameFirstParam`, `lameShearModulus`.

## Formalization Notes

- The `*With` operators and theorems formalize Sections 2.1 and 3.1–3.2 for an arbitrary
  continuous grid interpolant `I : ContinuousGridInterpolator d Tf` (Definition 2,
  `waveformIterations.tex`, lines 30–32), while the unparameterized variants (`fixedGridWROperator`,
  `taRelaxationStep`, `taQNWROperator`, `taQNWRStep`, etc.) specialize `I` to
  `ContinuousGridInterpolator.piecewiseLinear d Tf`.
- **Residual-difference sign convention (`QuasiNewton.tex`, lines 43, 67, 76)**: Fixed-grid QNWR
  uses `V_k = [-r(x^1) + r(x^0), ..., -r(x^k) + r(x^{k-1})]` (line 43) with the `+` update
  `\hat{x}^k + W_k (V_k^T V_k)^{-1} V_k^T r(x^k)`. In time-adaptive QNWR, line 67 keeps the `+`
  update while line 76 omits the leading minus sign in `V_k^{QN}`; `taQNWRStepWith` and
  `taQNWRStep` keep the `+` update of line 67 and require `V_QN` to use the consistent `-r_{QN}`
  difference convention of line 43 so that `taQNWRStep_eq_fixedGrid_of_constant_grids` holds
  identically when `\mathcal{T}_{QN} = \mathcal{T}_2`.
-/

public section

namespace Papers.arxiv_2502_03265

open Filter Set
open scoped Matrix

/-! ### 1. Continuous coupled ODEs and Gauss–Seidel waveform iteration -/

/-- A coupled ODE system `\dot{w} = g(w, v)`, `\dot{v} = h(v, w)` on `[0, T_f]` with initial
values `w(0) = w_0` and `v(0) = v_0`. -/
structure CoupledODESystem (dw dv : ℕ) (Tf : ℝ) where
  /-- Right-hand side `g(w, v)` of the first subsystem. -/
  g : (Fin dw → ℝ) → (Fin dv → ℝ) → (Fin dw → ℝ)
  /-- Right-hand side `h(v, w)` of the second subsystem. -/
  h : (Fin dv → ℝ) → (Fin dw → ℝ) → (Fin dv → ℝ)
  /-- Initial condition `w_0` for the first subsystem. -/
  w₀ : Fin dw → ℝ
  /-- Initial condition `v_0` for the second subsystem. -/
  v₀ : Fin dv → ℝ

namespace CoupledODESystem

/-- A pair of trajectories `(w, v)` solves `sys` on `[0, T_f]` when initial conditions hold and
both differential equations are satisfied pointwise on `[0, T_f]`. -/
@[expose] def IsSolution {dw dv : ℕ} {Tf : ℝ} (sys : CoupledODESystem dw dv Tf)
    (w : ℝ → Fin dw → ℝ) (v : ℝ → Fin dv → ℝ) : Prop :=
  w 0 = sys.w₀ ∧ v 0 = sys.v₀ ∧
    ∀ t ∈ Icc 0 Tf,
      HasDerivAt w (sys.g (w t) (v t)) t ∧ HasDerivAt v (sys.h (v t) (w t)) t

/-- One continuous Gauss–Seidel waveform iteration step `(w^{k+1}, v^{k+1})` given `v^k`:
first solve `\dot{w}^{k+1} = g(w^{k+1}, v^k)` with `w^{k+1}(0) = w_0`, then solve
`\dot{v}^{k+1} = h(v^{k+1}, w^{k+1})` with `v^{k+1}(0) = v_0`. -/
@[expose] def IsGaussSeidelStep {dw dv : ℕ} {Tf : ℝ} (sys : CoupledODESystem dw dv Tf)
    (vPrev : ℝ → Fin dv → ℝ) (wNext : ℝ → Fin dw → ℝ) (vNext : ℝ → Fin dv → ℝ) : Prop :=
  wNext 0 = sys.w₀ ∧
    (∀ t ∈ Icc 0 Tf, HasDerivAt wNext (sys.g (wNext t) (vPrev t)) t) ∧
    vNext 0 = sys.v₀ ∧
    (∀ t ∈ Icc 0 Tf, HasDerivAt vNext (sys.h (vNext t) (wNext t)) t)

/-- A trajectory pair `(w, v)` is a fixed point of the continuous Gauss–Seidel waveform
iteration if and only if it solves the coupled ODE system. -/
theorem isSolution_iff_gaussSeidel_fixedPoint {dw dv : ℕ} {Tf : ℝ}
    (sys : CoupledODESystem dw dv Tf) (w : ℝ → Fin dw → ℝ) (v : ℝ → Fin dv → ℝ) :
    sys.IsSolution w v ↔ sys.IsGaussSeidelStep v w v := by
  constructor
  · rintro ⟨hw0, hv0, hode⟩
    exact ⟨hw0, fun t ht ↦ (hode t ht).1, hv0, fun t ht ↦ (hode t ht).2⟩
  · rintro ⟨hw0, hgw, hv0, hhv⟩
    exact ⟨hw0, hv0, fun t ht ↦ ⟨hgw t ht, hhv t ht⟩⟩

end CoupledODESystem

/-! ### 2. Poincaré–Steklov waveform iterations and Quasi-Newton updates -/

section WaveformOperators

/-- Continuous Gauss–Seidel waveform step for interface-coupled PDEs with Poincaré–Steklov
operators `\mathcal{S}_1, \mathcal{S}_2`. -/
@[expose] def continuousPoincareSteklovStep {X₁ X₂ : Type*}
    (𝒮₁ : X₂ → X₁) (𝒮₂ : X₁ → X₂) (x₂ : X₂) : X₁ × X₂ :=
  let x₁ := 𝒮₁ x₂
  (x₁, 𝒮₂ x₁)

/-- Discrete fixed-grid Poincaré–Steklov waveform operator
`H(x_2) = S_2 \circ \mathbf{I}_{\mathcal{T}_1} \circ S_1(\mathbf{I}_{\mathcal{T}_2}(x_2))`
on `\mathbb{R}^{d N_2}` for a general continuous grid interpolator `I`. -/
@[expose] def fixedGridWROperatorWith {N₁ N₂ d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (x₂ : Fin N₂ × Fin d → ℝ) : Fin N₂ × Fin d → ℝ :=
  S₂ (I.interp 𝒯₁ (S₁ (I.interp 𝒯₂ x₂)))

/-- Discrete fixed-grid Poincaré–Steklov waveform operator
`H(x_2) = S_2 \circ \mathbf{I}_{\mathcal{T}_1} \circ S_1(\mathbf{I}_{\mathcal{T}_2}(x_2))`
on `\mathbb{R}^{d N_2}` using continuous piecewise linear interpolation `gridInterp`. -/
@[expose] noncomputable def fixedGridWROperator {N₁ N₂ d : ℕ} {Tf : ℝ}
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (x₂ : Fin N₂ × Fin d → ℝ) : Fin N₂ × Fin d → ℝ :=
  fixedGridWROperatorWith (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯₁ 𝒯₂ S₁ S₂ x₂

/-- Standard fixed-point residual `r(x) = H(x) - x`. -/
@[expose] def wrResidual {V : Type*} [Sub V] (H : V → V) (x : V) : V :=
  H x - x

/-- Modified residual `\tilde{r}(x) = H^{-1}(x) - x` used in Quasi-Newton methods. -/
@[expose] def wrModifiedResidual {V : Type*} [Sub V] (Hinv : V → V) (x : V) : V :=
  Hinv x - x

/-- Relationship between the standard residual `r(x) = H(x) - x` and the modified residual
`\tilde{r}(\hat{x}) = H^{-1}(\hat{x}) - \hat{x}` at `\hat{x} = H(x)`:
`r(x) = -\tilde{r}(H(x))`. -/
theorem wrResidual_eq_neg_wrModifiedResidual {V : Type*} [AddCommGroup V]
    {H Hinv : V → V} (hinv : Function.LeftInverse Hinv H) (x : V) :
    wrResidual H x = -wrModifiedResidual Hinv (H x) := by
  simp [wrResidual, wrModifiedResidual, hinv x]

/-- Time-adaptive relaxation update
`x_2^{\mathrm{new}} = \theta \hat{x}_2^k + (1 - \theta)
\mathbf{I}_{\mathcal{T}_2^k}(x_2^k)(\mathcal{T}_2^{k+1})` for a general continuous grid
interpolator `I`. -/
@[expose] def taRelaxationStepWith {N_old N_new d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯_old : TimeGrid N_old Tf) (𝒯_new : TimeGrid N_new Tf)
    (θ : ℝ) (xHat : Fin N_new × Fin d → ℝ) (xOld : Fin N_old × Fin d → ℝ) :
    Fin N_new × Fin d → ℝ :=
  θ • xHat + (1 - θ) • I.sample 𝒯_old 𝒯_new xOld

/-- Time-adaptive relaxation update
`x_2^{\mathrm{new}} = \theta \hat{x}_2^k + (1 - \theta)
\mathbf{I}_{\mathcal{T}_2^k}(x_2^k)(\mathcal{T}_2^{k+1})` using continuous piecewise linear
interpolation. -/
@[expose] noncomputable def taRelaxationStep {N_old N_new d : ℕ} {Tf : ℝ}
    (𝒯_old : TimeGrid N_old Tf) (𝒯_new : TimeGrid N_new Tf)
    (θ : ℝ) (xHat : Fin N_new × Fin d → ℝ) (xOld : Fin N_old × Fin d → ℝ) :
    Fin N_new × Fin d → ℝ :=
  taRelaxationStepWith (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯_old 𝒯_new θ xHat xOld

/-- Fixed-grid Quasi-Newton waveform relaxation (QNWR) update
`x^{k+1} = \hat{x}^k + W_k (V_k^T V_k)^{-1} V_k^T r(x^k)` where `\hat{x}^k = H(x^k)`. -/
@[expose] noncomputable def fixedGridQNWRStep {m k : ℕ} [Fintype (Fin m)]
    (H : (Fin m → ℝ) → (Fin m → ℝ))
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin k) ℝ)
    (x : Fin m → ℝ) : Fin m → ℝ :=
  H x + (W * (Vᵀ * V)⁻¹ * Vᵀ) *ᵥ wrResidual H x

/-- A time-adaptive discrete interface solver `S^{TA}` mapping continuous interface trajectories
`u : \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R})` to a dynamically chosen node count `N`,
time grid `\mathcal{T} : \mathrm{TimeGrid}\, N\, T_f`, and nodal interface vector
`y : \mathrm{Fin}\, N \times \mathrm{Fin}\, d \to \mathbb{R}`. -/
structure TimeAdaptiveSolver (d : ℕ) (Tf : ℝ) where
  /-- Dynamic node count produced by the adaptive solver. -/
  numNodes : (ℝ → Fin d → ℝ) → ℕ
  /-- Dynamic time grid produced by the adaptive solver. -/
  grid : ∀ u : ℝ → Fin d → ℝ, TimeGrid (numNodes u) Tf
  /-- Discrete interface values on the dynamic time grid. -/
  values : ∀ u : ℝ → Fin d → ℝ, Fin (numNodes u) × Fin d → ℝ

/-- Time-adaptive waveform operator evaluated on the fixed auxiliary Quasi-Newton grid
`\mathcal{T}_{QN}` for a general continuous grid interpolator `I`:
`H_{QN}(x_{QN}) = \mathbf{I}_{\mathcal{T}_2^{k+1}} \circ S_2^{TA} \circ
\mathbf{I}_{\mathcal{T}_1^{k+1}} \circ
S_1^{TA}(\mathbf{I}_{\mathcal{T}_{QN}}(x_{QN}))(\mathcal{T}_{QN})`. -/
@[expose] def taQNWROperatorWith {N_QN d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯_QN : TimeGrid N_QN Tf)
    (S₁ : TimeAdaptiveSolver d Tf) (S₂ : TimeAdaptiveSolver d Tf)
    (x_QN : Fin N_QN × Fin d → ℝ) : Fin N_QN × Fin d → ℝ :=
  let u₀ := I.interp 𝒯_QN x_QN
  let u₁ := I.interp (S₁.grid u₀) (S₁.values u₀)
  I.sample (S₂.grid u₁) 𝒯_QN (S₂.values u₁)

/-- Time-adaptive Quasi-Newton waveform relaxation (QNWR) step on the fixed auxiliary time grid
`\mathcal{T}_{QN}` for a general continuous grid interpolator `I`:
`x_{QN}^{k+1} = \hat{x}_{QN}^{k+1} + W_k^{QN} ((V_k^{QN})^T V_k^{QN})^{-1}
(V_k^{QN})^T r_{QN}(x_{QN}^k)` (using the `[-r_{QN}(x_{QN}^1) + r_{QN}(x_{QN}^0), ...]` convention
of `QuasiNewton.tex`, line 43, paired with the `+` update of line 67 rather than the omitted minus
sign in line 76). -/
@[expose] noncomputable def taQNWRStepWith {N_QN d k : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯_QN : TimeGrid N_QN Tf)
    (S₁ : TimeAdaptiveSolver d Tf) (S₂ : TimeAdaptiveSolver d Tf)
    (V_QN : Matrix (Fin N_QN × Fin d) (Fin k) ℝ)
    (W_QN : Matrix (Fin N_QN × Fin d) (Fin k) ℝ)
    (x_QN : Fin N_QN × Fin d → ℝ) : Fin N_QN × Fin d → ℝ :=
  let H_QN := taQNWROperatorWith I 𝒯_QN S₁ S₂
  H_QN x_QN + (W_QN * (V_QNᵀ * V_QN)⁻¹ * V_QNᵀ) *ᵥ wrResidual H_QN x_QN

/-- Time-adaptive waveform operator evaluated on the fixed auxiliary Quasi-Newton grid
`\mathcal{T}_{QN}` using continuous piecewise linear interpolation `gridInterp`. -/
@[expose] noncomputable def taQNWROperator {N_QN d : ℕ} {Tf : ℝ}
    (𝒯_QN : TimeGrid N_QN Tf)
    (S₁ : TimeAdaptiveSolver d Tf) (S₂ : TimeAdaptiveSolver d Tf)
    (x_QN : Fin N_QN × Fin d → ℝ) : Fin N_QN × Fin d → ℝ :=
  taQNWROperatorWith (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯_QN S₁ S₂ x_QN

/-- Time-adaptive Quasi-Newton waveform relaxation (QNWR) step on the fixed auxiliary time grid
`\mathcal{T}_{QN}` using continuous piecewise linear interpolation `gridInterp`. -/
@[expose] noncomputable def taQNWRStep {N_QN d k : ℕ} {Tf : ℝ}
    (𝒯_QN : TimeGrid N_QN Tf)
    (S₁ : TimeAdaptiveSolver d Tf) (S₂ : TimeAdaptiveSolver d Tf)
    (V_QN : Matrix (Fin N_QN × Fin d) (Fin k) ℝ)
    (W_QN : Matrix (Fin N_QN × Fin d) (Fin k) ℝ)
    (x_QN : Fin N_QN × Fin d → ℝ) : Fin N_QN × Fin d → ℝ :=
  taQNWRStepWith (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯_QN S₁ S₂ V_QN W_QN x_QN

/-- Construct a `TimeAdaptiveSolver` from a fixed-grid solver `S` on a constant grid `𝒯`. -/
@[expose] def TimeAdaptiveSolver.ofFixedGrid {N d : ℕ} {Tf : ℝ}
    (𝒯 : TimeGrid N Tf) (S : (ℝ → Fin d → ℝ) → (Fin N × Fin d → ℝ)) :
    TimeAdaptiveSolver d Tf where
  numNodes := fun _ ↦ N
  grid := fun _ ↦ 𝒯
  values := S

/-- For any continuous grid interpolator `I`, when both sub-solvers use constant time grids
`\mathcal{T}_1` and `\mathcal{T}_2` and `\mathcal{T}_{QN} = \mathcal{T}_2`, the time-adaptive
operator `taQNWROperatorWith I` reduces identically to `fixedGridWROperatorWith I`. -/
theorem taQNWROperatorWith_eq_fixedGrid_of_constant_grids {N₁ N₂ d : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (x₂ : Fin N₂ × Fin d → ℝ) :
    taQNWROperatorWith I 𝒯₂ (TimeAdaptiveSolver.ofFixedGrid 𝒯₁ S₁)
      (TimeAdaptiveSolver.ofFixedGrid 𝒯₂ S₂) x₂ =
      fixedGridWROperatorWith I 𝒯₁ 𝒯₂ S₁ S₂ x₂ := by
  funext ⟨i, j⟩
  exact I.node_eq 𝒯₂ _ i j

/-- For any continuous grid interpolator `I`, under constant sub-solver time grids
`\mathcal{T}_1, \mathcal{T}_2` and `\mathcal{T}_{QN} = \mathcal{T}_2`, each time-adaptive
QNWR step coincides identically with the fixed-grid QNWR step. -/
theorem taQNWRStepWith_eq_fixedGrid_of_constant_grids {N₁ N₂ d k : ℕ} {Tf : ℝ}
    (I : ContinuousGridInterpolator d Tf)
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (V : Matrix (Fin N₂ × Fin d) (Fin k) ℝ)
    (W : Matrix (Fin N₂ × Fin d) (Fin k) ℝ)
    (x₂ : Fin N₂ × Fin d → ℝ) :
    taQNWRStepWith I 𝒯₂ (TimeAdaptiveSolver.ofFixedGrid 𝒯₁ S₁)
      (TimeAdaptiveSolver.ofFixedGrid 𝒯₂ S₂) V W x₂ =
      let H := fixedGridWROperatorWith I 𝒯₁ 𝒯₂ S₁ S₂
      H x₂ + (W * (Vᵀ * V)⁻¹ * Vᵀ) *ᵥ wrResidual H x₂ := by
  have hop : taQNWROperatorWith I 𝒯₂ (TimeAdaptiveSolver.ofFixedGrid 𝒯₁ S₁)
      (TimeAdaptiveSolver.ofFixedGrid 𝒯₂ S₂) = fixedGridWROperatorWith I 𝒯₁ 𝒯₂ S₁ S₂ := by
    funext y
    exact taQNWROperatorWith_eq_fixedGrid_of_constant_grids I 𝒯₁ 𝒯₂ S₁ S₂ y
  simp only [taQNWRStepWith, hop]

/-- When both sub-solvers use constant time grids `\mathcal{T}_1` and `\mathcal{T}_2`, and the
auxiliary grid is chosen as `\mathcal{T}_{QN} = \mathcal{T}_2`, the time-adaptive operator
`taQNWROperator` reduces identically to `fixedGridWROperator`. -/
theorem taQNWROperator_eq_fixedGrid_of_constant_grids {N₁ N₂ d : ℕ} {Tf : ℝ}
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (x₂ : Fin N₂ × Fin d → ℝ) :
    taQNWROperator 𝒯₂ (TimeAdaptiveSolver.ofFixedGrid 𝒯₁ S₁)
      (TimeAdaptiveSolver.ofFixedGrid 𝒯₂ S₂) x₂ =
      fixedGridWROperator 𝒯₁ 𝒯₂ S₁ S₂ x₂ :=
  taQNWROperatorWith_eq_fixedGrid_of_constant_grids
    (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯₁ 𝒯₂ S₁ S₂ x₂

/-- Under constant sub-solver time grids `\mathcal{T}_1, \mathcal{T}_2` and
`\mathcal{T}_{QN} = \mathcal{T}_2`, each time-adaptive QNWR step coincides identically with
the fixed-grid QNWR step. -/
theorem taQNWRStep_eq_fixedGrid_of_constant_grids {N₁ N₂ d k : ℕ} {Tf : ℝ}
    (𝒯₁ : TimeGrid N₁ Tf) (𝒯₂ : TimeGrid N₂ Tf)
    (S₁ : (ℝ → Fin d → ℝ) → (Fin N₁ × Fin d → ℝ))
    (S₂ : (ℝ → Fin d → ℝ) → (Fin N₂ × Fin d → ℝ))
    (V : Matrix (Fin N₂ × Fin d) (Fin k) ℝ)
    (W : Matrix (Fin N₂ × Fin d) (Fin k) ℝ)
    (x₂ : Fin N₂ × Fin d → ℝ) :
    taQNWRStep 𝒯₂ (TimeAdaptiveSolver.ofFixedGrid 𝒯₁ S₁)
      (TimeAdaptiveSolver.ofFixedGrid 𝒯₂ S₂) V W x₂ =
      let H := fixedGridWROperator 𝒯₁ 𝒯₂ S₁ S₂
      H x₂ + (W * (Vᵀ * V)⁻¹ * Vᵀ) *ᵥ wrResidual H x₂ :=
  taQNWRStepWith_eq_fixedGrid_of_constant_grids
    (ContinuousGridInterpolator.piecewiseLinear d Tf) 𝒯₁ 𝒯₂ S₁ S₂ V W x₂

end WaveformOperators

/-! ### 3. Step-size controllers and material parameters from Sections 4–5 -/

section ControllersAndParameters

/-- CFL-matched fixed time step size
`\Delta t_1 = T_f / (\max(1, \lfloor (\alpha_1 \lambda_2) / (\alpha_2 \lambda_1) \rfloor) N)`
for coupled heat transfer simulations. -/
@[expose] noncomputable def cflMatchedStepSize (Tf : ℝ) (N : ℕ)
    (α₁ lam₁ α₂ lam₂ : ℝ) : ℝ :=
  Tf / ((max 1 (Int.toNat ⌊(α₁ * lam₂) / (α₂ * lam₁)⌋) : ℕ) * (N : ℝ))

/-- For `0 < T_f` and `0 < N`, `cflMatchedStepSize` is strictly positive. -/
lemma cflMatchedStepSize_pos {Tf : ℝ} {N : ℕ} (hTf : 0 < Tf) (hN : 0 < N)
    (α₁ lam₁ α₂ lam₂ : ℝ) :
    0 < cflMatchedStepSize Tf N α₁ lam₁ α₂ lam₂ := by
  unfold cflMatchedStepSize
  have hm : (0 : ℝ) < (max 1 (Int.toNat ⌊(α₁ * lam₂) / (α₂ * lam₁)⌋) : ℕ) := by
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  exact div_pos hTf (mul_pos hm (Nat.cast_pos.mpr hN))

/-- PI time-step controller
`\Delta t^{n+1} = \Delta t^n (TOL_{TA} / \|l^{n+1}\|_2)^{1/12} (TOL_{TA} / \|l^n\|_2)^{1/12}`
used for adaptive SDIRK2 integration in the heat transfer experiments. -/
@[expose] noncomputable def piStepSizeController (dtPrev tolTA errCurr errPrev : ℝ) : ℝ :=
  dtPrev * (tolTA / errCurr) ^ ((1 : ℝ) / 12) * (tolTA / errPrev) ^ ((1 : ℝ) / 12)

/-- Dead-beat time-step controller
`\Delta t^{n+1} = \Delta t^n (TOL_{TA} / \|l^{n+1}\|_2)^{1/2}`
used for adaptive SDIRK2 integration of the elastic beam in the FSI test case. -/
@[expose] noncomputable def deadBeatStepSizeController (dtPrev tolTA errCurr : ℝ) : ℝ :=
  dtPrev * (tolTA / errCurr) ^ ((1 : ℝ) / 2)

/-- First Lamé parameter `\lambda = E \nu / ((1 + \nu)(1 - 2\nu))` of an isotropic linear
elastic solid with Young's modulus `E` and Poisson ratio `\nu`. -/
@[expose] noncomputable def lameFirstParam (E ν : ℝ) : ℝ :=
  (E * ν) / ((1 + ν) * (1 - 2 * ν))

/-- Shear modulus (second Lamé parameter) `\mu = E / (2(1 + \nu))` of an isotropic linear
elastic solid with Young's modulus `E` and Poisson ratio `\nu`. -/
@[expose] noncomputable def lameShearModulus (E ν : ℝ) : ℝ :=
  E / (2 * (1 + ν))

end ControllersAndParameters

end Papers.arxiv_2502_03265
