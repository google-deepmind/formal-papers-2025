module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_19890.ComparisonPrinciple

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variable-Scaling Physics-Informed Neural Networks (VS-PINNs) and Scaled HJB Conjugacy

This module formalizes Sections 3.1 and 3.2 (`main.tex:277-382`) of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`), including:

1. **PINN collocation and continuous $L^2$ residual/boundary loss functionals** (`\eqref{eq:loss}`,
   `\eqref{problem}`, `\eqref{eq:problem_main}`, `\eqref{g}`), connecting the paper's HJB and
   linear transport operators $\mathcal{D}, \mathcal{D}^0$ directly to
   `NeuralNetwork.pinnLoss` as well as Lebesgue $L^2$ residual integrals.
2. **Affine variable scaling** $\hat{x} = N_x x + b_x$, $\hat{y} = N_y y + b_y$ ($N_x, N_y > 0$),
   the chain-rule gradient identity (`main.tex:345-349`), quantitative stiffness reduction by
   $N^{-1}$ under isotropic scaling $N_x = N_y = N$ (`main.tex:333-336`), the scaled operators
   $\hat{\mathcal{D}}$ and $\hat{\mathcal{D}}^0$ (`main.tex:351-357`), and exact classical and
   Crandall–Lions viscosity conjugacy between $u$ on $\Omega$ and $\hat{u}$ on
   $\hat{\Omega} = (b_x, \infty) \times (N_y \mu + b_y, \infty)$.
3. **Erratum 2 counterexample and sharp repair** (`main.tex:361-366` `\eqref{g-bar}`,
   `main.tex:375-380`): disproof of literal boundary evaluation at $(0, \hat{y})$ and
   $(\hat{x}, \mu)$ (`not_exists_literalScaledBoundary`) with standing-hypothesis witness
   (`literalScaledBoundary_standing_nonvacuous`), and proof of unique scaled viscosity solvability
   under the repaired boundary evaluation at $(b_x, \hat{y})$ and $(\hat{x}, N_y \mu + b_y)$
   (`scaledMinEradicationTime_isUniqueScaledViscositySol`).

## Main declarations

* `Papers.arxiv_2502_19890.sirBoundaryData`, `hjbPINNCollocationLoss`,
  `linearPINNCollocationLoss`, `hjbContinuousResidualLoss`: boundary data $g$, finite collocation
  PINN losses (`\eqref{eq:loss}`), and continuous Lebesgue $L^2$ PDE residual loss.
* `Papers.arxiv_2502_19890.scaleState`, `unscaleState`, `scaledFun`, `recoverFun`,
  `scaledOpenDomain`, `scaledClosedDomain`, `scaledDirichletBoundary`: affine variable-scaling
  bijections and scaled state domains (`main.tex:338-344`).
* `Papers.arxiv_2502_19890.gradient_recoverFun`, `norm_gradient_scaledFun_eq_div`: exact chain
  rule for $\nabla u$ and $\nabla \hat{u}$ and stiffness reduction by factor $N$ (`main.tex:335`,
  `346-349`).
* `Papers.arxiv_2502_19890.scaledHJBHamiltonian`, `scaledLinearHamiltonian`,
  `scaledHJBOperator`, `scaledLinearOperator`: scaled differential operators $\hat{\mathcal{D}}$
  and $\hat{\mathcal{D}}^0$ (`main.tex:351-357`) and operator conjugacy theorems.
* `Papers.arxiv_2502_19890.IsScaledHJBViscositySubsol`, `IsScaledHJBViscositySupersol`,
  `IsScaledHJBViscositySol`, `isScaledHJBViscositySol_iff_recoverFun`,
  `scaledMinEradicationTime_isUniqueScaledViscositySol`: viscosity equivalence and unique scaled
  HJB viscosity solution with repaired boundary data.
* `Papers.arxiv_2502_19890.not_exists_literalScaledBoundary`,
  `literalScaledBoundary_standing_nonvacuous`: Erratum 2 disproof and standing witness.

## Source correspondence

* `main.tex` (`arXiv:2502.19890v1`):
  - Section 3.1 (lines 280–317): `\eqref{eq:loss}`, `\eqref{problem}`, `\eqref{eq:problem_main}`,
    `\eqref{g}`.
  - Section 3.2 (lines 328–382): variable scaling, `\eqref{g-bar}`, and scaled loss formulation.

## Formalization Notes

Equation `\eqref{g-bar}` (`main.tex:361-366`) and the display at `main.tex:375-380` evaluate the
scaled boundary conditions at $\hat{x} = 0$ and $\hat{y} = \mu$ instead of the transformed boundary
lines $\hat{x} = b_x$ and $\hat{y} = N_y \mu + b_y$. Even for $b_x = b_y = 0$, whenever $N_y \ne 1$
(e.g. $N_y = 1/2$), the two branches contradict each other at $(0, \mu)$
(`not_exists_literalScaledBoundary`). Replacing $\hat{x} = 0$ by $\hat{x} = b_x$ and
$\hat{y} = \mu$ by $\hat{y} = N_y \mu + b_y$ restores exact equivalence with `\eqref{g}`
(`scaledMinEradicationTime_isUniqueScaledViscositySol`).
-/

namespace Papers.arxiv_2502_19890

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

public section

/-! ### 1. Unscaled PINN Loss Formulation and Boundary Data (`Section 3.1`) -/

private lemma inner_euclid2 (z w : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  conv_lhs => rw [euclid2_eta z, euclid2_eta w]
  exact inner_stateVec (z 0) (z 1) (w 0) (w 1)

private lemma norm_sq_euclid2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid2]; ring

private lemma continuous_coord (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) = ⇑(coordCLM i) :=
    funext fun z ↦ (coordCLM_apply i z).symm
  rw [heq]; exact (coordCLM i).continuous

private lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n fun z : EuclideanSpace ℝ (Fin 2) ↦ z i := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) = ⇑(coordCLM i) :=
    funext fun z ↦ (coordCLM_apply i z).symm
  rw [heq]; exact (coordCLM i).contDiff

private lemma hasFDerivAt_coord (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) (coordCLM i) z := by
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) = ⇑(coordCLM i) :=
    funext fun w ↦ (coordCLM_apply i w).symm
  rw [heq]; exact (coordCLM i).hasFDerivAt

/-- Exact Dirichlet boundary data $g$ on $\Gamma_D$ (`\eqref{g}`, `main.tex:311-316, 369-372`):
$g(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ on $\{0\} \times [\mu, \infty)$ and $g(x, \mu) = 0$ on
$[0, \gamma / \beta] \times \{\mu\}$ (consistent at the corner $(0, \mu)$ where $\ln 1 = 0$). -/
noncomputable def sirBoundaryData (γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z 0 = 0 then Real.log (z 1 / μ) / γ else 0

/-- Definitional expansion of `sirBoundaryData`. -/
lemma sirBoundaryData_def (γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sirBoundaryData γ μ z = if z 0 = 0 then Real.log (z 1 / μ) / γ else 0 := by rfl

/-- Left-axis evaluation $g(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ (`\eqref{g}`). -/
@[simp]
theorem sirBoundaryData_zero_left (γ μ y : ℝ) :
    sirBoundaryData γ μ (stateVec 0 y) = Real.log (y / μ) / γ := by
  simp [sirBoundaryData]

/-- Bottom-segment evaluation $g(x, \mu) = 0$ for all $x \in \mathbb{R}$ when $\mu \ne 0$
(`\eqref{g}`). -/
theorem sirBoundaryData_threshold (γ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (x : ℝ) :
    sirBoundaryData γ μ (stateVec x μ) = 0 := by
  rw [sirBoundaryData_def]
  split_ifs with hx0
  · simp [div_self hμ]
  · rfl

/-- Both $u$ and $u^{r_0}$ coincide with `sirBoundaryData γ μ` on the entire Dirichlet boundary
`sirDirichletBoundary β γ μ` (`\eqref{g}`, `main.tex:311-316`). -/
theorem minEradicationTimeVec_and_immediate_eq_sirBoundaryData {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirDirichletBoundary β γ μ) :
    minEradicationTimeVec β γ μ z = sirBoundaryData γ μ z ∧
      eradicationTimeVec β γ μ immediateControl z = sirBoundaryData γ μ z := by
  rcases mem_sirDirichletBoundary_iff.mp hz with ⟨hz0, hz1⟩ | ⟨hz0, hz_le, hz1⟩
  · have h_eta : z = stateVec 0 (z 1) := by ext i; fin_cases i <;> simp [hz0]
    have hm_eq : minEradicationTimeVec β γ μ z =
        minEradicationTimeVec β γ μ (stateVec 0 (z 1)) := congrArg _ h_eta
    have he_eq : eradicationTimeVec β γ μ immediateControl z =
        eradicationTimeVec β γ μ immediateControl (stateVec 0 (z 1)) := congrArg _ h_eta
    have hb_eq : sirBoundaryData γ μ z = sirBoundaryData γ μ (stateVec 0 (z 1)) :=
      congrArg _ h_eta
    rw [hm_eq, he_eq, hb_eq, sirBoundaryData_zero_left, minEradicationTimeVec_stateVec,
      eradicationTimeVec_stateVec, minEradicationTime_zero_left hβ hγ hμ hz1,
      eradicationTime_zero_left hβ hγ hμ immediateControl_mem_admissibleControls hz1]
    exact ⟨rfl, rfl⟩
  · have h_eta : z = stateVec (z 0) μ := by ext i; fin_cases i <;> simp [hz1]
    have hm_eq : minEradicationTimeVec β γ μ z =
        minEradicationTimeVec β γ μ (stateVec (z 0) μ) := congrArg _ h_eta
    have he_eq : eradicationTimeVec β γ μ immediateControl z =
        eradicationTimeVec β γ μ immediateControl (stateVec (z 0) μ) := congrArg _ h_eta
    have hb_eq : sirBoundaryData γ μ z = sirBoundaryData γ μ (stateVec (z 0) μ) :=
      congrArg _ h_eta
    rw [hm_eq, he_eq, hb_eq, sirBoundaryData_threshold γ hμ.ne' (z 0),
      minEradicationTimeVec_stateVec, eradicationTimeVec_stateVec,
      minEradicationTime_threshold hβ hγ hμ hz0 hz_le,
      eradicationTime_eq_zero_of_le hβ hγ hμ immediateControl_mem_admissibleControls
        hz0 hz_le hμ.le le_rfl]
    exact ⟨rfl, rfl⟩

/-- Empirical PINN weighted collocation loss (`\eqref{eq:loss}`, `main.tex:289-297`) for the
nonlinear HJB equation $\mathcal{D}[v] = 1$ with boundary values $g$, instantiated via
`NeuralNetwork.pinnLoss`. -/
noncomputable def hjbPINNCollocationLoss (β γ μ w_r w_b : ℝ) {ι_r ι_b : Type*}
    [Fintype ι_r] [Fintype ι_b]
    (x_r : ι_r → EuclideanSpace ℝ (Fin 2)) (x_b : ι_b → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_r w_b (hjbOperator β γ) (fun _ ↦ (1 : ℝ)) id (sirBoundaryData γ μ)
    x_r x_b v

/-- Definitional expansion of `hjbPINNCollocationLoss`. -/
lemma hjbPINNCollocationLoss_def (β γ μ w_r w_b : ℝ) {ι_r ι_b : Type*}
    [Fintype ι_r] [Fintype ι_b]
    (x_r : ι_r → EuclideanSpace ℝ (Fin 2)) (x_b : ι_b → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    hjbPINNCollocationLoss β γ μ w_r w_b x_r x_b v =
      NeuralNetwork.pinnLoss w_r w_b (hjbOperator β γ) (fun _ ↦ (1 : ℝ)) id (sirBoundaryData γ μ)
        x_r x_b v := by rfl

/-- Empirical PINN weighted collocation loss (`\eqref{eq:loss}`, `main.tex:289-297, 308`) for the
linear transport equation $\mathcal{D}^0[v] = 1$ with boundary values $g$. -/
noncomputable def linearPINNCollocationLoss (β γ μ w_r w_b : ℝ) {ι_r ι_b : Type*}
    [Fintype ι_r] [Fintype ι_b]
    (x_r : ι_r → EuclideanSpace ℝ (Fin 2)) (x_b : ι_b → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_r w_b (linearTransportOperator β γ) (fun _ ↦ (1 : ℝ)) id
    (sirBoundaryData γ μ) x_r x_b v

/-- Definitional expansion of `linearPINNCollocationLoss`. -/
lemma linearPINNCollocationLoss_def (β γ μ w_r w_b : ℝ) {ι_r ι_b : Type*}
    [Fintype ι_r] [Fintype ι_b]
    (x_r : ι_r → EuclideanSpace ℝ (Fin 2)) (x_b : ι_b → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    linearPINNCollocationLoss β γ μ w_r w_b x_r x_b v =
      NeuralNetwork.pinnLoss w_r w_b (linearTransportOperator β γ) (fun _ ↦ (1 : ℝ)) id
        (sirBoundaryData γ μ) x_r x_b v := by rfl

/-- Continuous Lebesgue $L^2(\Omega_0)$ PDE residual loss
$\int_{(x, y) \in \Omega_0} (\mathcal{D}[v](x, y) - 1)^2\,dx\,dy$ over a measurable subdomain
$\Omega_0 \subseteq \mathbb{R}^2$. -/
noncomputable def hjbContinuousResidualLoss (β γ : ℝ)
    (Ω₀ : Set (ℝ × ℝ)) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ p in Ω₀, (hjbOperator β γ v (stateVec p.1 p.2) - 1) ^ 2

/-- Definitional expansion of `hjbContinuousResidualLoss`. -/
lemma hjbContinuousResidualLoss_def (β γ : ℝ)
    (Ω₀ : Set (ℝ × ℝ)) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    hjbContinuousResidualLoss β γ Ω₀ v =
      ∫ p in Ω₀, (hjbOperator β γ v (stateVec p.1 p.2) - 1) ^ 2 := by rfl

/-- Nonnegativity of `hjbContinuousResidualLoss`. -/
theorem hjbContinuousResidualLoss_nonneg (β γ : ℝ)
    (Ω₀ : Set (ℝ × ℝ)) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ hjbContinuousResidualLoss β γ Ω₀ v :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact collocation-loss vanishing characterization (`\eqref{eq:loss}`): for $w_r > 0$,
$w_b > 0$, and nonempty collocation grids, `hjbPINNCollocationLoss` vanishes iff
$\mathcal{D}[v](x_r^i) = 1$ at all interior collocation points and $v(x_b^j) = g(x_b^j)$ at all
boundary points. -/
theorem hjbPINNCollocationLoss_eq_zero_iff {β γ μ w_r w_b : ℝ}
    (hwr : 0 < w_r) (hwb : 0 < w_b) {ι_r ι_b : Type*}
    [Fintype ι_r] [Fintype ι_b] [Nonempty ι_r] [Nonempty ι_b]
    (x_r : ι_r → EuclideanSpace ℝ (Fin 2)) (x_b : ι_b → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    hjbPINNCollocationLoss β γ μ w_r w_b x_r x_b v = 0 ↔
      (∀ i, hjbOperator β γ v (x_r i) = 1) ∧
        ∀ j, v (x_b j) = sirBoundaryData γ μ (x_b j) :=
  NeuralNetwork.pinnLoss_eq_zero_iff hwr hwb _ _ _ _ x_r x_b v

/-! ### 2. Affine Variable Scaling, Stiffness Reduction, and Scaled Operators (`Section 3.2`) -/

/-- Forward affine variable-scaling map $\hat{z} = (N_x z_0 + b_x,\, N_y z_1 + b_y)$
(`main.tex:339`). -/
noncomputable def scaleState (Nx Ny bx by_ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stateVec (Nx * z 0 + bx) (Ny * z 1 + by_)

/-- Inverse affine variable-scaling map $z = ((\hat{z}_0 - b_x) / N_x,\, (\hat{z}_1 - b_y) / N_y)$
(`main.tex:339-341`). -/
noncomputable def unscaleState (Nx Ny bx by_ : ℝ)
    (z_hat : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stateVec ((z_hat 0 - bx) / Nx) ((z_hat 1 - by_) / Ny)

/-- Scaled target function $\hat{v}(\hat{z}) := v(\text{unscaleState}(\hat{z}))$
(`main.tex:333, 340`). -/
noncomputable def scaledFun (Nx Ny bx by_ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v (unscaleState Nx Ny bx by_ z_hat)

/-- Recovered unscaled function $v(z) := \hat{v}(N_x z_0 + b_x, N_y z_1 + b_y)$
(`main.tex:336, 341`). -/
noncomputable def recoverFun (Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v_hat (scaleState Nx Ny bx by_ z)

/-- Definitional expansion of `scaleState`. -/
lemma scaleState_def (Nx Ny bx by_ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    scaleState Nx Ny bx by_ z = stateVec (Nx * z 0 + bx) (Ny * z 1 + by_) := by rfl

/-- Definitional expansion of `unscaleState`. -/
lemma unscaleState_def (Nx Ny bx by_ : ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    unscaleState Nx Ny bx by_ z_hat =
      stateVec ((z_hat 0 - bx) / Nx) ((z_hat 1 - by_) / Ny) := by rfl

/-- Definitional expansion of `scaledFun`. -/
lemma scaledFun_def (Nx Ny bx by_ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledFun Nx Ny bx by_ v z_hat = v (unscaleState Nx Ny bx by_ z_hat) := by rfl

/-- Definitional expansion of `recoverFun`. -/
lemma recoverFun_def (Nx Ny bx by_ : ℝ) (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    recoverFun Nx Ny bx by_ v_hat z = v_hat (scaleState Nx Ny bx by_ z) := by rfl

@[simp]
lemma scaleState_zero (Nx Ny bx by_ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    scaleState Nx Ny bx by_ z 0 = Nx * z 0 + bx := by simp [scaleState]

@[simp]
lemma scaleState_one (Nx Ny bx by_ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    scaleState Nx Ny bx by_ z 1 = Ny * z 1 + by_ := by simp [scaleState]

@[simp]
lemma unscaleState_zero (Nx Ny bx by_ : ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    unscaleState Nx Ny bx by_ z_hat 0 = (z_hat 0 - bx) / Nx := by simp [unscaleState]

@[simp]
lemma unscaleState_one (Nx Ny bx by_ : ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    unscaleState Nx Ny bx by_ z_hat 1 = (z_hat 1 - by_) / Ny := by simp [unscaleState]

/-- Left-inverse identity `unscaleState (scaleState z) = z` for $N_x \ne 0$, $N_y \ne 0$. -/
theorem unscaleState_scaleState {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) (bx by_ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    unscaleState Nx Ny bx by_ (scaleState Nx Ny bx by_ z) = z := by
  conv_rhs => rw [euclid2_eta z]
  simp only [unscaleState, scaleState_zero, scaleState_one, add_sub_cancel_right]
  rw [mul_div_cancel_left₀ _ hNx, mul_div_cancel_left₀ _ hNy]

/-- Right-inverse identity `scaleState (unscaleState z_hat) = z_hat` for $N_x \ne 0$ and
$N_y \ne 0$. -/
theorem scaleState_unscaleState {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) (bx by_ : ℝ)
    (z_hat : EuclideanSpace ℝ (Fin 2)) :
    scaleState Nx Ny bx by_ (unscaleState Nx Ny bx by_ z_hat) = z_hat := by
  conv_rhs => rw [euclid2_eta z_hat]
  simp only [scaleState, unscaleState_zero, unscaleState_one]
  rw [mul_div_cancel₀ _ hNx, sub_add_cancel, mul_div_cancel₀ _ hNy, sub_add_cancel]

/-- Exact recovery `recoverFun (scaledFun v) = v` (`main.tex:336, 341`). -/
theorem recoverFun_scaledFun {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) (bx by_ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    recoverFun Nx Ny bx by_ (scaledFun Nx Ny bx by_ v) = v :=
  funext fun z ↦ by simp [recoverFun, scaledFun, unscaleState_scaleState hNx hNy]

/-- Exact scaling `scaledFun (recoverFun v_hat) = v_hat`. -/
theorem scaledFun_recoverFun {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) (bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) :
    scaledFun Nx Ny bx by_ (recoverFun Nx Ny bx by_ v_hat) = v_hat :=
  funext fun z_hat ↦ by simp [recoverFun, scaledFun, scaleState_unscaleState hNx hNy]

/-- Smoothness (`ContDiff ℝ n`) of `scaleState`. -/
theorem contDiff_scaleState {n : WithTop ℕ∞} (Nx Ny bx by_ : ℝ) :
    ContDiff ℝ n (scaleState Nx Ny bx by_) := by
  have hfun : scaleState Nx Ny bx by_ = fun z ↦
      stateVecCLM (Nx * z 0 + bx, Ny * z 1 + by_) :=
    funext fun z ↦ by rw [scaleState_def, stateVecCLM_apply]
  rw [hfun]
  exact stateVecCLM.contDiff.comp
    (((contDiff_const.mul (contDiff_coord 0)).add contDiff_const).prodMk
      ((contDiff_const.mul (contDiff_coord 1)).add contDiff_const))

/-- Smoothness (`ContDiff ℝ n`) of `unscaleState`. -/
theorem contDiff_unscaleState {n : WithTop ℕ∞} (Nx Ny bx by_ : ℝ) :
    ContDiff ℝ n (unscaleState Nx Ny bx by_) := by
  have hfun : unscaleState Nx Ny bx by_ = fun z_hat ↦
      stateVecCLM ((z_hat 0 - bx) * Nx⁻¹, (z_hat 1 - by_) * Ny⁻¹) :=
    funext fun z_hat ↦ by
      rw [unscaleState_def, div_eq_mul_inv, div_eq_mul_inv, stateVecCLM_apply]
  rw [hfun]
  exact stateVecCLM.contDiff.comp
    ((((contDiff_coord 0).sub contDiff_const).mul contDiff_const).prodMk
      (((contDiff_coord 1).sub contDiff_const).mul contDiff_const))

/-- Exact Fréchet derivative of `scaleState`. -/
lemma hasFDerivAt_scaleState (Nx Ny bx by_ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (scaleState Nx Ny bx by_)
      (stateVecCLM.comp ((Nx • coordCLM 0).prod (Ny • coordCLM 1))) z := by
  have hfun : scaleState Nx Ny bx by_ = fun w ↦
      stateVecCLM (Nx * w 0 + bx, Ny * w 1 + by_) :=
    funext fun w ↦ by rw [scaleState_def, stateVecCLM_apply]
  rw [hfun]
  have h0 := ((hasFDerivAt_coord 0 z).const_mul Nx).add_const bx
  have h1 := ((hasFDerivAt_coord 1 z).const_mul Ny).add_const by_
  exact stateVecCLM.hasFDerivAt.comp z (h0.prodMk h1)

/-- Exact Fréchet derivative of `unscaleState`. -/
lemma hasFDerivAt_unscaleState (Nx Ny bx by_ : ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (unscaleState Nx Ny bx by_)
      (stateVecCLM.comp ((Nx⁻¹ • coordCLM 0).prod (Ny⁻¹ • coordCLM 1))) z_hat := by
  have hfun : unscaleState Nx Ny bx by_ = fun w ↦
      stateVecCLM (Nx⁻¹ * (w 0 - bx), Ny⁻¹ * (w 1 - by_)) :=
    funext fun w ↦ by
      rw [unscaleState_def, div_eq_mul_inv, div_eq_mul_inv, mul_comm _ Nx⁻¹, mul_comm _ Ny⁻¹,
        stateVecCLM_apply]
  rw [hfun]
  have h0 := ((hasFDerivAt_coord 0 z_hat).sub_const bx).const_mul Nx⁻¹
  have h1 := ((hasFDerivAt_coord 1 z_hat).sub_const by_).const_mul Ny⁻¹
  exact stateVecCLM.hasFDerivAt.comp z_hat (h0.prodMk h1)

/-- **Chain Rule for Variable Scaling (`main.tex:345-349`):**
if $\hat{v}$ is differentiable at $\hat{z} = (N_x z_0 + b_x, N_y z_1 + b_y)$, then
$v = \text{recoverFun } N_x\ N_y\ b_x\ b_y\ \hat{v}$ is differentiable at $z$ and
$$\nabla v(z) = \big(N_x \partial_{\hat{x}} \hat{v}(\hat{z}),\,
  N_y \partial_{\hat{y}} \hat{v}(\hat{z})\big).$$ -/
theorem gradient_recoverFun {Nx Ny bx by_ : ℝ}
    {v_hat : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv_hat : DifferentiableAt ℝ v_hat (scaleState Nx Ny bx by_ z)) :
    DifferentiableAt ℝ (recoverFun Nx Ny bx by_ v_hat) z ∧
      ∇ (recoverFun Nx Ny bx by_ v_hat) z =
        stateVec (Nx * (∇ v_hat (scaleState Nx Ny bx by_ z) 0))
          (Ny * (∇ v_hat (scaleState Nx Ny bx by_ z) 1)) := by
  have hg : HasGradientAt v_hat (∇ v_hat (scaleState Nx Ny bx by_ z))
      (scaleState Nx Ny bx by_ z) := hv_hat.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  have hcomp := hg.comp z (hasFDerivAt_scaleState Nx Ny bx by_ z)
  have hgrad : HasGradientAt (recoverFun Nx Ny bx by_ v_hat)
      (stateVec (Nx * (∇ v_hat (scaleState Nx Ny bx by_ z) 0))
        (Ny * (∇ v_hat (scaleState Nx Ny bx by_ z) 1))) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      toDual_apply_apply, inner_euclid2, coordCLM_apply, stateVecCLM_apply,
      stateVec_zero, stateVec_one, smul_eq_mul]
    ring
  exact ⟨hgrad.differentiableAt, hgrad.gradient⟩

/-- **Inverse Chain Rule (`main.tex:334-335`):**
if $v$ is differentiable at $z = \text{unscaleState}(\hat{z})$, then
$\hat{v} = \text{scaledFun } N_x\ N_y\ b_x\ b_y\ v$ is differentiable at $\hat{z}$ and
$$\nabla \hat{v}(\hat{z}) = \big(N_x^{-1} \partial_x v(z),\, N_y^{-1} \partial_y v(z)\big).$$ -/
theorem gradient_scaledFun {Nx Ny bx by_ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {z_hat : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v (unscaleState Nx Ny bx by_ z_hat)) :
    DifferentiableAt ℝ (scaledFun Nx Ny bx by_ v) z_hat ∧
      ∇ (scaledFun Nx Ny bx by_ v) z_hat =
        stateVec ((∇ v (unscaleState Nx Ny bx by_ z_hat) 0) / Nx)
          ((∇ v (unscaleState Nx Ny bx by_ z_hat) 1) / Ny) := by
  have hg : HasGradientAt v (∇ v (unscaleState Nx Ny bx by_ z_hat))
      (unscaleState Nx Ny bx by_ z_hat) := hv.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  have hcomp := hg.comp z_hat (hasFDerivAt_unscaleState Nx Ny bx by_ z_hat)
  have hgrad : HasGradientAt (scaledFun Nx Ny bx by_ v)
      (stateVec ((∇ v (unscaleState Nx Ny bx by_ z_hat) 0) / Nx)
        ((∇ v (unscaleState Nx Ny bx by_ z_hat) 1) / Ny)) z_hat := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      toDual_apply_apply, inner_euclid2, coordCLM_apply, stateVecCLM_apply,
      stateVec_zero, stateVec_one, smul_eq_mul, div_eq_mul_inv]
    ring
  exact ⟨hgrad.differentiableAt, hgrad.gradient⟩

/-- **Quantitative Stiffness Reduction (`main.tex:333-336`):**
under isotropic scaling $N_x = N_y = N > 0$, the Euclidean gradient norm (first-order stiffness)
of $\hat{v}(\hat{z}) = v((\hat{z} - b) / N)$ is reduced by an exact factor of $N$:
$$\|\nabla \hat{v}(\hat{z})\| = \frac{\|\nabla v(\text{unscaleState}(\hat{z}))\|}{N}.$$ -/
theorem norm_gradient_scaledFun_eq_div {N bx by_ : ℝ} (hN : 0 < N)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {z_hat : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v (unscaleState N N bx by_ z_hat)) :
    ‖∇ (scaledFun N N bx by_ v) z_hat‖ =
      ‖∇ v (unscaleState N N bx by_ z_hat)‖ / N := by
  rw [(gradient_scaledFun hv).2]
  set g := ∇ v (unscaleState N N bx by_ z_hat)
  have hsq : ‖stateVec (g 0 / N) (g 1 / N)‖ ^ 2 = (‖g‖ / N) ^ 2 := by
    rw [norm_sq_euclid2, div_pow, norm_sq_euclid2]
    simp only [stateVec_zero, stateVec_one]
    field_simp [hN.ne']
  have hnn_rhs : 0 ≤ ‖g‖ / N := div_nonneg (norm_nonneg g) hN.le
  nlinarith [norm_nonneg (stateVec (g 0 / N) (g 1 / N))]

/-- Scaled open interior $\hat{\Omega} = (b_x, \infty) \times (N_y \mu + b_y, \infty)$
(`main.tex:343`). -/
def scaledOpenDomain (μ Ny bx by_ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z_hat | bx < z_hat 0 ∧ Ny * μ + by_ < z_hat 1}

/-- Scaled closed domain $[b_x, \infty) \times [N_y \mu + b_y, \infty)$. -/
def scaledClosedDomain (μ Ny bx by_ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z_hat | bx ≤ z_hat 0 ∧ Ny * μ + by_ ≤ z_hat 1}

/-- Repaired scaled Dirichlet boundary
$(\{b_x\} \times [N_y \mu + b_y, \infty)) \cup
  ([b_x, N_x \gamma / \beta + b_x] \times \{N_y \mu + b_y\})$
(sharp repair of `\eqref{g-bar}`, `main.tex:361-366`). -/
def scaledDirichletBoundary (β γ μ Nx Ny bx by_ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z_hat | (z_hat 0 = bx ∧ Ny * μ + by_ ≤ z_hat 1) ∨
    (bx ≤ z_hat 0 ∧ z_hat 0 ≤ Nx * γ / β + bx ∧ z_hat 1 = Ny * μ + by_)}

/-- Definitional expansion of `scaledOpenDomain`. -/
lemma scaledOpenDomain_def (μ Ny bx by_ : ℝ) :
    scaledOpenDomain μ Ny bx by_ = {z_hat | bx < z_hat 0 ∧ Ny * μ + by_ < z_hat 1} := by rfl

/-- Definitional expansion of `scaledClosedDomain`. -/
lemma scaledClosedDomain_def (μ Ny bx by_ : ℝ) :
    scaledClosedDomain μ Ny bx by_ = {z_hat | bx ≤ z_hat 0 ∧ Ny * μ + by_ ≤ z_hat 1} := by rfl

/-- Definitional expansion of `scaledDirichletBoundary`. -/
lemma scaledDirichletBoundary_def (β γ μ Nx Ny bx by_ : ℝ) :
    scaledDirichletBoundary β γ μ Nx Ny bx by_ =
      {z_hat | (z_hat 0 = bx ∧ Ny * μ + by_ ≤ z_hat 1) ∨
        (bx ≤ z_hat 0 ∧ z_hat 0 ≤ Nx * γ / β + bx ∧ z_hat 1 = Ny * μ + by_)} := by rfl

/-- Openness of `scaledOpenDomain μ Ny bx by_`. -/
theorem isOpen_scaledOpenDomain (μ Ny bx by_ : ℝ) :
    IsOpen (scaledOpenDomain μ Ny bx by_) :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt continuous_const (continuous_coord 1))

/-- Exact domain correspondence under `unscaleState` (`main.tex:343`). -/
theorem mem_scaledOpenDomain_iff_unscale {μ Nx Ny bx by_ : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {z_hat : EuclideanSpace ℝ (Fin 2)} :
    z_hat ∈ scaledOpenDomain μ Ny bx by_ ↔
      unscaleState Nx Ny bx by_ z_hat ∈ sirOpenDomain μ := by
  rw [scaledOpenDomain_def, mem_sirOpenDomain_iff]
  simp only [mem_ofPred_eq, unscaleState_zero, unscaleState_one, div_pos_iff_of_pos_right hNx,
    lt_div_iff₀ hNy, sub_pos]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩

/-- Exact closed-domain correspondence under `unscaleState`. -/
theorem mem_scaledClosedDomain_iff_unscale {μ Nx Ny bx by_ : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {z_hat : EuclideanSpace ℝ (Fin 2)} :
    z_hat ∈ scaledClosedDomain μ Ny bx by_ ↔
      unscaleState Nx Ny bx by_ z_hat ∈ sirClosedDomain μ := by
  rw [scaledClosedDomain_def, mem_sirClosedDomain_iff]
  simp only [mem_ofPred_eq, unscaleState_zero, unscaleState_one, div_nonneg_iff, le_div_iff₀ hNy]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨Or.inl ⟨by linarith, hNx.le⟩, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨?_, by linarith⟩⟩
  rcases h0 with ⟨ha, _⟩ | ⟨_, hb⟩
  · linarith
  · linarith

/-- Scaled nonlinear HJB Hamiltonian (`main.tex:351-353`)
$$\hat{H}(\hat{z}, \hat{p}) =
  \beta \frac{(\hat{z}_0 - b_x)(\hat{z}_1 - b_y)}{N_y} \hat{p}_0 +
  (\hat{z}_0 - b_x) \max(\hat{p}_0, 0) +
  \left(\gamma - \beta \frac{\hat{z}_0 - b_x}{N_x}\right) (\hat{z}_1 - b_y) \hat{p}_1.$$ -/
noncomputable def scaledHJBHamiltonian (β γ Nx Ny bx by_ : ℝ)
    (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β * ((z_hat 0 - bx) * (z_hat 1 - by_) / Ny) * p_hat 0 +
    (z_hat 0 - bx) * max (p_hat 0) 0 +
    (γ - β * ((z_hat 0 - bx) / Nx)) * (z_hat 1 - by_) * p_hat 1

/-- Scaled linear transport Hamiltonian (`main.tex:355-357`)
$$\hat{H}^0(\hat{z}, \hat{p}) =
  \beta \frac{(\hat{z}_0 - b_x)(\hat{z}_1 - b_y)}{N_y} \hat{p}_0 +
  (\hat{z}_0 - b_x) \hat{p}_0 +
  \left(\gamma - \beta \frac{\hat{z}_0 - b_x}{N_x}\right) (\hat{z}_1 - b_y) \hat{p}_1.$$ -/
noncomputable def scaledLinearHamiltonian (β γ Nx Ny bx by_ : ℝ)
    (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β * ((z_hat 0 - bx) * (z_hat 1 - by_) / Ny) * p_hat 0 +
    (z_hat 0 - bx) * p_hat 0 +
    (γ - β * ((z_hat 0 - bx) / Nx)) * (z_hat 1 - by_) * p_hat 1

/-- Scaled nonlinear HJB differential operator $\hat{\mathcal{D}}$ (`main.tex:352`). -/
noncomputable def scaledHJBOperator (β γ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ v_hat z_hat)

/-- Scaled linear transport differential operator $\hat{\mathcal{D}}^0$ (`main.tex:356`). -/
noncomputable def scaledLinearOperator (β γ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scaledLinearHamiltonian β γ Nx Ny bx by_ z_hat (∇ v_hat z_hat)

/-- Definitional expansion of `scaledHJBHamiltonian`. -/
lemma scaledHJBHamiltonian_def (β γ Nx Ny bx by_ : ℝ)
    (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat p_hat =
      β * ((z_hat 0 - bx) * (z_hat 1 - by_) / Ny) * p_hat 0 +
        (z_hat 0 - bx) * max (p_hat 0) 0 +
        (γ - β * ((z_hat 0 - bx) / Nx)) * (z_hat 1 - by_) * p_hat 1 := by rfl

/-- Definitional expansion of `scaledLinearHamiltonian`. -/
lemma scaledLinearHamiltonian_def (β γ Nx Ny bx by_ : ℝ)
    (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledLinearHamiltonian β γ Nx Ny bx by_ z_hat p_hat =
      β * ((z_hat 0 - bx) * (z_hat 1 - by_) / Ny) * p_hat 0 +
        (z_hat 0 - bx) * p_hat 0 +
        (γ - β * ((z_hat 0 - bx) / Nx)) * (z_hat 1 - by_) * p_hat 1 := by rfl

/-- Definitional expansion of `scaledHJBOperator`. -/
lemma scaledHJBOperator_def (β γ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledHJBOperator β γ Nx Ny bx by_ v_hat z_hat =
      scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ v_hat z_hat) := by rfl

/-- Definitional expansion of `scaledLinearOperator`. -/
lemma scaledLinearOperator_def (β γ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledLinearOperator β γ Nx Ny bx by_ v_hat z_hat =
      scaledLinearHamiltonian β γ Nx Ny bx by_ z_hat (∇ v_hat z_hat) := by rfl

/-- **Exact Hamiltonian Conjugacy (`main.tex:351-353`):**
for $N_x > 0$ and $N_y > 0$, evaluating `hjbHamiltonian` at the unscaled state and chain-rule
covector $(N_x \hat{p}_0, N_y \hat{p}_1)$ equals `scaledHJBHamiltonian` identically. -/
theorem hjbHamiltonian_unscale_eq_scaled (β γ : ℝ) {Nx Ny : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (bx by_ : ℝ) (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian β γ (unscaleState Nx Ny bx by_ z_hat)
        (stateVec (Nx * p_hat 0) (Ny * p_hat 1)) =
      scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat p_hat := by
  rw [hjbHamiltonian_def, scaledHJBHamiltonian_def]
  simp only [unscaleState_zero, unscaleState_one, stateVec_zero, stateVec_one]
  have hmax : max (Nx * p_hat 0) 0 = Nx * max (p_hat 0) 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg (p_hat 0) 0 hNx.le).symm
  rw [hmax]
  field_simp [hNx.ne', hNy.ne']

/-- **Exact Linear Hamiltonian Conjugacy (`main.tex:355-357`):**
for $N_x \ne 0$ and $N_y \ne 0$, evaluating `linearHamiltonian` at the unscaled state and
chain-rule covector $(N_x \hat{p}_0, N_y \hat{p}_1)$ equals `scaledLinearHamiltonian`
identically. -/
theorem linearHamiltonian_unscale_eq_scaled (β γ : ℝ) {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0)
    (bx by_ : ℝ) (z_hat p_hat : EuclideanSpace ℝ (Fin 2)) :
    linearHamiltonian β γ (unscaleState Nx Ny bx by_ z_hat)
        (stateVec (Nx * p_hat 0) (Ny * p_hat 1)) =
      scaledLinearHamiltonian β γ Nx Ny bx by_ z_hat p_hat := by
  rw [linearHamiltonian_def, scaledLinearHamiltonian_def]
  simp only [unscaleState_zero, unscaleState_one, stateVec_zero, stateVec_one]
  field_simp [hNx, hNy]

/-- **Classical Operator Conjugacy for $\hat{\mathcal{D}}$ (`main.tex:351-359`):**
for $N_x > 0$, $N_y > 0$, and $\hat{v}$ differentiable at $\hat{z} = \text{scaleState}(z)$,
$$\mathcal{D}[\text{recoverFun}(\hat{v})](z) = \hat{\mathcal{D}}[\hat{v}](\hat{z}).$$ -/
theorem hjbOperator_recoverFun_eq_scaled (β γ : ℝ) {Nx Ny : ℝ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (bx by_ : ℝ) {v_hat : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv_hat : DifferentiableAt ℝ v_hat (scaleState Nx Ny bx by_ z)) :
    hjbOperator β γ (recoverFun Nx Ny bx by_ v_hat) z =
      scaledHJBOperator β γ Nx Ny bx by_ v_hat (scaleState Nx Ny bx by_ z) := by
  rw [hjbOperator_def, scaledHJBOperator_def, (gradient_recoverFun hv_hat).2]
  have heq := hjbHamiltonian_unscale_eq_scaled β γ hNx hNy bx by_ (scaleState Nx Ny bx by_ z)
    (∇ v_hat (scaleState Nx Ny bx by_ z))
  rwa [unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z] at heq

/-- **Classical Operator Conjugacy for $\hat{\mathcal{D}}^0$ (`main.tex:355-359`):**
for $N_x \ne 0$, $N_y \ne 0$, and $\hat{v}$ differentiable at $\hat{z} = \text{scaleState}(z)$,
$$\mathcal{D}^0[\text{recoverFun}(\hat{v})](z) = \hat{\mathcal{D}}^0[\hat{v}](\hat{z}).$$ -/
theorem linearOperator_recoverFun_eq_scaled (β γ : ℝ) {Nx Ny : ℝ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0)
    (bx by_ : ℝ) {v_hat : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv_hat : DifferentiableAt ℝ v_hat (scaleState Nx Ny bx by_ z)) :
    linearTransportOperator β γ (recoverFun Nx Ny bx by_ v_hat) z =
      scaledLinearOperator β γ Nx Ny bx by_ v_hat (scaleState Nx Ny bx by_ z) := by
  rw [linearTransportOperator_def, scaledLinearOperator_def, (gradient_recoverFun hv_hat).2]
  have heq := linearHamiltonian_unscale_eq_scaled β γ hNx hNy bx by_ (scaleState Nx Ny bx by_ z)
    (∇ v_hat (scaleState Nx Ny bx by_ z))
  rwa [unscaleState_scaleState hNx hNy bx by_ z] at heq

/-! ### 3. Scaled Crandall–Lions Viscosity Equivalence and Repaired Uniqueness -/

/-- Crandall–Lions viscosity subsolution of $\hat{\mathcal{D}}[\hat{v}] = 1$ on
$\hat{\Omega} = (b_x, \infty) \times (N_y \mu + b_y, \infty)$ (`main.tex:359`). -/
def IsScaledHJBViscositySubsol (β γ μ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ z_hat ∈ scaledOpenDomain μ Ny bx by_, ∀ φ_hat : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ_hat z_hat →
      TauCeti.PDE.TouchesFromAboveOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat →
      scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ φ_hat z_hat) ≤ 1

/-- Crandall–Lions viscosity supersolution of $\hat{\mathcal{D}}[\hat{v}] = 1$ on
$\hat{\Omega} = (b_x, \infty) \times (N_y \mu + b_y, \infty)$ (`main.tex:359`). -/
def IsScaledHJBViscositySupersol (β γ μ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ z_hat ∈ scaledOpenDomain μ Ny bx by_, ∀ φ_hat : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ 1 φ_hat z_hat →
      TauCeti.PDE.TouchesFromBelowOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat →
      1 ≤ scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ φ_hat z_hat)

/-- Crandall–Lions viscosity solution of $\hat{\mathcal{D}}[\hat{v}] = 1$ on
$\hat{\Omega} = (b_x, \infty) \times (N_y \mu + b_y, \infty)$ (`main.tex:359`). -/
def IsScaledHJBViscositySol (β γ μ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsScaledHJBViscositySubsol β γ μ Nx Ny bx by_ v_hat ∧
    IsScaledHJBViscositySupersol β γ μ Nx Ny bx by_ v_hat

/-- Definitional expansion of `IsScaledHJBViscositySol`. -/
lemma isScaledHJBViscositySol_def (β γ μ Nx Ny bx by_ : ℝ)
    (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsScaledHJBViscositySol β γ μ Nx Ny bx by_ v_hat =
      (IsScaledHJBViscositySubsol β γ μ Nx Ny bx by_ v_hat ∧
        IsScaledHJBViscositySupersol β γ μ Nx Ny bx by_ v_hat) := by rfl

/-- **Viscosity Solution Conjugacy under Variable Scaling (`main.tex:358-360`):**
for $N_x > 0$ and $N_y > 0$, $\hat{v}$ is a Crandall–Lions viscosity solution of
$\hat{\mathcal{D}}[\hat{v}] = 1$ on $\hat{\Omega}$ if and only if
$\text{recoverFun}(\hat{v})$ is a Crandall–Lions viscosity solution of $\mathcal{D}[v] = 1$ on
$\Omega$. -/
theorem isScaledHJBViscositySol_iff_recoverFun {β γ μ Nx Ny bx by_ : ℝ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (v_hat : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsScaledHJBViscositySol β γ μ Nx Ny bx by_ v_hat ↔
      IsHJBViscositySol β γ μ (recoverFun Nx Ny bx by_ v_hat) := by
  rw [IsScaledHJBViscositySol, isHJBViscositySol_def, IsScaledHJBViscositySubsol,
    IsScaledHJBViscositySupersol, isHJBViscositySubsol_def, isHJBViscositySupersol_def]
  have hsub :
      (∀ z_hat ∈ scaledOpenDomain μ Ny bx by_, ∀ φ_hat,
        ContDiffAt ℝ 1 φ_hat z_hat →
        TauCeti.PDE.TouchesFromAboveOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat →
        scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ φ_hat z_hat) ≤ 1) ↔
      (∀ z ∈ sirOpenDomain μ, ∀ φ,
        ContDiffAt ℝ 1 φ z →
        TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ)
          (recoverFun Nx Ny bx by_ v_hat) φ z →
        hjbHamiltonian β γ z (∇ φ z) ≤ 1) := by
    constructor
    · intro h z hz φ hφ hta
      set z_hat := scaleState Nx Ny bx by_ z
      have hz_hat : z_hat ∈ scaledOpenDomain μ Ny bx by_ := by
        rw [mem_scaledOpenDomain_iff_unscale hNx hNy,
          unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z]
        exact hz
      let φ_hat := scaledFun Nx Ny bx by_ φ
      have hφ_hat_cd : ContDiffAt ℝ 1 φ_hat z_hat := by
        have huz : unscaleState Nx Ny bx by_ z_hat = z :=
          unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z
        exact (huz ▸ hφ).comp z_hat (contDiff_unscaleState Nx Ny bx by_).contDiffAt
      have hta_hat :
          TauCeti.PDE.TouchesFromAboveOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff] at hta ⊢
        refine ⟨hz_hat, ?_, ?_⟩
        · dsimp only [φ_hat, scaledFun]
          rw [unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z]
          exact hta.2.1
        · have hcont : Tendsto (unscaleState Nx Ny bx by_)
              (𝓝[scaledOpenDomain μ Ny bx by_] z_hat) (𝓝[sirOpenDomain μ] z) := by
            have hc := (contDiff_unscaleState (n := 1) Nx Ny bx by_).continuous.tendsto z_hat
            rw [unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z] at hc
            exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun w hw ↦
                (mem_scaledOpenDomain_iff_unscale hNx hNy).mp hw⟩
          filter_upwards [hcont.eventually hta.2.2] with w hw
          simpa only [φ_hat, scaledFun, recoverFun,
            scaleState_unscaleState hNx.ne' hNy.ne' bx by_ w] using hw
      have hineq := h z_hat hz_hat φ_hat hφ_hat_cd hta_hat
      have heq_op := hjbOperator_recoverFun_eq_scaled β γ hNx hNy bx by_
        (hφ_hat_cd.differentiableAt one_ne_zero)
      rw [recoverFun_scaledFun hNx.ne' hNy.ne' bx by_ φ, hjbOperator_def,
        scaledHJBOperator_def] at heq_op
      rwa [heq_op]
    · intro h z_hat hz_hat φ_hat hφ_hat hta_hat
      set z := unscaleState Nx Ny bx by_ z_hat
      have hz : z ∈ sirOpenDomain μ := (mem_scaledOpenDomain_iff_unscale hNx hNy).mp hz_hat
      let φ := recoverFun Nx Ny bx by_ φ_hat
      have hsz : scaleState Nx Ny bx by_ z = z_hat :=
        scaleState_unscaleState hNx.ne' hNy.ne' bx by_ z_hat
      have hφ_cd : ContDiffAt ℝ 1 φ z :=
        (hsz ▸ hφ_hat).comp z (contDiff_scaleState Nx Ny bx by_).contDiffAt
      have hta : TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ)
          (recoverFun Nx Ny bx by_ v_hat) φ z := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff] at hta_hat ⊢
        refine ⟨hz, ?_, ?_⟩
        · dsimp only [φ, recoverFun]; rw [hsz]; exact hta_hat.2.1
        · have hcont : Tendsto (scaleState Nx Ny bx by_)
              (𝓝[sirOpenDomain μ] z) (𝓝[scaledOpenDomain μ Ny bx by_] z_hat) := by
            have hc := (contDiff_scaleState (n := 1) Nx Ny bx by_).continuous.tendsto z
            rw [hsz] at hc
            exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun w hw ↦ by
                rw [mem_scaledOpenDomain_iff_unscale hNx hNy,
                  unscaleState_scaleState hNx.ne' hNy.ne' bx by_ w]
                exact hw⟩
          filter_upwards [hcont.eventually hta_hat.2.2] with w hw
          exact hw
      have hineq := h z hz φ hφ_cd hta
      have heq_op := hjbOperator_recoverFun_eq_scaled β γ hNx hNy bx by_ (z := z)
        (hsz ▸ hφ_hat.differentiableAt one_ne_zero)
      rw [hjbOperator_def, scaledHJBOperator_def, hsz] at heq_op
      rwa [← heq_op]
  have hsup :
      (∀ z_hat ∈ scaledOpenDomain μ Ny bx by_, ∀ φ_hat,
        ContDiffAt ℝ 1 φ_hat z_hat →
        TauCeti.PDE.TouchesFromBelowOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat →
        1 ≤ scaledHJBHamiltonian β γ Nx Ny bx by_ z_hat (∇ φ_hat z_hat)) ↔
      (∀ z ∈ sirOpenDomain μ, ∀ φ,
        ContDiffAt ℝ 1 φ z →
        TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ)
          (recoverFun Nx Ny bx by_ v_hat) φ z →
        1 ≤ hjbHamiltonian β γ z (∇ φ z)) := by
    constructor
    · intro h z hz φ hφ htb
      set z_hat := scaleState Nx Ny bx by_ z
      have hz_hat : z_hat ∈ scaledOpenDomain μ Ny bx by_ := by
        rw [mem_scaledOpenDomain_iff_unscale hNx hNy,
          unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z]
        exact hz
      let φ_hat := scaledFun Nx Ny bx by_ φ
      have hφ_hat_cd : ContDiffAt ℝ 1 φ_hat z_hat := by
        have huz : unscaleState Nx Ny bx by_ z_hat = z :=
          unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z
        exact (huz ▸ hφ).comp z_hat (contDiff_unscaleState Nx Ny bx by_).contDiffAt
      have htb_hat :
          TauCeti.PDE.TouchesFromBelowOn (scaledOpenDomain μ Ny bx by_) v_hat φ_hat z_hat := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff] at htb ⊢
        refine ⟨hz_hat, ?_, ?_⟩
        · dsimp only [φ_hat, scaledFun]
          rw [unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z]
          exact htb.2.1
        · have hcont : Tendsto (unscaleState Nx Ny bx by_)
              (𝓝[scaledOpenDomain μ Ny bx by_] z_hat) (𝓝[sirOpenDomain μ] z) := by
            have hc := (contDiff_unscaleState (n := 1) Nx Ny bx by_).continuous.tendsto z_hat
            rw [unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z] at hc
            exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun w hw ↦
                (mem_scaledOpenDomain_iff_unscale hNx hNy).mp hw⟩
          filter_upwards [hcont.eventually htb.2.2] with w hw
          simpa only [φ_hat, scaledFun, recoverFun,
            scaleState_unscaleState hNx.ne' hNy.ne' bx by_ w] using hw
      have hineq := h z_hat hz_hat φ_hat hφ_hat_cd htb_hat
      have heq_op := hjbOperator_recoverFun_eq_scaled β γ hNx hNy bx by_
        (hφ_hat_cd.differentiableAt one_ne_zero)
      rw [recoverFun_scaledFun hNx.ne' hNy.ne' bx by_ φ, hjbOperator_def,
        scaledHJBOperator_def] at heq_op
      rwa [heq_op]
    · intro h z_hat hz_hat φ_hat hφ_hat htb_hat
      set z := unscaleState Nx Ny bx by_ z_hat
      have hz : z ∈ sirOpenDomain μ := (mem_scaledOpenDomain_iff_unscale hNx hNy).mp hz_hat
      let φ := recoverFun Nx Ny bx by_ φ_hat
      have hsz : scaleState Nx Ny bx by_ z = z_hat :=
        scaleState_unscaleState hNx.ne' hNy.ne' bx by_ z_hat
      have hφ_cd : ContDiffAt ℝ 1 φ z :=
        (hsz ▸ hφ_hat).comp z (contDiff_scaleState Nx Ny bx by_).contDiffAt
      have htb : TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ)
          (recoverFun Nx Ny bx by_ v_hat) φ z := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff] at htb_hat ⊢
        refine ⟨hz, ?_, ?_⟩
        · dsimp only [φ, recoverFun]; rw [hsz]; exact htb_hat.2.1
        · have hcont : Tendsto (scaleState Nx Ny bx by_)
              (𝓝[sirOpenDomain μ] z) (𝓝[scaledOpenDomain μ Ny bx by_] z_hat) := by
            have hc := (contDiff_scaleState (n := 1) Nx Ny bx by_).continuous.tendsto z
            rw [hsz] at hc
            exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun w hw ↦ by
                rw [mem_scaledOpenDomain_iff_unscale hNx hNy,
                  unscaleState_scaleState hNx.ne' hNy.ne' bx by_ w]
                exact hw⟩
          filter_upwards [hcont.eventually htb_hat.2.2] with w hw
          exact hw
      have hineq := h z hz φ hφ_cd htb
      have heq_op := hjbOperator_recoverFun_eq_scaled β γ hNx hNy bx by_ (z := z)
        (hsz ▸ hφ_hat.differentiableAt one_ne_zero)
      rw [hjbOperator_def, scaledHJBOperator_def, hsz] at heq_op
      rwa [← heq_op]
  exact and_congr hsub hsup

/-- Scaled minimum eradication time value function
$\hat{u}(\hat{x}, \hat{y}) := u((\hat{x} - b_x) / N_x, (\hat{y} - b_y) / N_y)$
(`main.tex:333, 341`). -/
noncomputable def scaledMinEradicationTime (β γ μ Nx Ny bx by_ : ℝ)
    (z_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scaledFun Nx Ny bx by_ (minEradicationTimeVec β γ μ) z_hat

/-- Definitional expansion of `scaledMinEradicationTime`. -/
lemma scaledMinEradicationTime_def (β γ μ Nx Ny bx by_ : ℝ)
    (z_hat : EuclideanSpace ℝ (Fin 2)) :
    scaledMinEradicationTime β γ μ Nx Ny bx by_ z_hat =
      scaledFun Nx Ny bx by_ (minEradicationTimeVec β γ μ) z_hat := by rfl

/-- **Sharp Repaired Scaled HJB Uniqueness Theorem** (repaired `\eqref{g-bar}`,
`main.tex:358-366`): for $\beta, \gamma, \mu, N_x, N_y > 0$ and shifts $b_x, b_y \in \mathbb{R}$,
`scaledMinEradicationTime` is the **unique** continuous viscosity solution of
$\hat{\mathcal{D}}[\hat{u}] = 1$ on $[b_x, \infty) \times [N_y \mu + b_y, \infty)$ satisfying the
repaired boundary conditions
$$\hat{u}(b_x, \hat{y}) = \frac{1}{\gamma} \ln\left(\frac{\hat{y} - b_y}{N_y \mu}\right)
  \quad (\hat{y} \ge N_y \mu + b_y), \qquad
  \hat{u}(\hat{x}, N_y \mu + b_y) = 0
  \quad \left(b_x \le \hat{x} \le \frac{N_x \gamma}{\beta} + b_x\right).$$ -/
theorem scaledMinEradicationTime_isUniqueScaledViscositySol {β γ μ Nx Ny : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (bx by_ : ℝ) :
    ContinuousOn (scaledMinEradicationTime β γ μ Nx Ny bx by_)
        (scaledClosedDomain μ Ny bx by_) ∧
      IsScaledHJBViscositySol β γ μ Nx Ny bx by_
        (scaledMinEradicationTime β γ μ Nx Ny bx by_) ∧
      (∀ y_hat ≥ Ny * μ + by_,
        scaledMinEradicationTime β γ μ Nx Ny bx by_ (stateVec bx y_hat) =
          Real.log ((y_hat - by_) / (Ny * μ)) / γ) ∧
      (∀ x_hat ∈ Icc bx (Nx * γ / β + bx),
        scaledMinEradicationTime β γ μ Nx Ny bx by_ (stateVec x_hat (Ny * μ + by_)) = 0) ∧
      ∀ v_hat : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn v_hat (scaledClosedDomain μ Ny bx by_) →
        IsScaledHJBViscositySol β γ μ Nx Ny bx by_ v_hat →
        (∀ y_hat ≥ Ny * μ + by_,
          v_hat (stateVec bx y_hat) = Real.log ((y_hat - by_) / (Ny * μ)) / γ) →
        (∀ x_hat ∈ Icc bx (Nx * γ / β + bx),
          v_hat (stateVec x_hat (Ny * μ + by_)) = 0) →
        EqOn v_hat (scaledMinEradicationTime β γ μ Nx Ny bx by_)
          (scaledClosedDomain μ Ny bx by_) := by
  obtain ⟨hu_cont, hu_sol, hu_left, hu_bot, hu_uniq⟩ :=
    minEradicationTimeVec_isUniqueViscositySol hβ hγ hμ
  have hrec_u : recoverFun Nx Ny bx by_ (scaledMinEradicationTime β γ μ Nx Ny bx by_) =
      minEradicationTimeVec β γ μ :=
    recoverFun_scaledFun hNx.ne' hNy.ne' bx by_ _
  have hcont_hat : ContinuousOn (scaledMinEradicationTime β γ μ Nx Ny bx by_)
      (scaledClosedDomain μ Ny bx by_) :=
    hu_cont.comp (contDiff_unscaleState (n := 1) Nx Ny bx by_).continuous.continuousOn
      fun _ hz_hat ↦ (mem_scaledClosedDomain_iff_unscale hNx hNy).mp hz_hat
  have hsol_hat : IsScaledHJBViscositySol β γ μ Nx Ny bx by_
      (scaledMinEradicationTime β γ μ Nx Ny bx by_) :=
    (isScaledHJBViscositySol_iff_recoverFun hNx hNy _).mpr (hrec_u.symm ▸ hu_sol)
  have hleft_hat : ∀ y_hat ≥ Ny * μ + by_,
      scaledMinEradicationTime β γ μ Nx Ny bx by_ (stateVec bx y_hat) =
        Real.log ((y_hat - by_) / (Ny * μ)) / γ := by
    intro y_hat hy_hat
    rw [scaledMinEradicationTime_def, scaledFun_def]
    have hun : unscaleState Nx Ny bx by_ (stateVec bx y_hat) =
        stateVec 0 ((y_hat - by_) / Ny) := by
      simp [unscaleState]
    have hy_ge : μ ≤ (y_hat - by_) / Ny := (le_div_iff₀ hNy).mpr (by linarith)
    rw [hun, hu_left _ hy_ge, div_div]
  have hbot_hat : ∀ x_hat ∈ Icc bx (Nx * γ / β + bx),
      scaledMinEradicationTime β γ μ Nx Ny bx by_ (stateVec x_hat (Ny * μ + by_)) = 0 := by
    intro x_hat hx_hat
    rw [scaledMinEradicationTime_def, scaledFun_def]
    have hun : unscaleState Nx Ny bx by_ (stateVec x_hat (Ny * μ + by_)) =
        stateVec ((x_hat - bx) / Nx) μ := by
      simp [unscaleState, mul_div_cancel_left₀ μ hNy.ne']
    have hx_mem : (x_hat - bx) / Nx ∈ Icc 0 (γ / β) := by
      refine ⟨div_nonneg (by linarith [hx_hat.1]) hNx.le, (div_le_iff₀ hNx).mpr ?_⟩
      have h1 : x_hat - bx ≤ Nx * γ / β := by linarith [hx_hat.2]
      calc x_hat - bx ≤ Nx * γ / β := h1
        _ = γ / β * Nx := by ring
    rw [hun, hu_bot _ hx_mem]
  refine ⟨hcont_hat, hsol_hat, hleft_hat, hbot_hat,
    fun v_hat hv_cont hv_sol hv_left hv_bot z_hat hz_hat ↦ ?_⟩
  let v := recoverFun Nx Ny bx by_ v_hat
  have hv_c : ContinuousOn v (sirClosedDomain μ) :=
    hv_cont.comp (contDiff_scaleState (n := 1) Nx Ny bx by_).continuous.continuousOn
      fun z hz ↦ by
        rw [mem_scaledClosedDomain_iff_unscale hNx hNy,
          unscaleState_scaleState hNx.ne' hNy.ne' bx by_ z]
        exact hz
  have hv_s : IsHJBViscositySol β γ μ v :=
    (isScaledHJBViscositySol_iff_recoverFun hNx hNy v_hat).mp hv_sol
  have hv_l : ∀ y ≥ μ, v (stateVec 0 y) = Real.log (y / μ) / γ := by
    intro y hy
    dsimp only [v, recoverFun]
    have hsc : scaleState Nx Ny bx by_ (stateVec 0 y) = stateVec bx (Ny * y + by_) := by
      simp [scaleState]
    have hy_hat : Ny * μ + by_ ≤ Ny * y + by_ := by linarith [mul_le_mul_of_nonneg_left hy hNy.le]
    rw [hsc, hv_left _ hy_hat, add_sub_cancel_right, mul_div_mul_left y μ hNy.ne']
  have hv_b : ∀ x ∈ Icc 0 (γ / β), v (stateVec x μ) = 0 := by
    intro x hx
    dsimp only [v, recoverFun]
    have hsc : scaleState Nx Ny bx by_ (stateVec x μ) =
        stateVec (Nx * x + bx) (Ny * μ + by_) := by
      simp [scaleState]
    have hx_hat : Nx * x + bx ∈ Icc bx (Nx * γ / β + bx) := by
      refine ⟨by linarith [mul_nonneg hNx.le hx.1], ?_⟩
      have hm := mul_le_mul_of_nonneg_left hx.2 hNx.le
      rw [← mul_div_assoc] at hm
      linarith
    rw [hsc, hv_bot _ hx_hat]
  have heq := hu_uniq v hv_c hv_s hv_l hv_b
    ((mem_scaledClosedDomain_iff_unscale hNx hNy).mp hz_hat)
  dsimp only [v, recoverFun, scaledMinEradicationTime, scaledFun] at heq ⊢
  rwa [scaleState_unscaleState hNx.ne' hNy.ne' bx by_ z_hat] at heq

/-! ### 4. Erratum 2 Disproof (`\eqref{g-bar}`, `main.tex:361-366` and `375-380`) -/

/-- **Erratum 2 Counterexample (`main.tex:361-366` `\eqref{g-bar}` & `main.tex:375-380`):**
under positive epidemic and variable-scaling parameters ($\beta = \gamma = \mu = N_x = 1$,
$N_y = 1 / 2$, $b_x = b_y = 0$), **no** function $\hat{g} : \mathbb{R}^2 \to \mathbb{R}$ can
simultaneously satisfy the two literal branches of `\eqref{g-bar}`:
1. $\hat{g}(0, \hat{y}) = \frac{1}{\gamma} \ln\left(\frac{\hat{y} - b_y}{N_y \mu}\right)$ for all
   $\hat{y} \ge N_y \mu + b_y$, and
2. $\hat{g}(\hat{x}, \mu) = 0$ for all $b_x \le \hat{x} \le \frac{N_x \gamma}{\beta} + b_x$,
because at $(\hat{x}, \hat{y}) = (0, \mu) = (0, 1)$ they require $\hat{g}(0, 1) = \ln 2 > 0$ and
$\hat{g}(0, 1) = 0$ simultaneously. -/
theorem not_exists_literalScaledBoundary :
    ∃ (β γ μ Nx Ny bx by_ : ℝ),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < Nx ∧ 0 < Ny ∧
        ¬ ∃ g_hat : EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ y_hat ≥ Ny * μ + by_,
            g_hat (stateVec 0 y_hat) = Real.log ((y_hat - by_) / (Ny * μ)) / γ) ∧
          (∀ x_hat ∈ Icc bx (Nx * γ / β + bx),
            g_hat (stateVec x_hat μ) = 0) := by
  refine ⟨1, 1, 1, 1, 1 / 2, 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨g_hat, h1, h2⟩
  have ha := h1 1 (by norm_num)
  have hb := h2 0 ⟨by norm_num, by norm_num⟩
  rw [hb] at ha
  have hlog_pos : 0 < Real.log ((1 - 0) / (1 / 2 * 1)) / 1 := by
    have h2_gt : (1 : ℝ) < (1 - 0) / (1 / 2 * 1) := by norm_num
    exact div_pos (Real.log_pos h2_gt) zero_lt_one
  linarith

/-- Standing-hypothesis non-vacuity witness for the Section 3.2 variable-scaling framework on the
experimental regime ($\beta = 2, \gamma = 10, \mu = 1 / 100, N_x = 2, N_y = 20, b_x = b_y = 0$,
`Table 1`, `main.tex:1035`). -/
theorem literalScaledBoundary_standing_nonvacuous :
    ∃ (β γ μ Nx Ny bx by_ : ℝ) (z_hat : EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 < Nx ∧ 0 < Ny ∧
        z_hat ∈ scaledOpenDomain μ Ny bx by_ ∧
        0 < scaledMinEradicationTime β γ μ Nx Ny bx by_ z_hat := by
  refine ⟨2, 10, 1 / 100, 2, 20, 0, 0, stateVec 10 20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by simp, by simp; norm_num⟩, ?_⟩
  rw [scaledMinEradicationTime_def, scaledFun_def]
  have hun : unscaleState 2 20 0 0 (stateVec 10 20) = stateVec 5 1 := by
    ext i
    fin_cases i
    · simp [unscaleState]; norm_num
    · simp [unscaleState]
  rw [hun, minEradicationTimeVec_stateVec]
  have hlow := lower_bound_minEradicationTime_of_gt (β := 2) (γ := 10) (μ := 1 / 100)
    (x := 5) (y := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < Real.log (1 / (1 / 100 : ℝ)) / (2 * 10) :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  linarith

end

end Papers.arxiv_2502_19890
