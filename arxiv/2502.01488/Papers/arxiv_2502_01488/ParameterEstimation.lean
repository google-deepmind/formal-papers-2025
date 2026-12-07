module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01488.BioreactorModel
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear Parameter Decomposition and Online Parameter Estimation

Formalizes the linear parameter reparameterization and online set-membership / projected Least
Mean Squares (LMS) parameter estimators from Section 5 of Niels Krausch,
Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and Mariano Nicolas Cruz Bournazou, *"Deep learning
adaptive Model Predictive Control of Fed-Batch Cultivations"* (`arXiv:2502.01488v2`,
`batch_bioreactor_tmpc.tex:598-684`).

## Main declarations

- `psiRegressor`, `thetaParam`, `bioreactorODE_eq_linpar_model`: linearly parameterized continuous-
  time bioreactor model `\dot{x} = \phi(x, u) + \underline{e}_2 \psi(x, u)^\top \theta + \xi`
  (`\label{eq:linpar_ct_model}`, `batch_bioreactor_tmpc.tex:604-612`).
- `recoverYXS`, `recoverSIn`, `recoverYXS_thetaParam`, `recoverSIn_thetaParam`: exact parameter
  recovery inversion `Y_{X/S} = (\hat{\theta}_{n,1} + \bar{Y}_{X/S}^{-1})^{-1}`,
  `S_i = 100 \hat{\theta}_{n,2} + \bar{S}_i` (`batch_bioreactor_tmpc.tex:681-684`).
- `initialThetaBox`, `trueThetaVec`, `trueThetaVec_mem_initialThetaBox`, `boxHalfspaceMatrix`,
  `boxHalfspaceRHS`, `polytopicThetaSet_boxHalfspaceMatrix_eq_Icc`, `thetaBoxVertex`,
  `Icc_fin2_eq_convexHull_vertices`: prior parameter box `\Theta_0`, true deviation vector
  `\theta^\ast`, explicit box half-space matrix `H = [I \;\; -I]^\top`, and exact 4-vertex
  convex-hull parameterization (`batch_bioreactor_tmpc.tex:635-647, 704`).
- `regressorIcnnWidth`, `linparDiscreteStep`, `regressorMatrixD`, `nominalIncrementD`,
  `linparDiscreteStep_eq_affine_theta`: discrete-time linearly parameterized DC model
  (`\label{eq:linpar_dt_dc_model}`, `batch_bioreactor_tmpc.tex:618-625, 648-650`).
- `polytopicThetaSet`, `isClosed_polytopicThetaSet`, `convex_polytopicThetaSet`,
  `unfalsifiedThetaSet`, `unfalsifiedWindowSet`, `trueTheta_mem_unfalsifiedWindowSet`,
  `IsSetMembershipLPUpdate`, `isSetMembershipLPUpdate_sSup`,
  `polytopicThetaSet_subset_of_isSetMembershipLPUpdate`, `setMembership_nested_chain`,
  `trueTheta_mem_setMembership_seq`: `N_{\mathrm{est}}`-step observation window set-membership LP
  update, nestedness `\Theta_n \subseteq \cdots \subseteq \Theta_0`, and unfalsified parameter
  invariance `\theta^\ast \in \Theta_n` (`batch_bioreactor_tmpc.tex:641-660`).
- `vecNormSq`, `thetaSetProj`, `thetaSetProj_mem`, `vecNormSq_thetaSetProj_sub_le`,
  `matrixEuclidOpNorm`, `vecNormSq_transpose_mulVec_le_opNorm_sq`, `lmsOneStepPred`,
  `lmsProjectedUpdate`, `lms_error_sq_decrement`, `lms_error_sq_nonincreasing`,
  `lms_seq_error_sq_antitone`: canonical Hilbert projection `Optimization.convexProj`, Euclidean
  operator norm `\|D_n\|`, projected LMS update, and Fejér contraction under
  `1 / \hat{\mu} > \|D_n\|^2` (`batch_bioreactor_tmpc.tex:661-672`).

## Source correspondence

- `\label{eq:linpar_ct_model}` (`batch_bioreactor_tmpc.tex:602-612`) -> `psiRegressor`,
  `thetaParam`, `bioreactorODE_eq_linpar_model`
- `\label{eq:linpar_dt_dc_model}` (`batch_bioreactor_tmpc.tex:618-626, 648-651`) ->
  `regressorIcnnWidth`, `linparDiscreteStep`, `regressorMatrixD`, `nominalIncrementD`,
  `linparDiscreteStep_eq_affine_theta`
- Prior bounds and `4`-vertex box polytope (`batch_bioreactor_tmpc.tex:635-647`) ->
  `initialThetaBox`, `trueThetaVec`, `trueThetaVec_mem_initialThetaBox`, `boxHalfspaceMatrix`,
  `boxHalfspaceRHS`, `polytopicThetaSet_boxHalfspaceMatrix_eq_Icc`,
  `initialThetaBox_eq_polytopicThetaSet`, `thetaBoxVertex`, `Icc_fin2_eq_convexHull_vertices`
- Online set-membership estimation (`batch_bioreactor_tmpc.tex:641-660`) ->
  `polytopicThetaSet`, `isClosed_polytopicThetaSet`, `convex_polytopicThetaSet`,
  `unfalsifiedThetaSet`, `unfalsifiedWindowSet`, `trueTheta_mem_unfalsifiedWindowSet`,
  `IsSetMembershipLPUpdate`, `isSetMembershipLPUpdate_sSup`,
  `polytopicThetaSet_subset_of_isSetMembershipLPUpdate`, `setMembership_nested_chain`,
  `trueTheta_mem_setMembership_seq`
- Online projected LMS estimator (`batch_bioreactor_tmpc.tex:661-672`) ->
  `thetaSetProj`, `matrixEuclidOpNorm`, `lmsOneStepPred`, `lmsProjectedUpdate`,
  `lms_error_sq_decrement`, `lms_error_sq_nonincreasing`, `lms_seq_error_sq_antitone`
- Parameter recovery (`batch_bioreactor_tmpc.tex:681-684`) -> `recoverYXS`, `recoverSIn`,
  `recoverYXS_thetaParam`, `recoverSIn_thetaParam`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Linear Parameter Decomposition and Parameter Recovery -/

/-- Regressor vector `\psi(x, u) = [-\mu(S) X,\; 100 u / (V + V_0)]^\top : Fin 2 → ℝ` multiplying
the parameter deviation vector `\theta` in the substrate balance
(`batch_bioreactor_tmpc.tex:609`). -/
noncomputable def psiRegressor (pBar : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![-haldaneGrowthRate pBar (x 1) * x 0, 100 * u / (pBar.v0 + x 3)]

theorem psiRegressor_def (pBar : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    psiRegressor pBar x u =
      ![-haldaneGrowthRate pBar (x 1) * x 0, 100 * u / (pBar.v0 + x 3)] := by
  rfl

@[simp, grind =]
theorem psiRegressor_zero (pBar : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    psiRegressor pBar x u 0 = -haldaneGrowthRate pBar (x 1) * x 0 := by
  rfl

@[simp, grind =]
theorem psiRegressor_one (pBar : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    psiRegressor pBar x u 1 = 100 * u / (pBar.v0 + x 3) := by
  rfl

/-- Parameter deviation vector
`\theta = [Y_{X/S}^{-1} - \bar{Y}_{X/S}^{-1},\; (S_i - \bar{S}_i) / 100]^\top : Fin 2 → ℝ`
measuring the deviation of uncertain parameters `(Y_{X/S}, S_i)` from nominal values
`(\bar{Y}_{X/S}, \bar{S}_i)` (`batch_bioreactor_tmpc.tex:611`). -/
noncomputable def thetaParam (p pBar : BioreactorKinetics) : Fin 2 → ℝ :=
  ![p.yXS⁻¹ - pBar.yXS⁻¹, (p.sIn - pBar.sIn) / 100]

theorem thetaParam_def (p pBar : BioreactorKinetics) :
    thetaParam p pBar = ![p.yXS⁻¹ - pBar.yXS⁻¹, (p.sIn - pBar.sIn) / 100] := by
  rfl

@[simp, grind =]
theorem thetaParam_zero (p pBar : BioreactorKinetics) :
    thetaParam p pBar 0 = p.yXS⁻¹ - pBar.yXS⁻¹ := by
  rfl

@[simp, grind =]
theorem thetaParam_one (p pBar : BioreactorKinetics) :
    thetaParam p pBar 1 = (p.sIn - pBar.sIn) / 100 := by
  rfl

@[simp, grind =]
theorem thetaParam_self (pBar : BioreactorKinetics) :
    thetaParam pBar pBar = 0 := by
  ext i
  fin_cases i <;> simp [thetaParam]

/-- **Bioreactor Linear Parameter Reparameterization Theorem** (`\label{eq:linpar_ct_model}`,
`batch_bioreactor_tmpc.tex:602-612`):
When true bioreactor parameters `p` and nominal parameters `pBar` share the known kinetic
constants `\mu_{\max}, K_S, K_i, v, Y_{P/S}, V_0`, the disturbed continuous-time bioreactor ODE
satisfies `\dot{x} = \phi_{\mathrm{nom}}(x, u) + \underline{e}_2 \psi(x, u)^\top \theta + \xi`
(with `\underline{e}_2 = Pi.single (1 : Fin 4) 1`). -/
theorem bioreactorODE_eq_linpar_model (p pBar : BioreactorKinetics)
    (hmu : p.muMax = pBar.muMax) (hkS : p.kS = pBar.kS) (hkI : p.kI = pBar.kI)
    (hv : p.vProd = pBar.vProd) (hyPS : p.yPS = pBar.yPS) (hv0 : p.v0 = pBar.v0)
    (x : Fin 4 → ℝ) (u : ℝ) (ξ : Fin 4 → ℝ) :
    bioreactorODE p x u ξ =
      bioreactorDrift pBar x u +
        (psiRegressor pBar x u ⬝ᵥ thetaParam p pBar) •
          (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) + ξ := by
  have hhald : haldaneGrowthRate p (x 1) = haldaneGrowthRate pBar (x 1) := by
    rw [haldaneGrowthRate_def, haldaneGrowthRate_def, hmu, hkS, hkI]
  ext i
  fin_cases i
  · simp [bioreactorODE_apply, bioreactorDrift_zero, hhald, hv0]
  · have hb1 := bioreactorDrift_one p x u
    have hb2 := bioreactorDrift_one pBar x u
    have hsingle : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 1 = 1 := rfl
    simp only [Fin.mk_one, bioreactorODE_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, hsingle, mul_one, dotProduct, Fin.sum_univ_two,
      psiRegressor_zero, psiRegressor_one, thetaParam_zero, thetaParam_one]
    rw [hb1, hb2, hhald, hv, hyPS, hv0]
    ring
  · simp [bioreactorODE_apply, bioreactorDrift_two, hv, hv0]
  · simp [bioreactorODE_apply, bioreactorDrift_three]

/-- Recovery of the biomass yield coefficient
`Y_{X/S} = (\hat{\theta}_{n,1} + \bar{Y}_{X/S}^{-1})^{-1}` from the parameter estimate
`\hat{\theta}_n` (`batch_bioreactor_tmpc.tex:682`). -/
noncomputable def recoverYXS (yXSBar : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  (θ 0 + yXSBar⁻¹)⁻¹

theorem recoverYXS_def (yXSBar : ℝ) (θ : Fin 2 → ℝ) :
    recoverYXS yXSBar θ = (θ 0 + yXSBar⁻¹)⁻¹ := by
  rfl

/-- Recovery of the inlet substrate concentration `S_i = 100 \hat{\theta}_{n,2} + \bar{S}_i`
from the parameter estimate `\hat{\theta}_n` (`batch_bioreactor_tmpc.tex:682`). -/
noncomputable def recoverSIn (sInBar : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  100 * θ 1 + sInBar

theorem recoverSIn_def (sInBar : ℝ) (θ : Fin 2 → ℝ) :
    recoverSIn sInBar θ = 100 * θ 1 + sInBar := by
  rfl

/-- `recoverYXS` is the exact left inverse of `thetaParam` on `Y_{X/S}`
(`batch_bioreactor_tmpc.tex:611, 682`). -/
@[simp, grind =]
theorem recoverYXS_thetaParam (p pBar : BioreactorKinetics) :
    recoverYXS pBar.yXS (thetaParam p pBar) = p.yXS := by
  simp [recoverYXS, thetaParam]

/-- `recoverSIn` is the exact left inverse of `thetaParam` on `S_i`
(`batch_bioreactor_tmpc.tex:611, 682`). -/
@[simp, grind =]
theorem recoverSIn_thetaParam (p pBar : BioreactorKinetics) :
    recoverSIn pBar.sIn (thetaParam p pBar) = p.sIn := by
  simp only [recoverSIn, thetaParam_one]
  ring

/-! ### 2. Prior Parameter Box, Polytopic Half-Spaces, and Discrete-Time DC Regressor -/

/-- Prior parameter bounding box
`\Theta_0 = \{ \theta \in \mathbb{R}^2 : (-2/9, -0.15) \le \theta \le (7/9, 0.25) \}`
corresponding to nominal values `\bar{Y}_{X/S} = 0.45`, `\bar{S}_i = 195` and prior intervals
`Y_{X/S} \in [1/3, 1/2]`, `S_i \in [180, 220]` (reported to 3 decimal places as
`[-0.222, 0.778] × [-0.15, 0.25]` in `batch_bioreactor_tmpc.tex:635-638`). -/
noncomputable def initialThetaBox : Set (Fin 2 → ℝ) :=
  Icc ![-2 / 9, -0.15] ![7 / 9, 0.25]

theorem initialThetaBox_def :
    initialThetaBox = Icc ![-2 / 9, -0.15] ![7 / 9, 0.25] := by
  rfl

/-- True parameter deviation vector `\theta^\ast = (5/18, 0.05)` (reported to 3 decimal places as
`(0.278, 0.05)` in `batch_bioreactor_tmpc.tex:639`) for true values `Y_{X/S} = 0.4`, `S_i = 200`
and nominal values `\bar{Y}_{X/S} = 0.45`, `\bar{S}_i = 195`. -/
noncomputable def trueThetaVec : Fin 2 → ℝ :=
  ![5 / 18, 0.05]

theorem trueThetaVec_def :
    trueThetaVec = ![5 / 18, 0.05] := by
  rfl

/-- The true parameter vector `\theta^\ast` belongs to `\Theta_0` and equals `thetaParam`
evaluated at `(Y_{X/S} = 0.4, S_i = 200)` and `(\bar{Y}_{X/S} = 0.45, \bar{S}_i = 195)`
(`batch_bioreactor_tmpc.tex:635-639`). -/
theorem trueThetaVec_mem_initialThetaBox :
    trueThetaVec ∈ initialThetaBox ∧
      trueThetaVec 0 = (0.4 : ℝ)⁻¹ - (0.45 : ℝ)⁻¹ ∧
      trueThetaVec 1 = ((200 : ℝ) - 195) / 100 := by
  refine ⟨?_, by norm_num [trueThetaVec], by norm_num [trueThetaVec]⟩
  rw [initialThetaBox_def]
  constructor
  · intro i; fin_cases i <;> norm_num [trueThetaVec]
  · intro i; fin_cases i <;> norm_num [trueThetaVec]

/-- Two-hidden-layer 16-node architecture width profile `width = ![16, 16]` used for the
regressor DC ICNNs `g_1, g_2` (`batch_bioreactor_tmpc.tex:618-620`). -/
def regressorIcnnWidth : Fin 2 → ℕ :=
  ![16, 16]

theorem regressorIcnnWidth_def : regressorIcnnWidth = ![16, 16] := by
  rfl

/-- Discrete-time linearly parameterized DC model (`\label{eq:linpar_dt_dc_model}`,
`batch_bioreactor_tmpc.tex:622-625`):
`x_{k+1} = \delta (f_1(x_k, u_k) - f_2(x_k, u_k))
  + \delta \underline{e}_{\mathrm{sIdx}} (g_1(x_k, u_k) - g_2(x_k, u_k))^\top \theta + w_k`. -/
def linparDiscreteStep {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  δ • (f₁ x u - f₂ x u) +
    (δ * ((g₁ x u - g₂ x u) ⬝ᵥ θ)) • (Pi.single sIdx (1 : ℝ)) + w

theorem linparDiscreteStep_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) :
    linparDiscreteStep δ sIdx f₁ f₂ g₁ g₂ θ x u w =
      δ • (f₁ x u - f₂ x u) +
        (δ * ((g₁ x u - g₂ x u) ⬝ᵥ θ)) • (Pi.single sIdx (1 : ℝ)) + w := by
  rfl

/-- Regressor matrix
`D_n = D(x_n, u_n) =
  \delta \underline{e}_{\mathrm{sIdx}} (g_1(x_n, u_n) - g_2(x_n, u_n))^\top`
(`batch_bioreactor_tmpc.tex:648`). -/
def regressorMatrixD {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) : Matrix (Fin nx) (Fin nθ) ℝ :=
  Matrix.of fun i m ↦
    δ * (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i * (g₁ x u m - g₂ x u m)

theorem regressorMatrixD_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) :
    regressorMatrixD δ sIdx g₁ g₂ x u =
      Matrix.of fun i m ↦
        δ * (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i * (g₁ x u m - g₂ x u m) := by
  rfl

/-- Nominal DC increment `d_n = d(x_n, u_n) = \delta (f_1(x_n, u_n) - f_2(x_n, u_n))`
(`batch_bioreactor_tmpc.tex:648`). -/
def nominalIncrementD {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) : Fin nx → ℝ :=
  δ • (f₁ x u - f₂ x u)

theorem nominalIncrementD_def {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) :
    nominalIncrementD δ f₁ f₂ x u = δ • (f₁ x u - f₂ x u) := by
  rfl

/-- Exact rewrite of `\label{eq:linpar_dt_dc_model}` as `x_{n+1} = D_n \theta + d_n + w_n`
(`batch_bioreactor_tmpc.tex:650`). -/
theorem linparDiscreteStep_eq_affine_theta {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (x : Fin nx → ℝ) (u : ℝ) (w : Fin nx → ℝ) :
    linparDiscreteStep δ sIdx f₁ f₂ g₁ g₂ θ x u w =
      regressorMatrixD δ sIdx g₁ g₂ x u *ᵥ θ + nominalIncrementD δ f₁ f₂ x u + w := by
  ext i
  simp only [linparDiscreteStep_def, regressorMatrixD_def, nominalIncrementD_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
  have hsum :
      ∑ m : Fin nθ,
        δ * (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i * (g₁ x u m - g₂ x u m) * θ m =
          ∑ m : Fin nθ,
            (δ * (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i) * ((g₁ x u m - g₂ x u m) * θ m) := by
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Polytopic parameter set `\Theta_n = \{ \theta \in \mathbb{R}^{n_\theta} : H \theta \le h_n \}`
(`batch_bioreactor_tmpc.tex:643`). -/
def polytopicThetaSet {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) (h : Fin nFaces → ℝ) : Set (Fin nθ → ℝ) :=
  {θ | ∀ i : Fin nFaces, (H *ᵥ θ) i ≤ h i}

theorem polytopicThetaSet_def {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) (h : Fin nFaces → ℝ) :
    polytopicThetaSet H h = {θ | ∀ i : Fin nFaces, (H *ᵥ θ) i ≤ h i} := by
  rfl

@[simp, grind =]
theorem mem_polytopicThetaSet_iff {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) (h : Fin nFaces → ℝ) (θ : Fin nθ → ℝ) :
    θ ∈ polytopicThetaSet H h ↔ ∀ i : Fin nFaces, (H *ᵥ θ) i ≤ h i := by
  rfl

/-- Coordinatewise monotonicity of `\Theta(H, h)`: if `h_n \le h_{n-1}`, then
`\Theta(H, h_n) \subseteq \Theta(H, h_{n-1})`. -/
theorem polytopicThetaSet_subset_of_le {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) {h₁ h₂ : Fin nFaces → ℝ}
    (hle : ∀ i : Fin nFaces, h₁ i ≤ h₂ i) :
    polytopicThetaSet H h₁ ⊆ polytopicThetaSet H h₂ :=
  fun _ hθ i ↦ (hθ i).trans (hle i)

/-- Every polytopic parameter set `\Theta(H, h)` is closed in `\mathbb{R}^{n_\theta}`. -/
theorem isClosed_polytopicThetaSet {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) (h : Fin nFaces → ℝ) :
    IsClosed (polytopicThetaSet H h) := by
  have heq :
      polytopicThetaSet H h = ⋂ i : Fin nFaces, {θ : Fin nθ → ℝ | (H *ᵥ θ) i ≤ h i} := by
    ext θ; simp [mem_polytopicThetaSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  simp only [mulVec, dotProduct]
  fun_prop

/-- Every polytopic parameter set `\Theta(H, h)` is convex in `\mathbb{R}^{n_\theta}`. -/
theorem convex_polytopicThetaSet {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ) (h : Fin nFaces → ℝ) :
    Convex ℝ (polytopicThetaSet H h) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab i
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : h i = a * h i + b * h i := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left (hθ₁ i) ha, mul_le_mul_of_nonneg_left (hθ₂ i) hb]

/-- Half-space matrix `H = [I \;\; -I]^\top \in \mathbb{R}^{(n_\theta + n_\theta) \times n_\theta}`
parameterizing axis-aligned boxes (`batch_bioreactor_tmpc.tex:646`). -/
def boxHalfspaceMatrix (nθ : ℕ) : Matrix (Fin (nθ + nθ)) (Fin nθ) ℝ :=
  Matrix.of (Fin.addCases (fun i j ↦ if i = j then 1 else 0) (fun i j ↦ if i = j then -1 else 0))

/-- Right-hand side vector `(hi, -lo)` pairing with `boxHalfspaceMatrix nθ` so that
`H \theta \le (hi, -lo)` iff `lo \le \theta \le hi`. -/
def boxHalfspaceRHS {nθ : ℕ} (lo hi : Fin nθ → ℝ) : Fin (nθ + nθ) → ℝ :=
  Fin.addCases hi (fun i ↦ -lo i)

theorem boxHalfspaceRHS_def {nθ : ℕ} (lo hi : Fin nθ → ℝ) :
    boxHalfspaceRHS lo hi = Fin.addCases hi (fun i ↦ -lo i) := by
  rfl

@[simp, grind =]
theorem boxHalfspaceRHS_castAdd {nθ : ℕ} (lo hi : Fin nθ → ℝ) (i : Fin nθ) :
    boxHalfspaceRHS lo hi (Fin.castAdd nθ i) = hi i := by
  simp only [boxHalfspaceRHS, Fin.addCases_left]

theorem boxHalfspaceRHS_natAdd {nθ : ℕ} (lo hi : Fin nθ → ℝ) (i : Fin nθ) :
    boxHalfspaceRHS lo hi (Fin.natAdd nθ i) = -lo i := by
  simp only [boxHalfspaceRHS, Fin.addCases_right]

@[simp, grind =]
theorem boxHalfspaceRHS_addNat {nθ : ℕ} (lo hi : Fin nθ → ℝ) (i : Fin nθ) :
    boxHalfspaceRHS lo hi (i.addNat nθ) = -lo i := by
  rw [← Fin.natAdd_eq_addNat]
  exact boxHalfspaceRHS_natAdd lo hi i

/-- The polytopic parameter set defined by `H = [I \;\; -I]^\top` and `(hi, -lo)` equals the
axis-aligned box `Icc lo hi` (`batch_bioreactor_tmpc.tex:646`). -/
theorem polytopicThetaSet_boxHalfspaceMatrix_eq_Icc {nθ : ℕ} (lo hi : Fin nθ → ℝ) :
    polytopicThetaSet (boxHalfspaceMatrix nθ) (boxHalfspaceRHS lo hi) = Icc lo hi := by
  ext θ
  rw [mem_polytopicThetaSet_iff, mem_Icc]
  have hrow₁ : ∀ i : Fin nθ,
      (boxHalfspaceMatrix nθ *ᵥ θ) (Fin.castAdd nθ i) = θ i := by
    intro i
    simp only [mulVec, dotProduct, boxHalfspaceMatrix, Matrix.of_apply, Fin.addCases_left]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  have hrow₂ : ∀ i : Fin nθ,
      (boxHalfspaceMatrix nθ *ᵥ θ) (Fin.natAdd nθ i) = -θ i := by
    intro i
    simp only [mulVec, dotProduct, boxHalfspaceMatrix, Matrix.of_apply, Fin.addCases_right]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hlt := h (Fin.natAdd nθ i)
      rw [hrow₂ i] at hlt
      simp only [boxHalfspaceRHS, Fin.addCases_right] at hlt
      linarith
    · have hgt := h (Fin.castAdd nθ i)
      rw [hrow₁ i] at hgt
      simp only [boxHalfspaceRHS, Fin.addCases_left] at hgt
      exact hgt
  · rintro ⟨hlo, hhi⟩ r
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
    · rw [hrow₁ i]
      simp only [boxHalfspaceRHS, Fin.addCases_left]
      exact hhi i
    · rw [hrow₂ i]
      simp only [boxHalfspaceRHS, Fin.addCases_right]
      linarith [hlo i]

/-- Concrete representation of `\Theta_0` (`batch_bioreactor_tmpc.tex:637, 646`) as a 4-face
box polytope `polytopicThetaSet (boxHalfspaceMatrix 2) h₀`. -/
theorem initialThetaBox_eq_polytopicThetaSet :
    initialThetaBox =
      polytopicThetaSet (boxHalfspaceMatrix 2) (boxHalfspaceRHS ![-2 / 9, -0.15] ![7 / 9, 0.25]) :=
  (polytopicThetaSet_boxHalfspaceMatrix_eq_Icc ![-2 / 9, -0.15] ![7 / 9, 0.25]).symm

/-- Explicit `4` vertices `\{\theta^m\}_{m=0:3}` of a two-dimensional axis-aligned parameter box
`Icc lo hi` (`batch_bioreactor_tmpc.tex:646, 704`). -/
def thetaBoxVertex (lo hi : Fin 2 → ℝ) : Fin 4 → Fin 2 → ℝ
  | 0 => ![lo 0, lo 1]
  | 1 => ![hi 0, lo 1]
  | 2 => ![lo 0, hi 1]
  | 3 => ![hi 0, hi 1]

/-- Every nonempty two-dimensional parameter box `Icc lo hi` equals the convex hull of its `4`
vertices `thetaBoxVertex lo hi` (`batch_bioreactor_tmpc.tex:646, 704`). -/
theorem Icc_fin2_eq_convexHull_vertices {lo hi : Fin 2 → ℝ} (hle : ∀ i : Fin 2, lo i ≤ hi i) :
    Icc lo hi = convexHull ℝ (range (thetaBoxVertex lo hi)) := by
  have hmem : ∀ m : Fin 4, thetaBoxVertex lo hi m ∈ Icc lo hi := by
    intro m
    fin_cases m <;> constructor <;> intro i <;> fin_cases i <;>
      simp [thetaBoxVertex, hle 0, hle 1]
  apply Subset.antisymm
  · intro θ hθ
    let t₀ : ℝ := if lo 0 = hi 0 then 0 else (θ 0 - lo 0) / (hi 0 - lo 0)
    let t₁ : ℝ := if lo 1 = hi 1 then 0 else (θ 1 - lo 1) / (hi 1 - lo 1)
    have ht₀_0 : 0 ≤ t₀ := by
      by_cases h0 : lo 0 = hi 0
      · simp [t₀, h0]
      · have hpos : 0 < hi 0 - lo 0 := sub_pos.mpr (lt_of_le_of_ne (hle 0) h0)
        simp only [t₀, h0, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr (hθ.1 0)) (le_of_lt hpos)
    have ht₀_1 : t₀ ≤ 1 := by
      by_cases h0 : lo 0 = hi 0
      · simp [t₀, h0]
      · have hpos : 0 < hi 0 - lo 0 := sub_pos.mpr (lt_of_le_of_ne (hle 0) h0)
        simp only [t₀, h0, ↓reduceIte]
        exact (div_le_one hpos).mpr (by linarith [hθ.2 0])
    have ht₁_0 : 0 ≤ t₁ := by
      by_cases h1 : lo 1 = hi 1
      · simp [t₁, h1]
      · have hpos : 0 < hi 1 - lo 1 := sub_pos.mpr (lt_of_le_of_ne (hle 1) h1)
        simp only [t₁, h1, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr (hθ.1 1)) (le_of_lt hpos)
    have ht₁_1 : t₁ ≤ 1 := by
      by_cases h1 : lo 1 = hi 1
      · simp [t₁, h1]
      · have hpos : 0 < hi 1 - lo 1 := sub_pos.mpr (lt_of_le_of_ne (hle 1) h1)
        simp only [t₁, h1, ↓reduceIte]
        exact (div_le_one hpos).mpr (by linarith [hθ.2 1])
    have hθ0_eq : (1 - t₀) * lo 0 + t₀ * hi 0 = θ 0 := by
      by_cases h0 : lo 0 = hi 0
      · have h1 : θ 0 = lo 0 := le_antisymm (by linarith [hθ.2 0]) (hθ.1 0)
        simp [t₀, h0, h1]
      · have hne : hi 0 - lo 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
        simp only [t₀, h0, ↓reduceIte]
        field_simp [hne]
        ring
    have hθ1_eq : (1 - t₁) * lo 1 + t₁ * hi 1 = θ 1 := by
      by_cases h1 : lo 1 = hi 1
      · have h2 : θ 1 = lo 1 := le_antisymm (by linarith [hθ.2 1]) (hθ.1 1)
        simp [t₁, h1, h2]
      · have hne : hi 1 - lo 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        simp only [t₁, h1, ↓reduceIte]
        field_simp [hne]
        ring
    let w : Fin 4 → ℝ := ![(1 - t₀) * (1 - t₁), t₀ * (1 - t₁), (1 - t₀) * t₁, t₀ * t₁]
    have hw_nonneg : ∀ m : Fin 4, 0 ≤ w m := by
      intro m
      fin_cases m <;> dsimp [w] <;> exact mul_nonneg (by linarith) (by linarith)
    have hw_sum : ∑ m : Fin 4, w m = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [w]
      ring
    have hw_eq : ∑ m : Fin 4, w m • thetaBoxVertex lo hi m = θ := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      fin_cases i
      · dsimp [w, thetaBoxVertex]
        linarith
      · dsimp [w, thetaBoxVertex]
        linarith
    rw [← hw_eq]
    exact (convex_convexHull ℝ (range (thetaBoxVertex lo hi))).sum_mem
      (fun m _ ↦ hw_nonneg m) hw_sum (fun m _ ↦ subset_convexHull ℝ _ (mem_range_self m))
  · exact convexHull_min (by rintro _ ⟨m, rfl⟩; exact hmem m) (convex_Icc lo hi)

/-! ### 3. Online Set-Membership LP Update and Observation Window -/

/-- Unfalsified parameter set `\{ \theta : x_{m+1} - d_m - D_m \theta \in \mathbb{W} \}` from a
single transition observation `(x_m, u_m, x_{m+1})` (`batch_bioreactor_tmpc.tex:651`). -/
def unfalsifiedThetaSet {nx nθ : ℕ}
    (W : Set (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nθ) ℝ)
    (d xNext : Fin nx → ℝ) : Set (Fin nθ → ℝ) :=
  {θ | xNext - d - D *ᵥ θ ∈ W}

theorem unfalsifiedThetaSet_def {nx nθ : ℕ}
    (W : Set (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nθ) ℝ)
    (d xNext : Fin nx → ℝ) :
    unfalsifiedThetaSet W D d xNext = {θ | xNext - d - D *ᵥ θ ∈ W} := by
  rfl

@[simp, grind =]
theorem mem_unfalsifiedThetaSet_iff {nx nθ : ℕ}
    (W : Set (Fin nx → ℝ)) (D : Matrix (Fin nx) (Fin nθ) ℝ)
    (d xNext : Fin nx → ℝ) (θ : Fin nθ → ℝ) :
    θ ∈ unfalsifiedThetaSet W D d xNext ↔ xNext - d - D *ᵥ θ ∈ W := by
  rfl

/-- If the system transitions via `x_{m+1} = D_m \theta^\ast + d_m + w_m` with `w_m \in \mathbb{W}`,
then `\theta^\ast` belongs to `unfalsifiedThetaSet W D_m d_m x_{m+1}`
(`batch_bioreactor_tmpc.tex:650-651`). -/
theorem trueTheta_mem_unfalsifiedThetaSet {nx nθ : ℕ}
    {W : Set (Fin nx → ℝ)} (D : Matrix (Fin nx) (Fin nθ) ℝ)
    (d : Fin nx → ℝ) {θStar : Fin nθ → ℝ} {w : Fin nx → ℝ} (hw : w ∈ W) :
    θStar ∈ unfalsifiedThetaSet W D d (D *ᵥ θStar + d + w) := by
  rw [mem_unfalsifiedThetaSet_iff]
  have heq : D *ᵥ θStar + d + w - d - D *ᵥ θStar = w := by
    ext i; simp; ring
  rwa [heq]

/-- Observation-window unfalsified set
`\mathcal{U}_n = \bigcap_{k=1}^{N_{\mathrm{est}}}
  \{ \theta : x_{n-k+1} - d_{n-k} - D_{n-k} \theta \in \mathbb{W} \}`
over `N_{\mathrm{est}}` discrete time steps (`batch_bioreactor_tmpc.tex:652-657`). -/
def unfalsifiedWindowSet {nx nθ : ℕ} (Nest n : ℕ)
    (W : Set (Fin nx → ℝ)) (D : ℕ → Matrix (Fin nx) (Fin nθ) ℝ)
    (d x : ℕ → Fin nx → ℝ) : Set (Fin nθ → ℝ) :=
  ⋂ k ∈ Finset.Icc 1 Nest, unfalsifiedThetaSet W (D (n - k)) (d (n - k)) (x (n - k + 1))

theorem mem_unfalsifiedWindowSet_iff {nx nθ : ℕ} (Nest n : ℕ)
    (W : Set (Fin nx → ℝ)) (D : ℕ → Matrix (Fin nx) (Fin nθ) ℝ)
    (d x : ℕ → Fin nx → ℝ) (θ : Fin nθ → ℝ) :
    θ ∈ unfalsifiedWindowSet Nest n W D d x ↔
      ∀ k ∈ Finset.Icc 1 Nest, x (n - k + 1) - d (n - k) - D (n - k) *ᵥ θ ∈ W := by
  simp [unfalsifiedWindowSet, mem_unfalsifiedThetaSet_iff]

/-- Under the linearly parameterized transition equation `x_{m+1} = D_m \theta^\ast + d_m + w_m`
with `w_m \in \mathbb{W}` for all `m`, `\theta^\ast` belongs to `unfalsifiedWindowSet` for every
window length `N_{\mathrm{est}}` and step `n` (`batch_bioreactor_tmpc.tex:650-657`). -/
theorem trueTheta_mem_unfalsifiedWindowSet {nx nθ : ℕ} (Nest n : ℕ)
    {W : Set (Fin nx → ℝ)} (D : ℕ → Matrix (Fin nx) (Fin nθ) ℝ)
    (d x w : ℕ → Fin nx → ℝ) {θStar : Fin nθ → ℝ}
    (htrans : ∀ m : ℕ, x (m + 1) = D m *ᵥ θStar + d m + w m)
    (hw : ∀ m : ℕ, w m ∈ W) :
    θStar ∈ unfalsifiedWindowSet Nest n W D d x := by
  rw [mem_unfalsifiedWindowSet_iff]
  intro k _
  rw [htrans (n - k)]
  have heq : D (n - k) *ᵥ θStar + d (n - k) + w (n - k) - d (n - k) - D (n - k) *ᵥ θStar =
      w (n - k) := by
    ext i; simp; ring
  rw [heq]
  exact hw (n - k)

/-- Specification of the set-membership linear program update (`batch_bioreactor_tmpc.tex:653-659`):
`h_{n,i} = \max \{ H_i \theta : \theta \in \Theta_{n-1} \cap \mathcal{U}_n \}`, so `h_n`
upper-bounds `H \theta` over all unfalsified parameters in `\Theta_{n-1} \cap \mathcal{U}_n` and
satisfies `h_n \le h_{n-1}`. -/
def IsSetMembershipLPUpdate {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ)
    (hPrev : Fin nFaces → ℝ) (Uwindow : Set (Fin nθ → ℝ)) (hNext : Fin nFaces → ℝ) : Prop :=
  (∀ θ ∈ polytopicThetaSet H hPrev ∩ Uwindow, ∀ i : Fin nFaces, (H *ᵥ θ) i ≤ hNext i) ∧
    (∀ i : Fin nFaces, hNext i ≤ hPrev i)

theorem isSetMembershipLPUpdate_def {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ)
    (hPrev : Fin nFaces → ℝ) (Uwindow : Set (Fin nθ → ℝ)) (hNext : Fin nFaces → ℝ) :
    IsSetMembershipLPUpdate H hPrev Uwindow hNext =
      ((∀ θ ∈ polytopicThetaSet H hPrev ∩ Uwindow, ∀ i : Fin nFaces, (H *ᵥ θ) i ≤ hNext i) ∧
        (∀ i : Fin nFaces, hNext i ≤ hPrev i)) := by
  rfl

/-- Concrete realization of `IsSetMembershipLPUpdate` via the supremum
`h_{n,i} = \sup \{ (H \theta)_i : \theta \in \Theta_{n-1} \cap \mathcal{U}_n \}` whenever the
feasible intersection `\Theta_{n-1} \cap \mathcal{U}_n` is nonempty
(`batch_bioreactor_tmpc.tex:654-658`). -/
theorem isSetMembershipLPUpdate_sSup {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ)
    (hPrev : Fin nFaces → ℝ) (Uwindow : Set (Fin nθ → ℝ))
    (hne : (polytopicThetaSet H hPrev ∩ Uwindow).Nonempty) :
    IsSetMembershipLPUpdate H hPrev Uwindow
      (fun i ↦ sSup ((fun θ ↦ (H *ᵥ θ) i) '' (polytopicThetaSet H hPrev ∩ Uwindow))) := by
  have hbdd : ∀ i : Fin nFaces,
      BddAbove ((fun θ ↦ (H *ᵥ θ) i) '' (polytopicThetaSet H hPrev ∩ Uwindow)) := by
    intro i
    refine ⟨hPrev i, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hθ.1 i
  constructor
  · intro θ hθ i
    exact le_csSup (hbdd i) ⟨θ, hθ, rfl⟩
  · intro i
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hθ.1 i

/-- **Nested Parameter Set Theorem** (`batch_bioreactor_tmpc.tex:659`):
Every set-membership LP update satisfies `\Theta_n \subseteq \Theta_{n-1}`. -/
theorem polytopicThetaSet_subset_of_isSetMembershipLPUpdate {nFaces nθ : ℕ}
    {H : Matrix (Fin nFaces) (Fin nθ) ℝ}
    {hPrev : Fin nFaces → ℝ} {Uwindow : Set (Fin nθ → ℝ)} {hNext : Fin nFaces → ℝ}
    (hup : IsSetMembershipLPUpdate H hPrev Uwindow hNext) :
    polytopicThetaSet H hNext ⊆ polytopicThetaSet H hPrev :=
  polytopicThetaSet_subset_of_le H hup.2

/-- Transitive nested chain `\Theta_n \subseteq \Theta_m` for all `m \le n`
(`batch_bioreactor_tmpc.tex:659`). -/
theorem setMembership_nested_chain {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ)
    (hSeq : ℕ → Fin nFaces → ℝ) (USeq : ℕ → Set (Fin nθ → ℝ))
    (hup : ∀ n : ℕ, IsSetMembershipLPUpdate H (hSeq n) (USeq n) (hSeq (n + 1)))
    {m n : ℕ} (hmn : m ≤ n) :
    polytopicThetaSet H (hSeq n) ⊆ polytopicThetaSet H (hSeq m) := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    exact (polytopicThetaSet_subset_of_isSetMembershipLPUpdate (hup k)).trans ih

/-- **True Parameter Unfalsified Invariance Theorem** (`batch_bioreactor_tmpc.tex:650-659`):
If `\theta^\ast \in \Theta_0` and `\theta^\ast \in \mathcal{U}_n` for all `n`, then
`\theta^\ast \in \Theta_n` for all `n \ge 0`. -/
theorem trueTheta_mem_setMembership_seq {nFaces nθ : ℕ}
    (H : Matrix (Fin nFaces) (Fin nθ) ℝ)
    (hSeq : ℕ → Fin nFaces → ℝ) (USeq : ℕ → Set (Fin nθ → ℝ))
    (hup : ∀ n : ℕ, IsSetMembershipLPUpdate H (hSeq n) (USeq n) (hSeq (n + 1)))
    {θStar : Fin nθ → ℝ}
    (h0 : θStar ∈ polytopicThetaSet H (hSeq 0))
    (hunf : ∀ n : ℕ, θStar ∈ USeq n) (n : ℕ) :
    θStar ∈ polytopicThetaSet H (hSeq n) := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [mem_polytopicThetaSet_iff]
    exact (hup k).1 θStar ⟨ih, hunf k⟩

/-! ### 4. Canonical Euclidean Projection and Operator-Norm Projected LMS Contraction -/

/-- Euclidean squared norm `\sum_i v_i^2` on `Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

theorem vecNormSq_def {n : ℕ} (v : Fin n → ℝ) :
    vecNormSq v = ∑ i : Fin n, (v i) ^ 2 := by
  rfl

theorem vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- Exact identification of `vecNormSq v` with the squared `EuclideanSpace ℝ (Fin n)` norm
`‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2`. -/
theorem vecNormSq_eq_euclidean_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    vecNormSq v = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Canonical Euclidean metric projection `\Pi_\Theta : \mathbb{R}^{n_\theta} \to \Theta` onto a
parameter set `\Theta \subseteq \mathbb{R}^{n_\theta}`, implemented directly via
`Optimization.convexProj` on `EuclideanSpace ℝ (Fin nθ)` (`batch_bioreactor_tmpc.tex:669-670`). -/
noncomputable def thetaSetProj {nθ : ℕ} (Θ : Set (Fin nθ → ℝ)) (z : Fin nθ → ℝ) : Fin nθ → ℝ :=
  (EuclideanSpace.equiv (Fin nθ) ℝ)
    (PaperLib.Optimization.convexProj ((EuclideanSpace.equiv (Fin nθ) ℝ) ⁻¹' Θ)
      ((EuclideanSpace.equiv (Fin nθ) ℝ).symm z))

/-- Whenever `\Theta` is nonempty, closed, and convex, `thetaSetProj Θ z` belongs to `\Theta`. -/
theorem thetaSetProj_mem {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (z : Fin nθ → ℝ) :
    thetaSetProj Θ z ∈ Θ := by
  let e := EuclideanSpace.equiv (Fin nθ) ℝ
  let C := e ⁻¹' Θ
  have hCne : C.Nonempty := by
    obtain ⟨θ, hθ⟩ := hΘne
    refine ⟨e.symm θ, ?_⟩
    change e (e.symm θ) ∈ Θ
    rw [e.apply_symm_apply]
    exact hθ
  have hCcl : IsClosed C := hΘcl.preimage e.continuous
  have hCconv : Convex ℝ C := hΘconv.linear_preimage e.toLinearMap
  have hmem := PaperLib.Optimization.convexProj_mem hCne hCcl hCconv (e.symm z)
  exact hmem

/-- **Pythagorean / Fejér Non-Expansiveness of Canonical Euclidean Projection**
(`batch_bioreactor_tmpc.tex:669-671`):
For any nonempty closed convex set `\Theta \subseteq \mathbb{R}^{n_\theta}` and any
`\theta^\ast \in \Theta`, the Euclidean projection `thetaSetProj Θ z` satisfies
`\|\Pi_\Theta[z] - \theta^\ast\|^2 \le \|z - \theta^\ast\|^2 - \|\Pi_\Theta[z] - z\|^2`
(proved directly from `Optimization.norm_convexProj_sub_sq_add_norm_sq_le`). -/
theorem vecNormSq_thetaSetProj_sub_le {nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (z : Fin nθ → ℝ) {θStar : Fin nθ → ℝ} (hθ : θStar ∈ Θ) :
    vecNormSq (thetaSetProj Θ z - θStar) ≤
      vecNormSq (z - θStar) - vecNormSq (thetaSetProj Θ z - z) := by
  let e := EuclideanSpace.equiv (Fin nθ) ℝ
  let C := e ⁻¹' Θ
  have hCne : C.Nonempty := by
    obtain ⟨θ, hθ₀⟩ := hΘne
    refine ⟨e.symm θ, ?_⟩
    change e (e.symm θ) ∈ Θ
    rw [e.apply_symm_apply]
    exact hθ₀
  have hCcl : IsClosed C := hΘcl.preimage e.continuous
  have hCconv : Convex ℝ C := hΘconv.linear_preimage e.toLinearMap
  have hzC : e.symm θStar ∈ C := by
    change e (e.symm θStar) ∈ Θ
    rw [e.apply_symm_apply]
    exact hθ
  have hineq :=
    PaperLib.Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hCconv (e.symm z) hzC
  have h1 : e.symm (thetaSetProj Θ z - θStar) =
      PaperLib.Optimization.convexProj C (e.symm z) - e.symm θStar := by
    ext i; simp [thetaSetProj, C, e]
  have h2 : e.symm (z - θStar) = e.symm z - e.symm θStar := by
    ext i; simp [e]
  have h3 : e.symm (thetaSetProj Θ z - z) =
      PaperLib.Optimization.convexProj C (e.symm z) - e.symm z := by
    ext i; simp [thetaSetProj, C, e]
  rw [vecNormSq_eq_euclidean_norm_sq, vecNormSq_eq_euclidean_norm_sq,
    vecNormSq_eq_euclidean_norm_sq]
  dsimp only [e] at h1 h2 h3
  rw [h1, h2, h3]
  exact hineq

/-- Canonical Euclidean operator norm `\|D\| = \|D\|_{\mathrm{op}, 2 \to 2}` of a matrix
`D : Matrix (Fin nx) (Fin nθ) ℝ` (`batch_bioreactor_tmpc.tex:671`). -/
noncomputable def matrixEuclidOpNorm {nx nθ : ℕ} (D : Matrix (Fin nx) (Fin nθ) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin D).toContinuousLinearMap‖

theorem matrixEuclidOpNorm_nonneg {nx nθ : ℕ} (D : Matrix (Fin nx) (Fin nθ) ℝ) :
    0 ≤ matrixEuclidOpNorm D :=
  norm_nonneg _

/-- Squared Euclidean operator norm bound `\|D u\|^2 \le \|D\|^2 \|u\|^2` for all `u`. -/
theorem vecNormSq_mulVec_le_opNorm_sq {nx nθ : ℕ}
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (u : Fin nθ → ℝ) :
    vecNormSq (D *ᵥ u) ≤ matrixEuclidOpNorm D ^ 2 * vecNormSq u := by
  let T := (Matrix.toEuclideanLin D).toContinuousLinearMap
  let ue := (EuclideanSpace.equiv (Fin nθ) ℝ).symm u
  have hDu : (EuclideanSpace.equiv (Fin nx) ℝ).symm (D *ᵥ u) = T ue := by
    change WithLp.toLp 2 (D *ᵥ u) = (Matrix.toLpLin 2 2 D) ue
    rw [Matrix.toLpLin_apply]
    rfl
  have hop : ‖T ue‖ ≤ matrixEuclidOpNorm D * ‖ue‖ := T.le_opNorm ue
  rw [vecNormSq_eq_euclidean_norm_sq, vecNormSq_eq_euclidean_norm_sq, hDu]
  change ‖T ue‖ ^ 2 ≤ matrixEuclidOpNorm D ^ 2 * ‖ue‖ ^ 2
  have hsq : ‖T ue‖ ^ 2 ≤ (matrixEuclidOpNorm D * ‖ue‖) ^ 2 := by
    nlinarith [norm_nonneg (T ue), matrixEuclidOpNorm_nonneg D, norm_nonneg ue]
  nlinarith

/-- Transpose squared Euclidean operator norm bound `\|D^\top v\|^2 \le \|D\|^2 \|v\|^2`
for all `v : Fin nx → ℝ` (`batch_bioreactor_tmpc.tex:671`). -/
theorem vecNormSq_transpose_mulVec_le_opNorm_sq {nx nθ : ℕ}
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (v : Fin nx → ℝ) :
    vecNormSq (Dᵀ *ᵥ v) ≤ matrixEuclidOpNorm D ^ 2 * vecNormSq v := by
  let T := (Matrix.toEuclideanLin D).toContinuousLinearMap
  let u : Fin nθ → ℝ := Dᵀ *ᵥ v
  let ue := (EuclideanSpace.equiv (Fin nθ) ℝ).symm u
  let ve := (EuclideanSpace.equiv (Fin nx) ℝ).symm v
  have hinner_eq : ‖ue‖ ^ 2 = inner ℝ ve (T ue) := by
    rw [← vecNormSq_eq_euclidean_norm_sq u, vecNormSq_def]
    have hT : ∀ i : Fin nx, (T ue).ofLp i = (D *ᵥ u) i := by
      intro i
      have hlp : T ue = WithLp.toLp 2 (D *ᵥ u) := by
        change (Matrix.toLpLin 2 2 D) ue = WithLp.toLp 2 (D *ᵥ u)
        rw [Matrix.toLpLin_apply]
        rfl
      rw [hlp]
    have hinner : inner ℝ ve (T ue) = ∑ i : Fin nx, (D *ᵥ u) i * v i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, hT i]
      simp [ve]
    rw [hinner]
    have hdot : ∑ m : Fin nθ, (u m) ^ 2 = ∑ i : Fin nx, (D *ᵥ u) i * v i := by
      calc ∑ m : Fin nθ, (u m) ^ 2
          = ∑ m : Fin nθ, (Dᵀ *ᵥ v) m * u m := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp [u, sq]
        _ = (Dᵀ *ᵥ v) ⬝ᵥ u := rfl
        _ = u ⬝ᵥ (Dᵀ *ᵥ v) := dotProduct_comm _ _
        _ = (u ᵥ* Dᵀ) ⬝ᵥ v := dotProduct_mulVec _ _ _
        _ = (D *ᵥ u) ⬝ᵥ v := by rw [vecMul_transpose]
        _ = v ⬝ᵥ (D *ᵥ u) := dotProduct_comm _ _
        _ = ∑ i : Fin nx, (D *ᵥ u) i * v i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    exact hdot
  have hcs : ‖ue‖ ^ 2 ≤ ‖ve‖ * (matrixEuclidOpNorm D * ‖ue‖) := by
    calc ‖ue‖ ^ 2
        = inner ℝ ve (T ue) := hinner_eq
      _ ≤ ‖ve‖ * ‖T ue‖ := real_inner_le_norm ve (T ue)
      _ ≤ ‖ve‖ * (matrixEuclidOpNorm D * ‖ue‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm ue) (norm_nonneg ve)
  have hnorm : ‖ue‖ ≤ matrixEuclidOpNorm D * ‖ve‖ := by
    by_cases huz : ‖ue‖ = 0
    · rw [huz]
      exact mul_nonneg (matrixEuclidOpNorm_nonneg D) (norm_nonneg ve)
    · have hpos : 0 < ‖ue‖ := lt_of_le_of_ne (norm_nonneg ue) (Ne.symm huz)
      have hsq' : ‖ue‖ * ‖ue‖ ≤ (matrixEuclidOpNorm D * ‖ve‖) * ‖ue‖ := by nlinarith
      exact le_of_mul_le_mul_right hsq' hpos
  rw [vecNormSq_eq_euclidean_norm_sq u, vecNormSq_eq_euclidean_norm_sq v]
  change ‖ue‖ ^ 2 ≤ matrixEuclidOpNorm D ^ 2 * ‖ve‖ ^ 2
  have hmul : ‖ue‖ ^ 2 ≤ (matrixEuclidOpNorm D * ‖ve‖) ^ 2 := by
    nlinarith [norm_nonneg ue, matrixEuclidOpNorm_nonneg D, norm_nonneg ve]
  nlinarith

/-- Nominal 1-step ahead state prediction `\hat{x}_{1|n} = D_n \hat{\theta}_n + d_n`
(`batch_bioreactor_tmpc.tex:666`). -/
def lmsOneStepPred {nx nθ : ℕ}
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (d : Fin nx → ℝ) (θHat : Fin nθ → ℝ) : Fin nx → ℝ :=
  D *ᵥ θHat + d

theorem lmsOneStepPred_def {nx nθ : ℕ}
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (d : Fin nx → ℝ) (θHat : Fin nθ → ℝ) :
    lmsOneStepPred D d θHat = D *ᵥ θHat + d := by
  rfl

/-- Online projected Least Mean Squares (LMS) parameter estimate update
`\hat{\theta}_{n+1} =
  \Pi_{\Theta_{n+1}}[\hat{\theta}_n + \hat{\mu} D_n^\top (x_{n+1} - \hat{x}_{1|n})]`
using the canonical Euclidean projection `thetaSetProj \Theta_{n+1}`
(`batch_bioreactor_tmpc.tex:669`). -/
noncomputable def lmsProjectedUpdate {nx nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (μHat : ℝ)
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (d xNext : Fin nx → ℝ)
    (θHat : Fin nθ → ℝ) : Fin nθ → ℝ :=
  thetaSetProj Θ (θHat + μHat • (Dᵀ *ᵥ (xNext - lmsOneStepPred D d θHat)))

theorem lmsProjectedUpdate_def {nx nθ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (μHat : ℝ)
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (d xNext : Fin nx → ℝ)
    (θHat : Fin nθ → ℝ) :
    lmsProjectedUpdate Θ μHat D d xNext θHat =
      thetaSetProj Θ (θHat + μHat • (Dᵀ *ᵥ (xNext - lmsOneStepPred D d θHat))) := by
  rfl

/-- Whenever `\Theta` is nonempty, closed, and convex, `lmsProjectedUpdate Θ ...` lies in
`\Theta`. -/
theorem lmsProjectedUpdate_mem {nx nθ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (μHat : ℝ) (D : Matrix (Fin nx) (Fin nθ) ℝ) (d xNext : Fin nx → ℝ) (θHat : Fin nθ → ℝ) :
    lmsProjectedUpdate Θ μHat D d xNext θHat ∈ Θ :=
  thetaSetProj_mem hΘne hΘcl hΘconv _

/-- **Projected LMS Estimation Error Decrement Identity** (`batch_bioreactor_tmpc.tex:661-672`):
For any closed convex parameter set `\Theta_{n+1}` containing `\theta^\ast`, in the
disturbance-free regime `x_{n+1} = D_n \theta^\ast + d_n`, the canonical projected LMS update
satisfies
`\|\hat{\theta}_{n+1} - \theta^\ast\|^2 \le \|\hat{\theta}_n - \theta^\ast\|^2
  - 2 \hat{\mu} \|D_n (\hat{\theta}_n - \theta^\ast)\|^2
  + \hat{\mu}^2 \|D_n^\top D_n (\hat{\theta}_n - \theta^\ast)\|^2`. -/
theorem lms_error_sq_decrement {nx nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    (μHat : ℝ) (D : Matrix (Fin nx) (Fin nθ) ℝ) (d : Fin nx → ℝ)
    (θHat : Fin nθ → ℝ) {θStar : Fin nθ → ℝ} (hθ : θStar ∈ Θ) :
    let e := θHat - θStar
    let θNext := lmsProjectedUpdate Θ μHat D d (D *ᵥ θStar + d) θHat
    vecNormSq (θNext - θStar) ≤
      vecNormSq e - 2 * μHat * vecNormSq (D *ᵥ e) + μHat ^ 2 * vecNormSq (Dᵀ *ᵥ (D *ᵥ e)) := by
  intro e θNext
  have hproj := vecNormSq_thetaSetProj_sub_le hΘne hΘcl hΘconv
    (θHat + μHat • (Dᵀ *ᵥ (D *ᵥ θStar + d - lmsOneStepPred D d θHat))) hθ
  have hle : vecNormSq (θNext - θStar) ≤
      vecNormSq (θHat + μHat • (Dᵀ *ᵥ (D *ᵥ θStar + d - lmsOneStepPred D d θHat)) - θStar) := by
    have hnn := vecNormSq_nonneg
      (thetaSetProj Θ (θHat + μHat • (Dᵀ *ᵥ (D *ᵥ θStar + d - lmsOneStepPred D d θHat))) -
        (θHat + μHat • (Dᵀ *ᵥ (D *ᵥ θStar + d - lmsOneStepPred D d θHat))))
    exact hproj.trans (sub_le_self _ hnn)
  refine hle.trans_eq ?_
  have herr : D *ᵥ θStar + d - lmsOneStepPred D d θHat = -(D *ᵥ e) := by
    ext i
    simp only [lmsOneStepPred_def, e, mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [herr, mulVec_neg]
  have hinner :
      ∑ m : Fin nθ, e m * (Dᵀ *ᵥ (D *ᵥ e)) m = ∑ i : Fin nx, ((D *ᵥ e) i) ^ 2 := by
    have hdot : e ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ e)) = (D *ᵥ e) ⬝ᵥ (D *ᵥ e) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    simpa only [dotProduct, sq] using hdot
  simp only [vecNormSq_def]
  have hexpand :
      ∑ m : Fin nθ,
        ((θHat + μHat • -(Dᵀ *ᵥ (D *ᵥ e)) - θStar) m) ^ 2 =
          (∑ m : Fin nθ, (e m) ^ 2) -
            2 * μHat * (∑ m : Fin nθ, e m * (Dᵀ *ᵥ (D *ᵥ e)) m) +
            μHat ^ 2 * (∑ m : Fin nθ, ((Dᵀ *ᵥ (D *ᵥ e)) m) ^ 2) := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, e]
    have hterm :
        ∑ m : Fin nθ, (θHat m + μHat * -(Dᵀ *ᵥ (D *ᵥ e)) m - θStar m) ^ 2 =
          ∑ m : Fin nθ,
            (((θHat m - θStar m) ^ 2 -
              2 * μHat * ((θHat m - θStar m) * (Dᵀ *ᵥ (D *ᵥ e)) m)) +
              μHat ^ 2 * ((Dᵀ *ᵥ (D *ᵥ e)) m) ^ 2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand, hinner]

/-- **Projected LMS Fejér Monotonicity under the Gain Bound `1 / \hat{\mu} > \|D_n\|^2`**
(`batch_bioreactor_tmpc.tex:669-672`):
When `\hat{\mu} > 0` satisfies the paper's step-size condition
`\|D_n\|^2 < 1 / \hat{\mu}` and `\theta^\ast \in \Theta_{n+1}` (closed convex), the canonical
projected LMS update reduces the squared parameter error by at least
`\hat{\mu} \|D_n (\hat{\theta}_n - \theta^\ast)\|^2`. -/
theorem lms_error_sq_nonincreasing {nx nθ : ℕ}
    {Θ : Set (Fin nθ → ℝ)} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ)
    {μHat : ℝ} (hμ : 0 < μHat)
    (D : Matrix (Fin nx) (Fin nθ) ℝ) (d : Fin nx → ℝ)
    (hgain : matrixEuclidOpNorm D ^ 2 < 1 / μHat)
    (θHat : Fin nθ → ℝ) {θStar : Fin nθ → ℝ} (hθ : θStar ∈ Θ) :
    let e := θHat - θStar
    let θNext := lmsProjectedUpdate Θ μHat D d (D *ᵥ θStar + d) θHat
    vecNormSq (θNext - θStar) ≤ vecNormSq e - μHat * vecNormSq (D *ᵥ e) := by
  intro e θNext
  have hdec := lms_error_sq_decrement hΘne hΘcl hΘconv μHat D d θHat hθ
  have hop := vecNormSq_transpose_mulVec_le_opNorm_sq D (D *ᵥ e)
  have hμ_op : μHat * matrixEuclidOpNorm D ^ 2 ≤ 1 := by
    have hlt := mul_lt_mul_of_pos_left hgain hμ
    rw [mul_one_div_cancel (ne_of_gt hμ)] at hlt
    exact le_of_lt hlt
  have hmul_op :
      μHat * vecNormSq (Dᵀ *ᵥ (D *ᵥ e)) ≤ vecNormSq (D *ᵥ e) := by
    calc μHat * vecNormSq (Dᵀ *ᵥ (D *ᵥ e))
        ≤ μHat * (matrixEuclidOpNorm D ^ 2 * vecNormSq (D *ᵥ e)) :=
          mul_le_mul_of_nonneg_left hop (le_of_lt hμ)
      _ = (μHat * matrixEuclidOpNorm D ^ 2) * vecNormSq (D *ᵥ e) := by ring
      _ ≤ 1 * vecNormSq (D *ᵥ e) :=
          mul_le_mul_of_nonneg_right hμ_op (vecNormSq_nonneg _)
      _ = vecNormSq (D *ᵥ e) := one_mul _
  have hmul := mul_le_mul_of_nonneg_left hmul_op (le_of_lt hμ)
  nlinarith

/-- **Multi-Step Projected LMS Error Monotonicity** (`batch_bioreactor_tmpc.tex:669-672`):
Along any sequence of closed convex parameter sets `\{\Theta_n\}` containing `\theta^\ast`
(in particular generated by `setMembership_nested_chain` and `trueTheta_mem_setMembership_seq`),
when `\hat{\mu} > 0` satisfies `\|D_n\|^2 < 1 / \hat{\mu}` at every step, the projected LMS
estimation error sequence `\|\hat{\theta}_n - \theta^\ast\|^2` is nonincreasing (`\le` for all
`m \le n`). -/
theorem lms_seq_error_sq_antitone {nx nθ : ℕ}
    (ΘSeq : ℕ → Set (Fin nθ → ℝ))
    (hΘne : ∀ n, (ΘSeq n).Nonempty)
    (hΘcl : ∀ n, IsClosed (ΘSeq n))
    (hΘconv : ∀ n, Convex ℝ (ΘSeq n))
    {μHat : ℝ} (hμ : 0 < μHat)
    (D : ℕ → Matrix (Fin nx) (Fin nθ) ℝ) (d : ℕ → Fin nx → ℝ)
    (hgain : ∀ n, matrixEuclidOpNorm (D n) ^ 2 < 1 / μHat)
    (θ0 : Fin nθ → ℝ) {θStar : Fin nθ → ℝ} (hθ : ∀ n, θStar ∈ ΘSeq n) :
    let θHat : ℕ → Fin nθ → ℝ :=
      Nat.rec θ0 (fun n prev ↦ lmsProjectedUpdate (ΘSeq (n + 1)) μHat (D n) (d n)
        (D n *ᵥ θStar + d n) prev)
    ∀ {m n : ℕ}, m ≤ n → vecNormSq (θHat n - θStar) ≤ vecNormSq (θHat m - θStar) := by
  intro θHat m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep := lms_error_sq_nonincreasing (hΘne (k + 1)) (hΘcl (k + 1)) (hΘconv (k + 1))
      hμ (D k) (d k) (hgain k) (θHat k) (hθ (k + 1))
    have hnn : 0 ≤ μHat * vecNormSq (D k *ᵥ (θHat k - θStar)) :=
      mul_nonneg (le_of_lt hμ) (vecNormSq_nonneg _)
    exact (hstep.trans (sub_le_self _ hnn)).trans ih

end Papers.arxiv_2502_01488
