module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hyperbolic Eigenstructure of the Two-Dimensional Hypersonic Small-Disturbance System

Formalization under standard Lean axioms of the algebraic and differential eigenstructure of the
2D steady non-isentropic hypersonic small-disturbance (HSD) conservation-law system in primitive
variables $\bar{U} = (\bar{\rho}, \bar{u}, \bar{v}, \bar{E})^\top \in \mathbb{R}^4$: thermodynamic
quantities, conservative fluxes, exact $4 \times 4$ Jacobians and Fréchet derivatives, smooth
quasilinear equivalence, characteristic determinant factorization, non-strict hyperbolicity
($\lambda_1 < \lambda_2 = \lambda_3 < \lambda_4$) with a linearly independent eigenbasis, linear
degeneracy of fields 2 and 3, genuine nonlinearity of fields 1 and 4, and a physically admissible
counterexample to the printed acoustic nonlinearity expression.

## Main declarations

* Thermodynamics & fluxes: `hsdPressure2D`, `hsdStatePressure`, `hsdSoundSpeedSq`, `hsdSoundSpeed`,
  `IsAdmissibleHSDState`, `hsdFluxW`, `hsdFluxH`.
* Jacobians & quasilinear form: `hsdJacobianW`, `hsdJacobianH`, `hasFDerivAt_hsdFluxW`,
  `hasFDerivAt_hsdFluxH`, `hsdFlux_divergence_eq_quasilinear`,
  `hsdFlux_conservation_iff_quasilinear`.
* Eigenstructure: `det_hsdCharMatrix`, `det_hsdCharMatrix_eq_zero_iff`, `hsdEigenvalue`,
  `det_hsdCharMatrix_factored`, `det_hsdCharMatrix_eq_zero_iff_eigenvalue`,
  `hsdEigenvalue_strict_order`, `hsdEigenvector`, `hsdCharMatrix_mulVec_hsdEigenvector`,
  `linearIndependent_hsdEigenvector`.
* Characteristic fields & errata: `gradLambda`, `hasFDerivAt_hsdEigenvalue`,
  `fderiv_hsdEigenvalue_apply`, `directional_deriv_eigenvalue_two_eq_zero`,
  `directional_deriv_eigenvalue_three_eq_zero`, `directional_deriv_eigenvalue_one_eq`,
  `directional_deriv_eigenvalue_four_eq`, `errataNegPressureHSDState`,
  `counterexample_hsd_eigenvalues_printed`, `errataSampleHSDState`,
  `counterexample_hsd_genuine_nonlinearity_printed`.

## Source correspondence

Appendix A (`\label{appendix a}`) of `arXiv:2508.16909v2`
(`Main-v6.tex:1653–1736`) and `\label{state eq for hsd}`
(`Main-v6.tex:298–300`):
- `\label{state eq for hsd}`, `\label{0.1}`, `\label{0.2}` (`Main-v6.tex:298–300, 1657–1679`):
  `hsdPressure2D`, `hsdStatePressure`, `hsdFluxW`, `hsdFluxH`, `hsdJacobianW`, `hsdJacobianH`,
  `hasFDerivAt_hsdFluxW`, `hasFDerivAt_hsdFluxH`, `hsdFlux_divergence_eq_quasilinear`,
  `hsdFlux_conservation_iff_quasilinear`.
- `\label{0.3}`, `\label{0.4}`, `\label{0.5}` (`Main-v6.tex:1680–1715`): `hsdSoundSpeedSq`,
  `hsdSoundSpeedSq_eq_gamma_mul_pressure_div_density`, `hsdSoundSpeed`, `IsAdmissibleHSDState`,
  `det_hsdCharMatrix`, `det_hsdCharMatrix_eq_zero_iff`, `hsdEigenvalue`,
  `det_hsdCharMatrix_factored`, `det_hsdCharMatrix_eq_zero_iff_eigenvalue`,
  `hsdEigenvalue_strict_order`, `errataNegPressureHSDState`,
  `counterexample_hsd_eigenvalues_printed`.
- `\label{0.7}` (`Main-v6.tex:1716–1724`): `hsdEigenvector`, `hsdCharMatrix_mulVec_hsdEigenvector`,
  `linearIndependent_hsdEigenvector`.
- `\label{0.8}`, `\label{0.9}` (`Main-v6.tex:1726–1735`): `gradLambda`, `hasFDerivAt_hsdEigenvalue`,
  `directional_deriv_eigenvalue_two_eq_zero`, `directional_deriv_eigenvalue_three_eq_zero`,
  `directional_deriv_eigenvalue_one_eq`, `directional_deriv_eigenvalue_four_eq`,
  `directional_deriv_eigenvalue_one_ne_zero`, `directional_deriv_eigenvalue_four_ne_zero`.

## Formalization Notes

- **Admissibility sign condition in `\label{0.5}` (`arXiv:2508.16909v2`,
  `Main-v6.tex:1680, 1715`)**: `Main-v6.tex:1715` asserts four real eigenvalues whenever
  $\gamma > 1$, $\bar{\rho} \neq 0$, and $\bar{p} \neq 0$. Whenever $\bar{p} / \bar{\rho} < 0$,
  $\bar{c}^2 = \gamma \bar{p} / \bar{\rho} < 0$ has no real square root, so
  `det (μ • W' - H') = 0` has only the root $\mu = \bar{v}$. At $\gamma = 2$,
  `errataNegPressureHSDState := ![1, 0, 0, -1]` ($\bar{\rho} = 1 > 0$, $\bar{p} = -1/4 \neq 0$,
  $\bar{c}^2 = -1/2$), the characteristic equation has only $\mu = 0$
  (`counterexample_hsd_eigenvalues_printed`). `IsAdmissibleHSDState` enforces $\bar{\rho} > 0$
  (`Main-v6.tex:1680`) and $\bar{p} > 0$.
- **Statement discrepancy in `\label{0.9}` (`arXiv:2508.16909v2`, `Main-v6.tex:1730–1734`)**:
  The directional derivatives $\nabla_{\bar{U}} \lambda_1(\bar{U}) \cdot \mathbf{r}_1$ and
  $\nabla_{\bar{U}} \lambda_4(\bar{U}) \cdot \mathbf{r}_4$ are printed as $(\gamma - 1)\bar{c} + 1$
  and $1 + (\gamma - 1)\bar{c}$. Differentiating $\bar{c} =
  \sqrt{\frac{\gamma - 1}{2}(\bar{E} - 2\bar{u} - \bar{v}^2)}$ introduces $1 / (2\bar{c})$, yielding
  $(\gamma + 1) / 2$ for both modes (`directional_deriv_eigenvalue_one_eq`,
  `directional_deriv_eigenvalue_four_eq`). At $\gamma = 3$, $\bar{U} = (1, 0, 0, 9)^\top$
  ($\bar{p} = 3$, $\bar{c} = 3$), both equal $2$ rather than $7$
  (`counterexample_hsd_genuine_nonlinearity_printed`). Genuine nonlinearity still holds since
  $(\gamma + 1) / 2 > 1 > 0$ for $\gamma > 1$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_16909
open Matrix

/-! ### 1. Thermodynamic state functions, physical admissibility, and conservative fluxes -/

/-- Two-dimensional HSD pressure law
$\bar{p} = \frac{\gamma - 1}{2\gamma} \bar{\rho} (\bar{E} - 2\bar{u} - \bar{v}^2)$. -/
def hsdPressure2D (γ ρ u v E : ℝ) : ℝ := (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2)
theorem hsdPressure2D_def (γ ρ u v E : ℝ) :
    hsdPressure2D γ ρ u v E = (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2) := rfl
@[simp, grind =] theorem hsdPressure2D_apply (γ ρ u v E : ℝ) :
    hsdPressure2D γ ρ u v E = (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2) := rfl

/-- Pressure $\bar{p}(\bar{U})$ on $\bar{U} = (\bar{\rho}, \bar{u}, \bar{v}, \bar{E})^\top$. -/
def hsdStatePressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := hsdPressure2D γ (U 0) (U 1) (U 2) (U 3)
/-- Squared sonic speed $\bar{c}^2 = \frac{\gamma - 1}{2}(\bar{E} - 2\bar{u} - \bar{v}^2)$. -/
def hsdSoundSpeedSq (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := (γ - 1) / 2 * (U 3 - 2 * U 1 - U 2 ^ 2)
/-- Non-dimensional sonic speed $\bar{c} = \sqrt{\bar{c}^2}$ of a 2D HSD state. -/
def hsdSoundSpeed (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := Real.sqrt (hsdSoundSpeedSq γ U)
/-- Physical admissibility for a 2D HSD state: $\gamma > 1$, $\bar{\rho} > 0$, $\bar{p} > 0$. -/
def IsAdmissibleHSDState (γ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  1 < γ ∧ 0 < U 0 ∧ 0 < hsdStatePressure γ U

section StateDefsAPI
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem hsdStatePressure_def : hsdStatePressure γ U = hsdPressure2D γ (U 0) (U 1) (U 2) (U 3) := rfl
theorem hsdStatePressure_eq :
    hsdStatePressure γ U = (γ - 1) / (2 * γ) * U 0 * (U 3 - 2 * U 1 - U 2 ^ 2) := rfl
theorem hsdSoundSpeedSq_def : hsdSoundSpeedSq γ U = (γ - 1) / 2 * (U 3 - 2 * U 1 - U 2 ^ 2) := rfl
theorem hsdSoundSpeed_def : hsdSoundSpeed γ U = Real.sqrt (hsdSoundSpeedSq γ U) := rfl
/-- Nonnegativity of `hsdSoundSpeed` for all parameters and state vectors. -/
theorem hsdSoundSpeed_nonneg : 0 ≤ hsdSoundSpeed γ U := Real.sqrt_nonneg _
theorem isAdmissibleHSDState_def :
    IsAdmissibleHSDState γ U = (1 < γ ∧ 0 < U 0 ∧ 0 < hsdStatePressure γ U) := rfl
end StateDefsAPI

/-- Thermodynamic identity $\bar{c}^2 = \gamma \bar{p} / \bar{\rho}$ for $\gamma \neq 0$,
$\bar{\rho} \neq 0$. -/
theorem hsdSoundSpeedSq_eq_gamma_mul_pressure_div_density {γ : ℝ} {U : Fin 4 → ℝ}
    (hγ : γ ≠ 0) (hρ : U 0 ≠ 0) : hsdSoundSpeedSq γ U = γ * hsdStatePressure γ U / U 0 := by
  rw [hsdSoundSpeedSq_def, hsdStatePressure_eq]; field_simp [hγ, hρ]

section AdmissibleAPI
variable {γ : ℝ} {U : Fin 4 → ℝ}
@[simp, grind =] theorem isAdmissibleHSDState_iff :
    IsAdmissibleHSDState γ U ↔ 1 < γ ∧ 0 < U 0 ∧ 0 < hsdStatePressure γ U := Iff.rfl
theorem IsAdmissibleHSDState.one_lt_gamma (h : IsAdmissibleHSDState γ U) : 1 < γ := h.1
theorem IsAdmissibleHSDState.density_pos (h : IsAdmissibleHSDState γ U) : 0 < U 0 := h.2.1
theorem IsAdmissibleHSDState.pressure_pos (h : IsAdmissibleHSDState γ U) :
    0 < hsdStatePressure γ U := h.2.2
theorem IsAdmissibleHSDState.gamma_pos (h : IsAdmissibleHSDState γ U) : 0 < γ :=
  lt_trans zero_lt_one h.one_lt_gamma
theorem IsAdmissibleHSDState.gamma_ne_zero (h : IsAdmissibleHSDState γ U) : γ ≠ 0 :=
  ne_of_gt h.gamma_pos
theorem IsAdmissibleHSDState.gamma_sub_one_pos (h : IsAdmissibleHSDState γ U) : 0 < γ - 1 :=
  sub_pos.mpr h.one_lt_gamma
theorem IsAdmissibleHSDState.gamma_ne_one (h : IsAdmissibleHSDState γ U) : γ ≠ 1 :=
  ne_of_gt h.one_lt_gamma
theorem IsAdmissibleHSDState.density_ne_zero (h : IsAdmissibleHSDState γ U) : U 0 ≠ 0 :=
  ne_of_gt h.density_pos
theorem IsAdmissibleHSDState.pressure_ne_zero (h : IsAdmissibleHSDState γ U) :
    hsdStatePressure γ U ≠ 0 := ne_of_gt h.pressure_pos
/-- Positivity of $\bar{E} - 2\bar{u} - \bar{v}^2$ on every physically admissible 2D HSD state. -/
theorem IsAdmissibleHSDState.thermal_pos (h : IsAdmissibleHSDState γ U) :
    0 < U 3 - 2 * U 1 - U 2 ^ 2 := by
  have hp := h.pressure_pos; rw [hsdStatePressure_eq] at hp
  have hcoef : 0 < (γ - 1) / (2 * γ) * U 0 :=
    mul_pos (div_pos h.gamma_sub_one_pos (by linarith [h.gamma_pos])) h.density_pos
  exact pos_of_mul_pos_right hp hcoef.le
theorem IsAdmissibleHSDState.thermal_ne_zero (h : IsAdmissibleHSDState γ U) :
    U 3 - 2 * U 1 - U 2 ^ 2 ≠ 0 := ne_of_gt h.thermal_pos
/-- Strict positivity of `hsdSoundSpeedSq` on every physically admissible 2D HSD state. -/
theorem IsAdmissibleHSDState.soundSpeedSq_pos (h : IsAdmissibleHSDState γ U) :
    0 < hsdSoundSpeedSq γ U := mul_pos (div_pos h.gamma_sub_one_pos zero_lt_two) h.thermal_pos
theorem IsAdmissibleHSDState.soundSpeedSq_ne_zero (h : IsAdmissibleHSDState γ U) :
    hsdSoundSpeedSq γ U ≠ 0 := ne_of_gt h.soundSpeedSq_pos
/-- Strict positivity of `hsdSoundSpeed` on every physically admissible 2D HSD state. -/
theorem IsAdmissibleHSDState.soundSpeed_pos (h : IsAdmissibleHSDState γ U) :
    0 < hsdSoundSpeed γ U := Real.sqrt_pos.mpr h.soundSpeedSq_pos
theorem IsAdmissibleHSDState.soundSpeed_ne_zero (h : IsAdmissibleHSDState γ U) :
    hsdSoundSpeed γ U ≠ 0 := ne_of_gt h.soundSpeed_pos
/-- Exact square identity $\bar{c}^2 = \mathrm{hsdSoundSpeedSq}(\gamma, \bar{U})$ on admissible
states. -/
theorem IsAdmissibleHSDState.soundSpeed_sq (h : IsAdmissibleHSDState γ U) :
    hsdSoundSpeed γ U ^ 2 = hsdSoundSpeedSq γ U := Real.sq_sqrt h.soundSpeedSq_pos.le
end AdmissibleAPI

/-- Streamwise conservative flux $W(\bar{U}) =
(\bar{\rho}, \bar{\rho}\bar{u} + \bar{p}, \bar{\rho}\bar{v}, \bar{\rho}\bar{E})^\top$. -/
def hsdFluxW (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 0, U 0 * U 1 + hsdStatePressure γ U, U 0 * U 2, U 0 * U 3]
/-- Transverse conservative flux $H(\bar{U}) =
(\bar{\rho}\bar{v}, \bar{\rho}\bar{u}\bar{v}, \bar{\rho}\bar{v}^2 + \bar{p},
\bar{\rho}\bar{v}\bar{E})^\top$. -/
def hsdFluxH (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 0 * U 2, U 0 * U 1 * U 2, U 0 * U 2 ^ 2 + hsdStatePressure γ U, U 0 * U 2 * U 3]

section FluxAPI
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem hsdFluxW_def :
    hsdFluxW γ U = ![U 0, U 0 * U 1 + hsdStatePressure γ U, U 0 * U 2, U 0 * U 3] := rfl
@[simp, grind =] theorem hsdFluxW_zero : hsdFluxW γ U 0 = U 0 := rfl
@[simp, grind =] theorem hsdFluxW_one : hsdFluxW γ U 1 = U 0 * U 1 + hsdStatePressure γ U := rfl
@[simp, grind =] theorem hsdFluxW_two : hsdFluxW γ U 2 = U 0 * U 2 := rfl
@[simp, grind =] theorem hsdFluxW_three : hsdFluxW γ U 3 = U 0 * U 3 := rfl
theorem hsdFluxH_def : hsdFluxH γ U =
    ![U 0 * U 2, U 0 * U 1 * U 2, U 0 * U 2 ^ 2 + hsdStatePressure γ U, U 0 * U 2 * U 3] := rfl
@[simp, grind =] theorem hsdFluxH_zero : hsdFluxH γ U 0 = U 0 * U 2 := rfl
@[simp, grind =] theorem hsdFluxH_one : hsdFluxH γ U 1 = U 0 * U 1 * U 2 := rfl
@[simp, grind =] theorem hsdFluxH_two : hsdFluxH γ U 2 = U 0 * U 2 ^ 2 + hsdStatePressure γ U := rfl
@[simp, grind =] theorem hsdFluxH_three : hsdFluxH γ U 3 = U 0 * U 2 * U 3 := rfl
end FluxAPI

/-! ### 2. Exact $4 \times 4$ Jacobian matrices, Fréchet derivatives, and quasilinear form -/

/-- Exact $4 \times 4$ Jacobian matrix $\nabla_{\bar{U}} W(\bar{U})$ of `hsdFluxW`. -/
def hsdJacobianW (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![U 1 + (γ - 1) / (2 * γ) * (U 3 - 2 * U 1 - U 2 ^ 2),
      1 / γ * U 0, (1 - γ) / γ * U 0 * U 2, (γ - 1) / (2 * γ) * U 0],
    ![U 2, 0, U 0, 0], ![U 3, 0, 0, U 0]]
theorem hsdJacobianW_def (γ : ℝ) (U : Fin 4 → ℝ) :
    hsdJacobianW γ U = Matrix.of ![![1, 0, 0, 0],
      ![U 1 + (γ - 1) / (2 * γ) * (U 3 - 2 * U 1 - U 2 ^ 2),
        1 / γ * U 0, (1 - γ) / γ * U 0 * U 2, (γ - 1) / (2 * γ) * U 0],
      ![U 2, 0, U 0, 0], ![U 3, 0, 0, U 0]] := rfl

/-- Exact $4 \times 4$ Jacobian matrix $\nabla_{\bar{U}} H(\bar{U})$ of `hsdFluxH`. -/
def hsdJacobianH (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![U 2, 0, U 0, 0], ![U 1 * U 2, U 0 * U 2, U 0 * U 1, 0],
    ![U 2 ^ 2 + (γ - 1) / (2 * γ) * (U 3 - 2 * U 1 - U 2 ^ 2),
      (1 - γ) / γ * U 0, (γ + 1) / γ * U 0 * U 2, (γ - 1) / (2 * γ) * U 0],
    ![U 2 * U 3, 0, U 0 * U 3, U 0 * U 2]]
theorem hsdJacobianH_def (γ : ℝ) (U : Fin 4 → ℝ) :
    hsdJacobianH γ U = Matrix.of ![![U 2, 0, U 0, 0], ![U 1 * U 2, U 0 * U 2, U 0 * U 1, 0],
      ![U 2 ^ 2 + (γ - 1) / (2 * γ) * (U 3 - 2 * U 1 - U 2 ^ 2),
        (1 - γ) / γ * U 0, (γ + 1) / γ * U 0 * U 2, (γ - 1) / (2 * γ) * U 0],
      ![U 2 * U 3, 0, U 0 * U 3, U 0 * U 2]] := rfl

private abbrev proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
private lemma hasFDerivAt_eq_of_apply {f : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {U : Fin 4 → ℝ} (hf : HasFDerivAt f f' U) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' U :=
  (ContinuousLinearMap.ext h) ▸ hf
private lemma pi_proj4_toLin (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ContinuousLinearMap.pi (fun i : Fin 4 ↦
      (proj4 i).comp (Matrix.toLin' A).toContinuousLinearMap) =
      (Matrix.toLin' A).toContinuousLinearMap := by ext v i; rfl
private lemma hasFDerivAt_thermal (U : Fin 4 → ℝ) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 3 - 2 * V 1 - V 2 ^ 2)
      (proj4 3 - (2 : ℝ) • proj4 1 - (2 * U 2) • proj4 2) U :=
  hasFDerivAt_eq_of_apply ((((proj4 3).hasFDerivAt (x := U)).sub
    (((proj4 1).hasFDerivAt (x := U)).const_mul 2)).sub (((proj4 2).hasFDerivAt (x := U)).pow 2))
    (fun v ↦ by simp [proj4])
private lemma hasFDerivAt_hsdStatePressure (γ : ℝ) (U : Fin 4 → ℝ) :
    HasFDerivAt (hsdStatePressure γ) (((γ - 1) / (2 * γ)) • ((U 3 - 2 * U 1 - U 2 ^ 2) • proj4 0 +
      U 0 • (proj4 3 - (2 : ℝ) • proj4 1 - (2 * U 2) • proj4 2))) U := by
  rw [show hsdStatePressure γ = fun V : Fin 4 → ℝ ↦
      (γ - 1) / (2 * γ) * (V 0 * (V 3 - 2 * V 1 - V 2 ^ 2)) from
    funext fun V ↦ by rw [hsdStatePressure_eq]; ring]
  exact hasFDerivAt_eq_of_apply
    ((((proj4 0).hasFDerivAt (x := U)).mul (hasFDerivAt_thermal U)).const_mul ((γ - 1) / (2 * γ)))
    (fun v ↦ by simp [proj4]; ring)

/-- `hsdJacobianW γ U` is the exact Fréchet derivative of `hsdFluxW γ` at `U` for $\gamma \neq 0$.
-/
theorem hasFDerivAt_hsdFluxW {γ : ℝ} (hγ : γ ≠ 0) (U : Fin 4 → ℝ) :
    HasFDerivAt (hsdFluxW γ) (Matrix.toLin' (hsdJacobianW γ U)).toContinuousLinearMap U := by
  have h0 := (proj4 0).hasFDerivAt (x := U); have h1 := (proj4 1).hasFDerivAt (x := U)
  have h2 := (proj4 2).hasFDerivAt (x := U); have h3 := (proj4 3).hasFDerivAt (x := U)
  have hp := hasFDerivAt_hsdStatePressure γ U
  have hcomp : ∀ i : Fin 4, HasFDerivAt (fun V ↦ hsdFluxW γ V i)
      ((proj4 i).comp (Matrix.toLin' (hsdJacobianW γ U)).toContinuousLinearMap) U := fun i ↦ by
    fin_cases i
    · exact hasFDerivAt_eq_of_apply h0 fun v ↦ by
        simp [proj4, hsdJacobianW, dotProduct, Fin.sum_univ_four]
    · exact hasFDerivAt_eq_of_apply ((h0.mul h1).add hp) fun v ↦ by
        simp [proj4, hsdJacobianW, dotProduct, Fin.sum_univ_four]; field_simp [hγ]; ring
    · exact hasFDerivAt_eq_of_apply (h0.mul h2) fun v ↦ by
        simp [proj4, hsdJacobianW, dotProduct, Fin.sum_univ_four]; ring
    · exact hasFDerivAt_eq_of_apply (h0.mul h3) fun v ↦ by
        simp [proj4, hsdJacobianW, dotProduct, Fin.sum_univ_four]; ring
  exact pi_proj4_toLin (hsdJacobianW γ U) ▸ hasFDerivAt_pi.mpr hcomp

/-- `hsdJacobianH γ U` is the exact Fréchet derivative of `hsdFluxH γ` at `U` for $\gamma \neq 0$.
-/
theorem hasFDerivAt_hsdFluxH {γ : ℝ} (hγ : γ ≠ 0) (U : Fin 4 → ℝ) :
    HasFDerivAt (hsdFluxH γ) (Matrix.toLin' (hsdJacobianH γ U)).toContinuousLinearMap U := by
  have h0 := (proj4 0).hasFDerivAt (x := U); have h1 := (proj4 1).hasFDerivAt (x := U)
  have h2 := (proj4 2).hasFDerivAt (x := U); have h3 := (proj4 3).hasFDerivAt (x := U)
  have hp := hasFDerivAt_hsdStatePressure γ U
  have hcomp : ∀ i : Fin 4, HasFDerivAt (fun V ↦ hsdFluxH γ V i)
      ((proj4 i).comp (Matrix.toLin' (hsdJacobianH γ U)).toContinuousLinearMap) U := fun i ↦ by
    fin_cases i
    · exact hasFDerivAt_eq_of_apply (h0.mul h2) fun v ↦ by
        simp [proj4, hsdJacobianH, dotProduct, Fin.sum_univ_four]; ring
    · exact hasFDerivAt_eq_of_apply ((h0.mul h1).mul h2) fun v ↦ by
        simp [proj4, hsdJacobianH, dotProduct, Fin.sum_univ_four]; ring
    · exact hasFDerivAt_eq_of_apply ((h0.mul (h2.pow 2)).add hp) fun v ↦ by
        simp [proj4, hsdJacobianH, dotProduct, Fin.sum_univ_four]; field_simp [hγ]; ring
    · exact hasFDerivAt_eq_of_apply ((h0.mul h2).mul h3) fun v ↦ by
        simp [proj4, hsdJacobianH, dotProduct, Fin.sum_univ_four]; ring
  exact pi_proj4_toLin (hsdJacobianH γ U) ▸ hasFDerivAt_pi.mpr hcomp

/-- Streamwise chain-rule identity $\partial_x (W(\bar{U})) = \nabla_{\bar{U}} W(\bar{U}) \bar{U}_x$
for any state field differentiable in the first coordinate. -/
theorem deriv_hsdFluxW_comp {γ : ℝ} (hγ : γ ≠ 0) {U : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hx : DifferentiableAt ℝ (fun x ↦ U (x, p.2)) p.1) :
    deriv (fun x ↦ hsdFluxW γ (U (x, p.2))) p.1 =
      hsdJacobianW γ (U p) *ᵥ deriv (fun x ↦ U (x, p.2)) p.1 := by
  simpa [Function.comp_def, Matrix.toLin'_apply] using
    ((hasFDerivAt_hsdFluxW hγ (U p)).comp_hasDerivAt p.1 hx.hasDerivAt).deriv

/-- Transverse chain-rule identity $\partial_y (H(\bar{U})) = \nabla_{\bar{U}} H(\bar{U}) \bar{U}_y$
for any state field differentiable in the second coordinate. -/
theorem deriv_hsdFluxH_comp {γ : ℝ} (hγ : γ ≠ 0) {U : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hy : DifferentiableAt ℝ (fun y ↦ U (p.1, y)) p.2) :
    deriv (fun y ↦ hsdFluxH γ (U (p.1, y))) p.2 =
      hsdJacobianH γ (U p) *ᵥ deriv (fun y ↦ U (p.1, y)) p.2 := by
  simpa [Function.comp_def, Matrix.toLin'_apply] using
    ((hasFDerivAt_hsdFluxH hγ (U p)).comp_hasDerivAt p.2 hy.hasDerivAt).deriv

/-- Flux-divergence chain rule $\partial_x W(\bar{U}) + \partial_y H(\bar{U}) =
\nabla_{\bar{U}} W(\bar{U}) \partial_x \bar{U} + \nabla_{\bar{U}} H(\bar{U}) \partial_y \bar{U}$
for any differentiable 2D state field when $\gamma \neq 0$. -/
theorem hsdFlux_divergence_eq_quasilinear {γ : ℝ} (hγ : γ ≠ 0) {U : ℝ × ℝ → Fin 4 → ℝ}
    {p : ℝ × ℝ} (hU : DifferentiableAt ℝ U p) :
    deriv (fun x ↦ hsdFluxW γ (U (x, p.2))) p.1 + deriv (fun y ↦ hsdFluxH γ (U (p.1, y))) p.2 =
      hsdJacobianW γ (U p) *ᵥ deriv (fun x ↦ U (x, p.2)) p.1 +
        hsdJacobianH γ (U p) *ᵥ deriv (fun y ↦ U (p.1, y)) p.2 := by
  have hx : DifferentiableAt ℝ (fun x ↦ U (x, p.2)) p.1 := (hU.hasFDerivAt.comp p.1
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).differentiableAt
  have hy : DifferentiableAt ℝ (fun y ↦ U (p.1, y)) p.2 := (hU.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).differentiableAt
  rw [deriv_hsdFluxW_comp hγ hx, deriv_hsdFluxH_comp hγ hy]

/-- Pointwise equivalence between $W(\bar{U})_x + H(\bar{U})_y = 0$ and
$\nabla_{\bar{U}} W(\bar{U}) \bar{U}_x + \nabla_{\bar{U}} H(\bar{U}) \bar{U}_y = 0$. -/
theorem hsdFlux_conservation_iff_quasilinear {γ : ℝ} (hγ : γ ≠ 0) {U : ℝ × ℝ → Fin 4 → ℝ}
    {p : ℝ × ℝ} (hU : DifferentiableAt ℝ U p) :
    deriv (fun x ↦ hsdFluxW γ (U (x, p.2))) p.1 +
        deriv (fun y ↦ hsdFluxH γ (U (p.1, y))) p.2 = 0 ↔
      hsdJacobianW γ (U p) *ᵥ deriv (fun x ↦ U (x, p.2)) p.1 +
        hsdJacobianH γ (U p) *ᵥ deriv (fun y ↦ U (p.1, y)) p.2 = 0 := by
  rw [hsdFlux_divergence_eq_quasilinear hγ hU]

/-! ### 3. Characteristic polynomial, eigenvalues, and non-strict hyperbolicity -/

/-- Exact characteristic determinant identity: for every $\gamma \neq 0$,
$\det(\mu \nabla_{\bar{U}} W(\bar{U}) - \nabla_{\bar{U}} H(\bar{U})) =
(\bar{\rho}^3 / \gamma) (\mu - \bar{v})^2 (\mu^2 - 2\mu\bar{v} + \bar{v}^2 - \bar{c}^2)$. -/
theorem det_hsdCharMatrix {γ : ℝ} (hγ : γ ≠ 0) (U : Fin 4 → ℝ) (μ : ℝ) :
    (μ • hsdJacobianW γ U - hsdJacobianH γ U).det =
      (U 0 ^ 3 / γ) * (μ - U 2) ^ 2 * (μ ^ 2 - 2 * μ * U 2 + U 2 ^ 2 - hsdSoundSpeedSq γ U) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, hsdJacobianW, hsdJacobianH, hsdSoundSpeedSq]
  field_simp [hγ]; ring

/-- Characteristic polynomial zero-locus equivalence for $\gamma \neq 0$ and $\bar{\rho} \neq 0$. -/
theorem det_hsdCharMatrix_eq_zero_iff {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 0) (hρ : U 0 ≠ 0)
    (μ : ℝ) : (μ • hsdJacobianW γ U - hsdJacobianH γ U).det = 0 ↔
      (μ - U 2) * (μ - U 2) * (μ ^ 2 - 2 * μ * U 2 + U 2 ^ 2 - hsdSoundSpeedSq γ U) = 0 := by
  rw [det_hsdCharMatrix hγ U μ, mul_assoc,
    mul_eq_zero_iff_left (div_ne_zero (pow_ne_zero 3 hρ) hγ), sq]

/-- Characteristic eigenvalues $(\lambda_1, \lambda_2, \lambda_3, \lambda_4) =
(\bar{v} - \bar{c}, \bar{v}, \bar{v}, \bar{v} + \bar{c})$ of the 2D HSD system. -/
def hsdEigenvalue (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 2 - hsdSoundSpeed γ U, U 2, U 2, U 2 + hsdSoundSpeed γ U]

section EigenvalueAPI
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem hsdEigenvalue_def :
    hsdEigenvalue γ U = ![U 2 - hsdSoundSpeed γ U, U 2, U 2, U 2 + hsdSoundSpeed γ U] := rfl
@[simp, grind =] theorem hsdEigenvalue_zero : hsdEigenvalue γ U 0 = U 2 - hsdSoundSpeed γ U := rfl
@[simp, grind =] theorem hsdEigenvalue_one : hsdEigenvalue γ U 1 = U 2 := rfl
@[simp, grind =] theorem hsdEigenvalue_two : hsdEigenvalue γ U 2 = U 2 := rfl
@[simp, grind =] theorem hsdEigenvalue_three : hsdEigenvalue γ U 3 = U 2 + hsdSoundSpeed γ U := rfl
end EigenvalueAPI

/-- Complete linear factorization of the characteristic determinant on admissible states. -/
theorem det_hsdCharMatrix_factored {γ : ℝ} {U : Fin 4 → ℝ} (hU : IsAdmissibleHSDState γ U)
    (μ : ℝ) : (μ • hsdJacobianW γ U - hsdJacobianH γ U).det =
      (U 0 ^ 3 / γ) * (μ - hsdEigenvalue γ U 0) * (μ - hsdEigenvalue γ U 1) *
        (μ - hsdEigenvalue γ U 2) * (μ - hsdEigenvalue γ U 3) := by
  rw [det_hsdCharMatrix hU.gamma_ne_zero U μ, ← hU.soundSpeed_sq]
  simp only [hsdEigenvalue_zero, hsdEigenvalue_one, hsdEigenvalue_two, hsdEigenvalue_three]; ring

/-- Root characterization $\det(\mu \nabla_{\bar{U}} W - \nabla_{\bar{U}} H) = 0 \leftrightarrow
\mu \in \{\lambda_1, \lambda_2, \lambda_4\}$ on admissible states. -/
theorem det_hsdCharMatrix_eq_zero_iff_eigenvalue {γ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsAdmissibleHSDState γ U) (μ : ℝ) :
    (μ • hsdJacobianW γ U - hsdJacobianH γ U).det = 0 ↔
      μ = hsdEigenvalue γ U 0 ∨ μ = hsdEigenvalue γ U 1 ∨ μ = hsdEigenvalue γ U 3 := by
  rw [det_hsdCharMatrix_factored hU μ, show hsdEigenvalue γ U 2 = hsdEigenvalue γ U 1 from rfl]
  have hlead : U 0 ^ 3 / γ ≠ 0 := div_ne_zero (pow_ne_zero 3 hU.density_ne_zero) hU.gamma_ne_zero
  simp only [mul_eq_zero, hlead, false_or, sub_eq_zero]; tauto

/-- Non-strict hyperbolicity ordering $\lambda_1 < \lambda_2 = \lambda_3 < \lambda_4$ on admissible
states. -/
theorem hsdEigenvalue_strict_order {γ : ℝ} {U : Fin 4 → ℝ} (hU : IsAdmissibleHSDState γ U) :
    hsdEigenvalue γ U 0 < hsdEigenvalue γ U 1 ∧ hsdEigenvalue γ U 1 = hsdEigenvalue γ U 2 ∧
      hsdEigenvalue γ U 2 < hsdEigenvalue γ U 3 :=
  ⟨by simp [hU.soundSpeed_pos], rfl, by simp [hU.soundSpeed_pos]⟩

/-! ### 4. Right eigenvectors and linear independence -/

/-- Explicit right eigenvectors $(\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4)$ of the
2D HSD system. -/
def hsdEigenvector (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  let c := hsdSoundSpeed γ U; let θ := U 3 - 2 * U 1 - U 2 ^ 2
  ![![-U 0 / c, c - U 2, 1, 0], ![2 * U 0 / θ, 1, 0, 0],
    ![-U 0 / θ, 0, 0, 1], ![U 0 / c, -U 2 - c, 1, 0]]

section EigenvectorAPI
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem hsdEigenvector_def :
    hsdEigenvector γ U = ![![-U 0 / hsdSoundSpeed γ U, hsdSoundSpeed γ U - U 2, 1, 0],
      ![2 * U 0 / (U 3 - 2 * U 1 - U 2 ^ 2), 1, 0, 0],
      ![-U 0 / (U 3 - 2 * U 1 - U 2 ^ 2), 0, 0, 1],
      ![U 0 / hsdSoundSpeed γ U, -U 2 - hsdSoundSpeed γ U, 1, 0]] := rfl
@[simp, grind =] theorem hsdEigenvector_zero :
    hsdEigenvector γ U 0 = ![-U 0 / hsdSoundSpeed γ U, hsdSoundSpeed γ U - U 2, 1, 0] := rfl
@[simp, grind =] theorem hsdEigenvector_one :
    hsdEigenvector γ U 1 = ![2 * U 0 / (U 3 - 2 * U 1 - U 2 ^ 2), 1, 0, 0] := rfl
@[simp, grind =] theorem hsdEigenvector_two :
    hsdEigenvector γ U 2 = ![-U 0 / (U 3 - 2 * U 1 - U 2 ^ 2), 0, 0, 1] := rfl
@[simp, grind =] theorem hsdEigenvector_three :
    hsdEigenvector γ U 3 = ![U 0 / hsdSoundSpeed γ U, -U 2 - hsdSoundSpeed γ U, 1, 0] := rfl
end EigenvectorAPI

private lemma hsdCharMatrix_mulVec_acoustic {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 0) {s : ℝ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = (γ - 1) / 2 * (U 3 - 2 * U 1 - U 2 ^ 2)) :
    ((U 2 + s) • hsdJacobianW γ U - hsdJacobianH γ U) *ᵥ ![U 0 / s, -U 2 - s, 1, 0] = 0 := by
  have hs3 : s ^ 3 = s * ((γ - 1) / 2 * (U 3 - 2 * U 1 - U 2 ^ 2)) := by linear_combination s * hs2
  ext i; fin_cases i <;>
    simp [hsdJacobianW, hsdJacobianH, mulVec, dotProduct, Fin.sum_univ_four] <;>
    field_simp [hγ, hs] <;> ring_nf <;> rw [hs2] <;> (try rw [hs3]) <;> ring

/-- Generalized right-eigenvector identity
$(\lambda_k \nabla_{\bar{U}} W(\bar{U}) - \nabla_{\bar{U}} H(\bar{U})) \mathbf{r}_k = 0$ for all
$k \in \mathrm{Fin}\,4$ on every physically admissible 2D HSD state. -/
theorem hsdCharMatrix_mulVec_hsdEigenvector {γ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsAdmissibleHSDState γ U) (k : Fin 4) :
    (hsdEigenvalue γ U k • hsdJacobianW γ U - hsdJacobianH γ U) *ᵥ hsdEigenvector γ U k = 0 := by
  have hγ := hU.gamma_ne_zero; have hθ := hU.thermal_ne_zero
  have hc2 : hsdSoundSpeed γ U ^ 2 = (γ - 1) / 2 * (U 3 - 2 * U 1 - U 2 ^ 2) := by
    rw [hU.soundSpeed_sq, hsdSoundSpeedSq_def]
  match k with
  | 0 =>
    have h := hsdCharMatrix_mulVec_acoustic (U := U) hγ (neg_ne_zero.mpr hU.soundSpeed_ne_zero)
      (by simpa using hc2)
    simpa [sub_eq_add_neg, div_neg, neg_div, add_comm (-U 2)] using h
  | 1 =>
    rw [hsdEigenvalue_one, hsdEigenvector_one, hsdJacobianW_def, hsdJacobianH_def]
    generalize U 3 - 2 * U 1 - U 2 ^ 2 = θ at hθ ⊢
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hγ, hθ] <;> ring
  | 2 =>
    rw [hsdEigenvalue_two, hsdEigenvector_two, hsdJacobianW_def, hsdJacobianH_def]
    generalize U 3 - 2 * U 1 - U 2 ^ 2 = θ at hθ ⊢
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hγ, hθ] <;> ring
  | 3 => exact hsdCharMatrix_mulVec_acoustic hγ hU.soundSpeed_ne_zero hc2

/-- Linear independence of $(\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3, \mathbf{r}_4)$ on
$\mathbb{R}^4$ for every physically admissible 2D HSD state. -/
theorem linearIndependent_hsdEigenvector {γ : ℝ} {U : Fin 4 → ℝ}
    (hU : IsAdmissibleHSDState γ U) : LinearIndependent ℝ (hsdEigenvector γ U) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hcomp : ∀ i : Fin 4, ∑ k : Fin 4, a k * hsdEigenvector γ U k i = 0 :=
    fun i ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun ha i
  have ha2 : a 2 = 0 := by simpa [Fin.sum_univ_four] using hcomp 3
  have ha3 : a 3 = -a 0 := by have h := hcomp 2; simp [Fin.sum_univ_four] at h; linarith
  have ha1 : a 1 = -(2 * hsdSoundSpeed γ U * a 0) := by
    have h := hcomp 1; simp [Fin.sum_univ_four, ha3] at h; linarith
  have ha0 : a 0 = 0 := by
    have h := hcomp 0
    simp only [Fin.sum_univ_four, hsdEigenvector_zero, hsdEigenvector_one, hsdEigenvector_two,
      hsdEigenvector_three, cons_val_zero, ha2, ha3, ha1] at h
    have hpos : 0 < 2 * U 0 / hsdSoundSpeed γ U +
        4 * hsdSoundSpeed γ U * U 0 / (U 3 - 2 * U 1 - U 2 ^ 2) :=
      add_pos (div_pos (by linarith [hU.density_pos]) hU.soundSpeed_pos)
        (div_pos (mul_pos (by linarith [hU.soundSpeed_pos]) hU.density_pos) hU.thermal_pos)
    have hmul : a 0 * (2 * U 0 / hsdSoundSpeed γ U +
        4 * hsdSoundSpeed γ U * U 0 / (U 3 - 2 * U 1 - U 2 ^ 2)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
  intro k; fin_cases k <;> simp [ha0, ha1, ha2, ha3]

/-! ### 5. Eigenvalue gradients, linear degeneracy, genuine nonlinearity, and errata witness -/

/-- Exact state-space gradients $\nabla_{\bar{U}} \lambda_k(\bar{U}) \in \mathbb{R}^4$ of the four
characteristic eigenvalues. -/
def gradLambda (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  let c := hsdSoundSpeed γ U
  ![![0, (γ - 1) / (2 * c), 1 + (γ - 1) * U 2 / (2 * c), -((γ - 1) / (4 * c))], ![0, 0, 1, 0],
    ![0, 0, 1, 0], ![0, -((γ - 1) / (2 * c)), 1 - (γ - 1) * U 2 / (2 * c), (γ - 1) / (4 * c)]]

section GradAPI
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem gradLambda_def : gradLambda γ U =
    ![![0, (γ - 1) / (2 * hsdSoundSpeed γ U),
        1 + (γ - 1) * U 2 / (2 * hsdSoundSpeed γ U), -((γ - 1) / (4 * hsdSoundSpeed γ U))],
      ![0, 0, 1, 0], ![0, 0, 1, 0],
      ![0, -((γ - 1) / (2 * hsdSoundSpeed γ U)),
        1 - (γ - 1) * U 2 / (2 * hsdSoundSpeed γ U), (γ - 1) / (4 * hsdSoundSpeed γ U)]] := rfl
@[simp, grind =] theorem gradLambda_zero :
    gradLambda γ U 0 = ![(0 : ℝ), (γ - 1) / (2 * hsdSoundSpeed γ U),
      1 + (γ - 1) * U 2 / (2 * hsdSoundSpeed γ U), -((γ - 1) / (4 * hsdSoundSpeed γ U))] := rfl
@[simp, grind =] theorem gradLambda_one : gradLambda γ U 1 = ![0, 0, 1, 0] := rfl
@[simp, grind =] theorem gradLambda_two : gradLambda γ U 2 = ![0, 0, 1, 0] := rfl
@[simp, grind =] theorem gradLambda_three :
    gradLambda γ U 3 = ![(0 : ℝ), -((γ - 1) / (2 * hsdSoundSpeed γ U)),
      1 - (γ - 1) * U 2 / (2 * hsdSoundSpeed γ U), (γ - 1) / (4 * hsdSoundSpeed γ U)] := rfl
end GradAPI

private lemma hasFDerivAt_hsdSoundSpeed {γ : ℝ} {U : Fin 4 → ℝ} (hU : IsAdmissibleHSDState γ U) :
    HasFDerivAt (hsdSoundSpeed γ) ((1 / (2 * hsdSoundSpeed γ U)) • (((γ - 1) / 2) •
      (proj4 3 - (2 : ℝ) • proj4 1 - (2 * U 2) • proj4 2))) U :=
  (Real.hasDerivAt_sqrt hU.soundSpeedSq_ne_zero).comp_hasFDerivAt U
    ((hasFDerivAt_thermal U).const_mul ((γ - 1) / 2))

/-- Exact Fréchet differentiability of `hsdEigenvalue γ · k` with coordinate gradient
`gradLambda γ U k` on every physically admissible 2D HSD state. -/
theorem hasFDerivAt_hsdEigenvalue {γ : ℝ} {U : Fin 4 → ℝ} (hU : IsAdmissibleHSDState γ U)
    (k : Fin 4) : HasFDerivAt (fun V ↦ hsdEigenvalue γ V k)
      (∑ i : Fin 4, gradLambda γ U k i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) U := by
  have h2 := (proj4 2).hasFDerivAt (x := U); have hc := hasFDerivAt_hsdSoundSpeed hU
  have hc_ne := hU.soundSpeed_ne_zero
  fin_cases k
  · exact hasFDerivAt_eq_of_apply (h2.sub hc) fun v ↦ by
      simp [proj4, Fin.sum_univ_four]; field_simp [hc_ne]; ring
  · exact hasFDerivAt_eq_of_apply h2 fun v ↦ by simp [proj4, Fin.sum_univ_four]
  · exact hasFDerivAt_eq_of_apply h2 fun v ↦ by simp [proj4, Fin.sum_univ_four]
  · exact hasFDerivAt_eq_of_apply (h2.add hc) fun v ↦ by
      simp [proj4, Fin.sum_univ_four]; field_simp [hc_ne]; ring

section CharacteristicFields
variable {γ : ℝ} {U : Fin 4 → ℝ}

/-- Directional Fréchet derivative identity
$D\lambda_k(\bar{U})(v) = \nabla_{\bar{U}} \lambda_k(\bar{U}) \cdot v$ on admissible states. -/
theorem fderiv_hsdEigenvalue_apply (hU : IsAdmissibleHSDState γ U) (k : Fin 4) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V k) U v = dotProduct (gradLambda γ U k) v := by
  rw [(hasFDerivAt_hsdEigenvalue hU k).fderiv]; simp [dotProduct, Fin.sum_univ_four]

/-- Algebraic orthogonality $\nabla_{\bar{U}} \lambda_2(\bar{U}) \cdot \mathbf{r}_2 = 0$. -/
theorem dotProduct_gradLambda_one_eigenvector (γ : ℝ) (U : Fin 4 → ℝ) :
    dotProduct (gradLambda γ U 1) (hsdEigenvector γ U 1) = 0 := by
  simp [dotProduct, Fin.sum_univ_four]
/-- Algebraic orthogonality $\nabla_{\bar{U}} \lambda_3(\bar{U}) \cdot \mathbf{r}_3 = 0$. -/
theorem dotProduct_gradLambda_two_eigenvector (γ : ℝ) (U : Fin 4 → ℝ) :
    dotProduct (gradLambda γ U 2) (hsdEigenvector γ U 2) = 0 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- Linear degeneracy $D\lambda_2(\bar{U})(\mathbf{r}_2(\bar{U})) = 0$ on admissible states. -/
theorem directional_deriv_eigenvalue_two_eq_zero (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 1) U (hsdEigenvector γ U 1) = 0 := by
  rw [fderiv_hsdEigenvalue_apply hU 1, dotProduct_gradLambda_one_eigenvector]
/-- Linear degeneracy $D\lambda_3(\bar{U})(\mathbf{r}_3(\bar{U})) = 0$ on admissible states. -/
theorem directional_deriv_eigenvalue_three_eq_zero (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 2) U (hsdEigenvector γ U 2) = 0 := by
  rw [fderiv_hsdEigenvalue_apply hU 2, dotProduct_gradLambda_two_eigenvector]

/-- Exact inner product $\nabla_{\bar{U}} \lambda_1(\bar{U}) \cdot \mathbf{r}_1 = (\gamma + 1) / 2$
on admissible states. -/
theorem dotProduct_gradLambda_zero_eigenvector (hU : IsAdmissibleHSDState γ U) :
    dotProduct (gradLambda γ U 0) (hsdEigenvector γ U 0) = (γ + 1) / 2 := by
  have hc := hU.soundSpeed_ne_zero; simp [dotProduct, Fin.sum_univ_four]; field_simp [hc]; ring
/-- Exact inner product $\nabla_{\bar{U}} \lambda_4(\bar{U}) \cdot \mathbf{r}_4 = (\gamma + 1) / 2$
on admissible states. -/
theorem dotProduct_gradLambda_three_eigenvector (hU : IsAdmissibleHSDState γ U) :
    dotProduct (gradLambda γ U 3) (hsdEigenvector γ U 3) = (γ + 1) / 2 := by
  have hc := hU.soundSpeed_ne_zero; simp [dotProduct, Fin.sum_univ_four]; field_simp [hc]; ring

/-- Exact directional derivative $D\lambda_1(\bar{U})(\mathbf{r}_1(\bar{U})) = (\gamma + 1) / 2$ on
admissible states. -/
theorem directional_deriv_eigenvalue_one_eq (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 0) U (hsdEigenvector γ U 0) = (γ + 1) / 2 := by
  rw [fderiv_hsdEigenvalue_apply hU 0, dotProduct_gradLambda_zero_eigenvector hU]
/-- Exact directional derivative $D\lambda_4(\bar{U})(\mathbf{r}_4(\bar{U})) = (\gamma + 1) / 2$ on
admissible states. -/
theorem directional_deriv_eigenvalue_four_eq (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 3) U (hsdEigenvector γ U 3) = (γ + 1) / 2 := by
  rw [fderiv_hsdEigenvalue_apply hU 3, dotProduct_gradLambda_three_eigenvector hU]

/-- Strict lower bound $1 < D\lambda_1(\bar{U})(\mathbf{r}_1(\bar{U}))$ on admissible states. -/
theorem directional_deriv_eigenvalue_one_gt_one (hU : IsAdmissibleHSDState γ U) :
    1 < fderiv ℝ (fun V ↦ hsdEigenvalue γ V 0) U (hsdEigenvector γ U 0) := by
  rw [directional_deriv_eigenvalue_one_eq hU]; linarith [hU.one_lt_gamma]
/-- Genuine nonlinearity $D\lambda_1(\bar{U})(\mathbf{r}_1) \neq 0$ on admissible states. -/
theorem directional_deriv_eigenvalue_one_ne_zero (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 0) U (hsdEigenvector γ U 0) ≠ 0 := by
  linarith [directional_deriv_eigenvalue_one_gt_one hU]
/-- Strict lower bound $1 < D\lambda_4(\bar{U})(\mathbf{r}_4(\bar{U}))$ on admissible states. -/
theorem directional_deriv_eigenvalue_four_gt_one (hU : IsAdmissibleHSDState γ U) :
    1 < fderiv ℝ (fun V ↦ hsdEigenvalue γ V 3) U (hsdEigenvector γ U 3) := by
  rw [directional_deriv_eigenvalue_four_eq hU]; linarith [hU.one_lt_gamma]
/-- Genuine nonlinearity $D\lambda_4(\bar{U})(\mathbf{r}_4) \neq 0$ on admissible states. -/
theorem directional_deriv_eigenvalue_four_ne_zero (hU : IsAdmissibleHSDState γ U) :
    fderiv ℝ (fun V ↦ hsdEigenvalue γ V 3) U (hsdEigenvector γ U 3) ≠ 0 := by
  linarith [directional_deriv_eigenvalue_four_gt_one hU]
end CharacteristicFields

/-- Concrete physically admissible benchmark state $\bar{U} = (1, 0, 0, 9)^\top$ at $\gamma = 3$. -/
def errataSampleHSDState : Fin 4 → ℝ := ![1, 0, 0, 9]
theorem errataSampleHSDState_def : errataSampleHSDState = ![1, 0, 0, 9] := rfl
/-- Physical admissibility of `errataSampleHSDState` at $\gamma = 3$. -/
theorem isAdmissibleHSDState_errataSampleHSDState :
    IsAdmissibleHSDState 3 errataSampleHSDState := by
  rw [isAdmissibleHSDState_iff, hsdStatePressure_eq, errataSampleHSDState_def]; norm_num
/-- Sonic speed evaluation $\bar{c} = 3$ at $\gamma = 3$ on `errataSampleHSDState`. -/
theorem hsdSoundSpeed_errataSampleHSDState : hsdSoundSpeed 3 errataSampleHSDState = 3 := by
  have hsq : hsdSoundSpeedSq 3 errataSampleHSDState = 3 ^ 2 := by
    simp [hsdSoundSpeedSq_def, errataSampleHSDState_def]; norm_num
  rw [hsdSoundSpeed_def, hsq]; exact Real.sqrt_sq (by norm_num)

/-- Concrete physically admissible counterexample showing that at $\gamma = 3$ and
$\bar{U} = (1, 0, 0, 9)^\top$ ($\bar{p} = 3 > 0$, $\bar{c} = 3$), both acoustic directional
derivatives equal $2 = (\gamma + 1) / 2$ rather than $(\gamma - 1)\bar{c} + 1 = 7$. -/
theorem counterexample_hsd_genuine_nonlinearity_printed :
    IsAdmissibleHSDState 3 errataSampleHSDState ∧ hsdSoundSpeed 3 errataSampleHSDState = 3 ∧
      fderiv ℝ (fun V ↦ hsdEigenvalue 3 V 0) errataSampleHSDState
          (hsdEigenvector 3 errataSampleHSDState 0) ≠
        (3 - 1) * hsdSoundSpeed 3 errataSampleHSDState + 1 ∧
      fderiv ℝ (fun V ↦ hsdEigenvalue 3 V 3) errataSampleHSDState
          (hsdEigenvector 3 errataSampleHSDState 3) ≠
        1 + (3 - 1) * hsdSoundSpeed 3 errataSampleHSDState := by
  have hAdm := isAdmissibleHSDState_errataSampleHSDState
  have hc := hsdSoundSpeed_errataSampleHSDState
  refine ⟨hAdm, hc, ?_, ?_⟩ <;> [rw [directional_deriv_eigenvalue_one_eq hAdm, hc];
    rw [directional_deriv_eigenvalue_four_eq hAdm, hc]] <;> norm_num

/-- Concrete state $\bar{U} = (1, 0, 0, -1)^\top$ at $\gamma = 2$ satisfying every printed
condition of `\label{0.5}` ($\gamma > 1$, $\bar{\rho} > 0$, $\bar{\rho} \neq 0$, and
$\bar{p} = -1/4 \neq 0$, `Main-v6.tex:1680, 1715`), yet admitting no real acoustic roots:
$\bar{c}^2 = -1/2 < 0$ and $\det(\mu \nabla_{\bar{U}} W - \nabla_{\bar{U}} H) = 0 \iff \mu = 0$
over $\mathbb{R}$. -/
def errataNegPressureHSDState : Fin 4 → ℝ := ![1, 0, 0, -1]
theorem errataNegPressureHSDState_def : errataNegPressureHSDState = ![1, 0, 0, -1] := rfl

/-- Counterexample to the printed `\label{0.5}` real-eigenvalue claim (`Main-v6.tex:1715`) when
$\bar{p} / \bar{\rho} < 0$. -/
theorem counterexample_hsd_eigenvalues_printed :
    (1 : ℝ) < 2 ∧ 0 < errataNegPressureHSDState 0 ∧
      hsdStatePressure 2 errataNegPressureHSDState = -1 / 4 ∧
      hsdStatePressure 2 errataNegPressureHSDState ≠ 0 ∧
      hsdSoundSpeedSq 2 errataNegPressureHSDState = -1 / 2 ∧
      (∀ c : ℝ, c ^ 2 ≠ hsdSoundSpeedSq 2 errataNegPressureHSDState) ∧
      (∀ μ : ℝ, (μ • hsdJacobianW 2 errataNegPressureHSDState -
        hsdJacobianH 2 errataNegPressureHSDState).det = 0 ↔ μ = 0) := by
  have hp : hsdStatePressure 2 errataNegPressureHSDState = -1 / 4 := by
    rw [hsdStatePressure_eq, errataNegPressureHSDState_def]; norm_num
  have hsq : hsdSoundSpeedSq 2 errataNegPressureHSDState = -1 / 2 := by
    rw [hsdSoundSpeedSq_def, errataNegPressureHSDState_def]; norm_num
  refine ⟨one_lt_two, by simp [errataNegPressureHSDState_def], hp, by norm_num [hp], hsq, ?_,
    fun μ ↦ ?_⟩
  · intro c hc; nlinarith [sq_nonneg c]
  · rw [det_hsdCharMatrix_eq_zero_iff (by norm_num) (by simp [errataNegPressureHSDState_def]),
      show errataNegPressureHSDState 2 = 0 by rfl, hsq]
    simp only [mul_eq_zero, sub_zero]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim id id) (fun h2 ↦ by nlinarith [sq_nonneg μ]),
      fun h ↦ Or.inl (Or.inl h)⟩

end Papers.arxiv_2508_16909
