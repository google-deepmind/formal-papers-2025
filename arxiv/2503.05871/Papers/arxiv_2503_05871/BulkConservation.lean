module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_05871.BulkSpacetime
public import Papers.arxiv_2503_05871.EnergyFlux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Klein–Gordon Reduction, Covariant Conservation, and Integrated Energy/Charge

This module formalizes the reduction of the covariant 4D charged Klein–Gordon equation
$(D_\mu D^\mu + 2)\psi = 0$ on `planeWaveField` to `hamiltonianAction`, the covariant scalar
$U(1)$ current $J^\mu$ and stress-energy tensor
$(T_\psi)^\mu{}_\nu$, Appendix B boundary-term vanishing
(`boundary_total_deriv_energy_eq_zero`), the horizon energy flux limit $-2 |\chi_t(1)|^2$,
$(x_1, x_2)$-translation invariance of the plane-wave bilinears, the 4D-to-2D covariant divergence
reduction and local conservation laws, and the
integrated bulk-to-mode energy and charge equalities connecting `\label{Epsidef}` and
`\label{Qdef}` to `scalarEnergy` and `scalarCharge`,
all proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral

private lemma fin4_vec0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_vec1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_vec2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_vec3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

/-! ### 1. Covariant Klein–Gordon Reduction to `hamiltonianAction` -/

/-- Gauge-covariant derivative $D_\mu \psi = \partial_\mu \psi - i q A_\mu \psi$
(`paper.tex:155`). -/
def covariantGaugeDeriv (q : ℝ) (A : Fin 4 → ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu : Fin 4) : ℂ :=
  dψ mu - Complex.I * (q : ℂ) * (A mu : ℂ) * ψ
theorem covariantGaugeDeriv_def (q : ℝ) (A : Fin 4 → ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu : Fin 4) :
    covariantGaugeDeriv q A ψ dψ mu = dψ mu - Complex.I * (q : ℂ) * (A mu : ℂ) * ψ := by
  unfold covariantGaugeDeriv; rfl

/-- Background hyperboloidal gauge 1-form $(A_\tau, A_z, 0, 0)$. -/
def hyperboloidalGaugeVec (μ hp z : ℝ) : Fin 4 → ℝ :=
  ![hyperboloidalGaugeTau μ z, hyperboloidalGaugeZ μ hp z, 0, 0]
theorem hyperboloidalGaugeVec_def (μ hp z : ℝ) : hyperboloidalGaugeVec μ hp z =
    ![hyperboloidalGaugeTau μ z, hyperboloidalGaugeZ μ hp z, 0, 0] := by
  unfold hyperboloidalGaugeVec; rfl

private lemma hyperboloidalGaugeVec_apply (μ hp z : ℝ) (nu : Fin 4) : hyperboloidalGaugeVec μ hp z
    nu = if nu = 0 then μ * (1 - z) else if nu = 1 then -μ * (1 - z) * hp else 0 := by
  rw [hyperboloidalGaugeVec_def, hyperboloidalGaugeTau_def, hyperboloidalGaugeZ_def]
  fin_cases nu <;> rfl

/-- Partial derivatives $\partial_\alpha A_\nu$ of `hyperboloidalGaugeVec`. -/
def hyperboloidalGaugeVecDeriv (μ hp hpp z : ℝ) (alpha nu : Fin 4) : ℝ :=
  if alpha = 1 then ![-μ, μ * hp - μ * (1 - z) * hpp, 0, 0] nu else 0
theorem hyperboloidalGaugeVecDeriv_def (μ hp hpp z : ℝ) (alpha nu : Fin 4) :
    hyperboloidalGaugeVecDeriv μ hp hpp z alpha nu =
      if alpha = 1 then ![-μ, μ * hp - μ * (1 - z) * hpp, 0, 0] nu else 0 := by
  unfold hyperboloidalGaugeVecDeriv; rfl

/-- Analytic radial derivative of `hyperboloidalGaugeVec`. -/
theorem hasDerivAt_hyperboloidalGaugeVec {μ z hpp : ℝ} {hpFn : ℝ → ℝ}
    (dhp : HasDerivAt hpFn hpp z) (nu : Fin 4) : HasDerivAt (fun x ↦ hyperboloidalGaugeVec μ
      (hpFn x) x nu) (hyperboloidalGaugeVecDeriv μ (hpFn z) hpp z 1 nu) z := by
  simp_rw [hyperboloidalGaugeVec_def, hyperboloidalGaugeTau_def, hyperboloidalGaugeZ_def]
  rw [hyperboloidalGaugeVecDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have h1z := (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
  fin_cases nu <;> dsimp; all_goals first
    | exact (h1z.const_mul μ).congr_deriv (by ring)
    | exact (((h1z.const_mul (-μ)).congr_deriv (by ring)).fun_mul dhp).congr_deriv (by ring)
    | exact hasDerivAt_const z 0

/-- Partial derivatives $\partial_\alpha g^{\mu\nu}$ of `hyperboloidalInvMetricGeneral`. -/
def hyperboloidalInvMetricGeneralDeriv (z ft dft hp hpp : ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if alpha = 1 then Matrix.of
    ![![dft / ft ^ 2 + 4 * z ^ 3 * ft * hp ^ 2 + z ^ 4 * dft * hp ^ 2 + 2 * z ^ 4 * ft * hp * hpp,
        4 * z ^ 3 * ft * hp + z ^ 4 * dft * hp + z ^ 4 * ft * hpp, 0, 0],
      ![4 * z ^ 3 * ft * hp + z ^ 4 * dft * hp + z ^ 4 * ft * hpp,
        4 * z ^ 3 * ft + z ^ 4 * dft, 0, 0], ![0, 0, 2 * z, 0], ![0, 0, 0, 2 * z]] mu nu else 0
theorem hyperboloidalInvMetricGeneralDeriv_def (z ft dft hp hpp : ℝ) (alpha mu nu : Fin 4) :
    hyperboloidalInvMetricGeneralDeriv z ft dft hp hpp alpha mu nu = if alpha = 1 then Matrix.of
      ![![dft / ft ^ 2 + 4 * z ^ 3 * ft * hp ^ 2 + z ^ 4 * dft * hp ^ 2 +
            2 * z ^ 4 * ft * hp * hpp, 4 * z ^ 3 * ft * hp + z ^ 4 * dft * hp + z ^ 4 * ft * hpp,
          0, 0], ![4 * z ^ 3 * ft * hp + z ^ 4 * dft * hp + z ^ 4 * ft * hpp,
          4 * z ^ 3 * ft + z ^ 4 * dft, 0, 0], ![0, 0, 2 * z, 0], ![0, 0, 0, 2 * z]] mu nu
      else 0 := by unfold hyperboloidalInvMetricGeneralDeriv; rfl

/-- Analytic radial derivative of `hyperboloidalInvMetricGeneral` along $z$. -/
theorem hasDerivAt_hyperboloidalInvMetricGeneral {z dft hpp : ℝ} {ftFn hpFn : ℝ → ℝ}
    (dftH : HasDerivAt ftFn dft z) (dhp : HasDerivAt hpFn hpp z) (hft : ftFn z ≠ 0)
    (mu nu : Fin 4) :
    HasDerivAt (fun x ↦ hyperboloidalInvMetricGeneral (ftFn x) (hpFn x) x mu nu)
      (hyperboloidalInvMetricGeneralDeriv z (ftFn z) dft (hpFn z) hpp 1 mu nu) z := by
  simp_rw [hyperboloidalInvMetricGeneral_def, Matrix.of_apply]
  rw [hyperboloidalInvMetricGeneralDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Matrix.of_apply]; have hz4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * z ^ 3) z :=
    (hasDerivAt_pow 4 z).congr_deriv (by norm_num)
  have hhp2 : HasDerivAt (fun x ↦ hpFn x ^ 2) (hpp * hpFn z + hpFn z * hpp) z :=
    (dhp.fun_mul dhp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ sq (hpFn x))
  fin_cases mu <;> fin_cases nu <;> dsimp; all_goals first
    | exact hasDerivAt_const z 0
    | exact (((hasDerivAt_const z (-1 : ℝ)).fun_div dftH hft).fun_add
        ((hz4.fun_mul dftH).fun_mul hhp2)).congr_deriv (by ring)
    | exact ((hz4.fun_mul dftH).fun_mul dhp).congr_deriv (by ring)
    | exact (hz4.fun_mul dftH).congr_deriv (by ring)
    | exact (hasDerivAt_pow 2 z).congr_deriv (by norm_num)

/-- Covariant Klein–Gordon operator
$(D_\mu D^\mu + 2)\psi = \frac{1}{\sqrt{-g}} D_\mu (\sqrt{-g} g^{\mu\nu} D_\nu \psi) + 2\psi$
in hyperboloidal coordinates (`paper.tex:159`). -/
def bulkScalarKG (μ q z ft dft hp hpp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ)
    (ddψ : Fin 4 → Fin 4 → ℂ) : ℂ :=
  let A := hyperboloidalGaugeVec μ hp z; let gI := hyperboloidalInvMetricGeneral ft hp z
  let Dψ := covariantGaugeDeriv q A ψ dψ; ((1 / (1 / z ^ 4) : ℝ) : ℂ) * (∑ mu : Fin 4,
    ((![(0 : ℝ), -4 / z ^ 5, 0, 0] mu : ℂ) * (∑ nu : Fin 4, (gI mu nu : ℂ) * Dψ nu) +
      ((1 / z ^ 4 : ℝ) : ℂ) * ∑ nu : Fin 4,
        ((hyperboloidalInvMetricGeneralDeriv z ft dft hp hpp mu mu nu : ℂ) * Dψ nu +
          (gI mu nu : ℂ) * (ddψ mu nu - Complex.I * (q : ℂ) *
            (hyperboloidalGaugeVecDeriv μ hp hpp z mu nu : ℂ) * ψ -
            Complex.I * (q : ℂ) * (A nu : ℂ) * dψ mu)) -
      Complex.I * (q : ℂ) * (A mu : ℂ) * ((1 / z ^ 4 : ℝ) : ℂ) *
        ∑ nu : Fin 4, (gI mu nu : ℂ) * Dψ nu)) + 2 * ψ
theorem bulkScalarKG_def (μ q z ft dft hp hpp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ)
    (ddψ : Fin 4 → Fin 4 → ℂ) : bulkScalarKG μ q z ft dft hp hpp ψ dψ ddψ =
    ((1 / (1 / z ^ 4) : ℝ) : ℂ) * (∑ mu : Fin 4, ((![(0 : ℝ), -4 / z ^ 5, 0, 0] mu : ℂ) *
      (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) * covariantGaugeDeriv q
        (hyperboloidalGaugeVec μ hp z) ψ dψ nu) + ((1 / z ^ 4 : ℝ) : ℂ) * ∑ nu : Fin 4,
      ((hyperboloidalInvMetricGeneralDeriv z ft dft hp hpp mu mu nu : ℂ) * covariantGaugeDeriv q
          (hyperboloidalGaugeVec μ hp z) ψ dψ nu + (hyperboloidalInvMetricGeneral ft hp z mu
          nu : ℂ) * (ddψ mu nu - Complex.I * (q : ℂ) * (hyperboloidalGaugeVecDeriv μ hp hpp z mu
          nu : ℂ) * ψ - Complex.I * (q : ℂ) * (hyperboloidalGaugeVec μ hp z nu : ℂ) * dψ mu)) -
      Complex.I * (q : ℂ) * (hyperboloidalGaugeVec μ hp z mu : ℂ) * ((1 / z ^ 4 : ℝ) : ℂ) *
      ∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) * covariantGaugeDeriv q
        (hyperboloidalGaugeVec μ hp z) ψ dψ nu)) + 2 * ψ := by unfold bulkScalarKG; rfl

/-- Single plane-wave ansatz $\psi = z^2 \chi(\tau, z) e^{i(k_1 x_1 + k_2 x_2)}$
(`paper.tex`). -/
def planeWaveField (χ : ℝ → ℝ → ℂ) (k1 k2 τ z x1 x2 : ℝ) : ℂ :=
  ((z ^ 2 : ℝ) : ℂ) * χ τ z * Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
theorem planeWaveField_def (χ : ℝ → ℝ → ℂ) (k1 k2 τ z x1 x2 : ℝ) :
    planeWaveField χ k1 k2 τ z x1 x2 = ((z ^ 2 : ℝ) : ℂ) * χ τ z *
      Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ)) := by unfold planeWaveField; rfl

/-- Coordinate gradient $\partial_\mu \psi$ of the plane-wave field. -/
def planeWaveGrad (k1 k2 z : ℝ) (χ χ_z χ_t expIkx : ℂ) : Fin 4 → ℂ :=
  ![((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx, (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx,
    Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx,
    Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx]
theorem planeWaveGrad_def (k1 k2 z : ℝ) (χ χ_z χ_t expIkx : ℂ) :
    planeWaveGrad k1 k2 z χ χ_z χ_t expIkx = ![((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx,
      (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx,
      Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx,
      Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx] := by unfold planeWaveGrad; rfl
private lemma planeWaveGrad_apply (k1 k2 z : ℝ) (χ χ_z χ_t expIkx : ℂ) (mu : Fin 4) :
    planeWaveGrad k1 k2 z χ χ_z χ_t expIkx mu = if mu = 0 then ((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx
      else if mu = 1 then (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx
      else if mu = 2 then Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx
      else Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx := by
  rw [planeWaveGrad_def]; fin_cases mu <;> rfl

/-- Coordinate Hessian $\partial_\mu \partial_\nu \psi$ of the plane-wave field. -/
def planeWaveHess (k1 k2 z : ℝ) (χ χ_z χ_zz χ_t χ_tz χ_tt expIkx : ℂ) (mu nu : Fin 4) : ℂ :=
  let z2 : ℂ := ((z ^ 2 : ℝ) : ℂ); let d := ((2 * z : ℝ) : ℂ) * χ + z2 * χ_z
  let dt := ((2 * z : ℝ) : ℂ) * χ_t + z2 * χ_tz
  Matrix.of ![![z2 * χ_tt * expIkx, dt * expIkx,
      Complex.I * (k1 : ℂ) * z2 * χ_t * expIkx, Complex.I * (k2 : ℂ) * z2 * χ_t * expIkx],
    ![dt * expIkx, (2 * χ + ((4 * z : ℝ) : ℂ) * χ_z + z2 * χ_zz) * expIkx,
      Complex.I * (k1 : ℂ) * d * expIkx, Complex.I * (k2 : ℂ) * d * expIkx],
    ![Complex.I * (k1 : ℂ) * z2 * χ_t * expIkx, Complex.I * (k1 : ℂ) * d * expIkx,
      -((k1 ^ 2 : ℝ) : ℂ) * z2 * χ * expIkx, -((k1 * k2 : ℝ) : ℂ) * z2 * χ * expIkx],
    ![Complex.I * (k2 : ℂ) * z2 * χ_t * expIkx, Complex.I * (k2 : ℂ) * d * expIkx,
      -((k1 * k2 : ℝ) : ℂ) * z2 * χ * expIkx, -((k2 ^ 2 : ℝ) : ℂ) * z2 * χ * expIkx]] mu nu
theorem planeWaveHess_def (k1 k2 z : ℝ) (χ χ_z χ_zz χ_t χ_tz χ_tt expIkx : ℂ) (mu nu : Fin 4) :
    planeWaveHess k1 k2 z χ χ_z χ_zz χ_t χ_tz χ_tt expIkx mu nu = Matrix.of ![
      ![((z ^ 2 : ℝ) : ℂ) * χ_tt * expIkx, (((2 * z : ℝ) : ℂ) * χ_t + ((z ^ 2 : ℝ) : ℂ) * χ_tz)
        * expIkx, Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx, Complex.I * (k2 : ℂ) *
        ((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx], ![(((2 * z : ℝ) : ℂ) * χ_t + ((z ^ 2 : ℝ) : ℂ) * χ_tz)
        * expIkx, (2 * χ + ((4 * z : ℝ) : ℂ) * χ_z + ((z ^ 2 : ℝ) : ℂ) * χ_zz) * expIkx,
        Complex.I * (k1 : ℂ) * (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx,
        Complex.I * (k2 : ℂ) * (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx],
      ![Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx, Complex.I * (k1 : ℂ) *
        (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx, -((k1 ^ 2 : ℝ) : ℂ) *
        ((z ^ 2 : ℝ) : ℂ) * χ * expIkx, -((k1 * k2 : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx],
      ![Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ_t * expIkx, Complex.I * (k2 : ℂ) *
        (((2 * z : ℝ) : ℂ) * χ + ((z ^ 2 : ℝ) : ℂ) * χ_z) * expIkx, -((k1 * k2 : ℝ) : ℂ) *
        ((z ^ 2 : ℝ) : ℂ) * χ * expIkx, -((k2 ^ 2 : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ * expIkx]]
      mu nu := by unfold planeWaveHess; rfl

/-- Analytic spacetime gradient verification for a $C^1$ plane-wave profile. -/
theorem hasDerivAt_planeWaveField {χ : ℝ → ℝ → ℂ} {χ_z χ_t : ℂ} {k1 k2 τ z x1 x2 : ℝ}
    (hdt : HasDerivAt (fun t ↦ χ t z) χ_t τ) (hdz : HasDerivAt (χ τ) χ_z z) :
    let E := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    HasDerivAt (fun t ↦ planeWaveField χ k1 k2 t z x1 x2)
        (planeWaveGrad k1 k2 z (χ τ z) χ_z χ_t E 0) τ ∧
      HasDerivAt (fun y ↦ planeWaveField χ k1 k2 τ y x1 x2)
        (planeWaveGrad k1 k2 z (χ τ z) χ_z χ_t E 1) z ∧
      HasDerivAt (fun y ↦ planeWaveField χ k1 k2 τ z y x2)
        (planeWaveGrad k1 k2 z (χ τ z) χ_z χ_t E 2) x1 ∧
      HasDerivAt (fun y ↦ planeWaveField χ k1 k2 τ z x1 y)
        (planeWaveGrad k1 k2 z (χ τ z) χ_z χ_t E 3) x2 := by
  have hR {f : ℝ → ℝ} {f' u : ℝ} (h : HasDerivAt f f' u) :
      HasDerivAt (fun s ↦ (f s : ℂ)) (f' : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hz2 : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ)) ((2 * z : ℝ) : ℂ) z :=
    hR ((hasDerivAt_pow 2 z).congr_deriv (by simp))
  have hk1 := (hR ((((hasDerivAt_id' x1).const_mul k1).add_const (k2 * x2)).congr_deriv
    (mul_one k1))).const_mul Complex.I
  have hk2 := (hR ((((hasDerivAt_id' x2).const_mul k2).const_add (k1 * x1)).congr_deriv
    (mul_one k2))).const_mul Complex.I
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [planeWaveGrad_apply]
  · exact ((hdt.const_mul ((z ^ 2 : ℝ) : ℂ)).mul_const _).congr_deriv (by simp)
  · exact ((hz2.fun_mul hdz).mul_const _).congr_deriv (by simp)
  · exact (hk1.cexp.const_mul (((z ^ 2 : ℝ) : ℂ) * χ τ z)).congr_deriv (by push_cast; ring)
  · exact (hk2.cexp.const_mul (((z ^ 2 : ℝ) : ℂ) * χ τ z)).congr_deriv (by push_cast; ring)

/-- **Exact Klein–Gordon to Hamiltonian Reduction (`paper.tex:159, 235–255`)**: $(D_\mu D^\mu +
2)\psi$ equals
$g^{\tau\tau} z^2 e^{i\vec{k}\cdot\vec{x}} (-i)(i \partial_\tau^2 \chi -
(\mathcal{H}(\chi, \partial_\tau \chi))^2)$ whenever $z \ne 0$, $\tilde{f} \ne 0$,
$z^4 \tilde{f}^2 h'^2 \ne 1$. -/
theorem bulkScalarKG_planeWave {μ q k1 k2 z ft dft hp hpp : ℝ} (hz : z ≠ 0) (hft : ft ≠ 0)
    (hsl : z ^ 4 * ft ^ 2 * hp ^ 2 ≠ 1) (χ χ_z χ_zz χ_t χ_tz χ_tt expIkx : ℂ) :
    bulkScalarKG μ q z ft dft hp hpp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx)
        (planeWaveHess k1 k2 z χ χ_z χ_zz χ_t χ_tz χ_tt expIkx) =
      ((-1 / ft + z ^ 4 * ft * hp ^ 2 : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ) * expIkx * (-Complex.I) *
        (Complex.I * χ_tt -
          (hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z ft dft hp hpp χ χ_z χ_zz χ_t χ_tz).2) := by
  rw [bulkScalarKG_def, hamiltonianAction_def, hamiltonianL1Action_def, hamiltonianL2Action_def]
  simp only [covariantGaugeDeriv_def, hyperboloidalGaugeVec_apply, hyperboloidalGaugeVecDeriv_def,
    hyperboloidalInvMetricGeneral_apply, hyperboloidalInvMetricGeneralDeriv_def,
    planeWaveGrad_apply, planeWaveHess_def, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Matrix.of_apply, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, and_self, and_false,
    false_and, or_self, true_or, false_or, one_div, div_inv_eq_mul, one_mul,
    Finset.sum_sub_distrib, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, zero_mul, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, mul_neg, neg_mul]
  have hslC : ((-1 + z ^ 4 * ft ^ 2 * hp ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr fun h0 ↦ hsl (by linarith)
  have hz4C : ((1 / z ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 4 hz))
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  push_cast at hslC ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hz, Complex.ofReal_ne_zero.mpr hft, hslC, hz4C]
  ring_nf; simp only [Complex.I_sq, hi3]; ring

/-- **Equivalence with the Hamiltonian Evolution System**: when
$z \ne 0$, $\tilde{f} \ne 0$, and $z^4 \tilde{f}^2 h'^2 \ne 1$, Klein–Gordon together with
$\pi = \partial_\tau \chi$ is equivalent to $i \partial_\tau (\chi, \pi)^T = \mathcal{H}
(\chi, \pi)^T$. -/
theorem bulkScalarKG_eq_zero_iff_hamiltonianAction {μ q k1 k2 z ft dft hp hpp : ℝ}
    (hz : z ≠ 0) (hft : ft ≠ 0) (hsl : z ^ 4 * ft ^ 2 * hp ^ 2 ≠ 1)
    (χ χ_z χ_zz χ_t χ_tz χ_tt : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    (bulkScalarKG μ q z ft dft hp hpp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx)
        (planeWaveHess k1 k2 z χ χ_z χ_zz χ_t χ_tz χ_tt expIkx) = 0 ∧ Complex.I * χ_t =
        (hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z ft dft hp hpp χ χ_z χ_zz χ_t χ_tz).1) ↔
      hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z ft dft hp hpp χ χ_z χ_zz χ_t χ_tz =
        (Complex.I * χ_t, Complex.I * χ_tt) := by
  intro expIkx; rw [bulkScalarKG_planeWave (k1 := k1) (k2 := k2) hz hft hsl]
  have h1 : ((-1 / ft + z ^ 4 * ft * hp ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    rw [show -1 / ft + z ^ 4 * ft * hp ^ 2 = (-1 + z ^ 4 * ft ^ 2 * hp ^ 2) / ft by
      field_simp [hft]]; exact div_ne_zero (fun h0 ↦ hsl (by linarith)) hft
  have hpref := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (Complex.ofReal_ne_zero.mpr
    (pow_ne_zero 2 hz))) (Complex.exp_ne_zero (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))))
    (neg_ne_zero.mpr Complex.I_ne_zero)
  have h1st : (hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z ft dft hp hpp χ χ_z χ_zz χ_t χ_tz).1 =
      Complex.I * χ_t := by rw [hamiltonianAction_def]
  exact ⟨fun ⟨hkg, _⟩ ↦ Prod.ext h1st (sub_eq_zero.mp ((mul_eq_zero.mp hkg).resolve_left
    hpref)).symm, fun hpde ↦ ⟨by rw [congrArg Prod.snd hpde, sub_self, mul_zero], h1st.symm⟩⟩

/-! ### 2. Unit Normal, Covariant Current, Stress Tensor, and $(x_1, x_2)$-Invariance -/

/-- Unit future-directed normal $n_\mu = (-1 / \sqrt{-g^{\tau\tau}}, 0, 0, 0)$ to $\Sigma_\tau$
(`paper.tex:264`). -/
def hyperboloidalUnitNormal (ft hp z : ℝ) : Fin 4 → ℝ :=
  ![-1 / Real.sqrt (-hyperboloidalInvMetricGeneral ft hp z 0 0), 0, 0, 0]
theorem hyperboloidalUnitNormal_def (ft hp z : ℝ) : hyperboloidalUnitNormal ft hp z =
    ![-1 / Real.sqrt (-hyperboloidalInvMetricGeneral ft hp z 0 0), 0, 0, 0] := by
  unfold hyperboloidalUnitNormal; rfl

/-- Induced hypersurface measure factor $d\Sigma_\tau / (dz\,dx_1\,dx_2) =
\sqrt{-g}\sqrt{-g^{\tau\tau}}$. -/
def hyperboloidalMeasureFactor (ft hp z : ℝ) : ℝ :=
  (1 / z ^ 4) * Real.sqrt (-hyperboloidalInvMetricGeneral ft hp z 0 0)
theorem hyperboloidalMeasureFactor_def (ft hp z : ℝ) : hyperboloidalMeasureFactor ft hp z =
    (1 / z ^ 4) * Real.sqrt (-hyperboloidalInvMetricGeneral ft hp z 0 0) := by
  unfold hyperboloidalMeasureFactor; rfl

/-- Positivity of $-g^{\tau\tau} = (1 - z^4 \tilde{f}^2 h'^2) / \tilde{f}$ on spacelike slices. -/
theorem hyperboloidalInvMetricGeneral_00_neg_pos {ft hp z : ℝ} (hft : 0 < ft)
    (hsl : z ^ 4 * ft ^ 2 * hp ^ 2 < 1) : 0 < -hyperboloidalInvMetricGeneral ft hp z 0 0 := by
  rw [hyperboloidalInvMetricGeneral_apply]; simp only [Fin.isValue, ↓reduceIte, and_self]
  rw [show -(-1 / ft + z ^ 4 * ft * hp ^ 2) = (1 - z ^ 4 * ft ^ 2 * hp ^ 2) / ft by
    field_simp [hft.ne']; ring]; exact div_pos (sub_pos.mpr hsl) hft

/-- Normalization $g^{\mu\nu} n_\mu n_\nu = -1$ of the unit future-directed normal. -/
theorem hyperboloidalUnitNormal_sq {ft hp z : ℝ} (hft : 0 < ft)
    (hsl : z ^ 4 * ft ^ 2 * hp ^ 2 < 1) :
    ∑ mu : Fin 4, ∑ nu : Fin 4, hyperboloidalInvMetricGeneral ft hp z mu nu *
        hyperboloidalUnitNormal ft hp z mu * hyperboloidalUnitNormal ft hp z nu = -1 := by
  have hpos := hyperboloidalInvMetricGeneral_00_neg_pos hft hsl; rw [hyperboloidalUnitNormal_def]
  simp only [Fin.sum_univ_four, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, mul_zero, add_zero]
  have hsq := Real.sq_sqrt hpos.le; field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith

/-- Measure-normal cancellation $n_\tau \sqrt{-g} \sqrt{-g^{\tau\tau}} = -\sqrt{-g}$
(`paper.tex`). -/
theorem hyperboloidalUnitNormal_mul_measureFactor {ft hp z : ℝ} (hft : 0 < ft)
    (hsl : z ^ 4 * ft ^ 2 * hp ^ 2 < 1) :
    hyperboloidalUnitNormal ft hp z 0 * hyperboloidalMeasureFactor ft hp z = -(1 / z ^ 4) := by
  have hne := (Real.sqrt_pos.mpr (hyperboloidalInvMetricGeneral_00_neg_pos hft hsl)).ne'
  rw [hyperboloidalUnitNormal_def, hyperboloidalMeasureFactor_def, fin4_vec0]; field_simp [hne]

/-- Covariant scalar $U(1)$ current $J^\mu = i q (\overline{\psi} D^\mu \psi -
\psi \overline{D^\mu \psi})$ (`paper.tex:163`). -/
def bulkScalarCurrent (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu : Fin 4) : ℝ :=
  let Dup := ∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) *
    covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z) ψ dψ nu
  (Complex.I * (q : ℂ) * (starRingEnd ℂ ψ * Dup - ψ * starRingEnd ℂ Dup)).re
theorem bulkScalarCurrent_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu : Fin 4) :
    bulkScalarCurrent μ q z ft hp ψ dψ mu = (Complex.I * (q : ℂ) * (starRingEnd ℂ ψ *
      (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) * covariantGaugeDeriv q
        (hyperboloidalGaugeVec μ hp z) ψ dψ nu) - ψ * starRingEnd ℂ (∑ nu : Fin 4,
      (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) * covariantGaugeDeriv q
        (hyperboloidalGaugeVec μ hp z) ψ dψ nu))).re := by unfold bulkScalarCurrent; rfl

/-- Scalar $U(1)$ charge density $-\sqrt{-g}\,J^\tau$. -/
def bulkScalarChargeDensity (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) : ℝ :=
  -(1 / z ^ 4) * bulkScalarCurrent μ q z ft hp ψ dψ 0
theorem bulkScalarChargeDensity_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) :
    bulkScalarChargeDensity μ q z ft hp ψ dψ = -(1 / z ^ 4) *
      bulkScalarCurrent μ q z ft hp ψ dψ 0 := by unfold bulkScalarChargeDensity; rfl

/-- Scalar radial $U(1)$ charge flux $+\sqrt{-g}\,J^z$. -/
def bulkScalarChargeFlux (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) : ℝ :=
  (1 / z ^ 4) * bulkScalarCurrent μ q z ft hp ψ dψ 1
theorem bulkScalarChargeFlux_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) :
    bulkScalarChargeFlux μ q z ft hp ψ dψ = (1 / z ^ 4) *
      bulkScalarCurrent μ q z ft hp ψ dψ 1 := by unfold bulkScalarChargeFlux; rfl

/-- Covariant scalar stress-energy tensor
$(T_\psi)_{\mu\nu} = \overline{D_\mu \psi} D_\nu \psi + D_\mu \psi \overline{D_\nu \psi} -
g_{\mu\nu} |D\psi|^2 + g_{\mu\nu} (2 |\psi|^2)$. -/
def bulkScalarStress (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu nu : Fin 4) : ℝ :=
  let Dψ := covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z) ψ dψ
  let g := hyperboloidalMetricGeneral ft (1 / z) hp (-1 / z ^ 2)
  let gradSq : ℝ := (∑ a : Fin 4, ∑ b : Fin 4,
    (hyperboloidalInvMetricGeneral ft hp z a b : ℂ) * starRingEnd ℂ (Dψ a) * Dψ b).re
  (starRingEnd ℂ (Dψ mu) * Dψ nu + Dψ mu * starRingEnd ℂ (Dψ nu)).re -
    g mu nu * gradSq + g mu nu * (2 * Complex.normSq ψ)
theorem bulkScalarStress_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu nu : Fin 4) :
    bulkScalarStress μ q z ft hp ψ dψ mu nu = (starRingEnd ℂ (covariantGaugeDeriv q
        (hyperboloidalGaugeVec μ hp z) ψ dψ mu) * covariantGaugeDeriv q (hyperboloidalGaugeVec μ
        hp z) ψ dψ nu + covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z) ψ dψ mu * starRingEnd
        ℂ (covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z) ψ dψ nu)).re -
      hyperboloidalMetricGeneral ft (1 / z) hp (-1 / z ^ 2) mu nu * (∑ a : Fin 4, ∑ b : Fin 4,
        (hyperboloidalInvMetricGeneral ft hp z a b : ℂ) * starRingEnd ℂ (covariantGaugeDeriv q
          (hyperboloidalGaugeVec μ hp z) ψ dψ a) * covariantGaugeDeriv q (hyperboloidalGaugeVec μ
          hp z) ψ dψ b).re + hyperboloidalMetricGeneral ft (1 / z) hp (-1 / z ^ 2) mu nu *
      (2 * Complex.normSq ψ) := by unfold bulkScalarStress; rfl

private lemma g_00_10_apply (f R hp Rp : ℝ) : hyperboloidalMetricGeneral f R hp Rp 0 0 = -f ∧
    hyperboloidalMetricGeneral f R hp Rp 1 0 = f * hp := by
  rw [hyperboloidalMetricGeneral_def]; exact ⟨rfl, rfl⟩

/-- Mixed scalar stress tensor $(T_\psi)^\mu{}_\nu = g^{\mu\alpha} (T_\psi)_{\alpha\nu}$. -/
def bulkScalarStressMixed (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu nu : Fin 4) : ℝ :=
  ∑ a : Fin 4, hyperboloidalInvMetricGeneral ft hp z mu a *
    bulkScalarStress μ q z ft hp ψ dψ a nu
theorem bulkScalarStressMixed_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) (mu nu : Fin 4) :
    bulkScalarStressMixed μ q z ft hp ψ dψ mu nu = ∑ a : Fin 4,
      hyperboloidalInvMetricGeneral ft hp z mu a * bulkScalarStress μ q z ft hp ψ dψ a nu := by
  unfold bulkScalarStressMixed; rfl

/-- Scalar energy density $-\sqrt{-g}\,(T_\psi)^\tau{}_\tau$. -/
def bulkScalarEnergyDensity (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) : ℝ :=
  -(1 / z ^ 4) * bulkScalarStressMixed μ q z ft hp ψ dψ 0 0
theorem bulkScalarEnergyDensity_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) :
    bulkScalarEnergyDensity μ q z ft hp ψ dψ = -(1 / z ^ 4) *
      bulkScalarStressMixed μ q z ft hp ψ dψ 0 0 := by unfold bulkScalarEnergyDensity; rfl

/-- Scalar radial energy flux $+\sqrt{-g}\,(T_\psi)^z{}_\tau$. -/
def bulkScalarEnergyFlux (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) : ℝ :=
  (1 / z ^ 4) * bulkScalarStressMixed μ q z ft hp ψ dψ 1 0
theorem bulkScalarEnergyFlux_def (μ q z ft hp : ℝ) (ψ : ℂ) (dψ : Fin 4 → ℂ) :
    bulkScalarEnergyFlux μ q z ft hp ψ dψ = (1 / z ^ 4) *
      bulkScalarStressMixed μ q z ft hp ψ dψ 1 0 := by unfold bulkScalarEnergyFlux; rfl

private lemma conj_exp_I_mul_self (θ : ℝ) : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) *
    Complex.exp (Complex.I * (θ : ℂ)) = 1 := by rw [← Complex.exp_conj]; simp [← Complex.exp_add]
private lemma normSq_exp_I (θ : ℝ) : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 :=
  Complex.ofReal_injective <| by rw [Complex.normSq_eq_conj_mul_self, conj_exp_I_mul_self]; simp
private lemma conj_mul_exp (a b : ℂ) (θ : ℝ) : starRingEnd ℂ (a * Complex.exp
    (Complex.I * (θ : ℂ))) * (b * Complex.exp (Complex.I * (θ : ℂ))) = starRingEnd ℂ a * b := by
  rw [map_mul]; linear_combination (starRingEnd ℂ a * b) * conj_exp_I_mul_self θ
private lemma mul_conj_exp (a b : ℂ) (θ : ℝ) : (a * Complex.exp (Complex.I * (θ : ℂ))) *
    starRingEnd ℂ (b * Complex.exp (Complex.I * (θ : ℂ))) = a * starRingEnd ℂ b := by
  rw [map_mul]; linear_combination (a * starRingEnd ℂ b) * conj_exp_I_mul_self θ
private def pwD0 (μ q z : ℝ) (χ χ_t : ℂ) : ℂ :=
  ((z ^ 2 : ℝ) : ℂ) * (χ_t - Complex.I * (q : ℂ) * ((μ * (1 - z) : ℝ) : ℂ) * χ)
private def pwD1 (μ q z hp : ℝ) (χ χ_z : ℂ) : ℂ := ((2 * z : ℝ) : ℂ) * χ +
  ((z ^ 2 : ℝ) : ℂ) * χ_z + Complex.I * (q : ℂ) * ((μ * (1 - z) * hp * z ^ 2 : ℝ) : ℂ) * χ
private lemma pw_D_apply (μ q k1 k2 z hp : ℝ) (χ χ_z χ_t expIkx : ℂ) (mu : Fin 4) :
    covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z) (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) mu =
      (if mu = 0 then pwD0 μ q z χ χ_t else if mu = 1 then pwD1 μ q z hp χ χ_z
        else if mu = 2 then Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ
        else Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ) * expIkx := by
  rw [covariantGaugeDeriv_def, hyperboloidalGaugeVec_apply, planeWaveGrad_apply, pwD0, pwD1]
  fin_cases mu <;> dsimp <;> push_cast <;> ring

private def pwDVec (μ q k1 k2 z hp : ℝ) (χ χ_z χ_t : ℂ) (mu : Fin 4) : ℂ :=
  if mu = 0 then pwD0 μ q z χ χ_t
  else if mu = 1 then pwD1 μ q z hp χ χ_z
  else if mu = 2 then Complex.I * (k1 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ
  else Complex.I * (k2 : ℂ) * ((z ^ 2 : ℝ) : ℂ) * χ

/-- **Transverse $(x_1, x_2)$-Translation Invariance of `bulkScalarCurrent`**: for any
plane-wave mode
$\psi = z^2 \chi e^{i(k_1 x_1 + k_2 x_2)}$, every component $J^\mu$ ($\mu \in \{0, 1, 2, 3\}$)
is independent of $(x_1, x_2)$, so $\partial_{x_1} J^\mu = \partial_{x_2} J^\mu = 0$
identically. -/
theorem bulkScalarCurrent_planeWave_indep (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) (mu : Fin 4) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) mu =
      bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * 1)
        (planeWaveGrad k1 k2 z χ χ_z χ_t 1) mu := by
  intro expIkx
  have h1 (a : ℂ) : starRingEnd ℂ (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) * (a * expIkx) -
      (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) * starRingEnd ℂ (a * expIkx) =
      starRingEnd ℂ (((z ^ 2 : ℝ) : ℂ) * χ * 1) * (a * 1) -
        (((z ^ 2 : ℝ) : ℂ) * χ * 1) * starRingEnd ℂ (a * 1) := by
    rw [show ((z ^ 2 : ℝ) : ℂ) * χ * expIkx = (((z ^ 2 : ℝ) : ℂ) * χ) * expIkx from rfl,
      conj_mul_exp, mul_conj_exp]
    simp only [mul_one]
  have hDup : (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) *
      covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z)
        (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) nu) =
      (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) *
        pwDVec μ q k1 k2 z hp χ χ_z χ_t nu) * expIkx := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [pw_D_apply]; dsimp only [pwDVec]; ring
  have hDup1 : (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) *
      covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z)
        (((z ^ 2 : ℝ) : ℂ) * χ * 1) (planeWaveGrad k1 k2 z χ χ_z χ_t 1) nu) =
      (∑ nu : Fin 4, (hyperboloidalInvMetricGeneral ft hp z mu nu : ℂ) *
        pwDVec μ q k1 k2 z hp χ χ_z χ_t nu) * 1 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [pw_D_apply]; dsimp only [pwDVec]; ring
  rw [bulkScalarCurrent_def, bulkScalarCurrent_def, hDup, hDup1]
  congr 2; rw [h1]

/-- Vanishing transverse derivatives $\partial_{x_1} J^\mu = 0$ and $\partial_{x_2} J^\mu = 0$
of the plane-wave current for all $\mu \in \{0, 1, 2, 3\}$. -/
theorem hasDerivAt_bulkScalarCurrent_transverse (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) (mu : Fin 4) :
    HasDerivAt (fun y ↦ bulkScalarCurrent μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))) mu) 0 x1 ∧
    HasDerivAt (fun y ↦ bulkScalarCurrent μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))) mu) 0 x2 :=
  ⟨(hasDerivAt_const x1 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      bulkScalarCurrent_planeWave_indep μ q k1 k2 z ft hp χ χ_z χ_t y x2 mu),
   (hasDerivAt_const x2 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      bulkScalarCurrent_planeWave_indep μ q k1 k2 z ft hp χ χ_z χ_t x1 y mu)⟩

private lemma pw_current_0_1 (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let E := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    let u0 := ((-1 / ft + z ^ 4 * ft * hp ^ 2 : ℝ) : ℂ) * pwD0 μ q z χ χ_t +
      ((z ^ 4 * ft * hp : ℝ) : ℂ) * pwD1 μ q z hp χ χ_z
    let u1 := ((z ^ 4 * ft * hp : ℝ) : ℂ) * pwD0 μ q z χ χ_t +
      ((z ^ 4 * ft : ℝ) : ℂ) * pwD1 μ q z hp χ χ_z
    bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * E)
        (planeWaveGrad k1 k2 z χ χ_z χ_t E) 0 = (Complex.I * (q : ℂ) * ((z ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ χ * u0 - χ * starRingEnd ℂ u0)).re ∧
      bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * E)
        (planeWaveGrad k1 k2 z χ χ_z χ_t E) 1 = (Complex.I * (q : ℂ) * ((z ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ χ * u1 - χ * starRingEnd ℂ u1)).re := by
  intro E u0 u1; have h1 (a : ℂ) : starRingEnd ℂ (((z ^ 2 : ℝ) : ℂ) * χ * E) * (a * E) -
      (((z ^ 2 : ℝ) : ℂ) * χ * E) * starRingEnd ℂ (a * E) =
      ((z ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ χ * a - χ * starRingEnd ℂ a) := by
    rw [show ((z ^ 2 : ℝ) : ℂ) * χ * E = (((z ^ 2 : ℝ) : ℂ) * χ) * E from rfl,
      conj_mul_exp, mul_conj_exp, map_mul, Complex.conj_ofReal]; ring
  have hcol (a b c d : ℂ) : a * (c * E) + b * (d * E) = (a * c + b * d) * E := by ring
  constructor
  all_goals
    rw [bulkScalarCurrent_def, Fin.sum_univ_four]
    simp only [pw_D_apply, hyperboloidalInvMetricGeneral_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, and_self, and_false, false_and, or_self, true_or, false_or,
      Complex.ofReal_zero, zero_mul, add_zero]
    rw [hcol, h1, ← mul_assoc]

private lemma hbf_factors_ne_zero {μ z : ℝ} (hz : z ≠ 0) (hft : hyperboloidalBlackening μ z ≠ 0) :
    1 - z ≠ 0 ∧ blackeningCubicFactor μ z ≠ 0 := by
  rw [hyperboloidalBlackening_eq_factor μ hz] at hft
  exact ⟨fun h ↦ hft (by simp [h]), fun h ↦ hft (by simp [h])⟩

/-- Identification of $-\sqrt{-g}\,J^\tau$ with `scalarChargeIntegrand`. -/
theorem bulkScalarChargeDensity_planeWave {μ q k1 k2 z : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) (hpFn : ℝ → ℝ) (ξ : HyperboloidalMode) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarChargeDensity μ q z (hyperboloidalBlackening μ z) (hpFn z)
        (((z ^ 2 : ℝ) : ℂ) * ξ.χ z * expIkx)
        (planeWaveGrad k1 k2 z (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z) expIkx) =
      scalarChargeIntegrand μ q hpFn ξ z := by
  intro expIkx; obtain ⟨h1mz, hQ⟩ := hbf_factors_ne_zero hz hft
  rw [bulkScalarChargeDensity_def, (pw_current_0_1 μ q k1 k2 z (hyperboloidalBlackening μ z)
      (hpFn z) (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z) x1 x2).1, scalarChargeIntegrand_def, wQ_eq_mul_wE,
    pQ_eq_mul_hyperboloidalBlackening hz, qQ_def, mul_qQTilde_eq_div_blackeningCubicFactor hz,
    wE_eq_div_hyperboloidalBlackening hz hft, pQTilde_def, hyperboloidalBlackening_eq_factor μ hz]
  dsimp only [pwD0, pwD1]; simp only [map_add, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; field_simp [hz, hQ, h1mz]; ring

/-- Identification of $+\sqrt{-g}\,J^z$ with `chargeFluxDensity`. -/
theorem bulkScalarChargeFlux_planeWave {μ q k1 k2 z : ℝ} (hz : z ≠ 0) (hpFn : ℝ → ℝ)
    (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarChargeFlux μ q z (hyperboloidalBlackening μ z) (hpFn z)
        (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) =
      chargeFluxDensity μ q (hpFn z) χ χ_z χ_t z := by
  intro expIkx
  rw [bulkScalarChargeFlux_def, (pw_current_0_1 μ q k1 k2 z (hyperboloidalBlackening μ z)
      (hpFn z) χ χ_z χ_t x1 x2).2, chargeFluxDensity_def]; dsimp only [pwD0, pwD1]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]; field_simp [hz]; ring

private def pwGradSqVal (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ) : ℝ :=
  (-1 / ft + z ^ 4 * ft * hp ^ 2) * Complex.normSq (pwD0 μ q z χ χ_t) + (z ^ 4 * ft * hp) *
    (starRingEnd ℂ (pwD0 μ q z χ χ_t) * pwD1 μ q z hp χ χ_z +
      starRingEnd ℂ (pwD1 μ q z hp χ χ_z) * pwD0 μ q z χ χ_t).re +
    (z ^ 4 * ft) * Complex.normSq (pwD1 μ q z hp χ χ_z) + z ^ 6 * (k1 ^ 2 + k2 ^ 2) *
    Complex.normSq χ
private lemma pw_gradSq (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    let Dψ := covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z)
      (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx)
    (∑ a : Fin 4, ∑ b : Fin 4, (hyperboloidalInvMetricGeneral ft hp z a b : ℂ) *
      starRingEnd ℂ (Dψ a) * Dψ b).re = pwGradSqVal μ q k1 k2 z ft hp χ χ_z χ_t := by
  intro expIkx Dψ; dsimp only [Dψ, pwGradSqVal]
  simp_rw [Fin.sum_univ_four, hyperboloidalInvMetricGeneral_apply, pw_D_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, or_self,
    true_or, false_or, Complex.ofReal_zero, zero_mul, add_zero]; dsimp only [expIkx]
  simp_rw [mul_assoc, conj_mul_exp, ← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, sub_zero,
    normSq_exp_I]; ring

/-- **Transverse $(x_1, x_2)$-Translation Invariance of `bulkScalarStress` and
`bulkScalarStressMixed`**: every component $(T_\psi)^\mu{}_\nu$
($\mu, \nu \in \{0, 1, 2, 3\}$) of the plane-wave stress-energy tensor is independent of $(x_1,
x_2)$. -/
theorem bulkScalarStress_planeWave_indep (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) (mu nu : Fin 4) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarStress μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) mu nu =
      bulkScalarStress μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * 1)
        (planeWaveGrad k1 k2 z χ χ_z χ_t 1) mu nu := by
  intro expIkx
  have hgsq1 := pw_gradSq μ q k1 k2 z ft hp χ χ_z χ_t x1 x2
  have hgsq0 : (∑ a : Fin 4, ∑ b : Fin 4, (hyperboloidalInvMetricGeneral ft hp z a b : ℂ) *
      starRingEnd ℂ (covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z)
        (((z ^ 2 : ℝ) : ℂ) * χ * 1) (planeWaveGrad k1 k2 z χ χ_z χ_t 1) a) *
      covariantGaugeDeriv q (hyperboloidalGaugeVec μ hp z)
        (((z ^ 2 : ℝ) : ℂ) * χ * 1) (planeWaveGrad k1 k2 z χ χ_z χ_t 1) b).re =
      pwGradSqVal μ q k1 k2 z ft hp χ χ_z χ_t := by
    have h := pw_gradSq μ q k1 k2 z ft hp χ χ_z χ_t 0 0
    simpa only [mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero] using h
  have hN1 : Complex.normSq (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) = z ^ 4 * Complex.normSq χ := by
    simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    rw [normSq_exp_I (k1 * x1 + k2 * x2), mul_one]; ring
  have hN0 : Complex.normSq (((z ^ 2 : ℝ) : ℂ) * χ * 1) = z ^ 4 * Complex.normSq χ := by
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, mul_one]; ring
  rw [bulkScalarStress_def, bulkScalarStress_def, hgsq1, hgsq0, hN1, hN0]
  rw [pw_D_apply, pw_D_apply, pw_D_apply, pw_D_apply]
  rw [conj_mul_exp, mul_conj_exp]; simp

/-- $(x_1, x_2)$-translation invariance of the mixed plane-wave stress tensor $(T_\psi)^\mu{}_\nu$
and vanishing of its transverse derivatives $\partial_{x_1} (T_\psi)^\mu{}_\nu = \partial_{x_2}
(T_\psi)^\mu{}_\nu = 0$ for all $\mu, \nu \in \{0, 1, 2, 3\}$. -/
theorem bulkScalarStressMixed_planeWave_indep (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) (mu nu : Fin 4) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarStressMixed μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) mu nu =
      bulkScalarStressMixed μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * 1)
        (planeWaveGrad k1 k2 z χ χ_z χ_t 1) mu nu := by
  intro expIkx
  rw [bulkScalarStressMixed_def, bulkScalarStressMixed_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [bulkScalarStress_planeWave_indep]

/-- Vanishing transverse derivatives $\partial_{x_1} (T_\psi)^\mu{}_\nu = 0$ and
$\partial_{x_2} (T_\psi)^\mu{}_\nu = 0$ of the plane-wave mixed stress tensor for all
$\mu, \nu \in \{0, 1, 2, 3\}$. -/
theorem hasDerivAt_bulkScalarStressMixed_transverse (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) (mu nu : Fin 4) :
    HasDerivAt (fun y ↦ bulkScalarStressMixed μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))) mu nu) 0 x1 ∧
    HasDerivAt (fun y ↦ bulkScalarStressMixed μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))) mu nu) 0 x2 :=
  ⟨(hasDerivAt_const x1 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      bulkScalarStressMixed_planeWave_indep μ q k1 k2 z ft hp χ χ_z χ_t y x2 mu nu),
   (hasDerivAt_const x2 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      bulkScalarStressMixed_planeWave_indep μ q k1 k2 z ft hp χ χ_z χ_t x1 y mu nu)⟩

private lemma pw_stress_00_10 (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    let g := hyperboloidalMetricGeneral ft (1 / z) hp (-1 / z ^ 2)
    let gradSq := pwGradSqVal μ q k1 k2 z ft hp χ χ_z χ_t
    bulkScalarStress μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) 0 0 =
      2 * Complex.normSq (pwD0 μ q z χ χ_t) - g 0 0 * gradSq +
        g 0 0 * (2 * z ^ 4 * Complex.normSq χ) ∧
    bulkScalarStress μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
        (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) 1 0 = (starRingEnd ℂ (pwD1 μ q z hp χ χ_z) *
        pwD0 μ q z χ χ_t + pwD1 μ q z hp χ χ_z * starRingEnd ℂ (pwD0 μ q z χ χ_t)).re -
      g 1 0 * gradSq + g 1 0 * (2 * z ^ 4 * Complex.normSq χ) := by
  intro expIkx g gradSq
  have hN : Complex.normSq (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) = z ^ 4 * Complex.normSq χ := by
    simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    rw [normSq_exp_I (k1 * x1 + k2 * x2), mul_one]; ring
  have hgsq := pw_gradSq μ q k1 k2 z ft hp χ χ_z χ_t x1 x2; dsimp only at hgsq
  constructor <;> (rw [bulkScalarStress_def, pw_D_apply]; try rw [pw_D_apply])
  · simp only [Fin.isValue, ↓reduceIte]; rw [hgsq, hN, conj_mul_exp, mul_conj_exp]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hgsq, hN, conj_mul_exp, mul_conj_exp]
    ring

/-! ### 3. Boundary Potential, Energy Density Derivation, and Horizon Limit -/

/-- Boundary potential $2 z^3 \tilde{p}_E(z) |\chi(z)|^2$ (`paper.tex:638`). -/
def energyBoundaryTerm (μ : ℝ) (χ : ℝ → ℂ) (z : ℝ) : ℝ :=
  2 * z ^ 3 * pETilde μ z * Complex.normSq (χ z)
theorem energyBoundaryTerm_def (μ : ℝ) (χ : ℝ → ℂ) (z : ℝ) : energyBoundaryTerm μ χ z =
    2 * z ^ 3 * pETilde μ z * Complex.normSq (χ z) := by unfold energyBoundaryTerm; rfl

/-- Polynomial identity $2 z^3 \tilde{p}_E(z) = \frac{1}{2}\mu^2 z^5 + 2 z -
\frac{1}{2}(\mu^2 + 4) z^4$. -/
theorem mul_pETilde_eq_poly (μ z : ℝ) :
    2 * z ^ 3 * pETilde μ z = μ ^ 2 / 2 * z ^ 5 + 2 * z - (μ ^ 2 + 4) / 2 * z ^ 4 := by
  rw [pETilde_def]; by_cases hz : z = 0; · subst hz; simp
  · field_simp [hz]; ring

@[simp] theorem energyBoundaryTerm_zero (μ : ℝ) (χ : ℝ → ℂ) : energyBoundaryTerm μ χ 0 = 0 := by
  rw [energyBoundaryTerm_def, mul_pETilde_eq_poly]; ring

@[simp] theorem energyBoundaryTerm_one (μ : ℝ) (χ : ℝ → ℂ) : energyBoundaryTerm μ χ 1 = 0 := by
  rw [energyBoundaryTerm_def, mul_pETilde_eq_poly]; ring

private def bdryPoly (μ z : ℝ) : ℝ := μ ^ 2 / 2 * z ^ 5 + 2 * z - (μ ^ 2 + 4) / 2 * z ^ 4
private lemma energyBoundaryTerm_eq_poly (μ : ℝ) (χ : ℝ → ℂ) :
    energyBoundaryTerm μ χ = fun z ↦ bdryPoly μ z * Complex.normSq (χ z) :=
  funext fun z ↦ by rw [energyBoundaryTerm_def, mul_pETilde_eq_poly, bdryPoly]
private lemma hasDerivAt_re_conj_mul' {a b : ℝ → ℂ} {a' b' : ℂ} {t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ (starRingEnd ℂ (a t) * b t).re)
      (starRingEnd ℂ a' * b t₀ + starRingEnd ℂ (a t₀) * b').re t₀ :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ ha).fun_mul hb)
private lemma hasDerivAt_re_const_conj_mul (c : ℂ) {a b : ℝ → ℂ} {a' b' : ℂ} {t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ (c * starRingEnd ℂ (a t) * b t).re)
      (c * (starRingEnd ℂ a' * b t₀ + starRingEnd ℂ (a t₀) * b')).re t₀ :=
  ((hasDerivAt_re_conj_mul' ha (hb.const_mul c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ congrArg Complex.re (by ring))).congr_deriv
    (congrArg Complex.re (by ring))
private lemma hasDerivAt_normSq_real' {χ : ℝ → ℂ} {χ' : ℂ} {z : ℝ} (hχ : HasDerivAt χ χ' z) :
    HasDerivAt (fun x : ℝ ↦ Complex.normSq (χ x)) (2 * (starRingEnd ℂ (χ z) * χ').re) z := by
  rw [show (fun x : ℝ ↦ Complex.normSq (χ x)) = fun x ↦ (starRingEnd ℂ (χ x) * χ x).re from
    funext fun _ ↦ by simp [Complex.normSq_apply, Complex.mul_re]]
  exact (hasDerivAt_re_conj_mul' hχ hχ).congr_deriv (by simp [Complex.mul_re]; ring)
private lemma hasDerivAt_bdryPoly (μ z : ℝ) :
    HasDerivAt (bdryPoly μ) (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) z :=
  ((((hasDerivAt_pow 5 z).const_mul (μ ^ 2 / 2)).fun_add ((hasDerivAt_id' z).const_mul 2)).fun_sub
    ((hasDerivAt_pow 4 z).const_mul ((μ ^ 2 + 4) / 2))).congr_deriv (by push_cast; ring)

/-- Analytic radial derivative of `energyBoundaryTerm μ χ`. -/
theorem hasDerivAt_energyBoundaryTerm {μ z : ℝ} {χ : ℝ → ℂ} {χ_z : ℂ} (hχ : HasDerivAt χ χ_z z) :
    HasDerivAt (energyBoundaryTerm μ χ)
      ((5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq (χ z) +
        4 * z ^ 3 * pETilde μ z * (starRingEnd ℂ (χ z) * χ_z).re) z := by
  rw [energyBoundaryTerm_eq_poly]
  exact ((hasDerivAt_bdryPoly μ z).fun_mul (hasDerivAt_normSq_real' hχ)).congr_deriv
    (by rw [bdryPoly, ← mul_pETilde_eq_poly]; ring)

/-- Vanishing of the Appendix B boundary integral (`paper.tex:638`):
$\int_0^1 \partial_z (2 z^3 \tilde{p}_E(z) |\chi(z)|^2)\, dz = 0$ for any $C^1([0, 1])$ $\chi$. -/
theorem boundary_total_deriv_energy_eq_zero {μ : ℝ} {χ χ_z : ℝ → ℂ}
    (hχ_cont : ContinuousOn χ (Set.Icc 0 1)) (hχz_cont : ContinuousOn χ_z (Set.Icc 0 1))
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt χ (χ_z z) z) :
    ∫ z in (0 : ℝ)..1, deriv (energyBoundaryTerm μ χ) z = 0 := by
  let g : ℝ → ℝ := fun z ↦ (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) *
    Complex.normSq (χ z) + 2 * bdryPoly μ z * (starRingEnd ℂ (χ z) * χ_z z).re
  have hB_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (energyBoundaryTerm μ χ) (g z) z :=
    fun z hz ↦ (hasDerivAt_energyBoundaryTerm (μ := μ) (hχ_dz z hz)).congr_deriv (by
      dsimp only [g, bdryPoly]; linear_combination
        (starRingEnd ℂ (χ z) * χ_z z).re * (2 * mul_pETilde_eq_poly μ z))
  have hcongr : ∫ z in (0 : ℝ)..1, deriv (energyBoundaryTerm μ χ) z =
      ∫ z in (0 : ℝ)..1, g z := integral_congr_ae (by
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)]
      with z hz hmem; rw [Set.uIoc_of_le zero_le_one] at hmem
    exact (hB_deriv z ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])⟩).deriv)
  have hns : ContinuousOn (fun z ↦ Complex.normSq (χ z)) (Set.Icc 0 1) :=
    Complex.continuous_normSq.comp_continuousOn hχ_cont
  have hre : ContinuousOn (fun z ↦ (starRingEnd ℂ (χ z) * χ_z z).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hχ_cont).mul hχz_cont)
  have hbp : ContinuousOn (bdryPoly μ) (Set.Icc 0 1) := by unfold bdryPoly; fun_prop
  have hB_cont : ContinuousOn (energyBoundaryTerm μ χ) (Set.Icc 0 1) := by
    rw [energyBoundaryTerm_eq_poly]; exact hbp.mul hns
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    dsimp only [g]
    exact ((by fun_prop : ContinuousOn (fun z : ℝ ↦
      5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) (Set.Icc 0 1)).mul hns).add
      ((hbp.const_mul 2).mul hre)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hB_cont hB_deriv
    (hg_cont.intervalIntegrable_of_Icc zero_le_one), energyBoundaryTerm_one,
    energyBoundaryTerm_zero, sub_zero]

private lemma qE_eq_hyperboloidal {μ q kSq z : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) :
    qE μ q kSq z = q ^ 2 * μ ^ 2 * (1 - z) ^ 2 / hyperboloidalBlackening μ z + 4 * z ^ 2 *
      hyperboloidalBlackening μ z + z ^ 2 * kSq - 2 - (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 *
      (μ ^ 2 + 4) * z ^ 3) := by
  obtain ⟨h1mz, hQ⟩ := hbf_factors_ne_zero hz hft
  rw [qE_eq_qERegular hz hQ, qERegular_def, hyperboloidalBlackening_eq_factor μ hz]
  field_simp [hz, hQ, h1mz]; rw [blackeningCubicFactor_def]; ring
private lemma bulkScalarEnergyDensity_pointwise {μ q k1 k2 z : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) (hp : ℝ) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z) hp
          (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) -
        ((5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq χ +
          4 * z ^ 3 * pETilde μ z * (starRingEnd ℂ χ * χ_z).re) =
      (energyInnerIntegrand μ q (k1 ^ 2 + k2 ^ 2) (fun _ ↦ hp)
          ⟨fun _ ↦ χ, fun _ ↦ χ_z, fun _ ↦ χ_t⟩ ⟨fun _ ↦ χ, fun _ ↦ χ_z, fun _ ↦ χ_t⟩ z).re := by
  intro expIkx; obtain ⟨hT00, hT10⟩ :=
    pw_stress_00_10 μ q k1 k2 z (hyperboloidalBlackening μ z) hp χ χ_z χ_t x1 x2
  obtain ⟨g00, g10⟩ := g_00_10_apply (hyperboloidalBlackening μ z) (1 / z) hp (-1 / z ^ 2)
  rw [bulkScalarEnergyDensity_def, bulkScalarStressMixed_def, Fin.sum_univ_four]
  simp only [hyperboloidalInvMetricGeneral_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    and_self, and_false, false_and, or_self, true_or, zero_mul, add_zero]
  rw [hT00, hT10, g00, g10, energyInnerIntegrand_def, wE_eq_div_hyperboloidalBlackening hz hft,
    pE_eq_mul_hyperboloidalBlackening (μ := μ) hz, qE_eq_hyperboloidal hz hft, alpha1_eq_mul_wE,
    wE_eq_div_hyperboloidalBlackening hz hft, alpha2_eq_mul_hyperboloidalBlackening hz,
    pETilde_eq_hyperboloidalBlackening μ hz]; dsimp only [pwD0, pwD1, pwGradSqVal]
  simp only [Complex.normSq_apply, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; field_simp [hz, hft]; ring

/-- **Derivation of the Scalar Energy Integrand**:
$-\sqrt{-g}\,(T_\psi)^\tau{}_\tau - \partial_z (2 z^3 \tilde{p}_E(z) |\chi|^2) =
\mathrm{Re}(\mathrm{energyInnerIntegrand})$ whenever $z \ne 0$ and $\tilde{f}(z) \ne 0$. -/
theorem bulkScalarEnergyDensity_planeWave {μ q k1 k2 z : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) (hpFn : ℝ → ℝ) {χ : ℝ → ℂ} {χ_z χ_t : ℂ}
    (hχ : HasDerivAt χ χ_z z) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z) (hpFn z)
          (((z ^ 2 : ℝ) : ℂ) * χ z * expIkx)
          (planeWaveGrad k1 k2 z (χ z) χ_z χ_t expIkx) - deriv (energyBoundaryTerm μ χ) z =
      (energyInnerIntegrand μ q (k1 ^ 2 + k2 ^ 2) hpFn
          ⟨χ, fun _ ↦ χ_z, fun _ ↦ χ_t⟩ ⟨χ, fun _ ↦ χ_z, fun _ ↦ χ_t⟩ z).re := by
  intro expIkx; rw [(hasDerivAt_energyBoundaryTerm (μ := μ) hχ).deriv]
  simpa only [expIkx, energyInnerIntegrand_def] using bulkScalarEnergyDensity_pointwise
    (μ := μ) (q := q) (k1 := k1) (k2 := k2) hz hft (hpFn z) (χ z) χ_z χ_t x1 x2

/-- Time-derivative boundary term $\partial_\tau (2 z^3 \tilde{f}(z) |\chi(\tau)|^2)$. -/
def energyFluxBoundaryTerm (μ z : ℝ) (χ : ℝ → ℂ) (τ : ℝ) : ℝ :=
  2 * z ^ 3 * hyperboloidalBlackening μ z * Complex.normSq (χ τ)
theorem energyFluxBoundaryTerm_def (μ z : ℝ) (χ : ℝ → ℂ) (τ : ℝ) :
    energyFluxBoundaryTerm μ z χ τ =
      2 * z ^ 3 * hyperboloidalBlackening μ z * Complex.normSq (χ τ) := by
  unfold energyFluxBoundaryTerm; rfl

/-- Analytic time derivative of `energyFluxBoundaryTerm`. -/
theorem hasDerivAt_energyFluxBoundaryTerm {μ z τ : ℝ} {χ : ℝ → ℂ} {χ_t : ℂ}
    (hχ : HasDerivAt χ χ_t τ) : HasDerivAt (energyFluxBoundaryTerm μ z χ)
      (4 * z ^ 3 * hyperboloidalBlackening μ z * (starRingEnd ℂ (χ τ) * χ_t).re) τ := by
  rw [show energyFluxBoundaryTerm μ z χ = fun t ↦ (2 * z ^ 3 * hyperboloidalBlackening μ z) *
      Complex.normSq (χ t) from funext fun t ↦ energyFluxBoundaryTerm_def μ z χ t]
  exact ((hasDerivAt_normSq_real' hχ).const_mul _).congr_deriv (by ring)

private lemma bulkScalarEnergyFlux_pointwise {μ q k1 k2 z : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) (hp : ℝ) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyFlux μ q z (hyperboloidalBlackening μ z) hp
          (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) -
        4 * z ^ 3 * hyperboloidalBlackening μ z * (starRingEnd ℂ χ * χ_t).re =
      energyPoyntingFlux μ q hp χ χ_z χ_t z := by
  intro expIkx; obtain ⟨hT00, hT10⟩ :=
    pw_stress_00_10 μ q k1 k2 z (hyperboloidalBlackening μ z) hp χ χ_z χ_t x1 x2
  obtain ⟨g00, g10⟩ := g_00_10_apply (hyperboloidalBlackening μ z) (1 / z) hp (-1 / z ^ 2)
  rw [bulkScalarEnergyFlux_def, bulkScalarStressMixed_def, Fin.sum_univ_four]
  simp only [hyperboloidalInvMetricGeneral_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    and_self, and_false, false_and, or_self, false_or, zero_mul, add_zero]
  rw [hT00, hT10, g00, g10, energyPoyntingFlux_def, chargeFluxDensity_def]
  dsimp only [pwD0, pwD1, pwGradSqVal]; simp only [Complex.normSq_apply, map_add, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  field_simp [hz, hft]; ring

/-- **Derivation of the Scalar Energy Poynting Flux**:
$+\sqrt{-g}\,(T_\psi)^z{}_\tau - \partial_\tau (2 z^3 \tilde{f}(z) |\chi|^2) =
\mathrm{energyPoyntingFlux}$ whenever $z \ne 0$ and $\tilde{f}(z) \ne 0$. -/
theorem bulkScalarEnergyFlux_planeWave {μ q k1 k2 z τ : ℝ} (hz : z ≠ 0)
    (hft : hyperboloidalBlackening μ z ≠ 0) (hp : ℝ) {χ : ℝ → ℂ} {χ_z χ_t : ℂ}
    (hχ : HasDerivAt χ χ_t τ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyFlux μ q z (hyperboloidalBlackening μ z) hp
          (((z ^ 2 : ℝ) : ℂ) * χ τ * expIkx)
          (planeWaveGrad k1 k2 z (χ τ) χ_z χ_t expIkx) -
        deriv (energyFluxBoundaryTerm μ z χ) τ = energyPoyntingFlux μ q hp (χ τ) χ_z χ_t z := by
  rw [(hasDerivAt_energyFluxBoundaryTerm (μ := μ) (z := z) hχ).deriv]
  exact bulkScalarEnergyFlux_pointwise hz hft hp (χ τ) χ_z χ_t x1 x2

/-- Pole-free continuation of $+\sqrt{-g}\,(T_\psi)^z{}_\tau$ across $[0, 1]$. -/
def bulkScalarEnergyFluxRegular (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) : ℝ :=
  energyPoyntingFluxRegular μ q zc χ χ_z π z +
    4 * z ^ 3 * hyperboloidalBlackening μ z * (starRingEnd ℂ χ * π).re
theorem bulkScalarEnergyFluxRegular_def (μ q zc : ℝ) (χ χ_z π : ℂ) (z : ℝ) :
    bulkScalarEnergyFluxRegular μ q zc χ χ_z π z = energyPoyntingFluxRegular μ q zc χ χ_z π z +
      4 * z ^ 3 * hyperboloidalBlackening μ z * (starRingEnd ℂ χ * π).re := by
  unfold bulkScalarEnergyFluxRegular; rfl

/-- Exact horizon evaluation (`paper.tex:467`): $+\sqrt{-g}\,(T_\psi)^z{}_\tau\big|_{z=1} =
-2 |\chi_t(1)|^2$. -/
@[simp] theorem bulkScalarEnergyFluxRegular_one (μ q zc : ℝ) (χ χ_z π : ℂ) :
    bulkScalarEnergyFluxRegular μ q zc χ χ_z π 1 = -2 * Complex.normSq π := by
  rw [bulkScalarEnergyFluxRegular_def, energyPoyntingFluxRegular_one, hyperboloidalBlackening_one]
  ring

private lemma bulkScalarEnergyFlux_eq_regular {μ q k1 k2 zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (χ χ_z χ_t : ℂ) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyFlux μ q z (hyperboloidalBlackening μ z) (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * χ * expIkx) (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) =
      bulkScalarEnergyFluxRegular μ q zc χ χ_z χ_t z := by
  have hft := (hyperboloidalBlackening_pos hμ12.le hz0 hz1).ne'
  rw [bulkScalarEnergyFluxRegular_def, ← energyPoyntingFlux_eq_regular hμ12 hroot hz0 hz1 χ χ_z
      χ_t, ← bulkScalarEnergyFlux_pointwise (k1 := k1) (k2 := k2) (μ := μ) (q := q)
      hz0.ne' hft (hyperboloidalHeightDeriv μ zc z) χ χ_z χ_t x1 x2]; ring

/-- Limit evaluation as $z \to 1^-$ inside $(0, 1)$: $+\sqrt{-g}\,(T_\psi)^z{}_\tau \to
-2 |\chi_t(1)|^2$ (`paper.tex:467`). -/
theorem tendsto_bulkScalarEnergyFlux_one {μ q k1 k2 zc τ₀ : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {χ : ℝ → ℝ → ℂ} {χ_z χ_t : ℝ → ℂ}
    (hχ_cont : ContinuousAt (χ τ₀) 1) (hχz_cont : ContinuousAt χ_z 1)
    (hχt_cont : ContinuousAt χ_t 1)
    (hdt : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ χ t z) (χ_t z) τ₀) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    Filter.Tendsto
      (fun z ↦ bulkScalarEnergyFlux μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * expIkx)
        (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z z) (deriv (fun t ↦ χ t z) τ₀) expIkx))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (-2 * Complex.normSq (χ_t 1))) := by
  intro expIkx; have hzc := pos_of_isCauchyHorizonRoot hroot
  have hQ1 := (blackeningCubicFactor_pos_of_lt hμ12 zero_le_one le_rfl).ne'
  have hft_cont : ContinuousAt (hyperboloidalBlackening μ) 1 :=
    ContinuousAt.congr_of_eventuallyEq (by rw [funext (blackeningCubicFactor_def μ)]; fun_prop
      (disch := norm_num)) (Filter.Eventually.mono (eventually_ne_nhds one_ne_zero)
      fun z hz ↦ hyperboloidalBlackening_eq_factor μ hz)
  have hcont : ContinuousAt
      (fun z ↦ bulkScalarEnergyFluxRegular μ q zc (χ τ₀ z) (χ_z z) (χ_t z) z) 1 := by
    simp_rw [bulkScalarEnergyFluxRegular_def, energyPoyntingFluxRegular_def,
      chargeFluxRegular_def, hyperboloidalShiftPoly_def, pERegular_def, blackeningCubicFactor_def]
    fun_prop (disch := positivity)
  refine Filter.Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_)
    (by rw [← bulkScalarEnergyFluxRegular_one μ q zc (χ τ₀ 1) (χ_z 1) (χ_t 1)]
        exact hcont.continuousWithinAt); dsimp only; rw [(hdt z hz).deriv]
  exact (bulkScalarEnergyFlux_eq_regular hμ12 hroot hz.1 hz.2 (χ τ₀ z) (χ_z z) (χ_t z) x1 x2).symm

/-! ### 4. 4D Covariant Divergence Reduction and Local Conservation Laws -/

private lemma re_I_mul_real_conj_self (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * (starRingEnd ℂ z * z)).re = 0 := by
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
private lemma re_neg_I_swap (r : ℝ) (x y : ℂ) : ((-Complex.I * (r : ℂ)) * starRingEnd ℂ y *
    x).re = (Complex.I * (r : ℂ) * starRingEnd ℂ x * y).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

/-- **Local Bulk Charge Conservation**:
$\partial_\tau (\sqrt{-g}\,J^\tau) + \partial_z (\sqrt{-g}\,J^z) = 0$ on $(0, 1)$ for any smooth
solution of `hamiltonianAction` along a subextremal Cauchy horizon root ($\mu^2 < 12$). -/
theorem bulkScalarCharge_local_conservation {μ q k1 k2 zc τ₀ z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ y) y)
    (hχz_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ y) y)
    (hχt_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ y) y)
    (hpde : hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    HasDerivAt (fun t ↦ bulkScalarChargeDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx))
      (dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ ∧
    HasDerivAt (fun y ↦ bulkScalarChargeFlux μ q y (hyperboloidalBlackening μ y)
        (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
        (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx))
      (dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) z ∧
    deriv (fun t ↦ (1 / z ^ 4) * bulkScalarCurrent μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx) 0) τ₀ +
      deriv (fun y ↦ bulkScalarChargeFlux μ q y (hyperboloidalBlackening μ y)
        (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
        (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx)) z = 0 := by
  intro expIkx; have hft := (hyperboloidalBlackening_pos hμ12.le hz0 hz1).ne'
  have hτ₀ := mem_of_mem_nhds hu
  let rhoFn : ℝ → ℝ := fun t ↦ bulkScalarChargeDensity μ q z (hyperboloidalBlackening μ z)
    (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
    (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx)
  let fluxFn : ℝ → ℝ := fun y ↦ bulkScalarChargeFlux μ q y (hyperboloidalBlackening μ y)
    (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
    (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx)
  have ht_deriv : HasDerivAt rhoFn
      (dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
    rw [show rhoFn = fun t ↦ 2 * ((Complex.I * ((q * wERegular μ zc z) : ℝ)) * starRingEnd ℂ
          (χ t z) * χ_t t z).re + 2 * ((-Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) :
          ℝ)) * starRingEnd ℂ (χ t z) * χ_z t z).re + (8 * μ * q ^ 2 * z ^ 2 /
        blackeningCubicFactor μ z) * Complex.normSq (χ t z) from funext fun t ↦ by
      dsimp only [rhoFn]; rw [bulkScalarChargeDensity_planeWave (k1 := k1) (k2 := k2) hz0.ne' hft
          (hyperboloidalHeightDeriv μ zc) ⟨χ t, χ_z t, χ_t t⟩ x1 x2,
        scalarChargeIntegrand_eq_regular hμ12 hroot hz0 hz1 ⟨χ t, χ_z t, χ_t t⟩,
        scalarChargeRegularIntegrand_def, Complex.add_re, mul_add]]
    refine ((((hasDerivAt_re_const_conj_mul _ (hχ_dt τ₀ hτ₀) (hχt_dt τ₀ hτ₀)).const_mul
      2).fun_add ((hasDerivAt_re_const_conj_mul _ (hχ_dt τ₀ hτ₀) (hχz_dt τ₀ hτ₀)).const_mul
      2)).fun_add ((hasDerivAt_normSq_real' (hχ_dt τ₀ hτ₀)).const_mul _)).congr_deriv (by
      rw [dtChargeRegular_def, Complex.add_re]
      simp only [mul_add, Complex.add_re, re_I_mul_real_conj_self]; ring)
  have hz_deriv : HasDerivAt fluxFn
      (dtChargeRegular μ q zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) (χ_tz τ₀ z) (χ_tt τ₀ z) z) z :=
    (hasDerivAt_chargeFluxRegular hμ12 hroot hz0 hz1 (hχ_dz z ⟨hz0, hz1⟩) (hχz_dz z ⟨hz0, hz1⟩)
      (hχt_dz z ⟨hz0, hz1⟩) hpde).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩] with y hy; dsimp only [fluxFn]
        rw [bulkScalarChargeFlux_planeWave (k1 := k1) (k2 := k2) hy.1.ne'
            (hyperboloidalHeightDeriv μ zc) (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) x1 x2,
          chargeFluxDensity_eq_regular hμ12 hroot hy.1 hy.2]); refine ⟨ht_deriv, hz_deriv, ?_⟩
  rw [show (fun t ↦ (1 / z ^ 4) * bulkScalarCurrent μ q z (hyperboloidalBlackening μ z)
      (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
      (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx) 0) = fun t ↦ -(rhoFn t) from
    funext fun _ ↦ by dsimp only [rhoFn]; rw [bulkScalarChargeDensity_def]; ring,
    ht_deriv.fun_neg.deriv, hz_deriv.deriv, neg_add_cancel]

/-- 4D density-divergence expression
$\partial_\tau (\sqrt{-g} J^\tau) + \partial_z (\sqrt{-g} J^z) +
\partial_{x_1} (\sqrt{-g} J^{x_1}) + \partial_{x_2} (\sqrt{-g} J^{x_2})$ on a plane-wave field
reduces identically to $\partial_\tau (\sqrt{-g} J^\tau) + \partial_z (\sqrt{-g} J^z)$, and
therefore vanishes along solutions of `hamiltonianAction`. -/
theorem bulkScalarCurrent_4d_div_reduction {μ q k1 k2 zc τ₀ z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ y) y)
    (hχz_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ y) y)
    (hχt_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ y) y)
    (hpde : hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    let f0 := fun t ↦ (1 / z ^ 4) * bulkScalarCurrent μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx) 0
    let f1 := fun y ↦ (1 / y ^ 4) * bulkScalarCurrent μ q y (hyperboloidalBlackening μ y)
        (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
        (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx) 1
    let f2 := fun y ↦ (1 / z ^ 4) * bulkScalarCurrent μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
          (Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))) 2
    let f3 := fun y ↦ (1 / z ^ 4) * bulkScalarCurrent μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
          (Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))) 3
    HasDerivAt f2 0 x1 ∧ HasDerivAt f3 0 x2 ∧
      deriv f0 τ₀ + deriv f1 z + deriv f2 x1 + deriv f3 x2 = deriv f0 τ₀ + deriv f1 z ∧
      deriv f0 τ₀ + deriv f1 z + deriv f2 x1 + deriv f3 x2 = 0 := by
  intro expIkx f0 f1 f2 f3
  have hd2 := ((hasDerivAt_bulkScalarCurrent_transverse μ q k1 k2 z (hyperboloidalBlackening μ z)
    (hyperboloidalHeightDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) x1 x2 2).1.const_mul
    (1 / z ^ 4)).congr_deriv (mul_zero _)
  have hd3 := ((hasDerivAt_bulkScalarCurrent_transverse μ q k1 k2 z (hyperboloidalBlackening μ z)
    (hyperboloidalHeightDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) x1 x2 3).2.const_mul
    (1 / z ^ 4)).congr_deriv (mul_zero _)
  have hcons := (bulkScalarCharge_local_conservation hμ12 hroot hz0 hz1 hu hχ_dt hχz_dt hχt_dt
    hχ_dz hχz_dz hχt_dz hpde x1 x2).2.2
  refine ⟨hd2, hd3, ?_, ?_⟩
  · rw [hd2.deriv, hd3.deriv, add_zero, add_zero]
  · rw [hd2.deriv, hd3.deriv, add_zero, add_zero]
    simpa only [f0, f1, bulkScalarChargeFlux_def] using hcons

/-- **4D-to-2D Covariant Stress-Energy Divergence Identity**:
in the static planar hyperboloidal background, $\partial_\tau g_{\mu\nu} =
\partial_{x_1} g_{\mu\nu} = \partial_{x_2} g_{\mu\nu} = 0$, $\Gamma^\mu_{\mu\tau} =
\Gamma^\mu_{\mu x_1} = \Gamma^\mu_{\mu x_2} = 0$, and the staticity Killing identity
$\Gamma^\alpha_{\mu\tau} (T_\psi)^\mu{}_\alpha = \frac{1}{2} (\partial_\tau g_{\mu\alpha})
(T_\psi)^{\mu\alpha} = 0$ holds automatically, while the Lorentz force $F_{\rho\tau} J^\rho$
reduces to $F_{z\tau} J^z = -\mu J^z$ and transverse derivatives
$\partial_{x_1} (T_\psi)^{x_1}{}_\tau, \partial_{x_2} (T_\psi)^{x_2}{}_\tau$ vanish.
Thus $\sqrt{-g} (\nabla_\mu (T_\psi)^\mu{}_\tau - F_{\rho\tau} J^\rho) = 0$ is identical to
$\partial_\tau (\sqrt{-g} (T_\psi)^\tau{}_\tau) + \partial_z (\sqrt{-g} (T_\psi)^z{}_\tau) +
\mu \sqrt{-g} J^z = 0$. -/
theorem bulkScalarStress_4d_lorentz_reduction (μ q k1 k2 z ft hp : ℝ) (χ χ_z χ_t : ℂ)
    (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    (∑ rho : Fin 4, hyperboloidalFieldStrength μ rho 0 *
        bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
          (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) rho) =
      -μ * bulkScalarCurrent μ q z ft hp (((z ^ 2 : ℝ) : ℂ) * χ * expIkx)
          (planeWaveGrad k1 k2 z χ χ_z χ_t expIkx) 1 ∧
    HasDerivAt (fun y ↦ (1 / z ^ 4) * bulkScalarStressMixed μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))) 2 0) 0 x1 ∧
    HasDerivAt (fun y ↦ (1 / z ^ 4) * bulkScalarStressMixed μ q z ft hp
      (((z ^ 2 : ℝ) : ℂ) * χ * Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))
      (planeWaveGrad k1 k2 z χ χ_z χ_t
        (Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))) 3 0) 0 x2 := by
  intro expIkx
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp [hyperboloidalFieldStrength_def]
  · exact ((hasDerivAt_bulkScalarStressMixed_transverse μ q k1 k2 z ft hp χ χ_z χ_t x1 x2 2
      0).1.const_mul (1 / z ^ 4)).congr_deriv (mul_zero _)
  · exact ((hasDerivAt_bulkScalarStressMixed_transverse μ q k1 k2 z ft hp χ χ_z χ_t x1 x2 3
      0).2.const_mul (1 / z ^ 4)).congr_deriv (mul_zero _)

private lemma energyDensity_eq_regular_split {μ q k1 k2 zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (ξ : HyperboloidalMode)
    (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z) (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * ξ.χ z * expIkx)
        (planeWaveGrad k1 k2 z (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z) expIkx) =
      (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re +
        (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq (ξ.χ z) +
        4 * z ^ 3 * pETilde μ z * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re := by
  have hpw := bulkScalarEnergyDensity_pointwise (μ := μ) (q := q) (k1 := k1) (k2 := k2) hz0.ne'
    (hyperboloidalBlackening_pos hμ12.le hz0 hz1).ne' (hyperboloidalHeightDeriv μ zc z)
    (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z) x1 x2
  have hreg := energyInnerIntegrand_eq_regular (kSq := k1 ^ 2 + k2 ^ 2) (q := q) hμ12 hroot hz0
    hz1 ξ ξ; rw [energyInnerIntegrand_def] at hpw hreg; linarith [hpw, congrArg Complex.re hreg]
private lemma hasDerivAt_energyInnerRegular_re {μ q kSq zc τ₀ z : ℝ} {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ) :
    HasDerivAt (fun t ↦ (energyInnerRegularIntegrand μ q kSq zc ⟨χ t, χ_z t, χ_t t⟩
      ⟨χ t, χ_z t, χ_t t⟩ z).re) (dtEnergyRegular μ q kSq zc (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
      (χ_tz τ₀ z) (χ_tt τ₀ z) z) τ₀ := by
  have hτ₀ := mem_of_mem_nhds hu
  have hfun : (fun t ↦ (energyInnerRegularIntegrand μ q kSq zc ⟨χ t, χ_z t, χ_t t⟩
        ⟨χ t, χ_z t, χ_t t⟩ z).re) = fun t ↦ wERegular μ zc z * Complex.normSq (χ_t t z) +
      pERegular μ z * Complex.normSq (χ_z t z) + qERegular μ q kSq z * Complex.normSq (χ t z) +
      (2 * μ * q * (1 - z) * wERegular μ zc z) * (Complex.I * starRingEnd ℂ (χ t z) * χ_t t z).re +
      (-2 * μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) *
        (Complex.I * starRingEnd ℂ (χ t z) * χ_z t z).re := by
    ext t; rw [energyInnerRegularIntegrand_def]; simp only [Complex.normSq_apply, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hfun]
  refine (((((hasDerivAt_normSq_real' (hχt τ₀ hτ₀)).const_mul (wERegular μ zc z)).fun_add
    ((hasDerivAt_normSq_real' (hχz τ₀ hτ₀)).const_mul (pERegular μ z))).fun_add
    ((hasDerivAt_normSq_real' (hχ τ₀ hτ₀)).const_mul (qERegular μ q kSq z))).fun_add
    ((hasDerivAt_re_const_conj_mul Complex.I (hχ τ₀ hτ₀) (hχt τ₀ hτ₀)).const_mul
      (2 * μ * q * (1 - z) * wERegular μ zc z))).fun_add
    ((hasDerivAt_re_const_conj_mul Complex.I (hχ τ₀ hτ₀) (hχz τ₀ hτ₀)).const_mul
      (-2 * μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z)) |>.congr_deriv (by
    rw [dtEnergyRegular_def]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring)
private lemma hasDerivAt_bulkScalarEnergyFluxRegular {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) {χ χ_z π : ℝ → ℂ}
    {χ_zz π_z π_t : ℂ} (hχ : HasDerivAt χ (χ_z z) z) (hχz : HasDerivAt χ_z χ_zz z)
    (hπ : HasDerivAt π π_z z) (hpde : hamiltonianAction μ q kSq z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ z) (χ_z z) χ_zz (π z) π_z =
      (Complex.I * π z, Complex.I * π_t)) :
    HasDerivAt (fun y ↦ bulkScalarEnergyFluxRegular μ q zc (χ y) (χ_z y) (π y) y)
      (dtEnergyRegular μ q kSq zc (χ z) (χ_z z) (π z) π_z π_t z -
        μ * chargeFluxRegular μ q zc (χ z) (χ_z z) (π z) z +
        (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) *
          (2 * (starRingEnd ℂ (χ z) * π z).re) + 4 * z ^ 3 * pETilde μ z *
          (starRingEnd ℂ (χ_z z) * π z + starRingEnd ℂ (χ z) * π_z).re) z := by
  rw [show (fun y ↦ bulkScalarEnergyFluxRegular μ q zc (χ y) (χ_z y) (π y) y) = fun y ↦
      energyPoyntingFluxRegular μ q zc (χ y) (χ_z y) (π y) y + 2 * bdryPoly μ y *
      (starRingEnd ℂ (χ y) * π y).re from funext fun y ↦ by
    rw [bulkScalarEnergyFluxRegular_def, bdryPoly]; by_cases hy : y = 0; · subst hy; simp
    · rw [← pETilde_eq_hyperboloidalBlackening μ hy]
      linear_combination (2 * (starRingEnd ℂ (χ y) * π y).re) * mul_pETilde_eq_poly μ y]
  refine ((hasDerivAt_energyPoyntingFluxRegular hμ12 hroot hz0 hz1 hχ hχz hπ hpde).fun_add
    (((hasDerivAt_bdryPoly μ z).const_mul 2).fun_mul (hasDerivAt_re_conj_mul' hχ hπ))).congr_deriv
    (by rw [show 2 * bdryPoly μ z = 4 * z ^ 3 * pETilde μ z by
      rw [bdryPoly]; linear_combination -(2 * mul_pETilde_eq_poly μ z)]; ring)

/-- **Local Bulk Energy Conservation**:
$\partial_\tau (-\sqrt{-g}\,(T_\psi)^\tau{}_\tau) = \partial_z (\sqrt{-g}\,(T_\psi)^z{}_\tau) +
\mu \sqrt{-g}\,J^z$ on $(0, 1)$ for any smooth solution of `hamiltonianAction` ($\mu^2 < 12$). -/
theorem bulkScalarEnergy_local_conservation {μ q k1 k2 zc τ₀ z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ y) y)
    (hχz_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ y) y)
    (hχt_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ y) y)
    (hpde : hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    deriv (fun t ↦ bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx)) τ₀ =
      deriv (fun y ↦ bulkScalarEnergyFlux μ q y (hyperboloidalBlackening μ y)
        (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
        (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx)) z +
        μ * bulkScalarChargeFlux μ q z (hyperboloidalBlackening μ z)
          (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * expIkx)
          (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) expIkx) := by
  intro expIkx; have hτ₀ := mem_of_mem_nhds hu
  have hE_dt := ((((hasDerivAt_energyInnerRegular_re (μ := μ) (q := q)
    (kSq := k1 ^ 2 + k2 ^ 2) (zc := zc) hu hχ_dt hχz_dt hχt_dt).fun_add
    ((hasDerivAt_normSq_real' (hχ_dt τ₀ hτ₀)).const_mul (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 *
      (μ ^ 2 + 4) * z ^ 3))).fun_add ((hasDerivAt_re_conj_mul' (hχ_dt τ₀ hτ₀)
      (hχz_dt τ₀ hτ₀)).const_mul (4 * z ^ 3 * pETilde μ z))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ energyDensity_eq_regular_split (q := q) (k1 := k1)
      (k2 := k2) hμ12 hroot hz0 hz1 ⟨χ t, χ_z t, χ_t t⟩ x1 x2)).deriv
  have hS_dz := ((hasDerivAt_bulkScalarEnergyFluxRegular hμ12 hroot hz0 hz1 (hχ_dz z ⟨hz0, hz1⟩)
    (hχz_dz z ⟨hz0, hz1⟩) (hχt_dz z ⟨hz0, hz1⟩) hpde).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩] with y hy
      exact bulkScalarEnergyFlux_eq_regular (k1 := k1) (k2 := k2) hμ12 hroot hy.1 hy.2
        (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) x1 x2)).deriv
  rw [hE_dt, hS_dz, bulkScalarChargeFlux_planeWave (k1 := k1) (k2 := k2) hz0.ne'
      (hyperboloidalHeightDeriv μ zc) (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) x1 x2,
    chargeFluxDensity_eq_regular hμ12 hroot hz0 hz1]; simp only [Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

/-- Complete 4D energy-momentum divergence identity on a smooth plane-wave solution of
`hamiltonianAction`: $\partial_\tau (\sqrt{-g} (T_\psi)^\tau{}_\tau) +
\partial_z (\sqrt{-g} (T_\psi)^z{}_\tau) + \partial_{x_1} (\sqrt{-g} (T_\psi)^{x_1}{}_\tau) +
\partial_{x_2} (\sqrt{-g} (T_\psi)^{x_2}{}_\tau) - \sqrt{-g} \sum_\rho F_{\rho\tau} J^\rho = 0$. -/
theorem bulkScalarStress_4d_div_conservation {μ q k1 k2 zc τ₀ z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) {u : Set ℝ}
    (hu : u ∈ nhds τ₀) {χ χ_z χ_zz χ_t χ_tz χ_tt : ℝ → ℝ → ℂ}
    (hχ_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ t z) (χ_t τ z) τ)
    (hχz_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_z t z) (χ_tz τ z) τ)
    (hχt_dt : ∀ τ ∈ u, HasDerivAt (fun t ↦ χ_t t z) (χ_tt τ z) τ)
    (hχ_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ τ₀) (χ_z τ₀ y) y)
    (hχz_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_z τ₀) (χ_zz τ₀ y) y)
    (hχt_dz : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (χ_t τ₀) (χ_tz τ₀ y) y)
    (hpde : hamiltonianAction μ q (k1 ^ 2 + k2 ^ 2) z (hyperboloidalBlackening μ z)
        (hyperboloidalBlackeningDeriv μ z) (hyperboloidalHeightDeriv μ zc z)
        (hyperboloidalHeightSecondDeriv μ zc z) (χ τ₀ z) (χ_z τ₀ z) (χ_zz τ₀ z)
        (χ_t τ₀ z) (χ_tz τ₀ z) = (Complex.I * χ_t τ₀ z, Complex.I * χ_tt τ₀ z)) (x1 x2 : ℝ) :
    let expIkx := Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))
    let t00 := fun t ↦ (1 / z ^ 4) * bulkScalarStressMixed μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx) 0 0
    let t10 := fun y ↦ (1 / y ^ 4) * bulkScalarStressMixed μ q y (hyperboloidalBlackening μ y)
        (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
        (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx) 1 0
    let t20 := fun y ↦ (1 / z ^ 4) * bulkScalarStressMixed μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
          (Complex.exp (Complex.I * ((k1 * y + k2 * x2 : ℝ) : ℂ)))) 2 0
    let t30 := fun y ↦ (1 / z ^ 4) * bulkScalarStressMixed μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z)
          (Complex.exp (Complex.I * ((k1 * x1 + k2 * y : ℝ) : ℂ)))) 3 0
    deriv t00 τ₀ + deriv t10 z + deriv t20 x1 + deriv t30 x2 -
      (1 / z ^ 4) * ∑ rho : Fin 4, hyperboloidalFieldStrength μ rho 0 *
        bulkScalarCurrent μ q z (hyperboloidalBlackening μ z) (hyperboloidalHeightDeriv μ zc z)
          (((z ^ 2 : ℝ) : ℂ) * χ τ₀ z * expIkx)
          (planeWaveGrad k1 k2 z (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) expIkx) rho = 0 := by
  intro expIkx t00 t10 t20 t30
  obtain ⟨hlor, ht2, ht3⟩ := bulkScalarStress_4d_lorentz_reduction μ q k1 k2 z
    (hyperboloidalBlackening μ z) (hyperboloidalHeightDeriv μ zc z)
    (χ τ₀ z) (χ_z τ₀ z) (χ_t τ₀ z) x1 x2
  have hcons := bulkScalarEnergy_local_conservation hμ12 hroot hz0 hz1 hu hχ_dt hχz_dt hχt_dt
    hχ_dz hχz_dz hχt_dz hpde x1 x2
  have ht00_eq : t00 = fun t ↦ -(bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z)
      (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
      (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx)) :=
    funext fun _ ↦ by dsimp only [t00]; rw [bulkScalarEnergyDensity_def]; ring
  have ht10_eq : t10 = fun y ↦ bulkScalarEnergyFlux μ q y (hyperboloidalBlackening μ y)
      (hyperboloidalHeightDeriv μ zc y) (((y ^ 2 : ℝ) : ℂ) * χ τ₀ y * expIkx)
      (planeWaveGrad k1 k2 y (χ τ₀ y) (χ_z τ₀ y) (χ_t τ₀ y) expIkx) :=
    funext fun _ ↦ by dsimp only [t10]; rw [bulkScalarEnergyFlux_def]
  rw [ht2.deriv, ht3.deriv, hlor, ht00_eq, ht10_eq,
    show (fun t ↦ -(bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx))) =
      -(fun t ↦ bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z) (((z ^ 2 : ℝ) : ℂ) * χ t z * expIkx)
        (planeWaveGrad k1 k2 z (χ t z) (χ_z t z) (χ_t t z) expIkx)) from rfl,
    deriv.neg]
  dsimp only [bulkScalarChargeFlux] at hcons
  linarith

/-! ### 5. Integrated Bulk-to-Mode Energy & Charge Theorems -/

private lemma continuousOn_wERegular {μ zc : ℝ} (hμ12 : μ ^ 2 < 12) (hzc : 0 < zc) :
    ContinuousOn (wERegular μ zc) (Set.Icc 0 1) := by
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 :=
    fun z hz ↦ (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hd_ne : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  have hQ_c : ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) := by
    rw [funext (blackeningCubicFactor_def μ)]; fun_prop
  have hg_c : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  rw [funext (wERegular_def μ zc)]; simp only [shiftOneAddFactor_def]
  fun_prop (disch := intro z hz; exact mul_ne_zero hd_ne (hQ_ne z hz))

private lemma ae_mem_Ioo_of_uIoc :
    ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) 1 → 0 < z ∧ z < 1 := by
  have hnull : ({0, 1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [compl_mem_ae_iff]; exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  filter_upwards [hnull] with z hz hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])⟩

/-- **Integrated Bulk-to-Mode Charge Equality**:
for any $C([0, 1])$ mode profile $\xi$ and $\mu^2 < 12$ along a Cauchy horizon root $z_c$, the
integral of the 4D bulk $U(1)$ charge density $-\sqrt{-g}\,J^\tau$ over $z \in (0, 1)$ equals
`scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ξ` and is `IntervalIntegrable` on $[0, 1]$. -/
theorem integral_bulkScalarChargeDensity_planeWave {μ q k1 k2 zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (ξ : HyperboloidalMode) (hξ : ξ.ContinuousOnIcc)
    (x1 x2 : ℝ) :
    let f : ℝ → ℝ := fun z ↦ bulkScalarChargeDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * ξ.χ z *
          Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z)
          (Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))))
    IntervalIntegrable f volume 0 1 ∧
      ∫ z in (0 : ℝ)..1, f z = scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ξ := by
  intro f
  obtain ⟨c1, c2, c3⟩ := (HyperboloidalMode.continuousOnIcc_iff ξ).mp hξ
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 :=
    fun z hz ↦ (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hQ_c : ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) := by
    rw [funext (blackeningCubicFactor_def μ)]; fun_prop
  have hg_c : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  have hw_c := continuousOn_wERegular hμ12 hzc
  have hreg_cont : ContinuousOn (scalarChargeRegularIntegrand μ q zc ξ) (Set.Icc 0 1) := by
    rw [funext (scalarChargeRegularIntegrand_def μ q zc ξ)]
    fun_prop (disch := intro z hz; exact hQ_ne z hz)
  have hreg_int : IntervalIntegrable (scalarChargeRegularIntegrand μ q zc ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hreg_cont).intervalIntegrable
  have hpt : ∀ z ∈ Set.Ioo (0 : ℝ) 1, f z = scalarChargeRegularIntegrand μ q zc ξ z :=
    fun z hz ↦ by
      have hft := (hyperboloidalBlackening_pos hμ12.le hz.1 hz.2).ne'
      dsimp only [f]
      rw [bulkScalarChargeDensity_planeWave (k1 := k1) (k2 := k2) hz.1.ne' hft
          (hyperboloidalHeightDeriv μ zc) ξ x1 x2,
        scalarChargeIntegrand_eq_regular hμ12 hroot hz.1 hz.2 ξ]
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hreg_int.congr_uIoo fun z hz ↦
      (hpt z (Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz)).symm
  refine ⟨hf_int, ?_⟩
  rw [integral_congr_ae (ae_mem_Ioo_of_uIoc.mono fun z hz hm ↦ hpt z (hz hm)),
    scalarCharge_eq_integral_regular hμ12 hroot]

/-- Pole-free regular continuation of the raw 4D bulk scalar energy density
$-\sqrt{-g}\,(T_\psi)^\tau{}_\tau$ across $[0, 1]$, obtained by adding the Appendix B
total-derivative boundary term $\partial_z (2 z^3 \tilde{p}_E(z) |\chi(z)|^2)$ to
$\mathrm{Re}(\mathrm{energyInnerRegularIntegrand})$. -/
def bulkScalarEnergyDensityRegular (μ q kSq zc : ℝ) (ξ : HyperboloidalMode) (z : ℝ) : ℝ :=
  (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re +
    (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq (ξ.χ z) +
    2 * (μ ^ 2 / 2 * z ^ 5 + 2 * z - (μ ^ 2 + 4) / 2 * z ^ 4) *
      (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re
theorem bulkScalarEnergyDensityRegular_def (μ q kSq zc : ℝ) (ξ : HyperboloidalMode) (z : ℝ) :
    bulkScalarEnergyDensityRegular μ q kSq zc ξ z =
      (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re +
        (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq (ξ.χ z) +
        2 * (μ ^ 2 / 2 * z ^ 5 + 2 * z - (μ ^ 2 + 4) / 2 * z ^ 4) *
          (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re := by
  unfold bulkScalarEnergyDensityRegular; rfl

/-- **Integrated Bulk-to-Mode Energy Equality**:
for any $C^1([0, 1])$ mode profile $\xi = (\chi, \chi_z, \chi_t)$ with $\chi' = \chi_z$ on
$(0, 1)$, and $\mu^2 < 12$ along a Cauchy horizon root $z_c$, the 4D covariant energy density
$-\sqrt{-g}\,(T_\psi)^\tau{}_\tau$ agrees a.e. on $(0, 1)$ with `bulkScalarEnergyDensityRegular`,
is `IntervalIntegrable` on $[0, 1]$, and its integral over $[0, 1]$ equals
`scalarEnergy μ q (k1 ^ 2 + k2 ^ 2) (hyperboloidalHeightDeriv μ zc) ξ` via
`boundary_total_deriv_energy_eq_zero`. -/
theorem integral_bulkScalarEnergyDensity_planeWave {μ q k1 k2 zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (ξ : HyperboloidalMode) (hξ : ξ.ContinuousOnIcc)
    (hχ_dz : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) (x1 x2 : ℝ) :
    let f : ℝ → ℝ := fun z ↦ bulkScalarEnergyDensity μ q z (hyperboloidalBlackening μ z)
        (hyperboloidalHeightDeriv μ zc z)
        (((z ^ 2 : ℝ) : ℂ) * ξ.χ z *
          Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ)))
        (planeWaveGrad k1 k2 z (ξ.χ z) (ξ.χ_z z) (ξ.χ_t z)
          (Complex.exp (Complex.I * ((k1 * x1 + k2 * x2 : ℝ) : ℂ))))
    IntervalIntegrable f volume 0 1 ∧
      ∫ z in (0 : ℝ)..1, f z =
        scalarEnergy μ q (k1 ^ 2 + k2 ^ 2) (hyperboloidalHeightDeriv μ zc) ξ := by
  intro f
  obtain ⟨c1, c2, c3⟩ := (HyperboloidalMode.continuousOnIcc_iff ξ).mp hξ
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hint_E := continuousOn_energyInnerRegularIntegrand (ξ₁ := ξ) (ξ₂ := ξ)
    q (k1 ^ 2 + k2 ^ 2) hμ12 hzc c1 c2 c3 c1 c2 c3
  have hint_E_re : ContinuousOn
      (fun z ↦ (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hint_E
  let bdryTerm : ℝ → ℝ := fun z ↦
    (5 / 2 * μ ^ 2 * z ^ 4 + 2 - 2 * (μ ^ 2 + 4) * z ^ 3) * Complex.normSq (ξ.χ z) +
      2 * (μ ^ 2 / 2 * z ^ 5 + 2 * z - (μ ^ 2 + 4) / 2 * z ^ 4) *
        (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re
  have hint_bdry : ContinuousOn bdryTerm (Set.Icc 0 1) := by dsimp only [bdryTerm]; fun_prop
  have hreg_cont : ContinuousOn
      (bulkScalarEnergyDensityRegular μ q (k1 ^ 2 + k2 ^ 2) zc ξ) (Set.Icc 0 1) := by
    rw [show bulkScalarEnergyDensityRegular μ q (k1 ^ 2 + k2 ^ 2) zc ξ =
        fun z ↦ (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re + bdryTerm z from
      funext fun z ↦ by rw [bulkScalarEnergyDensityRegular_def]; dsimp only [bdryTerm]; ring]
    exact hint_E_re.add hint_bdry
  have hreg_int :
      IntervalIntegrable (bulkScalarEnergyDensityRegular μ q (k1 ^ 2 + k2 ^ 2) zc ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hreg_cont).intervalIntegrable
  have hpt : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      f z = bulkScalarEnergyDensityRegular μ q (k1 ^ 2 + k2 ^ 2) zc ξ z := fun z hz ↦ by
    dsimp only [f]
    rw [energyDensity_eq_regular_split hμ12 hroot hz.1 hz.2 ξ x1 x2,
      bulkScalarEnergyDensityRegular_def]
    linear_combination (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re * (2 * mul_pETilde_eq_poly μ z)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hreg_int.congr_uIoo fun z hz ↦
      (hpt z (Set.uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz)).symm
  refine ⟨hf_int, ?_⟩
  have hE_int : IntervalIntegrable
      (fun z ↦ (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hint_E_re).intervalIntegrable
  have hbdry_int : IntervalIntegrable bdryTerm volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hint_bdry).intervalIntegrable
  have hbdry_zero := boundary_total_deriv_energy_eq_zero (μ := μ) c1 c2 hχ_dz
  have hae_bdry : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) 1 →
      deriv (energyBoundaryTerm μ ξ.χ) z = bdryTerm z :=
    ae_mem_Ioo_of_uIoc.mono fun z hz hm ↦ by
      rw [(hasDerivAt_energyBoundaryTerm (μ := μ) (hχ_dz z (hz hm))).deriv]
      dsimp only [bdryTerm]
      linear_combination (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re * (2 * mul_pETilde_eq_poly μ z)
  rw [integral_congr_ae hae_bdry] at hbdry_zero
  have hsplit : ∫ z in (0 : ℝ)..1, bulkScalarEnergyDensityRegular μ q (k1 ^ 2 + k2 ^ 2) zc ξ z =
      (∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re) +
        ∫ z in (0 : ℝ)..1, bdryTerm z := by
    rw [← intervalIntegral.integral_add hE_int hbdry_int]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [bulkScalarEnergyDensityRegular_def]; dsimp only [bdryTerm]; ring
  have hint_c : IntervalIntegrable
      (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hint_E).intervalIntegrable
  have hre_int : (∫ z in (0 : ℝ)..1,
        energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re =
      ∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q (k1 ^ 2 + k2 ^ 2) zc ξ ξ z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
  rw [integral_congr_ae (ae_mem_Ioo_of_uIoc.mono fun z hz hm ↦ hpt z (hz hm)), hsplit,
    hbdry_zero, add_zero, ← hre_int, scalarEnergy_def, energyInner_eq_integral_regular hμ12 hroot]

end Papers.arxiv_2503_05871
