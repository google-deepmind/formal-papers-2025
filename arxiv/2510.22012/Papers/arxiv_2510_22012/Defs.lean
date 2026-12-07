module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Boldeanu, Mircea Neagu, "Lagrange
   and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease",
   arXiv:2510.22012, https://arxiv.org/abs/2510.22012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# COVID-19 Compartmental Vector Field, Smoothness, and Jacobian Matrix

Defines the 6-compartment COVID-19 autonomous dynamical system on `EuclideanSpace ℝ (Fin 6)`
with coordinates `(x 0, x 1, x 2, x 3, x 4, x 5) = (S, E, I_s, I_a, I_h, R)` and total population
`N(x) = ∑ i, x i`, establishes population conservation with the deceased compartment `D`, proves
`C^∞` smoothness on the open domain `{x | totalPop x ≠ 0}`, and computes the exact `6 × 6`
Jacobian matrix `FinslerGeometry.jacobianMatrix (covidVectorField p) x`.

## Main declarations

- `Papers.arxiv_2510_22012.CovidRates`: The 11 real epidemiological rate constants of the
  six-compartment COVID-19 system.
- `Papers.arxiv_2510_22012.IsEpidemiological`: Positivity and `0 < r ≤ 1` admissibility
  predicate for `CovidRates`.
- `Papers.arxiv_2510_22012.totalPop`, `Papers.arxiv_2510_22012.infectionForce`,
  `Papers.arxiv_2510_22012.deceasedRate`, `Papers.arxiv_2510_22012.covidVectorField`:
  Compartmental quantities and right-hand-side vector field `X : ℝ⁶ → ℝ⁶`.
- `Papers.arxiv_2510_22012.sum_covidVectorField_eq_neg_deceasedRate`,
  `Papers.arxiv_2510_22012.hasDerivAt_totalPop_add_deceased`: Population-balance identity.
- `Papers.arxiv_2510_22012.isOpen_totalPop_ne_zero`,
  `Papers.arxiv_2510_22012.contDiffAt_covidVectorField`,
  `Papers.arxiv_2510_22012.contDiffOn_covidVectorField`: Smoothness on `{x | totalPop x ≠ 0}`.
- `Papers.arxiv_2510_22012.covidJacobian`,
  `Papers.arxiv_2510_22012.jacobianMatrix_covidVectorField`,
  `Papers.arxiv_2510_22012.covidJacobian_mulVec_self`: Closed-form `6 × 6` Jacobian matrix,
  Fréchet-derivative verification, and Euler degree-1 homogeneity check.
- `Papers.arxiv_2510_22012.sampleCovidRates`, `Papers.arxiv_2510_22012.sampleState`,
  `Papers.arxiv_2510_22012.sampleDFE`: Concrete non-degenerate positive witnesses.

## Source correspondence

- `COVID_v2.tex` (`arXiv:2510.22012v1`):
  - Section 1, eq. `(1)` (L63–89): `CovidRates`, `IsEpidemiological`, `totalPop`, `infectionForce`,
    `deceasedRate`, `sum_covidVectorField_eq_neg_deceasedRate`.
  - Section 2, eqs. `(2)`–`(3)` (L96–115): `covidVectorField`.
  - Section 2, Jacobian `J` (L156–211): `covidJacobian`, `jacobianMatrix_covidVectorField`.
-/

public section

open Filter Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_22012

/-! ### 1. Epidemiological Rate Constants and Compartmental Vector Field -/

/-- The 11 real rate constants `(β_s, β_a, β_h, σ, r, φ_s, γ_s, γ_a, γ_h, δ_s, δ_h)` governing
the six-compartment COVID-19 dynamical system. -/
@[ext]
structure CovidRates where
  /-- Transmission rate `β_s` from symptomatically infectious individuals. -/
  betaS : ℝ
  /-- Transmission rate `β_a` from asymptomatically infectious individuals. -/
  betaA : ℝ
  /-- Transmission rate `β_h` from hospitalized individuals. -/
  betaH : ℝ
  /-- Progression rate `σ` out of the exposed compartment `E`. -/
  sigma : ℝ
  /-- Fraction `r` of exposed individuals progressing to asymptomatic infection `I_a`. -/
  asympFrac : ℝ
  /-- Hospitalization or isolation rate `φ_s` of symptomatically infectious individuals. -/
  phiS : ℝ
  /-- Recovery rate `γ_s` of symptomatically infectious individuals. -/
  gammaS : ℝ
  /-- Recovery rate `γ_a` of asymptomatically infectious individuals. -/
  gammaA : ℝ
  /-- Recovery rate `γ_h` of hospitalized individuals. -/
  gammaH : ℝ
  /-- Disease-induced death rate `δ_s` of symptomatically infectious individuals. -/
  deltaS : ℝ
  /-- Disease-induced death rate `δ_h` of hospitalized individuals. -/
  deltaH : ℝ

/-- Admissibility condition for epidemiologically realistic COVID-19 rates: all transmission,
progression, hospitalization, recovery, and mortality rates are strictly positive and
`0 < r ≤ 1`. -/
def IsEpidemiological (p : CovidRates) : Prop :=
  0 < p.betaS ∧ 0 < p.betaA ∧ 0 < p.betaH ∧ 0 < p.sigma ∧
    0 < p.asympFrac ∧ p.asympFrac ≤ 1 ∧
    0 < p.phiS ∧ 0 < p.gammaS ∧ 0 < p.gammaA ∧ 0 < p.gammaH ∧
    0 < p.deltaS ∧ 0 < p.deltaH

/-- Unfolding equality for `IsEpidemiological`. -/
theorem isEpidemiological_def (p : CovidRates) :
    IsEpidemiological p =
      (0 < p.betaS ∧ 0 < p.betaA ∧ 0 < p.betaH ∧ 0 < p.sigma ∧
        0 < p.asympFrac ∧ p.asympFrac ≤ 1 ∧
        0 < p.phiS ∧ 0 < p.gammaS ∧ 0 < p.gammaA ∧ 0 < p.gammaH ∧
        0 < p.deltaS ∧ 0 < p.deltaH) := by
  rfl

/-- Characterization of `IsEpidemiological`. -/
@[simp, grind =]
theorem isEpidemiological_iff (p : CovidRates) :
    IsEpidemiological p ↔
      0 < p.betaS ∧ 0 < p.betaA ∧ 0 < p.betaH ∧ 0 < p.sigma ∧
        0 < p.asympFrac ∧ p.asympFrac ≤ 1 ∧
        0 < p.phiS ∧ 0 < p.gammaS ∧ 0 < p.gammaA ∧ 0 < p.gammaH ∧
        0 < p.deltaS ∧ 0 < p.deltaH := by
  rfl

/-- Total living population `N(x) = S + E + I_s + I_a + I_h + R` of a compartment state
`x ∈ EuclideanSpace ℝ (Fin 6)`. -/
def totalPop (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ i : Fin 6, x i

/-- Definitional formula for `totalPop`. -/
theorem totalPop_def : totalPop = fun x : EuclideanSpace ℝ (Fin 6) ↦ ∑ i : Fin 6, x i := by
  rfl

/-- Evaluation of `totalPop` as the sum over `Fin 6`. -/
@[simp, grind =]
theorem totalPop_apply (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = ∑ i : Fin 6, x i := by
  rfl

/-- Six-term coordinate expansion of `totalPop`. -/
theorem totalPop_eq_add (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp only [totalPop_apply, Fin.sum_univ_six]

/-- Weighted infectious numerator `B(x) = β_s I_s + β_a I_a + β_h I_h`. -/
def infectionForce (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  p.betaS * x 2 + p.betaA * x 3 + p.betaH * x 4

/-- Definitional formula for `infectionForce`. -/
theorem infectionForce_def (p : CovidRates) :
    infectionForce p = fun x ↦ p.betaS * x 2 + p.betaA * x 3 + p.betaH * x 4 := by
  rfl

/-- Evaluation of `infectionForce`. -/
@[simp, grind =]
theorem infectionForce_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectionForce p x = p.betaS * x 2 + p.betaA * x 3 + p.betaH * x 4 := by
  rfl

/-- Rate of change `dD/dt = δ_s I_s + δ_h I_h` of the COVID-19 deceased compartment. -/
def deceasedRate (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  p.deltaS * x 2 + p.deltaH * x 4

/-- Definitional formula for `deceasedRate`. -/
theorem deceasedRate_def (p : CovidRates) :
    deceasedRate p = fun x ↦ p.deltaS * x 2 + p.deltaH * x 4 := by
  rfl

/-- Evaluation of `deceasedRate`. -/
@[simp, grind =]
theorem deceasedRate_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    deceasedRate p x = p.deltaS * x 2 + p.deltaH * x 4 := by
  rfl

/-- Right-hand-side vector field `X : ℝ⁶ → ℝ⁶` of the six-compartment COVID-19 dynamical system on
`EuclideanSpace ℝ (Fin 6)` with coordinates `(S, E, I_s, I_a, I_h, R)`. -/
noncomputable def covidVectorField (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![-(infectionForce p x / totalPop x) * x 0,
      infectionForce p x / totalPop x * x 0 - p.sigma * x 1,
      (1 - p.asympFrac) * p.sigma * x 1 - (p.phiS + p.gammaS + p.deltaS) * x 2,
      p.asympFrac * p.sigma * x 1 - p.gammaA * x 3,
      p.phiS * x 2 - (p.gammaH + p.deltaH) * x 4,
      p.gammaS * x 2 + p.gammaA * x 3 + p.gammaH * x 4]

/-- Definitional formula for `covidVectorField`. -/
theorem covidVectorField_def (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x =
      WithLp.toLp 2
        ![-(infectionForce p x / totalPop x) * x 0,
          infectionForce p x / totalPop x * x 0 - p.sigma * x 1,
          (1 - p.asympFrac) * p.sigma * x 1 - (p.phiS + p.gammaS + p.deltaS) * x 2,
          p.asympFrac * p.sigma * x 1 - p.gammaA * x 3,
          p.phiS * x 2 - (p.gammaH + p.deltaH) * x 4,
          p.gammaS * x 2 + p.gammaA * x 3 + p.gammaH * x 4] := by
  rfl

/-- First coordinate `X¹(x) = -(B(x) / N(x)) * S` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_zero (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 0 = -(infectionForce p x / totalPop x) * x 0 := by
  rfl

/-- Second coordinate `X²(x) = (B(x) / N(x)) * S - σ E` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_one (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 1 = infectionForce p x / totalPop x * x 0 - p.sigma * x 1 := by
  rfl

/-- Third coordinate `X³(x) = (1 - r) σ E - (φ_s + γ_s + δ_s) I_s` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_two (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 2 =
      (1 - p.asympFrac) * p.sigma * x 1 - (p.phiS + p.gammaS + p.deltaS) * x 2 := by
  rfl

/-- Fourth coordinate `X⁴(x) = r σ E - γ_a I_a` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_three (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 3 = p.asympFrac * p.sigma * x 1 - p.gammaA * x 3 := by
  rfl

/-- Fifth coordinate `X⁵(x) = φ_s I_s - (γ_h + δ_h) I_h` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_four (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 4 = p.phiS * x 2 - (p.gammaH + p.deltaH) * x 4 := by
  rfl

/-- Sixth coordinate `X⁶(x) = γ_s I_s + γ_a I_a + γ_h I_h` of `covidVectorField`. -/
@[simp, grind =]
theorem covidVectorField_five (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidVectorField p x 5 = p.gammaS * x 2 + p.gammaA * x 3 + p.gammaH * x 4 := by
  rfl

/-- Sum of the six compartment rates equals minus the deceased-compartment rate `-dD/dt`. -/
theorem sum_covidVectorField_eq_neg_deceasedRate (p : CovidRates)
    (x : EuclideanSpace ℝ (Fin 6)) :
    ∑ i : Fin 6, covidVectorField p x i = -deceasedRate p x := by
  simp only [Fin.sum_univ_six, covidVectorField_zero, covidVectorField_one, covidVectorField_two,
    covidVectorField_three, covidVectorField_four, covidVectorField_five, deceasedRate_apply]
  ring

/-- Along any solution `q` of `dq/dt = X(q)` paired with a deceased compartment `D` satisfying
`dD/dt = δ_s I_s + δ_h I_h`, the combined population `N(q(t)) + D(t)` has zero derivative. -/
theorem hasDerivAt_totalPop_add_deceased {p : CovidRates}
    {q : ℝ → EuclideanSpace ℝ (Fin 6)} {D : ℝ → ℝ} {t : ℝ}
    (hq : HasDerivAt q (covidVectorField p (q t)) t)
    (hD : HasDerivAt D (deceasedRate p (q t)) t) :
    HasDerivAt (fun s ↦ totalPop (q s) + D s) 0 t := by
  have hN : HasDerivAt (fun s ↦ totalPop (q s)) (-deceasedRate p (q t)) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 6, (EuclideanSpace.proj i : _ →L[ℝ] ℝ) (q s))
        (∑ i : Fin 6, (EuclideanSpace.proj i : _ →L[ℝ] ℝ) (covidVectorField p (q t))) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          t hq
    simpa only [totalPop_apply, PiLp.proj_apply,
      sum_covidVectorField_eq_neg_deceasedRate] using hsum
  simpa only [neg_add_cancel] using hN.fun_add hD

/-! ### 2. Smoothness on the Nonzero-Population Open Domain -/

private noncomputable def coordCLM (i : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  ∑ i : Fin 6, coordCLM i

private theorem totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 6)) :
    totalPopCLM x = totalPop x := by
  simp [totalPopCLM, coordCLM, totalPop_apply]

private noncomputable def infectionForceCLM (p : CovidRates) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  p.betaS • coordCLM 2 + p.betaA • coordCLM 3 + p.betaH • coordCLM 4

private theorem infectionForceCLM_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectionForceCLM p x = infectionForce p x := by
  simp [infectionForceCLM, coordCLM, infectionForce_apply]

/-- The domain `{x ∈ ℝ⁶ | N(x) ≠ 0}` of nonzero total population is open. -/
theorem isOpen_totalPop_ne_zero :
    IsOpen {x : EuclideanSpace ℝ (Fin 6) | totalPop x ≠ 0} := by
  have hcont : Continuous totalPop := by
    rw [show totalPop = fun x ↦ totalPopCLM x from funext fun x ↦ (totalPopCLM_apply x).symm]
    exact totalPopCLM.continuous
  exact isOpen_ne.preimage hcont

private theorem contDiffAt_infectionTerm (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun z ↦ infectionForce p z / totalPop z * z 0) x := by
  have hB : ContDiffAt ℝ n (infectionForce p) x := by
    rw [show infectionForce p = fun z ↦ infectionForceCLM p z from
      funext fun z ↦ (infectionForceCLM_apply p z).symm]
    exact (infectionForceCLM p).contDiff.contDiffAt
  have hNcd : ContDiffAt ℝ n totalPop x := by
    rw [show totalPop = fun z ↦ totalPopCLM z from funext fun z ↦ (totalPopCLM_apply z).symm]
    exact totalPopCLM.contDiff.contDiffAt
  have hS : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) x :=
    (coordCLM 0).contDiff.contDiffAt
  exact (hB.div hNcd hN).mul hS

/-- The COVID-19 vector field is `C^n` (in particular `C^∞`) at every state `x` with `N(x) ≠ 0`. -/
theorem contDiffAt_covidVectorField (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (covidVectorField p) x := by
  have heq : covidVectorField p = fun z ↦
      ∑ i : Fin 6, covidVectorField p z i • EuclideanSpace.single i (1 : ℝ) := by
    ext z k
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hcoord : ContDiffAt ℝ n (fun z ↦ covidVectorField p z i) x := by
    fin_cases i
    · exact (contDiffAt_infectionTerm p hN n).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [neg_mul])
    · exact (contDiffAt_infectionTerm p hN n).sub
        (contDiffAt_const.mul (coordCLM 1).contDiff.contDiffAt)
    · exact (contDiffAt_const.mul (coordCLM 1).contDiff.contDiffAt).sub
        (contDiffAt_const.mul (coordCLM 2).contDiff.contDiffAt)
    · exact (contDiffAt_const.mul (coordCLM 1).contDiff.contDiffAt).sub
        (contDiffAt_const.mul (coordCLM 3).contDiff.contDiffAt)
    · exact (contDiffAt_const.mul (coordCLM 2).contDiff.contDiffAt).sub
        (contDiffAt_const.mul (coordCLM 4).contDiff.contDiffAt)
    · exact ((contDiffAt_const.mul (coordCLM 2).contDiff.contDiffAt).add
        (contDiffAt_const.mul (coordCLM 3).contDiff.contDiffAt)).add
        (contDiffAt_const.mul (coordCLM 4).contDiff.contDiffAt)
  exact hcoord.smul contDiffAt_const

/-- The COVID-19 vector field is differentiable at every state `x` with `N(x) ≠ 0`. -/
theorem differentiableAt_covidVectorField (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) :
    DifferentiableAt ℝ (covidVectorField p) x :=
  (contDiffAt_covidVectorField p hN 1).differentiableAt one_ne_zero

/-- The COVID-19 vector field is `C^n` on the open domain `{x | totalPop x ≠ 0}`. -/
theorem contDiffOn_covidVectorField (p : CovidRates) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (covidVectorField p) {x | totalPop x ≠ 0} := fun _ hx ↦
  (contDiffAt_covidVectorField p hx n).contDiffWithinAt

/-! ### 3. Closed-Form `6 × 6` Jacobian Matrix -/

/-- Exact `6 × 6` Jacobian matrix `J(x) = (∂Xⁱ / ∂xʲ)(x)` of `covidVectorField p` on the open
domain `N(x) ≠ 0`, with the six corrected `+(B/N²)S` / `-(B/N²)S` signs in rows 1 and 2. -/
noncomputable def covidJacobian (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => infectionForce p x / totalPop x ^ 2 * x 0 - infectionForce p x / totalPop x
  | 0, 1 => infectionForce p x / totalPop x ^ 2 * x 0
  | 0, 2 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 3 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 4 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
  | 0, 5 => infectionForce p x / totalPop x ^ 2 * x 0
  | 1, 0 => -(infectionForce p x / totalPop x ^ 2) * x 0 + infectionForce p x / totalPop x
  | 1, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma
  | 1, 2 => (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
  | 1, 3 => (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
  | 1, 4 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
  | 1, 5 => -(infectionForce p x / totalPop x ^ 2) * x 0
  | 2, 1 => (1 - p.asympFrac) * p.sigma
  | 2, 2 => -(p.phiS + p.gammaS + p.deltaS)
  | 3, 1 => p.asympFrac * p.sigma
  | 3, 3 => -p.gammaA
  | 4, 2 => p.phiS
  | 4, 4 => -(p.gammaH + p.deltaH)
  | 5, 2 => p.gammaS
  | 5, 3 => p.gammaA
  | 5, 4 => p.gammaH
  | _, _ => 0

/-- Definitional formula for `covidJacobian`. -/
theorem covidJacobian_def (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    covidJacobian p x =
      Matrix.of fun i j ↦ match i, j with
      | 0, 0 => infectionForce p x / totalPop x ^ 2 * x 0 - infectionForce p x / totalPop x
      | 0, 1 => infectionForce p x / totalPop x ^ 2 * x 0
      | 0, 2 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 3 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 4 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 5 => infectionForce p x / totalPop x ^ 2 * x 0
      | 1, 0 => -(infectionForce p x / totalPop x ^ 2) * x 0 + infectionForce p x / totalPop x
      | 1, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma
      | 1, 2 => (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 3 => (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 4 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 5 => -(infectionForce p x / totalPop x ^ 2) * x 0
      | 2, 1 => (1 - p.asympFrac) * p.sigma
      | 2, 2 => -(p.phiS + p.gammaS + p.deltaS)
      | 3, 1 => p.asympFrac * p.sigma
      | 3, 3 => -p.gammaA
      | 4, 2 => p.phiS
      | 4, 4 => -(p.gammaH + p.deltaH)
      | 5, 2 => p.gammaS
      | 5, 3 => p.gammaA
      | 5, 4 => p.gammaH
      | _, _ => 0 := by
  rfl

/-- Entrywise evaluation of `covidJacobian`. -/
@[simp]
theorem covidJacobian_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) (i j : Fin 6) :
    covidJacobian p x i j = match i, j with
      | 0, 0 => infectionForce p x / totalPop x ^ 2 * x 0 - infectionForce p x / totalPop x
      | 0, 1 => infectionForce p x / totalPop x ^ 2 * x 0
      | 0, 2 => (-p.betaS * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 3 => (-p.betaA * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 4 => (-p.betaH * totalPop x + infectionForce p x) / totalPop x ^ 2 * x 0
      | 0, 5 => infectionForce p x / totalPop x ^ 2 * x 0
      | 1, 0 => -(infectionForce p x / totalPop x ^ 2) * x 0 + infectionForce p x / totalPop x
      | 1, 1 => -(infectionForce p x / totalPop x ^ 2) * x 0 - p.sigma
      | 1, 2 => (p.betaS * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 3 => (p.betaA * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 4 => (p.betaH * totalPop x - infectionForce p x) / totalPop x ^ 2 * x 0
      | 1, 5 => -(infectionForce p x / totalPop x ^ 2) * x 0
      | 2, 1 => (1 - p.asympFrac) * p.sigma
      | 2, 2 => -(p.phiS + p.gammaS + p.deltaS)
      | 3, 1 => p.asympFrac * p.sigma
      | 3, 3 => -p.gammaA
      | 4, 2 => p.phiS
      | 4, 4 => -(p.gammaH + p.deltaH)
      | 5, 2 => p.gammaS
      | 5, 3 => p.gammaA
      | 5, 4 => p.gammaH
      | _, _ => 0 := by
  rfl

private theorem partialDeriv_infectionTerm (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) (j : Fin 6) :
    FinslerGeometry.partialDeriv (fun z ↦ infectionForce p z / totalPop z * z 0) x j =
      ((infectionForceCLM p (EuclideanSpace.single j (1 : ℝ)) * totalPop x -
          infectionForce p x) / totalPop x ^ 2) * x 0 +
        (infectionForce p x / totalPop x) * (EuclideanSpace.single j (1 : ℝ) 0) := by
  have hB : HasFDerivAt (infectionForce p) (infectionForceCLM p) x := by
    rw [show infectionForce p = fun z ↦ infectionForceCLM p z from
      funext fun z ↦ (infectionForceCLM_apply p z).symm]
    exact (infectionForceCLM p).hasFDerivAt
  have hN' : HasFDerivAt totalPop totalPopCLM x := by
    rw [show totalPop = fun z ↦ totalPopCLM z from funext fun z ↦ (totalPopCLM_apply z).symm]
    exact totalPopCLM.hasFDerivAt
  have hS : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) (coordCLM 0) x :=
    (coordCLM 0).hasFDerivAt
  have hinv : HasFDerivAt (fun z ↦ (totalPop z)⁻¹) (-(totalPop x ^ 2)⁻¹ • totalPopCLM) x := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hN).comp_hasFDerivAt x hN'
  have hdiv : HasFDerivAt (fun z ↦ infectionForce p z / totalPop z)
      (infectionForce p x • (-(totalPop x ^ 2)⁻¹ • totalPopCLM) +
        (totalPop x)⁻¹ • infectionForceCLM p) x := by
    simpa only [div_eq_mul_inv] using hB.fun_mul hinv
  have hprod := hdiv.fun_mul hS
  rw [FinslerGeometry.partialDeriv_apply, hprod.fderiv]
  have hNsingle : totalPopCLM (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    rw [totalPopCLM_apply, totalPop_apply]
    simp [EuclideanSpace.single]
  simp only [add_apply, smul_apply, smul_eq_mul, hNsingle, coordCLM, PiLp.proj_apply]
  field_simp [hN]
  ring

/-- **Exact Jacobian Matrix of the COVID-19 Vector Field.** At every state `x` with
`totalPop x ≠ 0`, the Fréchet Jacobian `FinslerGeometry.jacobianMatrix (covidVectorField p) x`
coincides with `covidJacobian p x`. -/
theorem jacobianMatrix_covidVectorField (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) :
    FinslerGeometry.jacobianMatrix (covidVectorField p) x = covidJacobian p x := by
  have hdiff := differentiableAt_covidVectorField p hN
  have htermDiff : DifferentiableAt ℝ (fun z ↦ infectionForce p z / totalPop z * z 0) x :=
    (contDiffAt_infectionTerm p hN 1).differentiableAt one_ne_zero
  ext i j
  rw [FinslerGeometry.jacobianMatrix_eq_partialDeriv hdiff i j]
  fin_cases i
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 0) x j =
      covidJacobian p x 0 j
    have hfun : (fun z ↦ covidVectorField p z 0) =
        fun z ↦ -(infectionForce p z / totalPop z * z 0) := by
      ext z; simp only [covidVectorField_zero, neg_mul]
    rw [hfun, FinslerGeometry.partialDeriv_apply, htermDiff.hasFDerivAt.fun_neg.fderiv,
      neg_apply, ← FinslerGeometry.partialDeriv_apply, partialDeriv_infectionTerm p hN j]
    fin_cases j <;>
      simp [covidJacobian_apply, infectionForceCLM, coordCLM, EuclideanSpace.single] <;>
      field_simp [hN] <;> ring
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 1) x j =
      covidJacobian p x 1 j
    have hfun : (fun z ↦ covidVectorField p z 1) =
        fun z ↦ infectionForce p z / totalPop z * z 0 - p.sigma * coordCLM 1 z := by
      ext z; rfl
    have hsub := htermDiff.hasFDerivAt.fun_sub ((coordCLM 1).hasFDerivAt.const_mul p.sigma)
    rw [hfun, FinslerGeometry.partialDeriv_apply, hsub.fderiv, sub_apply,
      ← FinslerGeometry.partialDeriv_apply, partialDeriv_infectionTerm p hN j]
    fin_cases j <;>
      simp [covidJacobian_apply, infectionForceCLM, coordCLM, EuclideanSpace.single] <;>
      field_simp [hN] <;> ring
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 2) x j =
      covidJacobian p x 2 j
    have hfun : (fun z ↦ covidVectorField p z 2) =
        fun z ↦ (1 - p.asympFrac) * p.sigma * coordCLM 1 z -
          (p.phiS + p.gammaS + p.deltaS) * coordCLM 2 z := by
      ext z; rfl
    have hd := (((coordCLM 1).hasFDerivAt (x := x)).const_mul ((1 - p.asympFrac) * p.sigma)).fun_sub
      (((coordCLM 2).hasFDerivAt (x := x)).const_mul (p.phiS + p.gammaS + p.deltaS))
    rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    fin_cases j <;>
      simp [covidJacobian_apply, coordCLM, EuclideanSpace.single]
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 3) x j =
      covidJacobian p x 3 j
    have hfun : (fun z ↦ covidVectorField p z 3) =
        fun z ↦ p.asympFrac * p.sigma * coordCLM 1 z - p.gammaA * coordCLM 3 z := by
      ext z; rfl
    have hd := (((coordCLM 1).hasFDerivAt (x := x)).const_mul (p.asympFrac * p.sigma)).fun_sub
      (((coordCLM 3).hasFDerivAt (x := x)).const_mul p.gammaA)
    rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    fin_cases j <;>
      simp [covidJacobian_apply, coordCLM, EuclideanSpace.single]
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 4) x j =
      covidJacobian p x 4 j
    have hfun : (fun z ↦ covidVectorField p z 4) =
        fun z ↦ p.phiS * coordCLM 2 z - (p.gammaH + p.deltaH) * coordCLM 4 z := by
      ext z; rfl
    have hd := (((coordCLM 2).hasFDerivAt (x := x)).const_mul p.phiS).fun_sub
      (((coordCLM 4).hasFDerivAt (x := x)).const_mul (p.gammaH + p.deltaH))
    rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    fin_cases j <;>
      simp [covidJacobian_apply, coordCLM, EuclideanSpace.single]
  · change FinslerGeometry.partialDeriv (fun z ↦ covidVectorField p z 5) x j =
      covidJacobian p x 5 j
    have hfun : (fun z ↦ covidVectorField p z 5) =
        fun z ↦ p.gammaS * coordCLM 2 z + p.gammaA * coordCLM 3 z + p.gammaH * coordCLM 4 z := by
      ext z; rfl
    have hd := ((((coordCLM 2).hasFDerivAt (x := x)).const_mul p.gammaS).fun_add
      (((coordCLM 3).hasFDerivAt (x := x)).const_mul p.gammaA)).fun_add
      (((coordCLM 4).hasFDerivAt (x := x)).const_mul p.gammaH)
    rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    fin_cases j <;>
      simp [covidJacobian_apply, coordCLM, EuclideanSpace.single]

/-- Euler homogeneity check: `J(x) * x = X(x)` for every state `x` with `totalPop x ≠ 0`,
reflecting degree-1 positive homogeneity of the COVID-19 vector field. -/
theorem covidJacobian_mulVec_self (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hN : totalPop x ≠ 0) :
    (covidJacobian p x).mulVec x.ofLp = (covidVectorField p x).ofLp := by
  ext i
  have hN_eq : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = totalPop x := (totalPop_eq_add x).symm
  fin_cases i
  · change ∑ j : Fin 6, covidJacobian p x 0 j * x j = covidVectorField p x 0
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_zero, infectionForce_apply]
    field_simp [hN]
    linear_combination (p.betaS * x 2 + p.betaA * x 3 + p.betaH * x 4) * x 0 * hN_eq
  · change ∑ j : Fin 6, covidJacobian p x 1 j * x j = covidVectorField p x 1
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_one, infectionForce_apply]
    field_simp [hN]
    linear_combination -(p.betaS * x 2 + p.betaA * x 3 + p.betaH * x 4) * x 0 * hN_eq
  · change ∑ j : Fin 6, covidJacobian p x 2 j * x j = covidVectorField p x 2
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_two]
    ring
  · change ∑ j : Fin 6, covidJacobian p x 3 j * x j = covidVectorField p x 3
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_three]
    ring
  · change ∑ j : Fin 6, covidJacobian p x 4 j * x j = covidVectorField p x 4
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_four]
    ring
  · change ∑ j : Fin 6, covidJacobian p x 5 j * x j = covidVectorField p x 5
    simp only [Fin.sum_univ_six, covidJacobian_apply, covidVectorField_five]
    ring

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete epidemiologically admissible COVID-19 parameter choice with all 11 rates strictly
positive and `r = 1/2 ∈ (0, 1]`. -/
noncomputable def sampleCovidRates : CovidRates where
  betaS := 1 / 2
  betaA := 1 / 4
  betaH := 1 / 8
  sigma := 1 / 5
  asympFrac := 1 / 2
  phiS := 1 / 10
  gammaS := 1 / 14
  gammaA := 1 / 10
  gammaH := 1 / 14
  deltaS := 1 / 100
  deltaH := 1 / 50

/-- Evaluation of `sampleCovidRates.betaS`. -/
@[simp] theorem sampleCovidRates_betaS : sampleCovidRates.betaS = 1 / 2 := by rfl

/-- Evaluation of `sampleCovidRates.betaA`. -/
@[simp] theorem sampleCovidRates_betaA : sampleCovidRates.betaA = 1 / 4 := by rfl

/-- Evaluation of `sampleCovidRates.betaH`. -/
@[simp] theorem sampleCovidRates_betaH : sampleCovidRates.betaH = 1 / 8 := by rfl

/-- Evaluation of `sampleCovidRates.sigma`. -/
@[simp] theorem sampleCovidRates_sigma : sampleCovidRates.sigma = 1 / 5 := by rfl

/-- Evaluation of `sampleCovidRates.asympFrac`. -/
@[simp] theorem sampleCovidRates_asympFrac : sampleCovidRates.asympFrac = 1 / 2 := by rfl

/-- Evaluation of `sampleCovidRates.phiS`. -/
@[simp] theorem sampleCovidRates_phiS : sampleCovidRates.phiS = 1 / 10 := by rfl

/-- Evaluation of `sampleCovidRates.gammaS`. -/
@[simp] theorem sampleCovidRates_gammaS : sampleCovidRates.gammaS = 1 / 14 := by rfl

/-- Evaluation of `sampleCovidRates.gammaA`. -/
@[simp] theorem sampleCovidRates_gammaA : sampleCovidRates.gammaA = 1 / 10 := by rfl

/-- Evaluation of `sampleCovidRates.gammaH`. -/
@[simp] theorem sampleCovidRates_gammaH : sampleCovidRates.gammaH = 1 / 14 := by rfl

/-- Evaluation of `sampleCovidRates.deltaS`. -/
@[simp] theorem sampleCovidRates_deltaS : sampleCovidRates.deltaS = 1 / 100 := by rfl

/-- Evaluation of `sampleCovidRates.deltaH`. -/
@[simp] theorem sampleCovidRates_deltaH : sampleCovidRates.deltaH = 1 / 50 := by rfl

/-- `sampleCovidRates` satisfies all positivity and `0 < r ≤ 1` epidemiological constraints. -/
theorem isEpidemiological_sampleCovidRates : IsEpidemiological sampleCovidRates := by
  rw [isEpidemiological_iff]
  simp only [sampleCovidRates_betaS, sampleCovidRates_betaA, sampleCovidRates_betaH,
    sampleCovidRates_sigma, sampleCovidRates_asympFrac, sampleCovidRates_phiS,
    sampleCovidRates_gammaS, sampleCovidRates_gammaA, sampleCovidRates_gammaH,
    sampleCovidRates_deltaS, sampleCovidRates_deltaH]
  norm_num

/-- Concrete strictly positive 6-compartment state `(S, E, I_s, I_a, I_h, R) = (10, 2, 4, 2, 1, 1)`
with total population `N = 20`. -/
noncomputable def sampleState : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![10, 2, 4, 2, 1, 1]

/-- Definitional formula for `sampleState`. -/
theorem sampleState_def :
    sampleState = WithLp.toLp 2 ![(10 : ℝ), 2, 4, 2, 1, 1] := by
  rfl

/-- Coordinate evaluation of `sampleState`. -/
@[simp]
theorem sampleState_apply (i : Fin 6) :
    sampleState i = (![(10 : ℝ), 2, 4, 2, 1, 1] : Fin 6 → ℝ) i := by
  rfl

/-- Every compartment of `sampleState` is strictly positive. -/
theorem sampleState_pos (i : Fin 6) : 0 < sampleState i := by
  fin_cases i <;> simp [sampleState_apply]

/-- The total population of `sampleState` equals `20`. -/
theorem totalPop_sampleState : totalPop sampleState = 20 := by
  rw [totalPop_eq_add]
  simp only [sampleState_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The total population of `sampleState` is nonzero. -/
theorem totalPop_sampleState_ne_zero : totalPop sampleState ≠ 0 := by
  rw [totalPop_sampleState]
  norm_num

/-- Concrete disease-free equilibrium `(S, E, I_s, I_a, I_h, R) = (10, 0, 0, 0, 0, 5)` with
total population `N = 15`. -/
noncomputable def sampleDFE : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![10, 0, 0, 0, 0, 5]

/-- Definitional formula for `sampleDFE`. -/
theorem sampleDFE_def :
    sampleDFE = WithLp.toLp 2 ![(10 : ℝ), 0, 0, 0, 0, 5] := by
  rfl

/-- Coordinate evaluation of `sampleDFE`. -/
@[simp]
theorem sampleDFE_apply (i : Fin 6) :
    sampleDFE i = (![(10 : ℝ), 0, 0, 0, 0, 5] : Fin 6 → ℝ) i := by
  rfl

/-- The total population of `sampleDFE` equals `15`. -/
theorem totalPop_sampleDFE : totalPop sampleDFE = 15 := by
  rw [totalPop_eq_add]
  simp only [sampleDFE_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The total population of `sampleDFE` is nonzero. -/
theorem totalPop_sampleDFE_ne_zero : totalPop sampleDFE ≠ 0 := by
  rw [totalPop_sampleDFE]
  norm_num

/-- Every disease-free state `(S, 0, 0, 0, 0, R)` is an equilibrium of `covidVectorField p`. -/
theorem covidVectorField_eq_zero_of_diseaseFree (p : CovidRates) {x : EuclideanSpace ℝ (Fin 6)}
    (hE : x 1 = 0) (hIs : x 2 = 0) (hIa : x 3 = 0) (hIh : x 4 = 0) :
    covidVectorField p x = 0 := by
  ext i
  fin_cases i <;>
    simp [covidVectorField, infectionForce, hE, hIs, hIa, hIh]

/-- `sampleDFE` is an equilibrium of `covidVectorField p` for every choice of rates `p`. -/
theorem covidVectorField_sampleDFE (p : CovidRates) :
    covidVectorField p sampleDFE = 0 :=
  covidVectorField_eq_zero_of_diseaseFree p rfl rfl rfl rfl

end Papers.arxiv_2510_22012
