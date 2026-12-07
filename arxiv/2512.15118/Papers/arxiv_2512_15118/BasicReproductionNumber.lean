module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2512_15118.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Disease-Free Equilibrium, Next-Generation Matrix, and Basic Reproduction Number

Formalizes the disease-free equilibrium (DFE) of the deterministic and stochastic
$SEI_sI_aR$–$B$ cattle HPAI system, its genuine Fréchet linearization on the four infected
compartments $(E, I_s, I_a, B)$, the next-generation decomposition $\psi_{\mathrm{NGM}} = F V^{-1}$,
the exact complex spectrum and `spectralRadius ℂ` of $\psi_{\mathrm{NGM}}$, the discrepancy in the
printed formula for $\mathcal{R}_0$, and analytical monotonicity properties of $\mathcal{R}_0$ with
respect to model parameters under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_15118.dfeState`, `odeDrift_dfeState`, `eq_dfeState_iff`,
  `sdeDiff_dfeState_infected_eq_zero`: unique nonnegative disease-free equilibrium
  $(\Lambda/\mu, 0, 0, 0, 0, 0)$ and vanishing of infected stochastic diffusion channels.
* `Papers.arxiv_2512_15118.infectedDrift`, `newInfectionMatrix`, `transitionMatrix`,
  `dfeInfectedJacobian`, `hasFDerivAt_infectedDrift_dfeState`: genuine Fréchet derivative of the
  infected subsystem at the DFE matching $F - V$.
* `Papers.arxiv_2512_15118.transitionMatrixInv`, `transitionMatrix_mul_inv`,
  `ngmMatrix`, `ngmComplex`, `basicReprodNum`, `spectrum_ngmComplex`, `spectralRadius_ngmComplex`:
  explicit inverse $V^{-1}$, next-generation matrix $\psi_{\mathrm{NGM}} = F V^{-1}$, spectrum
  $\{0, \mathcal{R}_0\}$, and spectral radius $\rho(\psi_{\mathrm{NGM}}) = \mathcal{R}_0$.
* `Papers.arxiv_2512_15118.printedR0`, `printedR0_eq_basicReprodNum_of_unit_dfe`,
  `printedR0_baselineRates_ne_spectralRadius`: comparison with the printed display formula omitting
  $S^* = \Lambda/\mu$ and concrete counterexample on `baselineRates`.
* Parameter sensitivity theorems establishing increasing/decreasing dependence of `basicReprodNum`
  on transmission, progression, shedding, removal, mortality, and decay rates, together with the
  exact threshold condition for the symptomatic proportion $\nu$.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`):
  * Section 3.2.1 (`main.tex:378-391, 476`): `dfeState`, `odeDrift_dfeState`, `eq_dfeState_iff`,
    `sdeDiff_dfeState_infected_eq_zero`.
  * Section 3.2.2 (`main.tex:392-475`): `newInfectionMatrix`, `transitionMatrix`,
    `hasFDerivAt_infectedDrift_dfeState`, `transitionMatrixInv`, `ngmMatrix`, `basicReprodNum`,
    `spectrum_ngmComplex`, `spectralRadius_ngmComplex`, `printedR0`.
  * Section 4.1 (`main.tex:724-732`): parameter monotonicity of `basicReprodNum` and exact
    symptomatic-fraction (`nu`) decrease criterion.

## Formalization Notes

* Eq. (6) (`main.tex:438-448`) omits the disease-free susceptible population
  factor $S^* = \Lambda/\mu$ from the environmental term, writing $\beta_B / (K\varepsilon)$
  instead of $\beta_B (\Lambda/\mu) / (K\varepsilon)$ as required by $F_{0,3} = \beta_B S^* / K$
  (`main.tex:399`), $\mathcal{R}_0 = \rho(FV^{-1})$ (`main.tex:421`), the prose explanation
  $\beta_B S^*/(K\varepsilon)$ (`main.tex:475`), and the endemic threshold (`main.tex:608-610`).
  Verified by counterexample `printedR0_baselineRates_ne_spectralRadius`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Real Set Matrix
open scoped NNReal ENNReal

/-! ## Disease-Free Equilibrium -/

/-- Disease-free equilibrium state $\mathrm{DFE} = (\Lambda/\mu, 0, 0, 0, 0, 0)$. -/
def dfeState (p : EpidemiologicalRates) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![p.Lambda / p.mu, 0, 0, 0, 0, 0]

theorem dfeState_def (p : EpidemiologicalRates) :
    dfeState p = WithLp.toLp 2 ![p.Lambda / p.mu, 0, 0, 0, 0, 0] := by rfl

@[simp, grind =]
theorem dfeState_apply_S (p : EpidemiologicalRates) : dfeState p 0 = p.Lambda / p.mu := by rfl

@[simp, grind =]
theorem dfeState_apply_E (p : EpidemiologicalRates) : dfeState p 1 = 0 := by rfl

@[simp, grind =]
theorem dfeState_apply_Is (p : EpidemiologicalRates) : dfeState p 2 = 0 := by rfl

@[simp, grind =]
theorem dfeState_apply_Ia (p : EpidemiologicalRates) : dfeState p 3 = 0 := by rfl

@[simp, grind =]
theorem dfeState_apply_R (p : EpidemiologicalRates) : dfeState p 4 = 0 := by rfl

@[simp, grind =]
theorem dfeState_apply_B (p : EpidemiologicalRates) : dfeState p 5 = 0 := by rfl

/-- The disease-free equilibrium lies in the nonnegative orthant under `NonnegRates p`. -/
theorem dfeState_mem_nonnegOrthant {p : EpidemiologicalRates} (hp : NonnegRates p) :
    dfeState p ∈ ODE.nonnegOrthant (Fin 6) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro i; fin_cases i
  · exact div_nonneg hp.Lambda_nonneg hp.mu_nonneg
  all_goals simp

/-- Total cattle population at the disease-free equilibrium equals $\Lambda/\mu$. -/
theorem totalPop_dfeState (p : EpidemiologicalRates) :
    totalPop (dfeState p) = p.Lambda / p.mu := by
  simp [totalPop_apply, dfeState_apply_S p]

/-- Force of infection vanishes at the disease-free equilibrium. -/
theorem forceOfInfection_dfeState (p : EpidemiologicalRates) :
    forceOfInfection p (dfeState p) = 0 := by
  simp [forceOfInfection_apply, dfeState_apply_Is p, dfeState_apply_Ia p, dfeState_apply_B p]

/-- When $0 < \mu$, `dfeState p` is an equilibrium of the deterministic drift `odeDrift p`. -/
theorem odeDrift_dfeState {p : EpidemiologicalRates} (hmu : 0 < p.mu) :
    odeDrift p (dfeState p) = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, odeDrift_apply_S, forceOfInfection_dfeState, zero_mul, sub_zero,
      dfeState_apply_S, PiLp.zero_apply, sub_eq_zero]
    exact (mul_div_cancel₀ p.Lambda hmu.ne').symm
  all_goals simp

/-- Uniqueness of the disease-free equilibrium: `dfeState p` is the unique nonnegative steady state
with $E = I_s = I_a = B = 0$. -/
theorem eq_dfeState_iff {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu)
    (x : EuclideanSpace ℝ (Fin 6)) :
    (x ∈ ODE.nonnegOrthant (Fin 6) ∧ odeDrift p x = 0 ∧
      x idxE = 0 ∧ x idxIs = 0 ∧ x idxIa = 0 ∧ x idxB = 0) ↔ x = dfeState p := by
  constructor
  · rintro ⟨_, hdrift, hE, hIs, hIa, hB⟩
    have hfoi : forceOfInfection p x = 0 := by simp [forceOfInfection_apply, hIs, hIa, hB]
    have h0 : odeDrift p x 0 = 0 := by rw [hdrift]; rfl
    rw [odeDrift_apply_S, hfoi, zero_mul, sub_zero, sub_eq_zero] at h0
    have hS : x 0 = p.Lambda / p.mu := (eq_div_iff hmu.ne').mpr (by linarith)
    have h4 : odeDrift p x 4 = 0 := by rw [hdrift]; rfl
    rw [odeDrift_apply_R, hIs, hIa] at h4
    have hR : x 4 = 0 := (mul_eq_zero.mp (show p.mu * x 4 = 0 by linarith)).resolve_left hmu.ne'
    ext i; fin_cases i <;> simpa using ‹_›
  · rintro rfl
    exact ⟨dfeState_mem_nonnegOrthant hp, odeDrift_dfeState hmu, rfl, rfl, rfl, rfl⟩

/-- At the disease-free equilibrium, every stochastic diffusion component in $(E, I_s, I_a, R, B)$
vanishes across all five Brownian channels. -/
theorem sdeDiff_dfeState_infected_eq_zero (p : EpidemiologicalRates) (k : Fin 5) {i : Fin 6}
    (hi : i ∈ ({idxE, idxIs, idxIa, idxR, idxB} : Finset (Fin 6))) :
    sdeDiff p k (dfeState p) i = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [sdeDiff_apply, dfeState_apply_E p, dfeState_apply_Is p, dfeState_apply_Ia p,
      dfeState_apply_B p]

/-! ## Next-Generation Matrices and Genuine Fréchet Linearization at the DFE -/

/-- Projection of the six-compartment state onto the four infected compartments $(E, I_s, I_a, B)$
in `EuclideanSpace ℝ (Fin 4)`. -/
def infectedProj : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x idxE, x idxIs, x idxIa, x idxB]
     map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
     map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl } :
    EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap

@[simp, grind =]
theorem infectedProj_apply_zero (x : EuclideanSpace ℝ (Fin 6)) : infectedProj x 0 = x 1 := by rfl

@[simp, grind =]
theorem infectedProj_apply_one (x : EuclideanSpace ℝ (Fin 6)) : infectedProj x 1 = x 2 := by rfl

@[simp, grind =]
theorem infectedProj_apply_two (x : EuclideanSpace ℝ (Fin 6)) : infectedProj x 2 = x 3 := by rfl

@[simp, grind =]
theorem infectedProj_apply_three (x : EuclideanSpace ℝ (Fin 6)) : infectedProj x 3 = x 5 := by rfl

/-- Four-component infected drift $(dE/dt, dI_s/dt, dI_a/dt, dB/dt)$ on
`EuclideanSpace ℝ (Fin 4)`. -/
def infectedDrift (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![odeDrift p x idxE, odeDrift p x idxIs, odeDrift p x idxIa, odeDrift p x idxB]

theorem infectedDrift_def (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectedDrift p x = WithLp.toLp 2
      ![odeDrift p x idxE, odeDrift p x idxIs, odeDrift p x idxIa, odeDrift p x idxB] := by rfl

@[simp, grind =]
theorem infectedDrift_apply_zero (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectedDrift p x 0 = odeDrift p x 1 := by rfl

@[simp, grind =]
theorem infectedDrift_apply_one (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectedDrift p x 1 = odeDrift p x 2 := by rfl

@[simp, grind =]
theorem infectedDrift_apply_two (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectedDrift p x 2 = odeDrift p x 3 := by rfl

@[simp, grind =]
theorem infectedDrift_apply_three (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectedDrift p x 3 = odeDrift p x 5 := by rfl

/-- Linearized new-infection matrix $F$ at the disease-free equilibrium ordered by
$(E, I_s, I_a, B)$, with $S^* = \Lambda/\mu$. -/
def newInfectionMatrix (p : EpidemiologicalRates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 1 => p.betaS
    | 0, 2 => p.betaA
    | 0, 3 => p.betaB * (p.Lambda / p.mu) / p.K
    | _, _ => 0

theorem newInfectionMatrix_def :
    newInfectionMatrix = fun p ↦ Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 1 => p.betaS
      | 0, 2 => p.betaA
      | 0, 3 => p.betaB * (p.Lambda / p.mu) / p.K
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem newInfectionMatrix_apply (p : EpidemiologicalRates) (i j : Fin 4) :
    newInfectionMatrix p i j =
      match i.1, j.1 with
      | 0, 1 => p.betaS
      | 0, 2 => p.betaA
      | 0, 3 => p.betaB * (p.Lambda / p.mu) / p.K
      | _, _ => 0 := by rfl

/-- Infected-compartment transition matrix $V$ ordered by $(E, I_s, I_a, B)$. -/
def transitionMatrix (p : EpidemiologicalRates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => p.sigma + p.mu
    | 1, 0 => -p.nu * p.sigma
    | 1, 1 => p.mu + p.d + p.gamma
    | 2, 0 => (p.nu - 1) * p.sigma
    | 2, 2 => p.mu + p.d + p.delta
    | 3, 1 => -p.omegaS
    | 3, 2 => -p.omegaA
    | 3, 3 => p.epsilon
    | _, _ => 0

theorem transitionMatrix_def :
    transitionMatrix = fun p ↦ Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => p.sigma + p.mu
      | 1, 0 => -p.nu * p.sigma
      | 1, 1 => p.mu + p.d + p.gamma
      | 2, 0 => (p.nu - 1) * p.sigma
      | 2, 2 => p.mu + p.d + p.delta
      | 3, 1 => -p.omegaS
      | 3, 2 => -p.omegaA
      | 3, 3 => p.epsilon
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem transitionMatrix_apply (p : EpidemiologicalRates) (i j : Fin 4) :
    transitionMatrix p i j =
      match i.1, j.1 with
      | 0, 0 => p.sigma + p.mu
      | 1, 0 => -p.nu * p.sigma
      | 1, 1 => p.mu + p.d + p.gamma
      | 2, 0 => (p.nu - 1) * p.sigma
      | 2, 2 => p.mu + p.d + p.delta
      | 3, 1 => -p.omegaS
      | 3, 2 => -p.omegaA
      | 3, 3 => p.epsilon
      | _, _ => 0 := by rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 6)` representing the Jacobian of
`infectedDrift p` at `dfeState p`: it vanishes on $(S, R)$ perturbations and acts on
$(E, I_s, I_a, B)$ via `newInfectionMatrix p - transitionMatrix p`. -/
def dfeInfectedJacobian (p : EpidemiologicalRates) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Matrix.toEuclideanLin (newInfectionMatrix p - transitionMatrix p)).toContinuousLinearMap.comp
    infectedProj

theorem dfeInfectedJacobian_def (p : EpidemiologicalRates) :
    dfeInfectedJacobian p =
      (Matrix.toEuclideanLin (newInfectionMatrix p - transitionMatrix p)).toContinuousLinearMap.comp
        infectedProj := by rfl

/-- `dfeInfectedJacobian p` acts on $(E, I_s, I_a, B)$ by matrix-vector multiplication with
$F - V$. -/
theorem dfeInfectedJacobian_ofLp (p : EpidemiologicalRates) (h : EuclideanSpace ℝ (Fin 6)) :
    (dfeInfectedJacobian p h).ofLp =
      (newInfectionMatrix p - transitionMatrix p) *ᵥ (infectedProj h).ofLp := by rfl

/-- `dfeInfectedJacobian p` vanishes on perturbations supported solely on $(S, R)$. -/
theorem dfeInfectedJacobian_eq_zero_of_infected_eq_zero (p : EpidemiologicalRates)
    {h : EuclideanSpace ℝ (Fin 6)} (hE : h idxE = 0) (hIs : h idxIs = 0) (hIa : h idxIa = 0)
    (hB : h idxB = 0) : dfeInfectedJacobian p h = 0 := by
  have hproj : infectedProj h = 0 := by ext k; fin_cases k <;> simp [hE, hIs, hIa, hB]
  rw [dfeInfectedJacobian_def, ContinuousLinearMap.comp_apply, hproj, map_zero]

/-- Genuine Fréchet derivative of `infectedDrift p` at `dfeState p`: when $\Lambda > 0$, $\mu > 0$,
and $K > 0$, the linearization at the DFE is `dfeInfectedJacobian p`. -/
theorem hasFDerivAt_infectedDrift_dfeState {p : EpidemiologicalRates}
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) :
    HasFDerivAt (infectedDrift p) (dfeInfectedJacobian p) (dfeState p) := by
  set x0 := dfeState p
  have hS0 : 0 < p.Lambda / p.mu := div_pos hLambda hmu
  have hN0 : totalPop x0 ≠ 0 := by simpa [x0] using hS0.ne'
  have hK0 : p.K + x0 5 ≠ 0 := by simpa [x0] using hK.ne'
  let proj (i : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj (i : Fin 6) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) (proj i) x0 :=
    (proj i).hasFDerivAt
  have htot : HasFDerivAt totalPop (proj 0 + proj 1 + proj 2 + proj 3 + proj 4) x0 := by
    have heq : totalPop = fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0 + x 1 + x 2 + x 3 + x 4 := by
      ext x; exact totalPop_apply x
    rw [heq]
    exact ((((hproj 0).add (hproj 1)).add (hproj 2)).add (hproj 3)).add (hproj 4)
  have hdivN : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0 / totalPop x) x0 := by
    simp only [div_eq_mul_inv]
    exact (hproj 0).differentiableAt.mul
      ((hasDerivAt_inv hN0).comp_hasFDerivAt x0 htot).differentiableAt
  have hdivK : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0 / (p.K + x 5)) x0 := by
    simp only [div_eq_mul_inv]
    exact (hproj 0).differentiableAt.mul
      ((hasDerivAt_inv hK0).comp_hasFDerivAt x0
        ((hasFDerivAt_const p.K x0).add (hproj 5))).differentiableAt
  have htermS : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ p.betaS * (x 2 / totalPop x) * x 0)
      (p.betaS • proj 2) x0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 6) ↦ p.betaS * (x 2 / totalPop x) * x 0) =
        fun x ↦ (p.betaS * x 2) * (x 0 / totalPop x) := by ext x; ring
    rw [heq]
    convert ((hproj 2).const_mul p.betaS).mul hdivN.hasFDerivAt using 1
    ext h; simp [x0, proj, div_self hS0.ne']
  have htermA : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ p.betaA * (x 3 / totalPop x) * x 0)
      (p.betaA • proj 3) x0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 6) ↦ p.betaA * (x 3 / totalPop x) * x 0) =
        fun x ↦ (p.betaA * x 3) * (x 0 / totalPop x) := by ext x; ring
    rw [heq]
    convert ((hproj 3).const_mul p.betaA).mul hdivN.hasFDerivAt using 1
    ext h; simp [x0, proj, div_self hS0.ne']
  have htermB : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦
      p.betaB * (x 5 / (p.K + x 5)) * x 0)
      ((p.betaB * (p.Lambda / p.mu) / p.K) • proj 5) x0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 6) ↦ p.betaB * (x 5 / (p.K + x 5)) * x 0) =
        fun x ↦ (p.betaB * x 5) * (x 0 / (p.K + x 5)) := by ext x; ring
    rw [heq]
    convert ((hproj 5).const_mul p.betaB).mul hdivK.hasFDerivAt using 1
    ext h; simp [x0, proj]; ring
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  have hpi : HasFDerivAt (fun x (k : Fin 4) ↦ infectedDrift p x k)
      (ContinuousLinearMap.pi fun k : Fin 4 ↦
        (EuclideanSpace.proj k).comp (dfeInfectedJacobian p)) x0 := by
    rw [hasFDerivAt_pi]
    intro k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have heq : (fun x ↦ infectedDrift p x 0) = fun x : EuclideanSpace ℝ (Fin 6) ↦
          p.betaS * (x 2 / totalPop x) * x 0 + p.betaA * (x 3 / totalPop x) * x 0 +
            p.betaB * (x 5 / (p.K + x 5)) * x 0 - p.sigma * x 1 - p.mu * x 1 := by
        ext x; simp only [infectedDrift_apply_zero, odeDrift_apply_E, forceOfInfection_apply]; ring
      rw [heq]
      convert (((htermS.add htermA).add htermB).sub ((hproj 1).const_mul p.sigma)).sub
        ((hproj 1).const_mul p.mu) using 1
      ext h
      simp [dfeInfectedJacobian_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four, proj]; ring
    · have heq : (fun x ↦ infectedDrift p x 1) = fun x : EuclideanSpace ℝ (Fin 6) ↦
          (p.nu * p.sigma) * x 1 - (p.mu + p.d + p.gamma) * x 2 := by
        ext x; simp [odeDrift_apply_Is]
      rw [heq]
      convert ((hproj 1).const_mul (p.nu * p.sigma)).sub
        ((hproj 2).const_mul (p.mu + p.d + p.gamma)) using 1
      ext h
      simp [dfeInfectedJacobian_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four, proj]; ring
    · have heq : (fun x ↦ infectedDrift p x 2) = fun x : EuclideanSpace ℝ (Fin 6) ↦
          ((1 - p.nu) * p.sigma) * x 1 - (p.mu + p.d + p.delta) * x 3 := by
        ext x; simp [odeDrift_apply_Ia]
      rw [heq]
      convert ((hproj 1).const_mul ((1 - p.nu) * p.sigma)).sub
        ((hproj 3).const_mul (p.mu + p.d + p.delta)) using 1
      ext h
      simp [dfeInfectedJacobian_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four, proj]; ring
    · have heq : (fun x ↦ infectedDrift p x 3) = fun x : EuclideanSpace ℝ (Fin 6) ↦
          p.omegaS * x 2 + p.omegaA * x 3 - p.epsilon * x 5 := by ext x; simp [odeDrift_apply_B]
      rw [heq]
      convert (((hproj 2).const_mul p.omegaS).add ((hproj 3).const_mul p.omegaA)).sub
        ((hproj 5).const_mul p.epsilon) using 1
      ext h
      simp [dfeInfectedJacobian_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four, proj]; ring
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x0 hpi

/-- Explicit inverse $V^{-1}$ of the transition matrix `transitionMatrix p`. -/
def transitionMatrixInv (p : EpidemiologicalRates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 1 / (p.sigma + p.mu)
    | 1, 0 => p.nu * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.gamma))
    | 1, 1 => 1 / (p.mu + p.d + p.gamma)
    | 2, 0 => (1 - p.nu) * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.delta))
    | 2, 2 => 1 / (p.mu + p.d + p.delta)
    | 3, 0 => p.nu * p.sigma * p.omegaS /
                (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.gamma)) +
              (1 - p.nu) * p.sigma * p.omegaA /
                (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.delta))
    | 3, 1 => p.omegaS / (p.epsilon * (p.mu + p.d + p.gamma))
    | 3, 2 => p.omegaA / (p.epsilon * (p.mu + p.d + p.delta))
    | 3, 3 => 1 / p.epsilon
    | _, _ => 0

theorem transitionMatrixInv_def :
    transitionMatrixInv = fun p ↦ Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => 1 / (p.sigma + p.mu)
      | 1, 0 => p.nu * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.gamma))
      | 1, 1 => 1 / (p.mu + p.d + p.gamma)
      | 2, 0 => (1 - p.nu) * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.delta))
      | 2, 2 => 1 / (p.mu + p.d + p.delta)
      | 3, 0 => p.nu * p.sigma * p.omegaS /
                  (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.gamma)) +
                (1 - p.nu) * p.sigma * p.omegaA /
                  (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.delta))
      | 3, 1 => p.omegaS / (p.epsilon * (p.mu + p.d + p.gamma))
      | 3, 2 => p.omegaA / (p.epsilon * (p.mu + p.d + p.delta))
      | 3, 3 => 1 / p.epsilon
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem transitionMatrixInv_apply (p : EpidemiologicalRates) (i j : Fin 4) :
    transitionMatrixInv p i j =
      match i.1, j.1 with
      | 0, 0 => 1 / (p.sigma + p.mu)
      | 1, 0 => p.nu * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.gamma))
      | 1, 1 => 1 / (p.mu + p.d + p.gamma)
      | 2, 0 => (1 - p.nu) * p.sigma / ((p.sigma + p.mu) * (p.mu + p.d + p.delta))
      | 2, 2 => 1 / (p.mu + p.d + p.delta)
      | 3, 0 => p.nu * p.sigma * p.omegaS /
                  (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.gamma)) +
                (1 - p.nu) * p.sigma * p.omegaA /
                  (p.epsilon * (p.sigma + p.mu) * (p.mu + p.d + p.delta))
      | 3, 1 => p.omegaS / (p.epsilon * (p.mu + p.d + p.gamma))
      | 3, 2 => p.omegaA / (p.epsilon * (p.mu + p.d + p.delta))
      | 3, 3 => 1 / p.epsilon
      | _, _ => 0 := by rfl

/-- Right inverse identity $V V^{-1} = I_4$ when $\mu > 0$ and $\varepsilon > 0$. -/
theorem transitionMatrix_mul_inv {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) :
    transitionMatrix p * transitionMatrixInv p = 1 := by
  have hsm := (hp.sigma_add_mu_pos hmu).ne'
  have hIs := (hp.exitIs_pos hmu).ne'
  have hIa := (hp.exitIa_pos hmu).ne'
  have he := heps.ne'
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Left inverse identity $V^{-1} V = I_4$ when $\mu > 0$ and $\varepsilon > 0$. -/
theorem inv_mul_transitionMatrix {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) :
    transitionMatrixInv p * transitionMatrix p = 1 := by
  have hsm := (hp.sigma_add_mu_pos hmu).ne'
  have hIs := (hp.exitIs_pos hmu).ne'
  have hIa := (hp.exitIa_pos hmu).ne'
  have he := heps.ne'
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Agreement of `transitionMatrixInv p` with Mathlib's nonsingular inverse
`(transitionMatrix p)⁻¹`. -/
theorem transitionMatrix_inv_eq {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) :
    (transitionMatrix p)⁻¹ = transitionMatrixInv p :=
  Matrix.inv_eq_right_inv (transitionMatrix_mul_inv hp hmu heps)

/-- Next-generation matrix $\psi_{\mathrm{NGM}} = F V^{-1}$ on `Fin 4`. -/
def ngmMatrix (p : EpidemiologicalRates) : Matrix (Fin 4) (Fin 4) ℝ :=
  newInfectionMatrix p * transitionMatrixInv p

theorem ngmMatrix_def (p : EpidemiologicalRates) :
    ngmMatrix p = newInfectionMatrix p * transitionMatrixInv p := by rfl

theorem ngmMatrix_eq_mul_inv {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) :
    ngmMatrix p = newInfectionMatrix p * (transitionMatrix p)⁻¹ := by
  rw [ngmMatrix_def, transitionMatrix_inv_eq hp hmu heps]

/-! ## Basic Reproduction Number, Exact Complex Spectrum, and `eqn:R0` Discrepancy -/

/-- True basic reproduction number $\mathcal{R}_0 = \rho(F V^{-1})$ retaining the disease-free
susceptible population $S^* = \Lambda/\mu$ in the environmental transmission pathway. -/
def basicReprodNum (p : EpidemiologicalRates) : ℝ :=
  (p.sigma / (p.sigma + p.mu)) *
    (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
      (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
      (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
        (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta)))

theorem basicReprodNum_def :
    basicReprodNum = fun p ↦
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
          (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
            (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
              (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta))) := by rfl

@[simp, grind =]
theorem basicReprodNum_apply (p : EpidemiologicalRates) :
    basicReprodNum p =
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
          (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
            (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
              (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta))) := by rfl

/-- Nonnegativity of `basicReprodNum p` under `NonnegRates p`. -/
theorem basicReprodNum_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) :
    0 ≤ basicReprodNum p := by
  have := hp.Lambda_nonneg; have := hp.mu_nonneg; have := hp.betaS_nonneg
  have := hp.betaA_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
  have := hp.sigma_nonneg; have := hp.nu_nonneg; have := hp.one_sub_nu_nonneg
  have := hp.gamma_nonneg; have := hp.delta_nonneg; have := hp.d_nonneg
  have := hp.omegaS_nonneg; have := hp.omegaA_nonneg; have := hp.epsilon_nonneg
  rw [basicReprodNum_apply]; positivity

/-- The $(0, 0)$ entry of `ngmMatrix p` equals `basicReprodNum p`. -/
theorem ngmMatrix_zero_zero (p : EpidemiologicalRates) :
    ngmMatrix p 0 0 = basicReprodNum p := by
  rw [ngmMatrix_def, Matrix.mul_apply, Fin.sum_univ_four, basicReprodNum_apply]
  dsimp [newInfectionMatrix, transitionMatrixInv]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Rows $1, 2, 3$ of `ngmMatrix p` vanish identically. -/
theorem ngmMatrix_apply_of_ne_zero (p : EpidemiologicalRates) {i : Fin 4} (hi : i ≠ 0)
    (j : Fin 4) : ngmMatrix p i j = 0 := by
  rw [ngmMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> [exact (hi rfl).elim; simp; simp; simp]

/-- Complexification of the next-generation matrix for spectral analysis over `ℂ`. -/
def ngmComplex (p : EpidemiologicalRates) : Matrix (Fin 4) (Fin 4) ℂ :=
  (ngmMatrix p).map Complex.ofReal

theorem ngmComplex_def (p : EpidemiologicalRates) :
    ngmComplex p = (ngmMatrix p).map Complex.ofReal := by rfl

@[simp, grind =]
theorem ngmComplex_apply (p : EpidemiologicalRates) (i j : Fin 4) :
    ngmComplex p i j = (ngmMatrix p i j : ℂ) := by rfl

private lemma ngmComplex_mul_self (p : EpidemiologicalRates) :
    ngmComplex p * ngmComplex p = (ngmComplex p 0 0) • ngmComplex p := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi
    simp [ngmMatrix_apply_of_ne_zero p (by decide : (1 : Fin 4) ≠ 0),
      ngmMatrix_apply_of_ne_zero p (by decide : (2 : Fin 4) ≠ 0),
      ngmMatrix_apply_of_ne_zero p (by decide : (3 : Fin 4) ≠ 0)]
  · simp [ngmMatrix_apply_of_ne_zero p hi]

/-- Exact complex spectrum of `ngmComplex p`: its eigenvalues are $0$ and `basicReprodNum p`. -/
theorem spectrum_ngmComplex (p : EpidemiologicalRates) :
    spectrum ℂ (ngmComplex p) = {0, (basicReprodNum p : ℂ)} := by
  set M := ngmComplex p
  set c : ℂ := (basicReprodNum p : ℂ)
  have hc0 : M 0 0 = c := by simp [M, c, ngmMatrix_zero_zero]
  have hM2 : M * M = c • M := by rw [← hc0]; exact ngmComplex_mul_self p
  have hzero_mem : (0 : ℂ) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, map_zero, zero_sub, isUnit_iff_exists_inv]
    rintro ⟨U, hU⟩
    have h11 := congr_fun (congr_fun hU 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h11
    have hrow (k : Fin 4) : (-M) 1 k = 0 := by
      simp [M, ngmMatrix_apply_of_ne_zero p (by decide : (1 : Fin 4) ≠ 0)]
    simp [hrow] at h11
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne
    push Not at hne
    rcases hne with ⟨hz0, hzc⟩
    have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
    let Q : Matrix (Fin 4) (Fin 4) ℂ := z⁻¹ • 1 + (z * (z - c))⁻¹ • M
    have hright : (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z - M) * Q = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp only [Q]
      rw [sub_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hM2, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      field_simp
      ring
    have hleft : Q * (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z - M) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp only [Q]
      rw [add_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hM2, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      field_simp
      ring
    exact hz ⟨⟨_, Q, hright, hleft⟩, rfl⟩
  · rintro (rfl | rfl)
    · exact hzero_mem
    · by_cases hc : c = 0
      · simpa [hc] using hzero_mem
      · rw [spectrum.mem_iff]
        rintro ⟨u, hu_eq⟩
        have hann : (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) c - M) * M = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hM2, sub_self]
        have hM_zero : M = 0 := by
          calc M = 1 * M := (one_mul M).symm
            _ = (↑u⁻¹ * (u : Matrix (Fin 4) (Fin 4) ℂ)) * M := by rw [Units.inv_mul]
            _ = ↑u⁻¹ * ((algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) c - M) * M) := by
                rw [hu_eq, Matrix.mul_assoc]
            _ = 0 := by rw [hann, mul_zero]
        exact hc (by rw [← hc0, hM_zero]; rfl)

/-- Exact spectral radius identity $\rho(\psi_{\mathrm{NGM}}) = \mathcal{R}_0$ in `ℝ≥0∞` and `ℝ`. -/
theorem spectralRadius_ngmComplex {p : EpidemiologicalRates} (hp : NonnegRates p) :
    spectralRadius ℂ (ngmComplex p) = ENNReal.ofReal (basicReprodNum p) ∧
      (spectralRadius ℂ (ngmComplex p)).toReal = basicReprodNum p := by
  have hr_nn : 0 ≤ basicReprodNum p := basicReprodNum_nonneg hp
  have hsr : spectralRadius ℂ (ngmComplex p) = ENNReal.ofReal (basicReprodNum p) := by
    rw [spectralRadius_eq_of_unital, spectrum_ngmComplex, iSup_insert, iSup_singleton]
    simp only [nnNorm_zero, ENNReal.coe_zero, zero_sup, Complex.nnNorm_real,
      Real.nnNorm_of_nonneg hr_nn]
    congr 1; ext; exact (Real.coe_toNNReal _ hr_nn).symm
  exact ⟨hsr, by rw [hsr, ENNReal.toReal_ofReal hr_nn]⟩

/-- Displayed reproduction expression omitting the disease-free susceptible factor
$S^* = \Lambda/\mu$ in the environmental transmission pathway. -/
def printedR0 (p : EpidemiologicalRates) : ℝ :=
  (p.sigma / (p.sigma + p.mu)) *
    (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
      (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
      (p.betaB / (p.K * p.epsilon)) *
        (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta)))

theorem printedR0_def :
    printedR0 = fun p ↦
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
          (p.betaB / (p.K * p.epsilon)) *
            (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
              (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta))) := by rfl

@[simp, grind =]
theorem printedR0_apply (p : EpidemiologicalRates) :
    printedR0 p =
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * p.betaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
          (p.betaB / (p.K * p.epsilon)) *
            (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
              (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta))) := by rfl

/-- `printedR0 p` agrees with `basicReprodNum p` when $S^* = \Lambda/\mu = 1$. -/
theorem printedR0_eq_basicReprodNum_of_unit_dfe {p : EpidemiologicalRates}
    (hunit : p.Lambda / p.mu = 1) : printedR0 p = basicReprodNum p := by
  rw [printedR0_apply, basicReprodNum_apply, hunit, mul_one]

/-- Concrete counterexample on `baselineRates` (`S^* = 3000`): `printedR0` disagrees with
`(spectralRadius ℂ (ngmComplex baselineRates)).toReal`. -/
theorem printedR0_baselineRates_ne_spectralRadius :
    printedR0 baselineRates ≠ (spectralRadius ℂ (ngmComplex baselineRates)).toReal := by
  rw [(spectralRadius_ngmComplex nonnegRates_baselineRates).2]
  simp only [printedR0_apply, basicReprodNum_apply, baselineRates_Lambda, baselineRates_mu,
    baselineRates_betaS, baselineRates_betaA, baselineRates_betaB, baselineRates_K,
    baselineRates_sigma, baselineRates_nu, baselineRates_gamma, baselineRates_delta,
    baselineRates_d, baselineRates_omegaS, baselineRates_omegaA, baselineRates_epsilon]
  norm_num

/-- On `baselineRates`, the true basic reproduction number satisfies $\mathcal{R}_0 < 1$. -/
theorem basicReprodNum_baselineRates_lt_one : basicReprodNum baselineRates < 1 := by
  simp only [basicReprodNum_apply, baselineRates_Lambda, baselineRates_mu, baselineRates_betaS,
    baselineRates_betaA, baselineRates_betaB, baselineRates_K, baselineRates_sigma,
    baselineRates_nu, baselineRates_gamma, baselineRates_delta, baselineRates_d,
    baselineRates_omegaS, baselineRates_omegaA, baselineRates_epsilon]
  norm_num

/-- On `endemicRates`, the true basic reproduction number satisfies $1 < \mathcal{R}_0$. -/
theorem one_lt_basicReprodNum_endemicRates : 1 < basicReprodNum endemicRates := by
  simp only [basicReprodNum_apply, endemicRates_Lambda, endemicRates_mu, endemicRates_betaS,
    endemicRates_betaA, endemicRates_betaB, endemicRates_K, endemicRates_sigma, endemicRates_nu,
    endemicRates_gamma, endemicRates_delta, endemicRates_d, endemicRates_omegaS,
    endemicRates_omegaA, endemicRates_epsilon]
  norm_num

/-! ## Parameter Sensitivity and Monotonicity of $\mathcal{R}_0$ -/

private lemma convex_pos_of_pos {ν a b : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < ν * a + (1 - ν) * b := by
  rcases lt_or_ge ν (1 / 2) with hlt | hge
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 ha.le) (mul_pos (by linarith) hb)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg (sub_nonneg.mpr h1) hb.le)

private lemma sheddingFactor_pos {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu)
    (hsig : 0 < p.sigma) (hows : 0 < p.omegaS) (howa : 0 < p.omegaA) :
    0 < (p.sigma / (p.sigma + p.mu)) *
      (p.nu * (p.omegaS / (p.mu + p.d + p.gamma)) +
        (1 - p.nu) * (p.omegaA / (p.mu + p.d + p.delta))) :=
  mul_pos (div_pos hsig (hp.sigma_add_mu_pos hmu))
    (convex_pos_of_pos hp.nu_nonneg hp.nu_le_one
      (div_pos hows (hp.exitIs_pos hmu)) (div_pos howa (hp.exitIa_pos hmu)))

/-- Strict monotonicity of `basicReprodNum` in the symptomatic transmission rate $\beta_s$. -/
theorem basicReprodNum_strictMono_betaS {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hsig : 0 < p.sigma) (hnu : 0 < p.nu) {b₁ b₂ : ℝ} (hb : b₁ < b₂) :
    basicReprodNum { p with betaS := b₁ } < basicReprodNum { p with betaS := b₂ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hdiff : basicReprodNum { p with betaS := b₂ } - basicReprodNum { p with betaS := b₁ } =
      (p.sigma / (p.sigma + p.mu)) * (p.nu / (p.mu + p.d + p.gamma)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsm (div_pos hnu (hp.exitIs_pos hmu))) (sub_pos.mpr hb)]

/-- Non-strict monotonicity of `basicReprodNum` in $\beta_s$. -/
theorem basicReprodNum_mono_betaS {p : EpidemiologicalRates} (hp : NonnegRates p)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    basicReprodNum { p with betaS := b₁ } ≤ basicReprodNum { p with betaS := b₂ } := by
  have := hp.sigma_nonneg; have := hp.mu_nonneg; have := hp.nu_nonneg
  have := hp.d_nonneg; have := hp.gamma_nonneg
  have hdiff : basicReprodNum { p with betaS := b₂ } - basicReprodNum { p with betaS := b₁ } =
      (p.sigma / (p.sigma + p.mu)) * (p.nu / (p.mu + p.d + p.gamma)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_nonneg (by positivity :
    0 ≤ (p.sigma / (p.sigma + p.mu)) * (p.nu / (p.mu + p.d + p.gamma))) (sub_nonneg.mpr hb)]

/-- Strict monotonicity of `basicReprodNum` in the asymptomatic transmission rate $\beta_a$. -/
theorem basicReprodNum_strictMono_betaA {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hsig : 0 < p.sigma) (hnu1 : p.nu < 1) {b₁ b₂ : ℝ} (hb : b₁ < b₂) :
    basicReprodNum { p with betaA := b₁ } < basicReprodNum { p with betaA := b₂ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hdiff : basicReprodNum { p with betaA := b₂ } - basicReprodNum { p with betaA := b₁ } =
      (p.sigma / (p.sigma + p.mu)) * ((1 - p.nu) / (p.mu + p.d + p.delta)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsm (div_pos (sub_pos.mpr hnu1) (hp.exitIa_pos hmu))) (sub_pos.mpr hb)]

/-- Non-strict monotonicity of `basicReprodNum` in $\beta_a$. -/
theorem basicReprodNum_mono_betaA {p : EpidemiologicalRates} (hp : NonnegRates p)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    basicReprodNum { p with betaA := b₁ } ≤ basicReprodNum { p with betaA := b₂ } := by
  have := hp.sigma_nonneg; have := hp.mu_nonneg; have := hp.one_sub_nu_nonneg
  have := hp.d_nonneg; have := hp.delta_nonneg
  have hdiff : basicReprodNum { p with betaA := b₂ } - basicReprodNum { p with betaA := b₁ } =
      (p.sigma / (p.sigma + p.mu)) * ((1 - p.nu) / (p.mu + p.d + p.delta)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_nonneg (by positivity :
    0 ≤ (p.sigma / (p.sigma + p.mu)) * ((1 - p.nu) / (p.mu + p.d + p.delta))) (sub_nonneg.mpr hb)]

/-- Strict monotonicity of `basicReprodNum` in the environmental transmission rate $\beta_B$. -/
theorem basicReprodNum_strictMono_betaB {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    (hsig : 0 < p.sigma) (hows : 0 < p.omegaS) (howa : 0 < p.omegaA)
    {b₁ b₂ : ℝ} (hb : b₁ < b₂) :
    basicReprodNum { p with betaB := b₁ } < basicReprodNum { p with betaB := b₂ } := by
  have hsh := sheddingFactor_pos hp hmu hsig hows howa
  have hpref : 0 < (p.Lambda / p.mu) / (p.K * p.epsilon) :=
    div_pos (div_pos hLambda hmu) (mul_pos hK heps)
  have hdiff : basicReprodNum { p with betaB := b₂ } - basicReprodNum { p with betaB := b₁ } =
      ((p.sigma / (p.sigma + p.mu)) *
        (p.nu * (p.omegaS / (p.mu + p.d + p.gamma)) +
          (1 - p.nu) * (p.omegaA / (p.mu + p.d + p.delta)))) *
        ((p.Lambda / p.mu) / (p.K * p.epsilon)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsh hpref) (sub_pos.mpr hb)]

/-- Non-strict monotonicity of `basicReprodNum` in $\beta_B$. -/
theorem basicReprodNum_mono_betaB {p : EpidemiologicalRates} (hp : NonnegRates p)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    basicReprodNum { p with betaB := b₁ } ≤ basicReprodNum { p with betaB := b₂ } := by
  have := hp.Lambda_nonneg; have := hp.mu_nonneg; have := hp.K_nonneg; have := hp.epsilon_nonneg
  have := hp.sigma_nonneg; have := hp.nu_nonneg; have := hp.one_sub_nu_nonneg
  have := hp.gamma_nonneg; have := hp.delta_nonneg; have := hp.d_nonneg
  have := hp.omegaS_nonneg; have := hp.omegaA_nonneg
  have hdiff : basicReprodNum { p with betaB := b₂ } - basicReprodNum { p with betaB := b₁ } =
      (p.sigma / (p.sigma + p.mu)) * ((p.Lambda / p.mu) / (p.K * p.epsilon)) *
        (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta)) * (b₂ - b₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_nonneg (by positivity :
    0 ≤ (p.sigma / (p.sigma + p.mu)) * ((p.Lambda / p.mu) / (p.K * p.epsilon)) *
      (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
        (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta))) (sub_nonneg.mpr hb)]

/-- Strict monotonicity of `basicReprodNum` in the progression rate $\sigma$ on $[0, \infty)$. -/
theorem basicReprodNum_strictMono_sigma {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hbS : 0 < p.betaS) (hbA : 0 < p.betaA)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) :
    basicReprodNum { p with sigma := s₁ } < basicReprodNum { p with sigma := s₂ } := by
  have hfrac : s₁ / (s₁ + p.mu) < s₂ / (s₂ + p.mu) := by
    rw [div_lt_div_iff₀ (add_pos_of_nonneg_of_pos hs₁ hmu) (add_pos (hs₁.trans_lt hs) hmu)]
    nlinarith
  have hdir : 0 < p.nu * (p.betaS / (p.mu + p.d + p.gamma)) +
      (1 - p.nu) * (p.betaA / (p.mu + p.d + p.delta)) :=
    convex_pos_of_pos hp.nu_nonneg hp.nu_le_one
      (div_pos hbS (hp.exitIs_pos hmu)) (div_pos hbA (hp.exitIa_pos hmu))
  have h_env : 0 ≤ (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
      (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
        (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta)) := by
    have := hp.Lambda_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
    have := hp.epsilon_nonneg; have := hp.nu_nonneg; have := hp.one_sub_nu_nonneg
    have := hp.omegaS_nonneg; have := hp.omegaA_nonneg
    have := hp.d_nonneg; have := hp.gamma_nonneg; have := hp.delta_nonneg
    positivity
  have hB : 0 < p.nu * p.betaS / (p.mu + p.d + p.gamma) +
      (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) +
      (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
        (p.nu * p.omegaS / (p.mu + p.d + p.gamma) +
          (1 - p.nu) * p.omegaA / (p.mu + p.d + p.delta)) := by
    have heq : p.nu * p.betaS / (p.mu + p.d + p.gamma) +
        (1 - p.nu) * p.betaA / (p.mu + p.d + p.delta) =
        p.nu * (p.betaS / (p.mu + p.d + p.gamma)) +
          (1 - p.nu) * (p.betaA / (p.mu + p.d + p.delta)) := by ring
    linarith
  simp only [basicReprodNum_apply]
  exact mul_lt_mul_of_pos_right hfrac hB

/-- Strict monotonicity of `basicReprodNum` in the symptomatic shedding rate $\omega_s$. -/
theorem basicReprodNum_strictMono_omegaS {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    (hsig : 0 < p.sigma) (hbB : 0 < p.betaB) (hnu : 0 < p.nu)
    {w₁ w₂ : ℝ} (hw : w₁ < w₂) :
    basicReprodNum { p with omegaS := w₁ } < basicReprodNum { p with omegaS := w₂ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hpref : 0 < p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) :=
    div_pos (mul_pos hbB (div_pos hLambda hmu)) (mul_pos hK heps)
  have hdiff : basicReprodNum { p with omegaS := w₂ } - basicReprodNum { p with omegaS := w₁ } =
      (p.sigma / (p.sigma + p.mu)) * (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
        (p.nu / (p.mu + p.d + p.gamma)) * (w₂ - w₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos (mul_pos hsm hpref) (div_pos hnu (hp.exitIs_pos hmu)))
    (sub_pos.mpr hw)]

/-- Strict monotonicity of `basicReprodNum` in the asymptomatic shedding rate $\omega_a$. -/
theorem basicReprodNum_strictMono_omegaA {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    (hsig : 0 < p.sigma) (hbB : 0 < p.betaB) (hnu1 : p.nu < 1)
    {w₁ w₂ : ℝ} (hw : w₁ < w₂) :
    basicReprodNum { p with omegaA := w₁ } < basicReprodNum { p with omegaA := w₂ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hpref : 0 < p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) :=
    div_pos (mul_pos hbB (div_pos hLambda hmu)) (mul_pos hK heps)
  have hdiff : basicReprodNum { p with omegaA := w₂ } - basicReprodNum { p with omegaA := w₁ } =
      (p.sigma / (p.sigma + p.mu)) * (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
        ((1 - p.nu) / (p.mu + p.d + p.delta)) * (w₂ - w₁) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos (mul_pos hsm hpref) (div_pos (sub_pos.mpr hnu1) (hp.exitIa_pos hmu)))
    (sub_pos.mpr hw)]

/-- Strict antitonicity of `basicReprodNum` in the symptomatic removal rate $\gamma$ on
$[0, \infty)$. -/
theorem basicReprodNum_strictAnti_gamma {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hsig : 0 < p.sigma) (hnu : 0 < p.nu) (hbS : 0 < p.betaS)
    {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg : g₁ < g₂) :
    basicReprodNum { p with gamma := g₂ } < basicReprodNum { p with gamma := g₁ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hd1 : 0 < p.mu + p.d + g₁ :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hp.d_nonneg) hg₁
  have hinv : 0 < 1 / (p.mu + p.d + g₁) - 1 / (p.mu + p.d + g₂) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hd1 (by linarith))
  have hnum_env : 0 ≤ (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) * (p.nu * p.omegaS) := by
    have := hp.Lambda_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
    have := hp.epsilon_nonneg; have := hp.omegaS_nonneg; positivity
  have hnum : 0 < p.nu * p.betaS +
      (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) * (p.nu * p.omegaS) :=
    add_pos_of_pos_of_nonneg (mul_pos hnu hbS) hnum_env
  have hdiff : basicReprodNum { p with gamma := g₁ } - basicReprodNum { p with gamma := g₂ } =
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * p.betaS + (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) * (p.nu * p.omegaS)) *
        (1 / (p.mu + p.d + g₁) - 1 / (p.mu + p.d + g₂)) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsm hnum) hinv]

/-- Strict antitonicity of `basicReprodNum` in the asymptomatic removal rate $\delta$ on
$[0, \infty)$. -/
theorem basicReprodNum_strictAnti_delta {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hsig : 0 < p.sigma) (hnu1 : p.nu < 1) (hbA : 0 < p.betaA)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂) :
    basicReprodNum { p with delta := δ₂ } < basicReprodNum { p with delta := δ₁ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hd1 : 0 < p.mu + p.d + δ₁ :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hp.d_nonneg) hδ₁
  have hinv : 0 < 1 / (p.mu + p.d + δ₁) - 1 / (p.mu + p.d + δ₂) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hd1 (by linarith))
  have hnum_env : 0 ≤ (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) *
      ((1 - p.nu) * p.omegaA) := by
    have := hp.Lambda_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
    have := hp.epsilon_nonneg; have := hp.one_sub_nu_nonneg; have := hp.omegaA_nonneg; positivity
  have hnum : 0 < (1 - p.nu) * p.betaA +
      (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) * ((1 - p.nu) * p.omegaA) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hnu1) hbA) hnum_env
  have hdiff : basicReprodNum { p with delta := δ₁ } - basicReprodNum { p with delta := δ₂ } =
      (p.sigma / (p.sigma + p.mu)) *
        ((1 - p.nu) * p.betaA +
          (p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon)) * ((1 - p.nu) * p.omegaA)) *
        (1 / (p.mu + p.d + δ₁) - 1 / (p.mu + p.d + δ₂)) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsm hnum) hinv]

/-- Strict antitonicity of `basicReprodNum` in the disease-induced mortality rate $d$ on
$[0, \infty)$. -/
theorem basicReprodNum_strictAnti_d {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (hsig : 0 < p.sigma) (hbS : 0 < p.betaS) (hbA : 0 < p.betaA)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd : d₁ < d₂) :
    basicReprodNum { p with d := d₂ } < basicReprodNum { p with d := d₁ } := by
  have hsm : 0 < p.sigma / (p.sigma + p.mu) := div_pos hsig (hp.sigma_add_mu_pos hmu)
  have hIs1 : 0 < p.mu + d₁ + p.gamma :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hd₁) hp.gamma_nonneg
  have hIa1 : 0 < p.mu + d₁ + p.delta :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hd₁) hp.delta_nonneg
  have hinvIs : 0 < 1 / (p.mu + d₁ + p.gamma) - 1 / (p.mu + d₂ + p.gamma) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hIs1 (by linarith))
  have hinvIa : 0 < 1 / (p.mu + d₁ + p.delta) - 1 / (p.mu + d₂ + p.delta) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hIa1 (by linarith))
  have hpref : 0 ≤ p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) := by
    have := hp.Lambda_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
    have := hp.epsilon_nonneg; positivity
  have hcS : 0 < p.betaS + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaS :=
    add_pos_of_pos_of_nonneg hbS (mul_nonneg hpref hp.omegaS_nonneg)
  have hcA : 0 < p.betaA + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaA :=
    add_pos_of_pos_of_nonneg hbA (mul_nonneg hpref hp.omegaA_nonneg)
  have hpos : 0 < p.nu * ((p.betaS + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaS) *
        (1 / (p.mu + d₁ + p.gamma) - 1 / (p.mu + d₂ + p.gamma))) +
      (1 - p.nu) * ((p.betaA + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaA) *
        (1 / (p.mu + d₁ + p.delta) - 1 / (p.mu + d₂ + p.delta))) :=
    convex_pos_of_pos hp.nu_nonneg hp.nu_le_one (mul_pos hcS hinvIs) (mul_pos hcA hinvIa)
  have hdiff : basicReprodNum { p with d := d₁ } - basicReprodNum { p with d := d₂ } =
      (p.sigma / (p.sigma + p.mu)) *
        (p.nu * ((p.betaS + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaS) *
            (1 / (p.mu + d₁ + p.gamma) - 1 / (p.mu + d₂ + p.gamma))) +
          (1 - p.nu) * ((p.betaA + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaA) *
            (1 / (p.mu + d₁ + p.delta) - 1 / (p.mu + d₂ + p.delta)))) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos hsm hpos]

/-- Strict antitonicity of `basicReprodNum` in the half-saturation constant $K$ on $(0, \infty)$. -/
theorem basicReprodNum_strictAnti_K {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (heps : 0 < p.epsilon) (hsig : 0 < p.sigma)
    (hbB : 0 < p.betaB) (hows : 0 < p.omegaS) (howa : 0 < p.omegaA)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    basicReprodNum { p with K := K₂ } < basicReprodNum { p with K := K₁ } := by
  have hsh := sheddingFactor_pos hp hmu hsig hows howa
  have hinv : 0 < 1 / K₁ - 1 / K₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hK₁ hK)
  have hpref : 0 < p.betaB * (p.Lambda / p.mu) / p.epsilon :=
    div_pos (mul_pos hbB (div_pos hLambda hmu)) heps
  have hdiff : basicReprodNum { p with K := K₁ } - basicReprodNum { p with K := K₂ } =
      ((p.sigma / (p.sigma + p.mu)) *
        (p.nu * (p.omegaS / (p.mu + p.d + p.gamma)) +
          (1 - p.nu) * (p.omegaA / (p.mu + p.d + p.delta)))) *
        (p.betaB * (p.Lambda / p.mu) / p.epsilon) * (1 / K₁ - 1 / K₂) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsh hpref) hinv]

/-- Strict antitonicity of `basicReprodNum` in the environmental pathogen decay rate $\varepsilon$
on $(0, \infty)$. -/
theorem basicReprodNum_strictAnti_epsilon {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (hsig : 0 < p.sigma)
    (hbB : 0 < p.betaB) (hows : 0 < p.omegaS) (howa : 0 < p.omegaA)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂) :
    basicReprodNum { p with epsilon := ε₂ } < basicReprodNum { p with epsilon := ε₁ } := by
  have hsh := sheddingFactor_pos hp hmu hsig hows howa
  have hinv : 0 < 1 / ε₁ - 1 / ε₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hε₁ hε)
  have hpref : 0 < p.betaB * (p.Lambda / p.mu) / p.K :=
    div_pos (mul_pos hbB (div_pos hLambda hmu)) hK
  have hdiff : basicReprodNum { p with epsilon := ε₁ } - basicReprodNum { p with epsilon := ε₂ } =
      ((p.sigma / (p.sigma + p.mu)) *
        (p.nu * (p.omegaS / (p.mu + p.d + p.gamma)) +
          (1 - p.nu) * (p.omegaA / (p.mu + p.d + p.delta)))) *
        (p.betaB * (p.Lambda / p.mu) / p.K) * (1 / ε₁ - 1 / ε₂) := by
    simp only [basicReprodNum_apply]; ring
  linarith [mul_pos (mul_pos hsh hpref) hinv]

/-- Strict antitonicity of `basicReprodNum` in the natural mortality rate $\mu$ on $(0, \infty)$. -/
theorem basicReprodNum_strictAnti_mu {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hsig : 0 < p.sigma) (hbS : 0 < p.betaS) (hbA : 0 < p.betaA)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    basicReprodNum { p with mu := μ₂ } < basicReprodNum { p with mu := μ₁ } := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  have hsm : p.sigma / (p.sigma + μ₂) < p.sigma / (p.sigma + μ₁) :=
    div_lt_div_of_pos_left hsig (add_pos hsig hμ₁) (by linarith)
  have hIs1 : 0 < μ₁ + p.d + p.gamma :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hμ₁ hp.d_nonneg) hp.gamma_nonneg
  have hIa1 : 0 < μ₁ + p.d + p.delta :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hμ₁ hp.d_nonneg) hp.delta_nonneg
  have hd_s : p.nu * p.betaS / (μ₂ + p.d + p.gamma) ≤ p.nu * p.betaS / (μ₁ + p.d + p.gamma) :=
    div_le_div_of_nonneg_left (mul_nonneg hp.nu_nonneg hp.betaS_nonneg) hIs1 (by linarith)
  have hd_a : (1 - p.nu) * p.betaA / (μ₂ + p.d + p.delta) ≤
      (1 - p.nu) * p.betaA / (μ₁ + p.d + p.delta) :=
    div_le_div_of_nonneg_left (mul_nonneg hp.one_sub_nu_nonneg hp.betaA_nonneg) hIa1 (by linarith)
  have he_pref : p.betaB * (p.Lambda / μ₂) / (p.K * p.epsilon) ≤
      p.betaB * (p.Lambda / μ₁) / (p.K * p.epsilon) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.Lambda_nonneg hμ₁ hμ.le)
        hp.betaB_nonneg) (mul_nonneg hp.K_nonneg hp.epsilon_nonneg)
  have hshed : p.nu * p.omegaS / (μ₂ + p.d + p.gamma) +
      (1 - p.nu) * p.omegaA / (μ₂ + p.d + p.delta) ≤
      p.nu * p.omegaS / (μ₁ + p.d + p.gamma) +
      (1 - p.nu) * p.omegaA / (μ₁ + p.d + p.delta) :=
    add_le_add
      (div_le_div_of_nonneg_left (mul_nonneg hp.nu_nonneg hp.omegaS_nonneg) hIs1 (by linarith))
      (div_le_div_of_nonneg_left (mul_nonneg hp.one_sub_nu_nonneg hp.omegaA_nonneg) hIa1
        (by linarith))
  have hshed2_nn : 0 ≤ p.nu * p.omegaS / (μ₂ + p.d + p.gamma) +
      (1 - p.nu) * p.omegaA / (μ₂ + p.d + p.delta) := by
    have := hp.nu_nonneg; have := hp.one_sub_nu_nonneg; have := hp.omegaS_nonneg
    have := hp.omegaA_nonneg; have := hp.d_nonneg; have := hp.gamma_nonneg
    have := hp.delta_nonneg; positivity
  have hpref1_nn : 0 ≤ p.betaB * (p.Lambda / μ₁) / (p.K * p.epsilon) := by
    have := hp.Lambda_nonneg; have := hp.betaB_nonneg; have := hp.K_nonneg
    have := hp.epsilon_nonneg; positivity
  have henv : (p.betaB * (p.Lambda / μ₂) / (p.K * p.epsilon)) *
      (p.nu * p.omegaS / (μ₂ + p.d + p.gamma) +
        (1 - p.nu) * p.omegaA / (μ₂ + p.d + p.delta)) ≤
      (p.betaB * (p.Lambda / μ₁) / (p.K * p.epsilon)) *
      (p.nu * p.omegaS / (μ₁ + p.d + p.gamma) +
        (1 - p.nu) * p.omegaA / (μ₁ + p.d + p.delta)) :=
    mul_le_mul he_pref hshed hshed2_nn hpref1_nn
  have hB1_pos : 0 < p.nu * p.betaS / (μ₁ + p.d + p.gamma) +
      (1 - p.nu) * p.betaA / (μ₁ + p.d + p.delta) +
      (p.betaB * (p.Lambda / μ₁) / (p.K * p.epsilon)) *
        (p.nu * p.omegaS / (μ₁ + p.d + p.gamma) +
          (1 - p.nu) * p.omegaA / (μ₁ + p.d + p.delta)) := by
    have hdir := convex_pos_of_pos hp.nu_nonneg hp.nu_le_one (div_pos hbS hIs1) (div_pos hbA hIa1)
    have heq : p.nu * p.betaS / (μ₁ + p.d + p.gamma) +
        (1 - p.nu) * p.betaA / (μ₁ + p.d + p.delta) =
        p.nu * (p.betaS / (μ₁ + p.d + p.gamma)) +
          (1 - p.nu) * (p.betaA / (μ₁ + p.d + p.delta)) := by ring
    linarith [mul_nonneg hpref1_nn (le_trans hshed2_nn hshed)]
  simp only [basicReprodNum_apply]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith) (div_pos hsig (add_pos hsig hμ₂)).le)
    (mul_lt_mul_of_pos_right hsm hB1_pos)

/-- Exact threshold criterion for `basicReprodNum` to decrease as the symptomatic proportion $\nu$
increases: the combined direct-plus-environmental secondary infection contribution per symptomatic
case must be strictly less than that per asymptomatic case. -/
theorem basicReprodNum_lt_iff_nu {p : EpidemiologicalRates} (hmu : 0 < p.mu) (hsig : 0 < p.sigma)
    {ν₁ ν₂ : ℝ} (hν : ν₁ < ν₂) :
    basicReprodNum { p with nu := ν₂ } < basicReprodNum { p with nu := ν₁ } ↔
      (p.betaS + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaS) /
          (p.mu + p.d + p.gamma) <
        (p.betaA + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaA) /
          (p.mu + p.d + p.delta) := by
  have hfac : 0 < (p.sigma / (p.sigma + p.mu)) * (ν₂ - ν₁) :=
    mul_pos (div_pos hsig (add_pos hsig hmu)) (sub_pos.mpr hν)
  set CS := (p.betaS + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaS) /
    (p.mu + p.d + p.gamma)
  set CA := (p.betaA + p.betaB * (p.Lambda / p.mu) / (p.K * p.epsilon) * p.omegaA) /
    (p.mu + p.d + p.delta)
  have hdiff : basicReprodNum { p with nu := ν₁ } - basicReprodNum { p with nu := ν₂ } =
      (p.sigma / (p.sigma + p.mu)) * (ν₂ - ν₁) * (CA - CS) := by
    simp only [basicReprodNum_apply, CS, CA]; ring
  constructor
  · intro hlt
    linarith [pos_of_mul_pos_right (show 0 < (p.sigma / (p.sigma + p.mu)) * (ν₂ - ν₁) * (CA - CS)
      by linarith) hfac.le]
  · intro hlt
    linarith [mul_pos hfac (sub_pos.mpr hlt)]

/-- On `baselineRates`, increasing the symptomatic fraction $\nu$ strictly decreases
`basicReprodNum`. -/
theorem basicReprodNum_baselineRates_strictAnti_nu {ν₁ ν₂ : ℝ} (hν : ν₁ < ν₂) :
    basicReprodNum { baselineRates with nu := ν₂ } <
      basicReprodNum { baselineRates with nu := ν₁ } := by
  rw [basicReprodNum_lt_iff_nu baselineRates_mu_pos (by simp) hν]
  simp only [baselineRates_Lambda, baselineRates_mu, baselineRates_betaS, baselineRates_betaA,
    baselineRates_betaB, baselineRates_K, baselineRates_gamma, baselineRates_delta,
    baselineRates_d, baselineRates_omegaS, baselineRates_omegaA, baselineRates_epsilon]
  norm_num

/-- On `endemicRates`, increasing the symptomatic fraction $\nu$ strictly decreases
`basicReprodNum`. -/
theorem basicReprodNum_endemicRates_strictAnti_nu {ν₁ ν₂ : ℝ} (hν : ν₁ < ν₂) :
    basicReprodNum { endemicRates with nu := ν₂ } <
      basicReprodNum { endemicRates with nu := ν₁ } := by
  rw [basicReprodNum_lt_iff_nu endemicRates_mu_pos (by simp) hν]
  simp only [endemicRates_Lambda, endemicRates_mu, endemicRates_betaS, endemicRates_betaA,
    endemicRates_betaB, endemicRates_K, endemicRates_gamma, endemicRates_delta,
    endemicRates_d, endemicRates_omegaS, endemicRates_omegaA, endemicRates_epsilon]
  norm_num

end Papers.arxiv_2512_15118

end
end
