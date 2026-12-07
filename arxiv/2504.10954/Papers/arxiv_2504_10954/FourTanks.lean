module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Schimperna, Lea Bold, Karl Worthmann,
   "Offset-free Nonlinear MPC with Koopman-based Surrogate Models", arXiv:2504.10954 (v2),
   https://arxiv.org/abs/2504.10954. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2504_10954.ControlRK4
public import Papers.arxiv_2504_10954.OffsetFreeMPC

import Mathlib.Tactic

/-!
# Section 5.2 Benchmark: Nonlinear Four-Tanks Hydraulic System

Formalization of the nonlinear four-tanks hydraulic benchmark (Section 5.2, eq. `(11)`,
lines 417–454) from Irene Schimperna, Lea Bold, and Karl Worthmann, *"Offset-free Nonlinear MPC
with Koopman-based Surrogate Models"* (`arXiv:2504.10954v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All physical parameter arguments (`a : Fin 4 → ℝ`, `S g γₐ γ_b : ℝ`) are passed explicitly with
individual physical positivity and non-singularity hypotheses rather than bundled into a custom
parameter record.

## Main declarations

* `Papers.arxiv_2504_10954.fourTanksDrift`, `Papers.arxiv_2504_10954.fourTanksInputVec`,
  `Papers.arxiv_2504_10954.fourTanksVectorField`,
  `Papers.arxiv_2504_10954.isControlAffine_fourTanksVectorField`,
  `Papers.arxiv_2504_10954.continuous_fourTanksVectorField`
* `Papers.arxiv_2504_10954.fourTanksRK4Step`, `Papers.arxiv_2504_10954.fourTanksDt`,
  `Papers.arxiv_2504_10954.continuous_fourTanksRK4Step`,
  `Papers.arxiv_2504_10954.isSystemEquilibrium_fourTanksRK4Step`,
  `Papers.arxiv_2504_10954.fourTanksOutput`
* `Papers.arxiv_2504_10954.fourTanks_equilibrium_inflow_eq_outflow`,
  `Papers.arxiv_2504_10954.fourTanks_equilibrium_unique_flows_of_output_eq`,
  `Papers.arxiv_2504_10954.fourTanks_equilibrium_unique_state_and_flows_of_output_eq`,
  `Papers.arxiv_2504_10954.fourTanks_exists_equilibrium_of_output`
* `Papers.arxiv_2504_10954.fourTanksDomain`, `Papers.arxiv_2504_10954.fourTanksInputSet`,
  `Papers.arxiv_2504_10954.fourTanksScaledInputSet`,
  `Papers.arxiv_2504_10954.fourTanksInitState`,
  `Papers.arxiv_2504_10954.fourTanksApproxState`,
  `Papers.arxiv_2504_10954.fourTanksApproxInput`,
  `Papers.arxiv_2504_10954.fourTanksSetpoint`,
  `Papers.arxiv_2504_10954.fourTanksRealState`,
  `Papers.arxiv_2504_10954.fourTanksRealInput`,
  `Papers.arxiv_2504_10954.fourTanksWitnessA`,
  `Papers.arxiv_2504_10954.fourTanksVectorField_witness_equilibrium`
* `Papers.arxiv_2504_10954.shiftState`, `Papers.arxiv_2504_10954.shiftScaleInput`,
  `Papers.arxiv_2504_10954.shiftScaleInput_bijOn`,
  `Papers.arxiv_2504_10954.fourTanksQuadDictionary`,
  `Papers.arxiv_2504_10954.fourTanksQuadObsBounded`,
  `Papers.arxiv_2504_10954.fourTanksQuadMonomialExps`
* `Papers.arxiv_2504_10954.fourTanksStageCost`,
  `Papers.arxiv_2504_10954.fourTanksTrackingCost`,
  `Papers.arxiv_2504_10954.fourTanks_exists_isOptimalMPCSeq`,
  `Papers.arxiv_2504_10954.fourTanks_offsetFree_benchmark`,
  `Papers.arxiv_2504_10954.fourTanks_witness_benchmark`

## Source correspondence

* Section 5.2, eq. `(11)` (`\label{eq:fourTanks}`, lines 418–428): `fourTanksDrift`,
  `fourTanksInputVec`, `fourTanksVectorField`, `isControlAffine_fourTanksVectorField`,
  `continuous_fourTanksVectorField`, `fourTanksRK4Step`, `fourTanksDt`.
* Section 5.2, steady-state & output analysis (lines 429–431): `fourTanksOutput`,
  `fourTanks_equilibrium_inflow_eq_outflow`,
  `fourTanks_equilibrium_unique_flows_of_output_eq`,
  `fourTanks_equilibrium_unique_state_and_flows_of_output_eq`,
  `fourTanks_exists_equilibrium_of_output`, `fourTanksWitnessA`,
  `fourTanksVectorField_witness_equilibrium`.
* Section 5.2, coordinate transforms, dictionary & OCP (lines 429–454): `fourTanksDomain`,
  `fourTanksInputSet`, `fourTanksScaledInputSet`, `shiftState`, `shiftScaleInput`,
  `shiftScaleInput_bijOn`, `fourTanksQuadDictionary`, `fourTanksQuadObsBounded`,
  `fourTanksQuadMonomialExps`, `fourTanksStageCost`, `fourTanksTrackingCost`,
  `fourTanks_exists_isOptimalMPCSeq`, `fourTanks_offsetFree_benchmark`,
  `fourTanks_witness_benchmark`.
-/

public section

namespace Papers.arxiv_2504_10954

open Filter Matrix Topology WithLp
open scoped BoundedContinuousFunction

/-! ### Four-Tanks Differential Equations and RK4 Discretization (Eq. (11)) -/

section FourTanksDynamics

/-- Autonomous drift vector field $G_0(h)$ of the four-tanks hydraulic system (Section 5.2,
eq. `(11)`). -/
noncomputable def fourTanksDrift (a : Fin 4 → ℝ) (S g : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(a 0 / S) * Real.sqrt (2 * g * h 0) + (a 2 / S) * Real.sqrt (2 * g * h 2),
     -(a 1 / S) * Real.sqrt (2 * g * h 1) + (a 3 / S) * Real.sqrt (2 * g * h 3),
     -(a 2 / S) * Real.sqrt (2 * g * h 2),
     -(a 3 / S) * Real.sqrt (2 * g * h 3)]

/-- Unfolding definition of `fourTanksDrift`. -/
theorem fourTanksDrift_def (a : Fin 4 → ℝ) (S g : ℝ) (h : EuclideanSpace ℝ (Fin 4)) :
    fourTanksDrift a S g h =
      !₂[-(a 0 / S) * Real.sqrt (2 * g * h 0) + (a 2 / S) * Real.sqrt (2 * g * h 2),
         -(a 1 / S) * Real.sqrt (2 * g * h 1) + (a 3 / S) * Real.sqrt (2 * g * h 3),
         -(a 2 / S) * Real.sqrt (2 * g * h 2),
         -(a 3 / S) * Real.sqrt (2 * g * h 3)] := by
  rfl

/-- Control input vector fields $G_1, G_2$ of the four-tanks system for pump flows
$q = (q_a, q_b)^\top \in \mathbb{R}^2$. -/
noncomputable def fourTanksInputVec (S γₐ γ_b : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  ![fun _ ↦ !₂[γₐ / S, 0, 0, (1 - γₐ) / S],
    fun _ ↦ !₂[0, γ_b / S, (1 - γ_b) / S, 0]]

/-- Unfolding definition of `fourTanksInputVec`. -/
theorem fourTanksInputVec_def (S γₐ γ_b : ℝ) :
    fourTanksInputVec S γₐ γ_b =
      ![fun _ ↦ !₂[γₐ / S, 0, 0, (1 - γₐ) / S],
        fun _ ↦ !₂[0, γ_b / S, (1 - γ_b) / S, 0]] := by
  rfl

/-- Continuous-time four-tanks ODE vector field $\dot{h} = f(h, q)$ (Section 5.2, eq. `(11)`,
lines 419–426) with outlet areas $a_0, \dots, a_3$, tank cross-section $S$, gravity $g$, and
three-way valve split fractions $\gamma_a, \gamma_b$. -/
noncomputable def fourTanksVectorField (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-(a 0 / S) * Real.sqrt (2 * g * h 0) +
       (a 2 / S) * Real.sqrt (2 * g * h 2) + (γₐ / S) * q 0,
     -(a 1 / S) * Real.sqrt (2 * g * h 1) +
       (a 3 / S) * Real.sqrt (2 * g * h 3) + (γ_b / S) * q 1,
     -(a 2 / S) * Real.sqrt (2 * g * h 2) + ((1 - γ_b) / S) * q 1,
     -(a 3 / S) * Real.sqrt (2 * g * h 3) + ((1 - γₐ) / S) * q 0]

/-- Unfolding definition of `fourTanksVectorField`. -/
theorem fourTanksVectorField_def (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksVectorField a S g γₐ γ_b h q =
      !₂[-(a 0 / S) * Real.sqrt (2 * g * h 0) +
           (a 2 / S) * Real.sqrt (2 * g * h 2) + (γₐ / S) * q 0,
         -(a 1 / S) * Real.sqrt (2 * g * h 1) +
           (a 3 / S) * Real.sqrt (2 * g * h 3) + (γ_b / S) * q 1,
         -(a 2 / S) * Real.sqrt (2 * g * h 2) + ((1 - γ_b) / S) * q 1,
         -(a 3 / S) * Real.sqrt (2 * g * h 3) + ((1 - γₐ) / S) * q 0] := by
  rfl

/-- Tank 1 rate $\dot{h}_1$. -/
@[simp, grind =]
theorem fourTanksVectorField_apply_zero (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksVectorField a S g γₐ γ_b h q 0 =
      -(a 0 / S) * Real.sqrt (2 * g * h 0) +
        (a 2 / S) * Real.sqrt (2 * g * h 2) + (γₐ / S) * q 0 := by
  rfl

/-- Tank 2 rate $\dot{h}_2$. -/
@[simp, grind =]
theorem fourTanksVectorField_apply_one (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksVectorField a S g γₐ γ_b h q 1 =
      -(a 1 / S) * Real.sqrt (2 * g * h 1) +
        (a 3 / S) * Real.sqrt (2 * g * h 3) + (γ_b / S) * q 1 := by
  rfl

/-- Tank 3 rate $\dot{h}_3$. -/
@[simp, grind =]
theorem fourTanksVectorField_apply_two (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksVectorField a S g γₐ γ_b h q 2 =
      -(a 2 / S) * Real.sqrt (2 * g * h 2) + ((1 - γ_b) / S) * q 1 := by
  rfl

/-- Tank 4 rate $\dot{h}_4$. -/
@[simp, grind =]
theorem fourTanksVectorField_apply_three (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksVectorField a S g γₐ γ_b h q 3 =
      -(a 3 / S) * Real.sqrt (2 * g * h 3) + ((1 - γₐ) / S) * q 0 := by
  rfl

/-- Control-affine decomposition of `fourTanksVectorField`. -/
theorem fourTanksVectorField_eq_controlAffineMap (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ) :
    fourTanksVectorField a S g γₐ γ_b =
      controlAffineMap (fourTanksDrift a S g) (fourTanksInputVec S γₐ γ_b) := by
  funext h q
  refine PiLp.ext fun j ↦ ?_
  rw [controlAffineMap_apply, Fin.sum_univ_two]
  fin_cases j <;>
    simp [fourTanksVectorField_def, fourTanksDrift_def, fourTanksInputVec_def] <;>
    ring

/-- The continuous-time four-tanks ODE vector field is control-affine (`IsControlAffine`). -/
theorem isControlAffine_fourTanksVectorField (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ) :
    IsControlAffine (fourTanksVectorField a S g γₐ γ_b) := by
  rw [isControlAffine_iff]
  exact ⟨fourTanksDrift a S g, fourTanksInputVec S γₐ γ_b,
    fourTanksVectorField_eq_controlAffineMap a S g γₐ γ_b⟩

/-- At zero water heights and zero flows, `fourTanksVectorField` vanishes. -/
@[simp, grind =]
theorem fourTanksVectorField_origin (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ) :
    fourTanksVectorField a S g γₐ γ_b 0 0 = 0 := by
  refine PiLp.ext fun j ↦ ?_
  fin_cases j <;> simp [fourTanksVectorField_def]

/-- Joint continuity of `fourTanksVectorField a S g γₐ γ_b` on $\mathbb{R}^4 \times \mathbb{R}^2$
via `Real.continuous_sqrt`. -/
theorem continuous_fourTanksVectorField (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ) :
    Continuous (Function.uncurry (fourTanksVectorField a S g γₐ γ_b)) := by
  have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
      fun j : Fin 4 ↦
        ![-(a 0 / S) * Real.sqrt (2 * g * p.1 0) +
            (a 2 / S) * Real.sqrt (2 * g * p.1 2) + (γₐ / S) * p.2 0,
          -(a 1 / S) * Real.sqrt (2 * g * p.1 1) +
            (a 3 / S) * Real.sqrt (2 * g * p.1 3) + (γ_b / S) * p.2 1,
          -(a 2 / S) * Real.sqrt (2 * g * p.1 2) + ((1 - γ_b) / S) * p.2 1,
          -(a 3 / S) * Real.sqrt (2 * g * p.1 3) + ((1 - γₐ) / S) * p.2 0] j) := by
    refine continuous_pi fun j ↦ ?_
    have hh (k : Fin 4) :
        Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1 k) :=
      (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hq (k : Fin 2) :
        Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.2 k) :=
      (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have hs (k : Fin 4) : Continuous (fun p : EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (2 * g * p.1 k)) :=
      Real.continuous_sqrt.comp (continuous_const.mul (hh k))
    fin_cases j
    · simpa using by fun_prop
    · simpa using by fun_prop
    · simpa using by fun_prop
    · simpa using by fun_prop
  have hvec : Function.uncurry (fourTanksVectorField a S g γₐ γ_b) = fun p ↦
      WithLp.toLp 2 (fun j : Fin 4 ↦
        ![-(a 0 / S) * Real.sqrt (2 * g * p.1 0) +
            (a 2 / S) * Real.sqrt (2 * g * p.1 2) + (γₐ / S) * p.2 0,
          -(a 1 / S) * Real.sqrt (2 * g * p.1 1) +
            (a 3 / S) * Real.sqrt (2 * g * p.1 3) + (γ_b / S) * p.2 1,
          -(a 2 / S) * Real.sqrt (2 * g * p.1 2) + ((1 - γ_b) / S) * p.2 1,
          -(a 3 / S) * Real.sqrt (2 * g * p.1 3) + ((1 - γₐ) / S) * p.2 0] j) := by
    funext p
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> rfl
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp hcoord

/-- RK4 sampled-data transition map for the four-tanks system (line 428). -/
noncomputable def fourTanksRK4Step (a : Fin 4 → ℝ) (S g γₐ γ_b dt : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  controlRK4Step (fourTanksVectorField a S g γₐ γ_b) dt h q

/-- Unfolding definition of `fourTanksRK4Step`. -/
theorem fourTanksRK4Step_def (a : Fin 4 → ℝ) (S g γₐ γ_b dt : ℝ)
    (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)) :
    fourTanksRK4Step a S g γₐ γ_b dt h q =
      controlRK4Step (fourTanksVectorField a S g γₐ γ_b) dt h q := by
  rfl

/-- Sampling interval $\Delta t = 25\,\mathrm{s}$ (Section 5.2, line 427). -/
def fourTanksDt : ℝ := 25

/-- Unfolding definition of `fourTanksDt`. -/
theorem fourTanksDt_def : fourTanksDt = 25 := by
  rfl

/-- Joint continuity of `fourTanksRK4Step a S g γₐ γ_b dt` on $\mathbb{R}^4 \times \mathbb{R}^2$.
-/
theorem continuous_fourTanksRK4Step (a : Fin 4 → ℝ) (S g γₐ γ_b dt : ℝ) :
    Continuous (Function.uncurry (fourTanksRK4Step a S g γₐ γ_b dt)) :=
  continuous_controlRK4Step (continuous_fourTanksVectorField a S g γₐ γ_b) dt

/-- Exact discrete-time RK4 equilibrium preservation for `fourTanksRK4Step`. -/
theorem isSystemEquilibrium_fourTanksRK4Step {a : Fin 4 → ℝ} {S g γₐ γ_b : ℝ}
    {h_bar : EuclideanSpace ℝ (Fin 4)} {q_bar : EuclideanSpace ℝ (Fin 2)}
    (heq : fourTanksVectorField a S g γₐ γ_b h_bar q_bar = 0) (dt : ℝ) :
    IsSystemEquilibrium (fourTanksRK4Step a S g γₐ γ_b dt) h_bar q_bar :=
  isSystemEquilibrium_controlRK4Step_of_vectorField_zero heq dt

/-- Controlled output map $r(h) = (h_1, h_2)^\top \in \mathbb{R}^2$ (Section 5.2, line 429). -/
def fourTanksOutput (h : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[h 0, h 1]

/-- Unfolding definition of `fourTanksOutput`. -/
theorem fourTanksOutput_def (h : EuclideanSpace ℝ (Fin 4)) :
    fourTanksOutput h = !₂[h 0, h 1] := by
  rfl

/-- First coordinate of `fourTanksOutput`. -/
@[simp, grind =]
theorem fourTanksOutput_apply_zero (h : EuclideanSpace ℝ (Fin 4)) :
    fourTanksOutput h 0 = h 0 := by
  rfl

/-- Second coordinate of `fourTanksOutput`. -/
@[simp, grind =]
theorem fourTanksOutput_apply_one (h : EuclideanSpace ℝ (Fin 4)) :
    fourTanksOutput h 1 = h 1 := by
  rfl

end FourTanksDynamics

/-! ### Analytical Steady-State Mass Balance, Uniqueness, and Existence -/

section EquilibriumAnalysis

/-- **Analytical Steady-State Mass-Balance Laws**: at any continuous-time equilibrium $(h, q)$ of
`fourTanksVectorField` with $S \neq 0$, upper-tank outflows equal valve splits and total inflow
$q_a + q_b$ equals total lower-tank outflow. -/
theorem fourTanks_equilibrium_inflow_eq_outflow {a : Fin 4 → ℝ} {S g γₐ γ_b : ℝ}
    (hS : S ≠ 0) {h : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 2)}
    (heq : fourTanksVectorField a S g γₐ γ_b h q = 0) :
    a 2 * Real.sqrt (2 * g * h 2) = (1 - γ_b) * q 1 ∧
      a 3 * Real.sqrt (2 * g * h 3) = (1 - γₐ) * q 0 ∧
      γₐ * q 0 + (1 - γ_b) * q 1 = a 0 * Real.sqrt (2 * g * h 0) ∧
      (1 - γₐ) * q 0 + γ_b * q 1 = a 1 * Real.sqrt (2 * g * h 1) ∧
      q 0 + q 1 = a 0 * Real.sqrt (2 * g * h 0) + a 1 * Real.sqrt (2 * g * h 1) := by
  have h0 : S * fourTanksVectorField a S g γₐ γ_b h q 0 = 0 := by rw [heq]; simp
  have h1 : S * fourTanksVectorField a S g γₐ γ_b h q 1 = 0 := by rw [heq]; simp
  have h2 : S * fourTanksVectorField a S g γₐ γ_b h q 2 = 0 := by rw [heq]; simp
  have h3 : S * fourTanksVectorField a S g γₐ γ_b h q 3 = 0 := by rw [heq]; simp
  rw [fourTanksVectorField_apply_zero] at h0
  rw [fourTanksVectorField_apply_one] at h1
  rw [fourTanksVectorField_apply_two] at h2
  rw [fourTanksVectorField_apply_three] at h3
  have eq0 : -a 0 * Real.sqrt (2 * g * h 0) + a 2 * Real.sqrt (2 * g * h 2) + γₐ * q 0 = 0 := by
    linear_combination (norm := (field_simp [hS]; ring)) h0
  have eq1 : -a 1 * Real.sqrt (2 * g * h 1) + a 3 * Real.sqrt (2 * g * h 3) + γ_b * q 1 = 0 := by
    linear_combination (norm := (field_simp [hS]; ring)) h1
  have eq2 : a 2 * Real.sqrt (2 * g * h 2) = (1 - γ_b) * q 1 := by
    have h2' : -a 2 * Real.sqrt (2 * g * h 2) + (1 - γ_b) * q 1 = 0 := by
      linear_combination (norm := (field_simp [hS]; ring)) h2
    linarith
  have eq3 : a 3 * Real.sqrt (2 * g * h 3) = (1 - γₐ) * q 0 := by
    have h3' : -a 3 * Real.sqrt (2 * g * h 3) + (1 - γₐ) * q 0 = 0 := by
      linear_combination (norm := (field_simp [hS]; ring)) h3
    linarith
  refine ⟨eq2, eq3, by linarith, by linarith, by linarith⟩

/-- **Unique Determination of Equilibrium Flows from Controlled Output**: when $S \neq 0$ and
$\gamma_a + \gamma_b \neq 1$, equal lower-tank outputs at two equilibria force identical flows
$q = q'$. -/
theorem fourTanks_equilibrium_unique_flows_of_output_eq {a : Fin 4 → ℝ} {S g γₐ γ_b : ℝ}
    (hS : S ≠ 0) (hγ : γₐ + γ_b ≠ 1)
    {h h' : EuclideanSpace ℝ (Fin 4)} {q q' : EuclideanSpace ℝ (Fin 2)}
    (heq : fourTanksVectorField a S g γₐ γ_b h q = 0)
    (heq' : fourTanksVectorField a S g γₐ γ_b h' q' = 0)
    (hout : fourTanksOutput h = fourTanksOutput h') :
    q = q' := by
  have hh0 : h 0 = h' 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hout
  have hh1 : h 1 = h' 1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hout
  rcases fourTanks_equilibrium_inflow_eq_outflow hS heq with ⟨_, _, hbal1, hbal2, _⟩
  rcases fourTanks_equilibrium_inflow_eq_outflow hS heq' with ⟨_, _, hbal1', hbal2', _⟩
  rw [hh0] at hbal1
  rw [hh1] at hbal2
  have hdet : γₐ + γ_b - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hq0 : (γₐ + γ_b - 1) * (q 0 - q' 0) = 0 := by
    linear_combination γ_b * (hbal1 - hbal1') - (1 - γ_b) * (hbal2 - hbal2')
  have hq1 : (γₐ + γ_b - 1) * (q 1 - q' 1) = 0 := by
    linear_combination -(1 - γₐ) * (hbal1 - hbal1') + γₐ * (hbal2 - hbal2')
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hq1).resolve_left hdet)

/-- **Full State-and-Input Equilibrium Uniqueness (Section 5.2, lines 430–431)**: for physically
nonnegative tank levels $h, h' \ge 0$, $a_i > 0$, $S \neq 0$, $g > 0$, and non-singular valve
splits $\gamma_a + \gamma_b \neq 1$, two equilibria with the same output $r(h) = r(h')$ have
$h = h'$ and $q = q'$. -/
theorem fourTanks_equilibrium_unique_state_and_flows_of_output_eq
    {a : Fin 4 → ℝ} {S g γₐ γ_b : ℝ}
    (ha : ∀ i, 0 < a i) (hS : S ≠ 0) (hg : 0 < g) (hγ : γₐ + γ_b ≠ 1)
    {h h' : EuclideanSpace ℝ (Fin 4)} {q q' : EuclideanSpace ℝ (Fin 2)}
    (hh_nonneg : ∀ i, 0 ≤ h i) (hh'_nonneg : ∀ i, 0 ≤ h' i)
    (heq : fourTanksVectorField a S g γₐ γ_b h q = 0)
    (heq' : fourTanksVectorField a S g γₐ γ_b h' q' = 0)
    (hout : fourTanksOutput h = fourTanksOutput h') :
    h = h' ∧ q = q' := by
  have hq : q = q' := fourTanks_equilibrium_unique_flows_of_output_eq hS hγ heq heq' hout
  subst hq
  rcases fourTanks_equilibrium_inflow_eq_outflow hS heq with ⟨hu2, hu3, _, _, _⟩
  rcases fourTanks_equilibrium_inflow_eq_outflow hS heq' with ⟨hu2', hu3', _, _, _⟩
  have hh0 : h 0 = h' 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hout
  have hh1 : h 1 = h' 1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hout
  have hsq2 : Real.sqrt (2 * g * h 2) = Real.sqrt (2 * g * h' 2) :=
    mul_left_cancel₀ (ne_of_gt (ha 2)) (hu2.trans hu2'.symm)
  have hsq3 : Real.sqrt (2 * g * h 3) = Real.sqrt (2 * g * h' 3) :=
    mul_left_cancel₀ (ne_of_gt (ha 3)) (hu3.trans hu3'.symm)
  have hh2_mul : 2 * g * h 2 = 2 * g * h' 2 :=
    (Real.sqrt_inj (mul_nonneg (by positivity) (hh_nonneg 2))
      (mul_nonneg (by positivity) (hh'_nonneg 2))).mp hsq2
  have hh3_mul : 2 * g * h 3 = 2 * g * h' 3 :=
    (Real.sqrt_inj (mul_nonneg (by positivity) (hh_nonneg 3))
      (mul_nonneg (by positivity) (hh'_nonneg 3))).mp hsq3
  have hh2 : h 2 = h' 2 := mul_left_cancel₀ (by positivity) hh2_mul
  have hh3 : h 3 = h' 3 := mul_left_cancel₀ (by positivity) hh3_mul
  refine ⟨PiLp.ext fun i ↦ ?_, rfl⟩
  fin_cases i
  · exact hh0
  · exact hh1
  · exact hh2
  · exact hh3

/-- **Exact Equilibrium Existence Criterion from Desired Lower-Tank Levels**: for $a_i > 0$,
$S \neq 0$, $g > 0$, $\gamma_a, \gamma_b \in (0, 1)$, $\gamma_a + \gamma_b \neq 1$, and desired
nonnegative output $y = (y_0, y_1)^\top \ge 0$, if the uniquely solved valve inflows $q_0, q_1$ are
nonnegative then there exists a nonnegative physical equilibrium $(h, q)$ satisfying
`fourTanksVectorField ... h q = 0` and `fourTanksOutput h = y`. -/
theorem fourTanks_exists_equilibrium_of_output
    {a : Fin 4 → ℝ} {S g γₐ γ_b : ℝ}
    (ha : ∀ i, 0 < a i) (hS : S ≠ 0) (hg : 0 < g)
    (hγₐ_lt : γₐ < 1) (hγ_b_lt : γ_b < 1) (hγ : γₐ + γ_b ≠ 1)
    (y : EuclideanSpace ℝ (Fin 2)) (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1)
    (hq0_nonneg :
      0 ≤ (γ_b * (a 0 * Real.sqrt (2 * g * y 0)) -
        (1 - γ_b) * (a 1 * Real.sqrt (2 * g * y 1))) / (γₐ + γ_b - 1))
    (hq1_nonneg :
      0 ≤ (γₐ * (a 1 * Real.sqrt (2 * g * y 1)) -
        (1 - γₐ) * (a 0 * Real.sqrt (2 * g * y 0))) / (γₐ + γ_b - 1)) :
    ∃ (h : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 ≤ h i) ∧ (∀ i, 0 ≤ q i) ∧
        fourTanksVectorField a S g γₐ γ_b h q = 0 ∧ fourTanksOutput h = y := by
  let b0 : ℝ := a 0 * Real.sqrt (2 * g * y 0)
  let b1 : ℝ := a 1 * Real.sqrt (2 * g * y 1)
  let d : ℝ := γₐ + γ_b - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hγ
  let q0 : ℝ := (γ_b * b0 - (1 - γ_b) * b1) / d
  let q1 : ℝ := (γₐ * b1 - (1 - γₐ) * b0) / d
  let q : EuclideanSpace ℝ (Fin 2) := !₂[q0, q1]
  let h2 : ℝ := ((1 - γ_b) * q1 / a 2) ^ 2 / (2 * g)
  let h3 : ℝ := ((1 - γₐ) * q0 / a 3) ^ 2 / (2 * g)
  let h : EuclideanSpace ℝ (Fin 4) := !₂[y 0, y 1, h2, h3]
  refine ⟨h, q, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hy0
    · exact hy1
    · dsimp [h, h2]; positivity
    · dsimp [h, h3]; positivity
  · intro i
    fin_cases i
    · exact hq0_nonneg
    · exact hq1_nonneg
  · have h2g_ne : 2 * g ≠ 0 := by positivity
    have hsq2 : a 2 * Real.sqrt (2 * g * h2) = (1 - γ_b) * q1 := by
      have harg : 2 * g * h2 = ((1 - γ_b) * q1 / a 2) ^ 2 := by
        dsimp [h2]
        field_simp [h2g_ne]
      rw [harg, Real.sqrt_sq (div_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hγ_b_lt)) hq1_nonneg)
        (le_of_lt (ha 2))), mul_div_cancel₀ _ (ne_of_gt (ha 2))]
    have hsq3 : a 3 * Real.sqrt (2 * g * h3) = (1 - γₐ) * q0 := by
      have harg : 2 * g * h3 = ((1 - γₐ) * q0 / a 3) ^ 2 := by
        dsimp [h3]
        field_simp [h2g_ne]
      rw [harg, Real.sqrt_sq (div_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hγₐ_lt)) hq0_nonneg)
        (le_of_lt (ha 3))), mul_div_cancel₀ _ (ne_of_gt (ha 3))]
    have hsys0 : γₐ * q0 + (1 - γ_b) * q1 = b0 := by
      dsimp [q0, q1]
      field_simp [hd]
      dsimp [d]
      ring
    have hsys1 : (1 - γₐ) * q0 + γ_b * q1 = b1 := by
      dsimp [q0, q1]
      field_simp [hd]
      dsimp [d]
      ring
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change -(a 0 / S) * Real.sqrt (2 * g * y 0) + (a 2 / S) * Real.sqrt (2 * g * h2) +
          (γₐ / S) * q0 = 0
      have hmul : S * (-(a 0 / S) * Real.sqrt (2 * g * y 0) +
          (a 2 / S) * Real.sqrt (2 * g * h2) + (γₐ / S) * q0) = 0 := by
        calc S * (-(a 0 / S) * Real.sqrt (2 * g * y 0) +
            (a 2 / S) * Real.sqrt (2 * g * h2) + (γₐ / S) * q0)
            = -b0 + a 2 * Real.sqrt (2 * g * h2) + γₐ * q0 := by
              dsimp [b0]; field_simp [hS]
        _ = -b0 + (1 - γ_b) * q1 + γₐ * q0 := by rw [hsq2]
        _ = 0 := by linarith [hsys0]
      exact (mul_eq_zero.mp hmul).resolve_left hS
    · change -(a 1 / S) * Real.sqrt (2 * g * y 1) + (a 3 / S) * Real.sqrt (2 * g * h3) +
          (γ_b / S) * q1 = 0
      have hmul : S * (-(a 1 / S) * Real.sqrt (2 * g * y 1) +
          (a 3 / S) * Real.sqrt (2 * g * h3) + (γ_b / S) * q1) = 0 := by
        calc S * (-(a 1 / S) * Real.sqrt (2 * g * y 1) +
            (a 3 / S) * Real.sqrt (2 * g * h3) + (γ_b / S) * q1)
            = -b1 + a 3 * Real.sqrt (2 * g * h3) + γ_b * q1 := by
              dsimp [b1]; field_simp [hS]
        _ = -b1 + (1 - γₐ) * q0 + γ_b * q1 := by rw [hsq3]
        _ = 0 := by linarith [hsys1]
      exact (mul_eq_zero.mp hmul).resolve_left hS
    · change -(a 2 / S) * Real.sqrt (2 * g * h2) + ((1 - γ_b) / S) * q1 = 0
      have hmul : S * (-(a 2 / S) * Real.sqrt (2 * g * h2) + ((1 - γ_b) / S) * q1) = 0 := by
        calc S * (-(a 2 / S) * Real.sqrt (2 * g * h2) + ((1 - γ_b) / S) * q1)
            = -(a 2 * Real.sqrt (2 * g * h2)) + (1 - γ_b) * q1 := by
              field_simp [hS]
        _ = 0 := by rw [hsq2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hS
    · change -(a 3 / S) * Real.sqrt (2 * g * h3) + ((1 - γₐ) / S) * q0 = 0
      have hmul : S * (-(a 3 / S) * Real.sqrt (2 * g * h3) + ((1 - γₐ) / S) * q0) = 0 := by
        calc S * (-(a 3 / S) * Real.sqrt (2 * g * h3) + ((1 - γₐ) / S) * q0)
            = -(a 3 * Real.sqrt (2 * g * h3)) + (1 - γₐ) * q0 := by
              field_simp [hS]
        _ = 0 := by rw [hsq3]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hS
  · refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> rfl

end EquilibriumAnalysis

/-! ### Domains, Paper Equilibrium Constants, Witness Parameters, and Coordinate Shifts -/

section DomainsAndWitness

/-- Compact convex state sampling domain $\Omega = [0.2, 1.36]^2 \times [0.2, 1.30]^2 \subset
\mathbb{R}^4$ (Section 5.2, line 434). -/
def fourTanksDomain : Set (EuclideanSpace ℝ (Fin 4)) :=
  {h | (2 / 10 ≤ h 0 ∧ h 0 ≤ 136 / 100) ∧ (2 / 10 ≤ h 1 ∧ h 1 ≤ 136 / 100) ∧
       (2 / 10 ≤ h 2 ∧ h 2 ≤ 130 / 100) ∧ (2 / 10 ≤ h 3 ∧ h 3 ≤ 130 / 100)}

/-- Membership characterization for `fourTanksDomain`. -/
@[simp, grind =]
theorem mem_fourTanksDomain_iff (h : EuclideanSpace ℝ (Fin 4)) :
    h ∈ fourTanksDomain ↔
      (2 / 10 ≤ h 0 ∧ h 0 ≤ 136 / 100) ∧ (2 / 10 ≤ h 1 ∧ h 1 ≤ 136 / 100) ∧
      (2 / 10 ≤ h 2 ∧ h 2 ≤ 130 / 100) ∧ (2 / 10 ≤ h 3 ∧ h 3 ≤ 130 / 100) := by
  rfl

/-- `fourTanksDomain` is compact in $\mathbb{R}^4$. -/
theorem isCompact_fourTanksDomain : IsCompact fourTanksDomain := by
  have hclosed : IsClosed fourTanksDomain := by
    have h_eq : fourTanksDomain =
        {h : EuclideanSpace ℝ (Fin 4) | h 0 ∈ Set.Icc (2 / 10 : ℝ) (136 / 100)} ∩
        {h : EuclideanSpace ℝ (Fin 4) | h 1 ∈ Set.Icc (2 / 10 : ℝ) (136 / 100)} ∩
        {h : EuclideanSpace ℝ (Fin 4) | h 2 ∈ Set.Icc (2 / 10 : ℝ) (130 / 100)} ∩
        {h : EuclideanSpace ℝ (Fin 4) | h 3 ∈ Set.Icc (2 / 10 : ℝ) (130 / 100)} := by
      ext h
      simp [mem_fourTanksDomain_iff, Set.mem_Icc, and_assoc]
    rw [h_eq]
    have hc (k : Fin 4) (lo hi : ℝ) :
        IsClosed {h : EuclideanSpace ℝ (Fin 4) | h k ∈ Set.Icc lo hi} :=
      isClosed_Icc.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
    exact (((hc 0 _ _).inter (hc 1 _ _)).inter (hc 2 _ _)).inter (hc 3 _ _)
  have hsub : fourTanksDomain ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 3 := by
    intro h hh
    rcases hh with ⟨hh0, hh1, hh2, hh3⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖h‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have b0 : (h 0) ^ 2 ≤ (136 / 100 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hh0.1]) hh0.2
      have b1 : (h 1) ^ 2 ≤ (136 / 100 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hh1.1]) hh1.2
      have b2 : (h 2) ^ 2 ≤ (130 / 100 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hh2.1]) hh2.2
      have b3 : (h 3) ^ 2 ≤ (130 / 100 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hh3.1]) hh3.2
      nlinarith
    nlinarith [norm_nonneg h]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 3).of_isClosed_subset hclosed hsub

/-- `fourTanksDomain` is convex in $\mathbb{R}^4$. -/
theorem convex_fourTanksDomain : Convex ℝ fourTanksDomain := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3⟩
  simp only [mem_fourTanksDomain_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Physical input constraint set $\mathbb{U} = [0, 3.26] \times [0, 4] \subset \mathbb{R}^2$
(Section 5.2, line 429). -/
def fourTanksInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 0 ∧ q 0 ≤ 326 / 100 ∧ 0 ≤ q 1 ∧ q 1 ≤ 4}

/-- Membership characterization for `fourTanksInputSet`. -/
@[simp, grind =]
theorem mem_fourTanksInputSet_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ fourTanksInputSet ↔ 0 ≤ q 0 ∧ q 0 ≤ 326 / 100 ∧ 0 ≤ q 1 ∧ q 1 ≤ 4 := by
  rfl

/-- `fourTanksInputSet` is compact in $\mathbb{R}^2$. -/
theorem isCompact_fourTanksInputSet : IsCompact fourTanksInputSet := by
  have hclosed : IsClosed fourTanksInputSet := by
    have h_eq : fourTanksInputSet =
        {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Icc (0 : ℝ) (326 / 100)} ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Set.Icc (0 : ℝ) 4} := by
      ext q
      simp [mem_fourTanksInputSet_iff, Set.mem_Icc, and_assoc]
    rw [h_eq]
    have hc (k : Fin 2) (lo hi : ℝ) :
        IsClosed {q : EuclideanSpace ℝ (Fin 2) | q k ∈ Set.Icc lo hi} :=
      isClosed_Icc.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
    exact (hc 0 _ _).inter (hc 1 _ _)
  have hsub : fourTanksInputSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q‖ ^ 2 ≤ 6 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
    nlinarith [norm_nonneg q]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6).of_isClosed_subset hclosed hsub

/-- `fourTanksInputSet` is convex in $\mathbb{R}^2$. -/
theorem convex_fourTanksInputSet : Convex ℝ fourTanksInputSet := by
  intro u hu v hv a b ha hb hab
  simp only [mem_fourTanksInputSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Sufficient condition for strict interior membership in `fourTanksInputSet`. -/
theorem mem_interior_fourTanksInputSet_of_lt {q : EuclideanSpace ℝ (Fin 2)}
    (hq0_lo : 0 < q 0) (hq0_hi : q 0 < 326 / 100) (hq1_lo : 0 < q 1) (hq1_hi : q 1 < 4) :
    q ∈ interior fourTanksInputSet := by
  let ε : ℝ := min (min (q 0) (326 / 100 - q 0)) (min (q 1) (4 - q 1))
  have hε : 0 < ε :=
    lt_min (lt_min hq0_lo (sub_pos.mpr hq0_hi)) (lt_min hq1_lo (sub_pos.mpr hq1_hi))
  refine mem_interior.mpr ⟨Metric.ball q ε, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hle (i : Fin 2) : |x i - q i| ≤ ‖x - q‖ := by
    have hsq : (x i - q i) ^ 2 ≤ ‖x - q‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
      fin_cases i
      · change (x 0 - q 0) ^ 2 ≤ (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2
        linarith [sq_nonneg (x 1 - q 1)]
      · change (x 1 - q 1) ^ 2 ≤ (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2
        linarith [sq_nonneg (x 0 - q 0)]
    have ha : |x i - q i| ^ 2 = (x i - q i) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (x i - q i), norm_nonneg (x - q)]
  have h0 : |x 0 - q 0| < ε := (hle 0).trans_lt hx
  have h1 : |x 1 - q 1| < ε := (hle 1).trans_lt hx
  have hε0_lo : ε ≤ q 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0_hi : ε ≤ 326 / 100 - q 0 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1_lo : ε ≤ q 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1_hi : ε ≤ 4 - q 1 := (min_le_right _ _).trans (min_le_right _ _)
  rcases abs_lt.mp h0 with ⟨h0a, h0b⟩
  rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Shifted and scaled input box $[-2, 2]^2 \subset \mathbb{R}^2$ (Section 5.2, line 433). -/
def fourTanksScaledInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∀ i : Fin 2, -2 ≤ u i ∧ u i ≤ 2}

/-- Membership characterization for `fourTanksScaledInputSet`. -/
@[simp, grind =]
theorem mem_fourTanksScaledInputSet_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ fourTanksScaledInputSet ↔ ∀ i : Fin 2, -2 ≤ u i ∧ u i ≤ 2 := by
  rfl

/-- Initial state $x^0 = (1.0, 1.0, 1.0, 1.0)^\top \in \Omega$ (Section 5.2, line 436). -/
def fourTanksInitState : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 1, 1]

/-- `fourTanksInitState` belongs to `fourTanksDomain`. -/
theorem fourTanksInitState_mem_domain : fourTanksInitState ∈ fourTanksDomain := by
  simp [fourTanksInitState, mem_fourTanksDomain_iff]; norm_num

/-- Approximated equilibrium state $\tilde{x} = (0.65, 0.66, 0.65, 0.66)^\top$ (line 429). -/
noncomputable def fourTanksApproxState : EuclideanSpace ℝ (Fin 4) :=
  !₂[65 / 100, 66 / 100, 65 / 100, 66 / 100]

/-- `fourTanksApproxState` belongs to `fourTanksDomain`. -/
theorem fourTanksApproxState_mem_domain : fourTanksApproxState ∈ fourTanksDomain := by
  simp [fourTanksApproxState, mem_fourTanksDomain_iff]; norm_num

/-- Approximated equilibrium input $\tilde{u} = (1.63, 2.0)^\top$ (line 429). -/
noncomputable def fourTanksApproxInput : EuclideanSpace ℝ (Fin 2) := !₂[163 / 100, 2]

/-- `fourTanksApproxInput` lies strictly in $\mathrm{interior}(\mathbb{U})$. -/
theorem fourTanksApproxInput_mem_interior :
    fourTanksApproxInput ∈ interior fourTanksInputSet :=
  mem_interior_fourTanksInputSet_of_lt (by norm_num [fourTanksApproxInput])
    (by norm_num [fourTanksApproxInput]) (by norm_num [fourTanksApproxInput])
    (by norm_num [fourTanksApproxInput])

/-- Desired controlled output setpoint $\bar{y}_\mathrm{c} = (0.65, 0.66)^\top$ (line 429). -/
noncomputable def fourTanksSetpoint : EuclideanSpace ℝ (Fin 2) := !₂[65 / 100, 66 / 100]

/-- True steady-state equilibrium levels $\bar{x} = (0.65, 0.66, 0.6417, 0.6882)^\top$ (line 431).
-/
noncomputable def fourTanksRealState : EuclideanSpace ℝ (Fin 4) :=
  !₂[65 / 100, 66 / 100, 6417 / 10000, 6882 / 10000]

/-- `fourTanksRealState` belongs to `fourTanksDomain` and attains `fourTanksSetpoint`. -/
theorem fourTanksRealState_mem_domain : fourTanksRealState ∈ fourTanksDomain := by
  simp [fourTanksRealState, mem_fourTanksDomain_iff]; norm_num

/-- `fourTanksOutput fourTanksRealState = fourTanksSetpoint`. -/
@[simp, grind =]
theorem fourTanksOutput_realState : fourTanksOutput fourTanksRealState = fourTanksSetpoint := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

/-- True steady-state equilibrium flows $\bar{u} = (1.666, 1.974)^\top$ (line 431). -/
noncomputable def fourTanksRealInput : EuclideanSpace ℝ (Fin 2) := !₂[1666 / 1000, 1974 / 1000]

/-- `fourTanksRealInput` lies strictly in $\mathrm{interior}(\mathbb{U})$. -/
theorem fourTanksRealInput_mem_interior :
    fourTanksRealInput ∈ interior fourTanksInputSet :=
  mem_interior_fourTanksInputSet_of_lt (by norm_num [fourTanksRealInput])
    (by norm_num [fourTanksRealInput]) (by norm_num [fourTanksRealInput])
    (by norm_num [fourTanksRealInput])

/-- Exact calibrated orifice cross-sections `a : Fin 4 → ℝ` satisfying eq. `(11)` with $S = 1$,
$g = 9.81$, $\gamma_a = 0.3$, $\gamma_b = 0.4$ at the exact reported equilibrium
$(\bar{x}, \bar{u}) = ((0.65, 0.66, 0.6417, 0.6882)^\top, (1.666, 1.974)^\top)$ (line 431). -/
noncomputable def fourTanksWitnessA (i : Fin 4) : ℝ :=
  ![(16842 / 10000 : ℝ), 19558 / 10000, 11844 / 10000, 11662 / 10000] i /
    Real.sqrt (2 * (981 / 100) * fourTanksRealState i)

/-- Every witness orifice area `fourTanksWitnessA i` is strictly positive. -/
theorem fourTanksWitnessA_pos (i : Fin 4) : 0 < fourTanksWitnessA i := by
  dsimp [fourTanksWitnessA]
  fin_cases i <;>
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num [fourTanksRealState]))

/-- Exact steady-state verification: `(fourTanksRealState, fourTanksRealInput)` is an exact
continuous-time equilibrium of `fourTanksVectorField fourTanksWitnessA 1 (981/100) (3/10) (2/5)`.
-/
theorem fourTanksVectorField_witness_equilibrium :
    fourTanksVectorField fourTanksWitnessA 1 (981 / 100) (3 / 10) (2 / 5)
      fourTanksRealState fourTanksRealInput = 0 := by
  have hmul (i : Fin 4) :
      fourTanksWitnessA i * Real.sqrt (2 * (981 / 100) * fourTanksRealState i) =
        ![(16842 / 10000 : ℝ), 19558 / 10000, 11844 / 10000, 11662 / 10000] i := by
    have hpos : Real.sqrt (2 * (981 / 100) * fourTanksRealState i) ≠ 0 := by
      fin_cases i <;>
        exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num [fourTanksRealState]))
    exact div_mul_cancel₀ _ hpos
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change -(fourTanksWitnessA 0 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 0) +
        (fourTanksWitnessA 2 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 2) +
        ((3 / 10 : ℝ) / 1) * fourTanksRealInput 0 = 0
    simp only [div_one, neg_mul, hmul 0, hmul 2]
    norm_num [fourTanksRealInput]
  · change -(fourTanksWitnessA 1 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 1) +
        (fourTanksWitnessA 3 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 3) +
        ((2 / 5 : ℝ) / 1) * fourTanksRealInput 1 = 0
    simp only [div_one, neg_mul, hmul 1, hmul 3]
    norm_num [fourTanksRealInput]
  · change -(fourTanksWitnessA 2 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 2) +
        ((1 - (2 / 5 : ℝ)) / 1) * fourTanksRealInput 1 = 0
    simp only [div_one, neg_mul, hmul 2]
    norm_num [fourTanksRealInput]
  · change -(fourTanksWitnessA 3 / 1) * Real.sqrt (2 * (981 / 100) * fourTanksRealState 3) +
        ((1 - (3 / 10 : ℝ)) / 1) * fourTanksRealInput 0 = 0
    simp only [div_one, neg_mul, hmul 3]
    norm_num [fourTanksRealInput]

/-- State coordinate shift $x \mapsto x - x_{\mathrm{ref}}$ centering the equilibrium at $0$
(Section 5.2, lines 433 and 435). -/
def shiftState {n : ℕ} (x_ref x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - x_ref

/-- At $x = x_{\mathrm{ref}}$, `shiftState` vanishes. -/
@[simp, grind =]
theorem shiftState_self {n : ℕ} (x_ref : EuclideanSpace ℝ (Fin n)) :
    shiftState x_ref x_ref = 0 :=
  sub_self x_ref

/-- Input shift-and-scale transformation $u_i \mapsto \frac{4 (u_i - u_{\mathrm{ref}, i})}{u_{\max,
i}}$ mapping $[0, 3.26] \times [0, 4]$ onto $[-2, 2]^2$ (Section 5.2, line 433). -/
noncomputable def shiftScaleInput {m : ℕ} (u_ref u_max u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  toLp 2 fun i ↦ 4 * (u i - u_ref i) / u_max i

/-- At $u = u_{\mathrm{ref}}$, `shiftScaleInput` vanishes. -/
@[simp, grind =]
theorem shiftScaleInput_self {m : ℕ} (u_ref u_max : EuclideanSpace ℝ (Fin m)) :
    shiftScaleInput u_ref u_max u_ref = 0 := by
  refine PiLp.ext fun i ↦ ?_
  change 4 * (u_ref i - u_ref i) / u_max i = 0
  simp

/-- `shiftScaleInput !₂[1.63, 2] !₂[3.26, 4]` maps `fourTanksInputSet` bijectively onto
`fourTanksScaledInputSet`. -/
theorem shiftScaleInput_bijOn :
    Set.BijOn (shiftScaleInput fourTanksApproxInput !₂[326 / 100, 4])
      fourTanksInputSet fourTanksScaledInputSet := by
  let u_max : EuclideanSpace ℝ (Fin 2) := !₂[326 / 100, 4]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    !₂[163 / 100 + (326 / 100) / 4 * v 0, 2 + v 1]
  refine Set.BijOn.mk ?_ ?_ ?_
  · intro q hq i
    rcases hq with ⟨hq0_lo, hq0_hi, hq1_lo, hq1_hi⟩
    fin_cases i
    · change -2 ≤ 4 * (q 0 - fourTanksApproxInput 0) / u_max 0 ∧
        4 * (q 0 - fourTanksApproxInput 0) / u_max 0 ≤ 2
      have ha : fourTanksApproxInput 0 = 163 / 100 := rfl
      have hm : u_max 0 = 326 / 100 := rfl
      rw [ha, hm]; constructor <;> linarith
    · change -2 ≤ 4 * (q 1 - fourTanksApproxInput 1) / u_max 1 ∧
        4 * (q 1 - fourTanksApproxInput 1) / u_max 1 ≤ 2
      have ha : fourTanksApproxInput 1 = 2 := rfl
      have hm : u_max 1 = 4 := rfl
      rw [ha, hm]; constructor <;> linarith
  · intro q₁ _ q₂ _ heq
    refine PiLp.ext fun i ↦ ?_
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) heq
    fin_cases i
    · change q₁ 0 = q₂ 0
      change 4 * (q₁ 0 - fourTanksApproxInput 0) / u_max 0 =
        4 * (q₂ 0 - fourTanksApproxInput 0) / u_max 0 at hi
      have hm : u_max 0 = 326 / 100 := rfl
      rw [hm] at hi; linarith
    · change q₁ 1 = q₂ 1
      change 4 * (q₁ 1 - fourTanksApproxInput 1) / u_max 1 =
        4 * (q₂ 1 - fourTanksApproxInput 1) / u_max 1 at hi
      have hm : u_max 1 = 4 := rfl
      rw [hm] at hi; linarith
  · intro v hv
    refine ⟨g v, ?_, ?_⟩
    · have h0 := hv 0
      have h1 := hv 1
      refine ⟨by dsimp [g]; linarith, by dsimp [g]; linarith,
        by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    · refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · change 4 * ((163 / 100 + (326 / 100) / 4 * v 0) - 163 / 100) / (326 / 100) = v 0
        ring
      · change 4 * ((2 + v 1) - 2) / 4 = v 1
        ring

end DomainsAndWitness

/-! ### Quadratic Observable Dictionary, Stage Cost, and Benchmark Verification -/

section DictionaryAndBenchmark

/-- The 15-element quadratic 4D monomial dictionary ($M = 14, M + 1 = 15$, Section 5.2, line 434)
containing all monomials of degree $\le 2$ in $x \in \mathbb{R}^4$. -/
def fourTanksQuadDictionary (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 15) :=
  !₂[1, x 0, x 1, x 2, x 3,
     (x 0) ^ 2, x 0 * x 1, x 0 * x 2, x 0 * x 3,
     (x 1) ^ 2, x 1 * x 2, x 1 * x 3,
     (x 2) ^ 2, x 2 * x 3, (x 3) ^ 2]

/-- Unfolding definition of `fourTanksQuadDictionary`. -/
theorem fourTanksQuadDictionary_def (x : EuclideanSpace ℝ (Fin 4)) :
    fourTanksQuadDictionary x =
      !₂[1, x 0, x 1, x 2, x 3,
         (x 0) ^ 2, x 0 * x 1, x 0 * x 2, x 0 * x 3,
         (x 1) ^ 2, x 1 * x 2, x 1 * x 3,
         (x 2) ^ 2, x 2 * x 3, (x 3) ^ 2] := by
  rfl

/-- Constant observable $\psi_0(x) = 1$ in `fourTanksQuadDictionary`. -/
@[simp, grind =]
theorem fourTanksQuadDictionary_zero (x : EuclideanSpace ℝ (Fin 4)) :
    fourTanksQuadDictionary x 0 = 1 := by
  rfl

/-- `fourTanksQuadDictionary` satisfies `IsStandardDictionary` ($4 \le 14$). -/
theorem isStandardDictionary_fourTanksQuadDictionary :
    IsStandardDictionary fourTanksQuadDictionary (by decide : 4 ≤ 14) where
  zero_eq_one _ := rfl
  coord_eq x j := by fin_cases j <;> rfl

/-- All 14 non-constant observables in `fourTanksQuadDictionary` vanish at $x = 0$. -/
@[simp, grind =]
theorem fourTanksQuadDictionary_origin_succ (j : Fin 14) :
    fourTanksQuadDictionary 0 j.succ = 0 := by
  fin_cases j <;> simp [fourTanksQuadDictionary_def]

/-- Global continuity of `fourTanksQuadDictionary`. -/
theorem continuous_fourTanksQuadDictionary : Continuous fourTanksQuadDictionary := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ fun k : Fin 15 ↦
      ![(1 : ℝ), x 0, x 1, x 2, x 3,
        (x 0) ^ 2, x 0 * x 1, x 0 * x 2, x 0 * x 3,
        (x 1) ^ 2, x 1 * x 2, x 1 * x 3,
        (x 2) ^ 2, x 2 * x 3, (x 3) ^ 2] k) := by
    refine continuous_pi fun k ↦ ?_
    have h (j : Fin 4) : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) :=
      (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
    fin_cases k <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val] <;> fun_prop
  have hvec : fourTanksQuadDictionary = fun x ↦ WithLp.toLp 2 (fun k : Fin 15 ↦
      ![(1 : ℝ), x 0, x 1, x 2, x 3,
        (x 0) ^ 2, x 0 * x 1, x 0 * x 2, x 0 * x 3,
        (x 1) ^ 2, x 1 * x 2, x 1 * x 3,
        (x 2) ^ 2, x 2 * x 3, (x 3) ^ 2] k) := by
    funext x
    refine PiLp.ext fun k ↦ ?_
    rfl
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 15 ↦ ℝ)).comp hcoord

/-- The 15 observables of `fourTanksQuadDictionary` realized as bounded continuous functions in
$C_b(\Omega)$ on the compact domain $\Omega = [0.2, 1.36]^2 \times [0.2, 1.30]^2$. -/
noncomputable def fourTanksQuadObsBounded (j : Fin 15) : ↥fourTanksDomain →ᵇ ℝ :=
  @BoundedContinuousFunction.mkOfCompact (↥fourTanksDomain) ℝ _ _
    (isCompact_iff_compactSpace.mp isCompact_fourTanksDomain)
    ⟨fun x ↦ fourTanksQuadDictionary x.1 j,
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        continuous_fourTanksQuadDictionary)).comp continuous_subtype_val⟩

/-- Pointwise evaluation of `fourTanksQuadObsBounded`. -/
@[simp, grind =]
theorem fourTanksQuadObsBounded_apply (j : Fin 15) (x : ↥fourTanksDomain) :
    fourTanksQuadObsBounded j x = fourTanksQuadDictionary x.1 j := by
  rfl

private def fourTanksExpTuple (k : Fin 15) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (2, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1),
    (0, 2, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1),
    (0, 0, 2, 0), (0, 0, 1, 1), (0, 0, 0, 2)] k

private def fourTanksExpIndex (a b c d : Fin 3) : Fin 15 :=
  if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 0
  else if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1
  else if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 then 2
  else if a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 then 3
  else if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 then 4
  else if a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 5
  else if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0 then 6
  else if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 then 7
  else if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 then 8
  else if a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0 then 9
  else if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 then 10
  else if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1 then 11
  else if a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0 then 12
  else if a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1 then 13
  else 14

/-- Explicit bijection between `Fin 15` and the degree-`≤ 2` 4-variable exponent tuples
(Section 5.2, line 434). -/
def fourTanksQuadMonomialExps :
    Fin 15 ≃ {e : Fin 3 × Fin 3 × Fin 3 × Fin 3 // e.1.1 + e.2.1.1 + e.2.2.1.1 + e.2.2.2.1 ≤ 2}
    where
  toFun k := ⟨fourTanksExpTuple k, by fin_cases k <;> decide⟩
  invFun e := fourTanksExpIndex e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2
  left_inv k := by fin_cases k <;> decide
  right_inv e := by
    rcases e with ⟨⟨a, b, c, d⟩, habcd⟩
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact False.elim (by revert habcd; decide) | rfl

/-- Every entry of `fourTanksQuadDictionary x` equals the corresponding monomial in $x_0, \dots,
x_3$. -/
theorem fourTanksQuadDictionary_eq_monomial (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 15) :
    fourTanksQuadDictionary x k =
      (x 0) ^ (fourTanksQuadMonomialExps k).1.1.1 *
        (x 1) ^ (fourTanksQuadMonomialExps k).1.2.1.1 *
        (x 2) ^ (fourTanksQuadMonomialExps k).1.2.2.1.1 *
        (x 3) ^ (fourTanksQuadMonomialExps k).1.2.2.2.1 := by
  fin_cases k <;>
    simp [fourTanksQuadDictionary_def, fourTanksQuadMonomialExps, fourTanksExpTuple, pow_two]

/-- The set of 4D monomial exponents of total degree `≤ 2` has cardinality $15$ ($M = 14$). -/
theorem card_fourTanks_monomial_exps :
    Fintype.card
      {e : Fin 3 × Fin 3 × Fin 3 × Fin 3 // e.1.1 + e.2.1.1 + e.2.2.1.1 + e.2.2.2.1 ≤ 2} =
      15 := by
  simpa using (Fintype.card_congr fourTanksQuadMonomialExps).symm

/-- Quadratic MPC stage cost $\ell(dx, du) = \|dx\|_{I_4}^2 + \|du\|_{10^{-4} I_2}^2$ for the
four-tanks benchmark (Section 5.2, line 437). -/
noncomputable def fourTanksStageCost (dx : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  weightedQuadForm (1 : Matrix (Fin 4) (Fin 4) ℝ) dx +
    weightedQuadForm ((1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) du

/-- Reference-shifted tracking cost $\ell(x - \bar{x}, u - \bar{u})$ (line 437). -/
noncomputable def fourTanksTrackingCost (x_bar : EuclideanSpace ℝ (Fin 4))
    (u_bar : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fourTanksStageCost (x - x_bar) (u - u_bar)

/-- Coordinate expansion of `fourTanksStageCost`. -/
theorem fourTanksStageCost_eq (dx : EuclideanSpace ℝ (Fin 4)) (du : EuclideanSpace ℝ (Fin 2)) :
    fourTanksStageCost dx du =
      (dx 0) ^ 2 + (dx 1) ^ 2 + (dx 2) ^ 2 + (dx 3) ^ 2 +
        (1 / 10000 : ℝ) * ((du 0) ^ 2 + (du 1) ^ 2) := by
  rw [fourTanksStageCost, weightedQuadForm_one, weightedQuadForm_smul_one,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_two]

/-- `fourTanksStageCost` vanishes at $(0, 0)$. -/
@[simp, grind =]
theorem fourTanksStageCost_zero : fourTanksStageCost 0 0 = 0 := by
  simp [fourTanksStageCost_eq]

/-- `fourTanksStageCost` is nonnegative everywhere. -/
theorem fourTanksStageCost_nonneg (dx : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) : 0 ≤ fourTanksStageCost dx du := by
  rw [fourTanksStageCost_eq]
  positivity

/-- `fourTanksStageCost` is strictly positive definite: $\ell(dx, du) = 0 \iff dx = 0 \land du = 0$.
-/
theorem fourTanksStageCost_eq_zero_iff (dx : EuclideanSpace ℝ (Fin 4))
    (du : EuclideanSpace ℝ (Fin 2)) :
    fourTanksStageCost dx du = 0 ↔ dx = 0 ∧ du = 0 := by
  rw [fourTanksStageCost_eq]
  constructor
  · intro h
    have hx0 : dx 0 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    have hx1 : dx 1 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    have hx2 : dx 2 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    have hx3 : dx 3 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    have hu0 : du 0 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    have hu1 : du 1 = 0 := by
      nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2), sq_nonneg (dx 3),
        sq_nonneg (du 0), sq_nonneg (du 1)]
    exact ⟨PiLp.ext fun i ↦ by fin_cases i <;> assumption,
      PiLp.ext fun i ↦ by fin_cases i <;> assumption⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `fourTanksTrackingCost x_bar u_bar x u` vanishes iff $x = \bar{x}$ and $u = \bar{u}$. -/
theorem fourTanksTrackingCost_eq_zero_iff (x_bar : EuclideanSpace ℝ (Fin 4))
    (u_bar : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    fourTanksTrackingCost x_bar u_bar x u = 0 ↔ x = x_bar ∧ u = u_bar := by
  rw [fourTanksTrackingCost, fourTanksStageCost_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- Continuity of `fourTanksStageCost` on $\mathbb{R}^4 \times \mathbb{R}^2$. -/
theorem continuous_fourTanksStageCost : Continuous (Function.uncurry fourTanksStageCost) := by
  have h_eq : Function.uncurry fourTanksStageCost = fun p : EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 2) ↦
      (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 + (p.1 3) ^ 2 +
        (1 / 10000 : ℝ) * ((p.2 0) ^ 2 + (p.2 1) ^ 2) := by
    funext p
    exact fourTanksStageCost_eq p.1 p.2
  rw [h_eq]
  have hx (i : Fin 4) : Continuous (fun p : EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.1 i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  have hu (i : Fin 2) : Continuous (fun p : EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.2 i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  fun_prop

/-- Existence of an optimal finite-horizon MPC control sequence for the four-tanks benchmark. -/
theorem fourTanks_exists_isOptimalMPCSeq
    (F_hat : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    (hF_cont : ContinuousOn (Function.uncurry F_hat) (Set.univ ×ˢ fourTanksInputSet))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin 4))
    (u_bar : EuclideanSpace ℝ (Fin 2)) :
    ∃ u_star : ℕ → EuclideanSpace ℝ (Fin 2),
      IsOptimalMPCSeq fourTanksStageCost F_hat fourTanksInputSet N
        x_init d_hat x_bar u_bar u_star :=
  exists_isOptimalMPCSeq ⟨fourTanksRealInput, interior_subset fourTanksRealInput_mem_interior⟩
    isCompact_fourTanksInputSet hF_cont continuous_fourTanksStageCost N x_init d_hat x_bar u_bar

/-- **Joint Intended-Domain Benchmark Verification for the Four-Tanks System (Section 5.2)**:
For any physical parameters $(a, S, g, \gamma_a, \gamma_b)$ with $a_i > 0, S > 0, g > 0,
\gamma_a + \gamma_b \neq 1$, any continuous-time equilibrium $(\bar{h}, \bar{q})$ with $\bar{q}
\in \mathbb{U}$, any bilinear EDMD matrices $(K_0, K)$ on `fourTanksQuadDictionary` ($M = 14$),
and shifted SafEDMD matrices $(A, b, B)$ around $(\bar{h}, \bar{q})$:
1. the continuous-time four-tanks ODE is control-affine and satisfies steady-state mass balance,
2. $(\bar{h}, \bar{q})$ is an exact equilibrium of `F = fourTanksRK4Step ... fourTanksDt`,
3. for general bilinear EDMD $\widehat{F}$, the disturbance observer initialized at $0$ converges in
   one step to $\bar{w} = \bar{h} - \widehat{F}(\bar{h}, \bar{q})$, $(\bar{h}, \bar{q})$ is
   reference-feasible and optimal for $N = 50$ MPC at $\hat{d} = \bar{w}$, and
4. in equilibrium-centered coordinates $x_{\mathrm{sh}} = h - \bar{h}$, $u_{\mathrm{sh}} =
   q - \bar{q}$, the SafEDMD surrogate has $\bar{w} = 0$ and satisfies full
   `IsOffsetFreeMPCClosedLoop` at $N = 50$. -/
theorem fourTanks_offsetFree_benchmark
    (a : Fin 4 → ℝ) (S g γₐ γ_b : ℝ)
    (hS : S ≠ 0) (hγ : γₐ + γ_b ≠ 1)
    {h_bar : EuclideanSpace ℝ (Fin 4)} {q_bar : EuclideanSpace ℝ (Fin 2)}
    (heq_ode : fourTanksVectorField a S g γₐ γ_b h_bar q_bar = 0)
    (hq_mem : q_bar ∈ fourTanksInputSet)
    (K₀ : Matrix (Fin 15) (Fin 15) ℝ) (K : Fin 2 → Matrix (Fin 15) (Fin 15) ℝ)
    (A_saf : Matrix (Fin 14) (Fin 14) ℝ) (b_saf : Fin 2 → Fin 14 → ℝ)
    (B_saf : Fin 2 → Matrix (Fin 14) (Fin 14) ℝ) :
    let hn : 4 ≤ 14 := by decide
    let F := fourTanksRK4Step a S g γₐ γ_b fourTanksDt
    let F_hat := bilinearEDMDSurrogate hn K₀ K fourTanksQuadDictionary
    let w_bar := h_bar - F_hat h_bar q_bar
    let y_bar := fourTanksOutput h_bar
    let x : ℕ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ h_bar
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ q_bar
    let F_sh : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
      fun dx dq ↦ F (dx + h_bar) (dq + q_bar) - h_bar
    let F_saf := bilinearEDMDSurrogate hn (safEDMDMatrix0 A_saf)
      (fun i ↦ safEDMDMatrixCtrl (b_saf i) (B_saf i)) fourTanksQuadDictionary
    let U_sh : Set (EuclideanSpace ℝ (Fin 2)) := {dq | dq + q_bar ∈ fourTanksInputSet}
    IsControlAffine (fourTanksVectorField a S g γₐ γ_b) ∧
      q_bar 0 + q_bar 1 =
        a 0 * Real.sqrt (2 * g * h_bar 0) + a 1 * Real.sqrt (2 * g * h_bar 1) ∧
      (∀ h' q', fourTanksVectorField a S g γₐ γ_b h' q' = 0 →
        fourTanksOutput h' = y_bar → q' = q_bar) ∧
      IsStandardDictionary fourTanksQuadDictionary hn ∧
      IsSystemEquilibrium F h_bar q_bar ∧
      IsReferenceFeasible F_hat fourTanksOutput fourTanksInputSet y_bar w_bar h_bar q_bar ∧
      IsOptimalMPCSeq fourTanksStageCost F_hat fourTanksInputSet 50
        h_bar w_bar h_bar q_bar (fun _ ↦ q_bar) ∧
      (Bornology.IsBounded (Set.range (modelingError F F_hat x u)) ∧
        Tendsto (fun k ↦ x k - observerPrediction F_hat 0 x u k) atTop (𝓝 0) ∧
        Tendsto (observerDisturbance F_hat 0 x u) atTop (𝓝 w_bar) ∧
        (∀ k, observerDisturbance F_hat 0 x u (k + 1) = w_bar) ∧
        fourTanksOutput h_bar = y_bar) ∧
      IsOffsetFreeMPCClosedLoop F_sh F_saf fourTanksStageCost fourTanksStageCost
        fourTanksOutput U_sh 50 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (observerPrediction F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
        (observerMemoryState (fun _ ↦ 0))
        (observerDisturbance F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  dsimp only
  let hn : 4 ≤ 14 := by decide
  let F := fourTanksRK4Step a S g γₐ γ_b fourTanksDt
  let F_hat := bilinearEDMDSurrogate hn K₀ K fourTanksQuadDictionary
  let w_bar := h_bar - F_hat h_bar q_bar
  let y_bar := fourTanksOutput h_bar
  let x : ℕ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ h_bar
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ q_bar
  let F_sh : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun dx dq ↦ F (dx + h_bar) (dq + q_bar) - h_bar
  let F_saf := bilinearEDMDSurrogate hn (safEDMDMatrix0 A_saf)
    (fun i ↦ safEDMDMatrixCtrl (b_saf i) (B_saf i)) fourTanksQuadDictionary
  let U_sh : Set (EuclideanSpace ℝ (Fin 2)) := {dq | dq + q_bar ∈ fourTanksInputSet}
  rcases fourTanks_equilibrium_inflow_eq_outflow hS heq_ode with ⟨_, _, _, _, hcons⟩
  have huniq_q : ∀ h' q', fourTanksVectorField a S g γₐ γ_b h' q' = 0 →
      fourTanksOutput h' = y_bar → q' = q_bar :=
    fun _ _ heq' hout ↦
      fourTanks_equilibrium_unique_flows_of_output_eq hS hγ heq' heq_ode hout
  have heq_rk4 : IsSystemEquilibrium F h_bar q_bar :=
    isSystemEquilibrium_fourTanksRK4Step heq_ode fourTanksDt
  have heq_rk4_val : F h_bar q_bar = h_bar := (isSystemEquilibrium_iff F h_bar q_bar).mp heq_rk4
  have haug : h_bar = F_hat h_bar q_bar + w_bar := by dsimp [w_bar]; abel
  have href : IsReferenceFeasible F_hat fourTanksOutput fourTanksInputSet y_bar w_bar h_bar q_bar :=
    ⟨haug, rfl, hq_mem⟩
  have hmpc : IsOptimalMPCSeq fourTanksStageCost F_hat fourTanksInputSet 50
      h_bar w_bar h_bar q_bar (fun _ ↦ q_bar) :=
    isOptimalMPCSeq_const_of_augmentedEquilibrium haug hq_mem
      fourTanksStageCost_zero fourTanksStageCost_nonneg 50
  have htraj : IsSystemTrajectory F x u :=
    (isSystemTrajectory_const_iff F h_bar q_bar).mpr heq_rk4
  have hmod_eq : modelingError F F_hat x u = fun _ ↦ w_bar := by
    funext k
    rw [modelingError_def, heq_rk4_val]
  have hw : Tendsto (modelingError F F_hat x u) atTop (𝓝 w_bar) := by
    rw [hmod_eq]
    exact tendsto_const_nhds
  rcases theorem1_observer_convergence_rollout 0 htraj hw with ⟨hb, herr, hdt⟩
  have hd_step : ∀ k, observerDisturbance F_hat 0 x u (k + 1) = w_bar := fun k ↦ by
    rw [observerDisturbance_succ_eq_modelingError F_hat 0 htraj k, hmod_eq]
  have hFsh0 : IsSystemEquilibrium F_sh 0 0 := by
    rw [isSystemEquilibrium_iff]
    change F (0 + h_bar) (0 + q_bar) - h_bar = 0
    rw [zero_add, zero_add, heq_rk4_val, sub_self]
  have hUsh0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U_sh := by
    change 0 + q_bar ∈ fourTanksInputSet
    simpa [zero_add] using hq_mem
  rcases safEDMD_zero_modelingError_at_origin hn A_saf b_saf B_saf fourTanksQuadDictionary
    hFsh0 fourTanksQuadDictionary_origin_succ hUsh0
    fourTanksStageCost_zero fourTanksStageCost_nonneg 50 with
    ⟨hFsaf0, _, hd_saf, hmpc_saf, _⟩
  have hFsaf0_eq : F_saf 0 0 = 0 := (isSystemEquilibrium_iff F_saf 0 0).mp hFsaf0
  have htraj_sh : IsSystemTrajectory F_sh (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isSystemTrajectory_const_iff F_sh 0 0).mpr hFsh0
  have hobs_sh : IsObserverSequence F_saf (fun _ ↦ 0) (fun _ ↦ 0)
      (observerPrediction F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
      (observerMemoryState (fun _ ↦ 0))
      (observerDisturbance F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0)) :=
    isObserverSequence_observerRollout F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0)
  have href_sh (d : EuclideanSpace ℝ (Fin 4)) (hd0 : d = 0) :
      IsOptimalReference fourTanksStageCost F_saf fourTanksOutput U_sh 0 d 0 0 := by
    subst hd0
    rw [isOptimalReference_iff]
    refine ⟨⟨by rw [hFsaf0_eq, add_zero], by simp [fourTanksOutput_def], hUsh0⟩, fun x' u' _ ↦ ?_⟩
    rw [fourTanksStageCost_zero]
    exact fourTanksStageCost_nonneg x' u'
  have hmpc_sh (k : ℕ) :
      IsOptimalMPCSeq fourTanksStageCost F_saf U_sh 50
        0 (observerDisturbance F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0) k) 0 0 (fun _ ↦ 0) := by
    rw [hd_saf k]
    exact hmpc_saf
  have hcl : IsOffsetFreeMPCClosedLoop F_sh F_saf fourTanksStageCost fourTanksStageCost
      fourTanksOutput U_sh 50 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (observerPrediction F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
      (observerMemoryState (fun _ ↦ 0))
      (observerDisturbance F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨by decide, observerDisturbance_zero F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0), htraj_sh,
      fun k ↦ href_sh _ (hd_saf k), hmpc_sh, fun _ ↦ rfl, hobs_sh⟩
  exact ⟨isControlAffine_fourTanksVectorField a S g γₐ γ_b, hcons, huniq_q,
    isStandardDictionary_fourTanksQuadDictionary, heq_rk4, href, hmpc,
    ⟨hb, herr, hdt, hd_step, rfl⟩, hcl⟩

/-- **Calibrated Non-Vacuity Witness for `fourTanks_offsetFree_benchmark`**: instantiates all
physical positivity, non-singularity, domain compactness/convexity, interior-input, and closed-loop
tracking conclusions on the exact paper setpoint `(0.65, 0.66, 0.6417, 0.6882)` and
`(1.666, 1.974)`. -/
theorem fourTanks_witness_benchmark
    (K₀ : Matrix (Fin 15) (Fin 15) ℝ) (K : Fin 2 → Matrix (Fin 15) (Fin 15) ℝ)
    (A_saf : Matrix (Fin 14) (Fin 14) ℝ) (b_saf : Fin 2 → Fin 14 → ℝ)
    (B_saf : Fin 2 → Matrix (Fin 14) (Fin 14) ℝ) :
    (∀ i, 0 < fourTanksWitnessA i) ∧
      IsCompact fourTanksDomain ∧
      Convex ℝ fourTanksDomain ∧
      fourTanksInitState ∈ fourTanksDomain ∧
      fourTanksRealState ∈ fourTanksDomain ∧
      IsCompact fourTanksInputSet ∧
      Convex ℝ fourTanksInputSet ∧
      fourTanksRealInput ∈ interior fourTanksInputSet ∧
      fourTanksVectorField fourTanksWitnessA 1 (981 / 100) (3 / 10) (2 / 5)
        fourTanksRealState fourTanksRealInput = 0 ∧
      fourTanksOutput fourTanksRealState = fourTanksSetpoint ∧
      fourTanksRealInput 0 + fourTanksRealInput 1 =
        fourTanksWitnessA 0 * Real.sqrt (2 * (981 / 100) * fourTanksRealState 0) +
          fourTanksWitnessA 1 * Real.sqrt (2 * (981 / 100) * fourTanksRealState 1) ∧
      let hn : 4 ≤ 14 := by decide
      let F := fourTanksRK4Step fourTanksWitnessA 1 (981 / 100) (3 / 10) (2 / 5) fourTanksDt
      let F_hat := bilinearEDMDSurrogate hn K₀ K fourTanksQuadDictionary
      let w_bar := fourTanksRealState - F_hat fourTanksRealState fourTanksRealInput
      let x : ℕ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ fourTanksRealState
      let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ fourTanksRealInput
      let F_sh : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
        fun dx dq ↦ F (dx + fourTanksRealState) (dq + fourTanksRealInput) - fourTanksRealState
      let F_saf := bilinearEDMDSurrogate hn (safEDMDMatrix0 A_saf)
        (fun i ↦ safEDMDMatrixCtrl (b_saf i) (B_saf i)) fourTanksQuadDictionary
      let U_sh : Set (EuclideanSpace ℝ (Fin 2)) :=
        {dq | dq + fourTanksRealInput ∈ fourTanksInputSet}
      IsSystemEquilibrium F fourTanksRealState fourTanksRealInput ∧
        IsReferenceFeasible F_hat fourTanksOutput fourTanksInputSet
          fourTanksSetpoint w_bar fourTanksRealState fourTanksRealInput ∧
        IsOptimalMPCSeq fourTanksStageCost F_hat fourTanksInputSet 50
          fourTanksRealState w_bar fourTanksRealState fourTanksRealInput
          (fun _ ↦ fourTanksRealInput) ∧
        (Tendsto (fun k ↦ x k - observerPrediction F_hat 0 x u k) atTop (𝓝 0) ∧
          Tendsto (observerDisturbance F_hat 0 x u) atTop (𝓝 w_bar)) ∧
        IsOffsetFreeMPCClosedLoop F_sh F_saf fourTanksStageCost fourTanksStageCost
          fourTanksOutput U_sh 50 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (observerPrediction F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
          (observerMemoryState (fun _ ↦ 0))
          (observerDisturbance F_saf 0 (fun _ ↦ 0) (fun _ ↦ 0))
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  dsimp only
  rcases fourTanks_offsetFree_benchmark fourTanksWitnessA 1 (981 / 100) (3 / 10) (2 / 5)
    one_ne_zero (by norm_num) fourTanksVectorField_witness_equilibrium
    (interior_subset fourTanksRealInput_mem_interior) K₀ K A_saf b_saf B_saf with
    ⟨_, hcons, _, _, heq_rk4, href, hmpc, ⟨_, herr, hdt, _, _⟩, hcl⟩
  exact ⟨fourTanksWitnessA_pos, isCompact_fourTanksDomain, convex_fourTanksDomain,
    fourTanksInitState_mem_domain, fourTanksRealState_mem_domain, isCompact_fourTanksInputSet,
    convex_fourTanksInputSet, fourTanksRealInput_mem_interior,
    fourTanksVectorField_witness_equilibrium, fourTanksOutput_realState,
    hcons, heq_rk4, href, hmpc, ⟨herr, hdt⟩, hcl⟩

end DictionaryAndBenchmark

end Papers.arxiv_2504_10954

end
