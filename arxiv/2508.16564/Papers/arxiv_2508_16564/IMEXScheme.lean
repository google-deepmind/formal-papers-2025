module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import Papers.arxiv_2508_16564.MomentsAndLimiters

/-!
# Stiffly Accurate Second-Order IMEX Runge–Kutta Time Discretization

Formalizes the second-order stiffly accurate `ARS(2,2,2)` implicit–explicit Runge–Kutta time
integration scheme for the nodal discontinuous Galerkin (NDG) and low-rank velocity discretization
of the multiscale 1D2V BGK kinetic equation, exact periodic global conservation of the discrete
macroscopic moment stages, exact algebraic stage resolution, and post-processing minmod flowchart
composition under standard Lean axioms. (The asymptotic-preserving limit `ε → 0⁺` and `NDG2`
asymptotic witness live in `Papers.arxiv_2508_16564.AsymptoticPreserving`.)

## Main declarations

* `imexGamma`, `imexDelta`, `ars222Tableau_stage_weights_match`, `cflTimeStep`: `ARS(2,2,2)` stage
  parameters, explicit identification with `ars222Tableau`, and CFL time-step formula.
* `UniformMesh.momentTransportRHS`, `UniformMesh.imexMomentStage1`,
  `UniformMesh.imexMomentStage2`, `UniformMesh.sum_mass_smul_imexMomentStage1_eq`,
  `UniformMesh.sum_mass_smul_imexMomentStage2_eq`: explicit Runge–Kutta discrete moment updates
  and exact periodic conservation of global mass, momentum, and energy.
* `UniformMesh.kineticTransportRHS`, `IsIMEXKineticStage1`, `IsIMEXKineticStage2`,
  `imexAuxStage0`, `imexAuxStage1`, `imexResolvedStage1`, `imexResolvedStage2`,
  `imexSubstitutedStage2`, `isIMEXKineticStage1_iff`, `isIMEXKineticStage2_iff`,
  `imexResolvedStage2_eq_substituted`, `discreteMoments_imexStage1_eq_momentStage1`,
  `discreteMoments_imexStage2_eq_momentStage2`: implicit–explicit kinetic stage equations,
  explicit stage resolution, substituted stage-2 representation, and exact moment consistency.
* `UniformMesh.postProcessMinmod`, `UniformMesh.cellAverage_postProcessMinmod`,
  `UniformMesh.sum_mass_smul_postProcessMinmod`, `UniformMesh.IsIMEXQCMFlowchartStep`,
  `UniformMesh.imexQCMFlowchartStep_properties`, `exists_imex_ars222_flowchart_witness`: coupled
  explicit-moment, post-processing minmod limiter, QCM, and implicit-kinetic flowchart composition,
  conservation properties, and non-vacuity witness.

## Source correspondence

* `sec_algorithm.tex:214–250`, Eq. (41a)–(41d):
  `imexGamma`, `imexDelta`, `ars222Tableau_stage_weights_match`,
  `UniformMesh.imexMomentStage1`, `UniformMesh.imexMomentStage2`, `IsIMEXKineticStage1`,
  `IsIMEXKineticStage2`, `imexResolvedStage1`, `imexResolvedStage2`.
* `sec_algorithm.tex:258–259, 361–363`: `UniformMesh.postProcessMinmod`,
  `UniformMesh.IsIMEXQCMFlowchartStep`, `UniformMesh.imexQCMFlowchartStep_properties`.
* `sec_algorithm.tex:325–359`, Proposition 1, Eq. (46a)–(48):
  `imexAuxStage0`, `imexAuxStage1`, `imexResolvedStage2_eq_substituted`.

## Formalization Notes

None.

All declarations live in `namespace Papers.arxiv_2508_16564` and use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_16564

open NumericalAnalysis.DiscontinuousGalerkin
open scoped Matrix

/-! ### 1. ARS(2,2,2) Parameters, Butcher Tableau Identification & CFL Time Step -/

section ARS222Parameters

/-- Stiffly accurate DIRK diagonal parameter `γ = 1 - √2 / 2` of the ARS(2,2,2) IMEX scheme. -/
noncomputable def imexGamma : ℝ := dirk2Nu

/-- Definitional unfolding `imexGamma = dirk2Nu`. -/
theorem imexGamma_def : imexGamma = dirk2Nu := by rfl

/-- Explicit radical formula `imexGamma = 1 - √2 / 2`. -/
theorem imexGamma_eq_one_sub_sqrt_two_div_two : imexGamma = 1 - Real.sqrt 2 / 2 :=
  dirk2Nu_def

/-- Strict positivity `0 < imexGamma`. -/
theorem imexGamma_pos : 0 < imexGamma := dirk2Nu_pos

/-- Non-vanishing `imexGamma ≠ 0`. -/
theorem imexGamma_ne_zero : imexGamma ≠ 0 := dirk2Nu_ne_zero

/-- Strict upper bound `imexGamma < 1`. -/
theorem imexGamma_lt_one : imexGamma < 1 :=
  dirk2Nu_lt_one_third.trans (by norm_num)

/-- Defining quadratic identity `imexGamma^2 - 2 * imexGamma + 1 / 2 = 0`. -/
theorem imexGamma_sq : imexGamma ^ 2 - 2 * imexGamma + 1 / 2 = 0 :=
  dirk2Nu_sq

/-- Explicit Runge–Kutta coupling parameter `δ = 1 - 1 / (2 * γ)` of the ARS(2,2,2) IMEX
scheme. -/
noncomputable def imexDelta : ℝ := ars222Delta

/-- Definitional unfolding `imexDelta = ars222Delta`. -/
theorem imexDelta_def : imexDelta = ars222Delta := by rfl

/-- Explicit expression `imexDelta = 1 - 1 / (2 * imexGamma)`. -/
theorem imexDelta_eq_one_sub_inv : imexDelta = 1 - 1 / (2 * imexGamma) :=
  ars222Delta_def

/-- Coupling identity `(1 - imexDelta) * imexGamma = 1 / 2`. -/
theorem one_sub_imexDelta_mul_imexGamma : (1 - imexDelta) * imexGamma = 1 / 2 :=
  one_sub_ars222Delta_mul_dirk2Nu

/-- Exact identification of `ars222Tableau` stage coefficients, weights, shared stage nodes
`![0, γ, 1]`, DIRK–explicit structure, stiff accuracy, and order-2 IMEX Butcher conditions. -/
theorem ars222Tableau_stage_weights_match :
    ars222Tableau.explicit.matrix 1 0 = imexGamma ∧
      ars222Tableau.explicit.matrix 2 0 = imexDelta ∧
      ars222Tableau.explicit.matrix 2 1 = 1 - imexDelta ∧
      ars222Tableau.implicit.matrix 1 1 = imexGamma ∧
      ars222Tableau.implicit.matrix 2 1 = 1 - imexGamma ∧
      ars222Tableau.implicit.matrix 2 2 = imexGamma ∧
      ars222Tableau.implicit.weights = ![0, 1 - imexGamma, imexGamma] ∧
      ars222Tableau.explicit.weights = ![imexDelta, 1 - imexDelta, 0] ∧
      ars222Tableau.implicit.nodes = ![0, imexGamma, 1] ∧
      ars222Tableau.explicit.nodes = ![0, imexGamma, 1] ∧
      ars222Tableau.IsNodeConsistent ∧
      ars222Tableau.IsDIRKExplicit ∧
      ars222Tableau.IsStifflyAccurate ∧
      ars222Tableau.IsIMEXOrderTwo := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    ars222Tableau_isNodeConsistent, ars222Tableau_isDIRKExplicit,
    ars222Tableau_isStifflyAccurate, ars222Tableau_isIMEXOrderTwo⟩ <;>
    · ext i; fin_cases i <;> rfl

/-- CFL time step `Δt = (1 / (2k + 3)) * hx / vmax` for degree-`k` nodal DG discretization. -/
noncomputable def cflTimeStep (k : ℕ) (hx vmax : ℝ) : ℝ :=
  (1 / (2 * (k : ℝ) + 3)) * hx / vmax

/-- Definitional unfolding of `cflTimeStep`. -/
theorem cflTimeStep_def (k : ℕ) :
    cflTimeStep k = fun hx vmax ↦ (1 / (2 * (k : ℝ) + 3)) * hx / vmax := by rfl

/-- Pointwise evaluation of `cflTimeStep`. -/
@[simp, grind =]
theorem cflTimeStep_apply (k : ℕ) (hx vmax : ℝ) :
    cflTimeStep k hx vmax = (1 / (2 * (k : ℝ) + 3)) * hx / vmax := by rfl

/-- Strict positivity of the CFL time step for `0 < hx` and `0 < vmax`. -/
theorem cflTimeStep_pos (k : ℕ) {hx vmax : ℝ} (hhx : 0 < hx) (hvmax : 0 < vmax) :
    0 < cflTimeStep k hx vmax := by
  rw [cflTimeStep_apply]
  positivity

end ARS222Parameters

/-! ### 2. Discrete Moment Stages & Exact Global Conservation -/

section DiscreteMomentStages

/-- Spatial nodal DG transport operator `(P^+_p + P^-_p)` acting on the discrete velocity moments
of the matrix-valued kinetic distribution `C`. -/
noncomputable def UniformMesh.momentTransportRHS {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) : Fin 4 → ℝ :=
  m.momentUpwindPosFlux k p i (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) +
    m.momentUpwindNegFlux k p i (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q))

theorem UniformMesh.momentTransportRHS_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) :
    m.momentTransportRHS k hv vx vy = fun C i p ↦
      m.momentUpwindPosFlux k p i (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) +
        m.momentUpwindNegFlux k p i (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q)) := by rfl

@[simp, grind =]
theorem UniformMesh.momentTransportRHS_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) :
    m.momentTransportRHS k hv vx vy C i p =
      m.momentUpwindPosFlux k p i (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q)) +
        m.momentUpwindNegFlux k p i (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q)) := by rfl

/-- Periodic global conservation of the discrete moment transport operator: summing the
mass-weighted `momentTransportRHS` over all cells and quadrature nodes vanishes identically. -/
theorem UniformMesh.sum_mass_smul_momentTransportRHS_periodic {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    ∑ i : Fin nx, ∑ p : Fin (k + 1),
      m.dgMassEntry k i p p • m.momentTransportRHS k hv vx vy C i p = 0 :=
  m.sum_mass_smul_momentUpwindFlux_periodic k
    (fun j q ↦ momentPosFluxMatrix hv vx vy (C j q))
    (fun j q ↦ momentNegFluxMatrix hv vx vy (C j q))

/-- Explicit ARS(2,2,2) stage-1 update `(U^i_p)^{(1)} = (U^i_p)^{(0)} + γ Δt (P^+_p + P^-_p)^{(0)}`
for the discrete macroscopic moments. -/
noncomputable def UniformMesh.imexMomentStage1 {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) : Fin 4 → ℝ :=
  U0 i p + (imexGamma * dt) • m.momentTransportRHS k hv vx vy C0 i p

theorem UniformMesh.imexMomentStage1_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ) :
    m.imexMomentStage1 k hv vx vy dt = fun U0 C0 i p ↦
      U0 i p + (imexGamma * dt) • m.momentTransportRHS k hv vx vy C0 i p := by rfl

@[simp, grind =]
theorem UniformMesh.imexMomentStage1_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) :
    m.imexMomentStage1 k hv vx vy dt U0 C0 i p =
      U0 i p + (imexGamma * dt) • m.momentTransportRHS k hv vx vy C0 i p := by rfl

/-- Explicit ARS(2,2,2) stage-2 update
`(U^i_p)^{(2)} = (U^i_p)^{(0)} + δ Δt (P^+_p + P^-_p)^{(0)} + (1 - δ) Δt (P^+_p + P^-_p)^{(1)}`
for the discrete macroscopic moments. -/
noncomputable def UniformMesh.imexMomentStage2 {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) : Fin 4 → ℝ :=
  U0 i p + (imexDelta * dt) • m.momentTransportRHS k hv vx vy C0 i p +
    ((1 - imexDelta) * dt) • m.momentTransportRHS k hv vx vy C1 i p

theorem UniformMesh.imexMomentStage2_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ) :
    m.imexMomentStage2 k hv vx vy dt = fun U0 C0 C1 i p ↦
      U0 i p + (imexDelta * dt) • m.momentTransportRHS k hv vx vy C0 i p +
        ((1 - imexDelta) * dt) • m.momentTransportRHS k hv vx vy C1 i p := by rfl

@[simp, grind =]
theorem UniformMesh.imexMomentStage2_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) :
    m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p =
      U0 i p + (imexDelta * dt) • m.momentTransportRHS k hv vx vy C0 i p +
        ((1 - imexDelta) * dt) • m.momentTransportRHS k hv vx vy C1 i p := by rfl

/-- **Exact periodic global conservation at stage 1**: the mass-weighted sum of `imexMomentStage1`
over all cells and quadrature nodes equals that of `U0` for mass, momentum, and energy. -/
theorem UniformMesh.sum_mass_smul_imexMomentStage1_eq {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    ∑ i : Fin nx, ∑ p : Fin (k + 1),
      m.dgMassEntry k i p p • m.imexMomentStage1 k hv vx vy dt U0 C0 i p =
      ∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U0 i p := by
  simp_rw [UniformMesh.imexMomentStage1_apply, smul_add, Finset.sum_add_distrib,
    smul_comm (m.dgMassEntry k _ _ _) (imexGamma * dt), ← Finset.smul_sum,
    m.sum_mass_smul_momentTransportRHS_periodic, smul_zero, add_zero]

/-- **Exact periodic global conservation at stage 2**: the mass-weighted sum of `imexMomentStage2`
over all cells and quadrature nodes equals that of `U0` for mass, momentum, and energy. -/
theorem UniformMesh.sum_mass_smul_imexMomentStage2_eq {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ) :
    ∑ i : Fin nx, ∑ p : Fin (k + 1),
      m.dgMassEntry k i p p • m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p =
      ∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U0 i p := by
  simp_rw [UniformMesh.imexMomentStage2_apply, smul_add, Finset.sum_add_distrib,
    smul_comm (m.dgMassEntry k _ _ _) (imexDelta * dt),
    smul_comm (m.dgMassEntry k _ _ _) ((1 - imexDelta) * dt),
    ← Finset.smul_sum, m.sum_mass_smul_momentTransportRHS_periodic, smul_zero, add_zero]

end DiscreteMomentStages

/-! ### 3. Implicit–Explicit Kinetic Stages, Exact Resolution & Moment Consistency -/

section IMEXKineticStages

/-- Spatial nodal DG transport operator `(F^p_+ + F^p_-)` acting on the matrix-valued kinetic
distribution `C`. -/
noncomputable def UniformMesh.kineticTransportRHS {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) : Matrix (Fin nv) (Fin nv) ℝ :=
  m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C

theorem UniformMesh.kineticTransportRHS_def {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) :
    m.kineticTransportRHS k vx = fun C i p ↦
      m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C := by rfl

@[simp, grind =]
theorem UniformMesh.kineticTransportRHS_apply {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) :
    m.kineticTransportRHS k vx C i p =
      m.nodalUpwindPosFlux k vx p i C + m.nodalUpwindNegFlux k vx p i C := by rfl

/-- Discrete velocity moments commute with `UniformMesh.kineticTransportRHS`. -/
theorem UniformMesh.discreteMoments_kineticTransportRHS_eq {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) (hv : ℝ) (vx vy : Fin nv → ℝ)
    (C : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1)) :
    discreteMoments hv vx vy (m.kineticTransportRHS k vx C i p) =
      m.momentTransportRHS k hv vx vy C i p := by
  rw [UniformMesh.kineticTransportRHS_apply, UniformMesh.momentTransportRHS_apply,
    discreteMoments_add, m.discreteMoments_nodalUpwindPosFlux_eq,
    m.discreteMoments_nodalUpwindNegFlux_eq]

/-- Implicit ARS(2,2,2) stage-1 equation
`C1 = C0 + (γ * dt) • F0 + (γ * dt / eps) • (M1 - C1)`. -/
def IsIMEXKineticStage1 {nv : ℕ} (dt eps : ℝ)
    (C0 F0 M1 C1 : Matrix (Fin nv) (Fin nv) ℝ) : Prop :=
  C1 = C0 + (imexGamma * dt) • F0 + (imexGamma * dt / eps) • (M1 - C1)

theorem isIMEXKineticStage1_def {nv : ℕ} (dt eps : ℝ)
    (C0 F0 M1 C1 : Matrix (Fin nv) (Fin nv) ℝ) :
    IsIMEXKineticStage1 dt eps C0 F0 M1 C1 ↔
      C1 = C0 + (imexGamma * dt) • F0 + (imexGamma * dt / eps) • (M1 - C1) := by rfl

/-- Implicit ARS(2,2,2) stage-2 equation
`C2 = C0 + (δ * dt) • F0 + ((1 - δ) * dt) • F1 + ((1 - γ) * dt / eps) • (M1 - C1) +`
`(γ * dt / eps) • (M2 - C2)`. -/
def IsIMEXKineticStage2 {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 C1 M2 C2 : Matrix (Fin nv) (Fin nv) ℝ) : Prop :=
  C2 = C0 + (imexDelta * dt) • F0 + ((1 - imexDelta) * dt) • F1 +
    ((1 - imexGamma) * dt / eps) • (M1 - C1) + (imexGamma * dt / eps) • (M2 - C2)

theorem isIMEXKineticStage2_def {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 C1 M2 C2 : Matrix (Fin nv) (Fin nv) ℝ) :
    IsIMEXKineticStage2 dt eps C0 F0 F1 M1 C1 M2 C2 ↔
      C2 = C0 + (imexDelta * dt) • F0 + ((1 - imexDelta) * dt) • F1 +
        ((1 - imexGamma) * dt / eps) • (M1 - C1) + (imexGamma * dt / eps) • (M2 - C2) := by rfl

/-- Explicit stage-1 transport auxiliary `(A^i_p)^{(0)} = C0 + (γ * dt) • F0`. -/
noncomputable def imexAuxStage0 {nv : ℕ} (dt : ℝ)
    (C0 F0 : Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  C0 + (imexGamma * dt) • F0

theorem imexAuxStage0_def {nv : ℕ} (dt : ℝ) :
    (imexAuxStage0 (nv := nv) dt) = fun C0 F0 ↦ C0 + (imexGamma * dt) • F0 := by rfl

@[simp, grind =]
theorem imexAuxStage0_apply {nv : ℕ} (dt : ℝ)
    (C0 F0 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexAuxStage0 dt C0 F0 = C0 + (imexGamma * dt) • F0 := by rfl

/-- Explicit stage-2 transport auxiliary
`(A^i_p)^{(1)} = C0 + (δ * dt) • F0 + ((1 - δ) * dt) • F1`. -/
noncomputable def imexAuxStage1 {nv : ℕ} (dt : ℝ)
    (C0 F0 F1 : Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  C0 + (imexDelta * dt) • F0 + ((1 - imexDelta) * dt) • F1

theorem imexAuxStage1_def {nv : ℕ} (dt : ℝ) :
    (imexAuxStage1 (nv := nv) dt) = fun C0 F0 F1 ↦
      C0 + (imexDelta * dt) • F0 + ((1 - imexDelta) * dt) • F1 := by rfl

@[simp, grind =]
theorem imexAuxStage1_apply {nv : ℕ} (dt : ℝ)
    (C0 F0 F1 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexAuxStage1 dt C0 F0 F1 = C0 + (imexDelta * dt) • F0 + ((1 - imexDelta) * dt) • F1 := by rfl

/-- Resolved explicit formula for the stage-1 kinetic matrix `(C^i_p)^{(1)}`. -/
noncomputable def imexResolvedStage1 {nv : ℕ} (dt eps : ℝ)
    (C0 F0 M1 : Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  (eps / (eps + imexGamma * dt)) • imexAuxStage0 dt C0 F0 +
    (imexGamma * dt / (eps + imexGamma * dt)) • M1

theorem imexResolvedStage1_def {nv : ℕ} (dt eps : ℝ) :
    (imexResolvedStage1 (nv := nv) dt eps) = fun C0 F0 M1 ↦
      (eps / (eps + imexGamma * dt)) • imexAuxStage0 dt C0 F0 +
        (imexGamma * dt / (eps + imexGamma * dt)) • M1 := by rfl

@[simp, grind =]
theorem imexResolvedStage1_apply {nv : ℕ} (dt eps : ℝ)
    (C0 F0 M1 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexResolvedStage1 dt eps C0 F0 M1 =
      (eps / (eps + imexGamma * dt)) • imexAuxStage0 dt C0 F0 +
        (imexGamma * dt / (eps + imexGamma * dt)) • M1 := by rfl

/-- Resolved explicit formula for the stage-2 kinetic matrix `(C^i_p)^{(2)}` in terms of `C1`. -/
noncomputable def imexResolvedStage2 {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 C1 M2 : Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
    ((1 - imexGamma) * dt / (eps + imexGamma * dt)) • (M1 - C1) +
    (imexGamma * dt / (eps + imexGamma * dt)) • M2

theorem imexResolvedStage2_def {nv : ℕ} (dt eps : ℝ) :
    (imexResolvedStage2 (nv := nv) dt eps) = fun C0 F0 F1 M1 C1 M2 ↦
      (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
        ((1 - imexGamma) * dt / (eps + imexGamma * dt)) • (M1 - C1) +
        (imexGamma * dt / (eps + imexGamma * dt)) • M2 := by rfl

@[simp, grind =]
theorem imexResolvedStage2_apply {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 C1 M2 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexResolvedStage2 dt eps C0 F0 F1 M1 C1 M2 =
      (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
        ((1 - imexGamma) * dt / (eps + imexGamma * dt)) • (M1 - C1) +
        (imexGamma * dt / (eps + imexGamma * dt)) • M2 := by rfl

/-- Substituted explicit formula for the stage-2 kinetic matrix `(C^i_p)^{(2)}` after eliminating
`C1` via `imexResolvedStage1`. -/
noncomputable def imexSubstitutedStage2 {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 M2 : Matrix (Fin nv) (Fin nv) ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
    (eps * (1 - imexGamma) * dt / (eps + imexGamma * dt) ^ 2) • (M1 - imexAuxStage0 dt C0 F0) +
    (imexGamma * dt / (eps + imexGamma * dt)) • M2

theorem imexSubstitutedStage2_def {nv : ℕ} (dt eps : ℝ) :
    (imexSubstitutedStage2 (nv := nv) dt eps) = fun C0 F0 F1 M1 M2 ↦
      (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
        (eps * (1 - imexGamma) * dt / (eps + imexGamma * dt) ^ 2) •
          (M1 - imexAuxStage0 dt C0 F0) +
        (imexGamma * dt / (eps + imexGamma * dt)) • M2 := by rfl

@[simp, grind =]
theorem imexSubstitutedStage2_apply {nv : ℕ} (dt eps : ℝ)
    (C0 F0 F1 M1 M2 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexSubstitutedStage2 dt eps C0 F0 F1 M1 M2 =
      (eps / (eps + imexGamma * dt)) • imexAuxStage1 dt C0 F0 F1 +
        (eps * (1 - imexGamma) * dt / (eps + imexGamma * dt) ^ 2) •
          (M1 - imexAuxStage0 dt C0 F0) +
        (imexGamma * dt / (eps + imexGamma * dt)) • M2 := by rfl

private lemma linear_damping_solve_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {eps a : ℝ} (heps : eps ≠ 0) (hden : eps + a ≠ 0) (A M C : V) :
    C = A + (a / eps) • (M - C) ↔
      C = (eps / (eps + a)) • A + (a / (eps + a)) • M := by
  have h1 : 1 + a / eps = (eps + a) / eps := by field_simp [heps]
  have hinv1 : (eps / (eps + a)) * ((eps + a) / eps) = 1 := by field_simp [heps, hden]
  have hinv2 : ((eps + a) / eps) * (eps / (eps + a)) = 1 := by field_simp [heps, hden]
  have hmul : (eps / (eps + a)) * (a / eps) = a / (eps + a) := by field_simp [heps, hden]
  constructor
  · intro hC
    have hstep : ((eps + a) / eps) • C = A + (a / eps) • M := by
      calc ((eps + a) / eps) • C = (1 + a / eps) • C := by rw [h1]
        _ = C + (a / eps) • C := by rw [add_smul, one_smul]
        _ = (A + (a / eps) • (M - C)) + (a / eps) • C := by nth_rw 1 [hC]
        _ = A + ((a / eps) • (M - C) + (a / eps) • C) := by rw [add_assoc]
        _ = A + (a / eps) • M := by rw [← smul_add, sub_add_cancel]
    calc C = ((eps / (eps + a)) * ((eps + a) / eps)) • C := by rw [hinv1, one_smul]
      _ = (eps / (eps + a)) • (((eps + a) / eps) • C) := by rw [mul_smul]
      _ = (eps / (eps + a)) • (A + (a / eps) • M) := by rw [hstep]
      _ = (eps / (eps + a)) • A + (a / (eps + a)) • M := by
          rw [smul_add, ← mul_smul, hmul]
  · intro hC
    have hstep : ((eps + a) / eps) • C = A + (a / eps) • M := by
      calc ((eps + a) / eps) • C
          = (((eps + a) / eps) * (eps / (eps + a))) • A +
              (((eps + a) / eps) * (a / (eps + a))) • M := by
                rw [hC, smul_add, ← mul_smul, ← mul_smul]
        _ = A + (a / eps) • M := by
              have hmul' : ((eps + a) / eps) * (a / (eps + a)) = a / eps := by
                field_simp [heps, hden]
              rw [hinv2, one_smul, hmul']
    calc C = (1 + a / eps) • C - (a / eps) • C := by rw [add_smul, one_smul, add_sub_cancel_right]
      _ = ((eps + a) / eps) • C - (a / eps) • C := by rw [h1]
      _ = (A + (a / eps) • M) - (a / eps) • C := by rw [hstep]
      _ = A + ((a / eps) • M - (a / eps) • C) := by rw [add_sub_assoc]
      _ = A + (a / eps) • (M - C) := by rw [← smul_sub]

/-- **Unique solvability of implicit stage 1**: for `0 < eps` and `0 < dt`, `IsIMEXKineticStage1`
holds if and only if `C1 = imexResolvedStage1 dt eps C0 F0 M1`. -/
@[simp, grind =]
theorem isIMEXKineticStage1_iff {nv : ℕ} {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (C0 F0 M1 C1 : Matrix (Fin nv) (Fin nv) ℝ) :
    IsIMEXKineticStage1 dt eps C0 F0 M1 C1 ↔
      C1 = imexResolvedStage1 dt eps C0 F0 M1 := by
  have ha : 0 < imexGamma * dt := mul_pos imexGamma_pos hdt
  have hden : eps + imexGamma * dt ≠ 0 := (add_pos heps ha).ne'
  rw [isIMEXKineticStage1_def, imexResolvedStage1_apply, ← imexAuxStage0_apply]
  exact linear_damping_solve_iff heps.ne' hden (imexAuxStage0 dt C0 F0) M1 C1

/-- **Unique solvability of implicit stage 2**: for `0 < eps` and `0 < dt`, `IsIMEXKineticStage2`
holds if and only if `C2 = imexResolvedStage2 dt eps C0 F0 F1 M1 C1 M2`. -/
@[simp, grind =]
theorem isIMEXKineticStage2_iff {nv : ℕ} {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (C0 F0 F1 M1 C1 M2 C2 : Matrix (Fin nv) (Fin nv) ℝ) :
    IsIMEXKineticStage2 dt eps C0 F0 F1 M1 C1 M2 C2 ↔
      C2 = imexResolvedStage2 dt eps C0 F0 F1 M1 C1 M2 := by
  have ha : 0 < imexGamma * dt := mul_pos imexGamma_pos hdt
  have hden : eps + imexGamma * dt ≠ 0 := (add_pos heps ha).ne'
  let A := imexAuxStage1 dt C0 F0 F1 + ((1 - imexGamma) * dt / eps) • (M1 - C1)
  have hstage : IsIMEXKineticStage2 dt eps C0 F0 F1 M1 C1 M2 C2 ↔
      C2 = A + ((imexGamma * dt) / eps) • (M2 - C2) := by
    rw [isIMEXKineticStage2_def]
    simp only [A, imexAuxStage1_apply]
  rw [hstage, linear_damping_solve_iff heps.ne' hden A M2 C2]
  have hcoeff : (eps / (eps + imexGamma * dt)) * ((1 - imexGamma) * dt / eps) =
      (1 - imexGamma) * dt / (eps + imexGamma * dt) := by
    field_simp [heps.ne', hden]
  simp only [A, imexResolvedStage2_apply, smul_add, ← mul_smul, hcoeff]

/-- **Substituted stage-2 identity**: eliminating `C1 = imexResolvedStage1 dt eps C0 F0 M1` from
`imexResolvedStage2` yields `imexSubstitutedStage2`. -/
theorem imexResolvedStage2_eq_substituted {nv : ℕ} {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (C0 F0 F1 M1 M2 : Matrix (Fin nv) (Fin nv) ℝ) :
    imexResolvedStage2 dt eps C0 F0 F1 M1 (imexResolvedStage1 dt eps C0 F0 M1) M2 =
      imexSubstitutedStage2 dt eps C0 F0 F1 M1 M2 := by
  have ha : 0 < imexGamma * dt := mul_pos imexGamma_pos hdt
  have hden : eps + imexGamma * dt ≠ 0 := (add_pos heps ha).ne'
  set A0 := imexAuxStage0 dt C0 F0
  have hdiff : M1 - imexResolvedStage1 dt eps C0 F0 M1 =
      (eps / (eps + imexGamma * dt)) • (M1 - A0) := by
    rw [imexResolvedStage1_apply]
    have h1 : 1 - imexGamma * dt / (eps + imexGamma * dt) = eps / (eps + imexGamma * dt) := by
      field_simp [hden]; ring
    calc M1 - ((eps / (eps + imexGamma * dt)) • A0 +
            (imexGamma * dt / (eps + imexGamma * dt)) • M1)
        = (1 - imexGamma * dt / (eps + imexGamma * dt)) • M1 -
            (eps / (eps + imexGamma * dt)) • A0 := by
          rw [sub_smul, one_smul]; abel
      _ = (eps / (eps + imexGamma * dt)) • (M1 - A0) := by
          rw [h1, smul_sub]
  rw [imexResolvedStage2_apply, imexSubstitutedStage2_apply, hdiff, ← mul_smul]
  have hcoeff : ((1 - imexGamma) * dt / (eps + imexGamma * dt)) *
      (eps / (eps + imexGamma * dt)) =
      eps * (1 - imexGamma) * dt / (eps + imexGamma * dt) ^ 2 := by
    field_simp [hden]
  rw [hcoeff]

/-- **Stage-1 discrete moment consistency (without truncation or limiting)**: if `U0` matches
`discreteMoments C0`, `M1` matches the explicit moment stage `U1`, and `C1` solves the implicit
stage-1 kinetic equation for `0 < eps` and `0 < dt`, then `discreteMoments C1 = U1`. -/
theorem discreteMoments_imexStage1_eq_momentStage1 {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 M1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1))
    (hU0 : U0 i p = discreteMoments hv vx vy (C0 i p))
    (hM1 : discreteMoments hv vx vy (M1 i p) = m.imexMomentStage1 k hv vx vy dt U0 C0 i p)
    (hStage1 : IsIMEXKineticStage1 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (M1 i p) (C1 i p)) :
    discreteMoments hv vx vy (C1 i p) = m.imexMomentStage1 k hv vx vy dt U0 C0 i p := by
  have ha : 0 < imexGamma * dt := mul_pos imexGamma_pos hdt
  have hden : eps + imexGamma * dt ≠ 0 := (add_pos heps ha).ne'
  rw [isIMEXKineticStage1_iff hdt heps, imexResolvedStage1_apply, imexAuxStage0_apply] at hStage1
  have hA0 : discreteMoments hv vx vy
      (C0 i p + (imexGamma * dt) • m.kineticTransportRHS k vx C0 i p) =
      m.imexMomentStage1 k hv vx vy dt U0 C0 i p := by
    rw [discreteMoments_add, discreteMoments_smul, m.discreteMoments_kineticTransportRHS_eq,
      ← hU0, UniformMesh.imexMomentStage1_apply]
  have hsum : eps / (eps + imexGamma * dt) + imexGamma * dt / (eps + imexGamma * dt) = 1 := by
    field_simp [hden]
  calc discreteMoments hv vx vy (C1 i p)
      = (eps / (eps + imexGamma * dt)) •
            discreteMoments hv vx vy
              (C0 i p + (imexGamma * dt) • m.kineticTransportRHS k vx C0 i p) +
          (imexGamma * dt / (eps + imexGamma * dt)) • discreteMoments hv vx vy (M1 i p) := by
          rw [hStage1, discreteMoments_add, discreteMoments_smul, discreteMoments_smul]
    _ = (eps / (eps + imexGamma * dt) + imexGamma * dt / (eps + imexGamma * dt)) •
          m.imexMomentStage1 k hv vx vy dt U0 C0 i p := by
          rw [hA0, hM1, add_smul]
    _ = m.imexMomentStage1 k hv vx vy dt U0 C0 i p := by rw [hsum, one_smul]

/-- **Stage-2 discrete moment consistency (without truncation or limiting)**: if `U0` matches
`discreteMoments C0`, `M1` and `M2` match the explicit moment stages `U1` and `U2`, and `(C1, C2)`
solves the implicit kinetic stage equations for `0 < eps` and `0 < dt`, then
`discreteMoments C2 = U2`. -/
theorem discreteMoments_imexStage2_eq_momentStage2 {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 C2 M1 M2 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (i : Fin nx) (p : Fin (k + 1))
    (hU0 : U0 i p = discreteMoments hv vx vy (C0 i p))
    (hM1 : discreteMoments hv vx vy (M1 i p) = m.imexMomentStage1 k hv vx vy dt U0 C0 i p)
    (hM2 : discreteMoments hv vx vy (M2 i p) = m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p)
    (hStage1 : IsIMEXKineticStage1 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (M1 i p) (C1 i p))
    (hStage2 : IsIMEXKineticStage2 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (m.kineticTransportRHS k vx C1 i p) (M1 i p) (C1 i p) (M2 i p) (C2 i p)) :
    discreteMoments hv vx vy (C2 i p) = m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p := by
  have ha : 0 < imexGamma * dt := mul_pos imexGamma_pos hdt
  have hden : eps + imexGamma * dt ≠ 0 := (add_pos heps ha).ne'
  have hC1_mom : discreteMoments hv vx vy (C1 i p) =
      m.imexMomentStage1 k hv vx vy dt U0 C0 i p :=
    discreteMoments_imexStage1_eq_momentStage1 m k hv vx vy hdt heps U0 C0 C1 M1 i p
      hU0 hM1 hStage1
  rw [isIMEXKineticStage2_iff hdt heps, imexResolvedStage2_apply, imexAuxStage1_apply] at hStage2
  have hA1 : discreteMoments hv vx vy
      (C0 i p + (imexDelta * dt) • m.kineticTransportRHS k vx C0 i p +
        ((1 - imexDelta) * dt) • m.kineticTransportRHS k vx C1 i p) =
      m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p := by
    rw [discreteMoments_add, discreteMoments_add, discreteMoments_smul, discreteMoments_smul,
      m.discreteMoments_kineticTransportRHS_eq, m.discreteMoments_kineticTransportRHS_eq,
      ← hU0, UniformMesh.imexMomentStage2_apply]
  have hcol1 : discreteMoments hv vx vy (M1 i p - C1 i p) = 0 := by
    rw [discreteMoments_sub, hM1, hC1_mom, sub_self]
  have hsum : eps / (eps + imexGamma * dt) + imexGamma * dt / (eps + imexGamma * dt) = 1 := by
    field_simp [hden]
  calc discreteMoments hv vx vy (C2 i p)
      = (eps / (eps + imexGamma * dt)) •
            discreteMoments hv vx vy
              (C0 i p + (imexDelta * dt) • m.kineticTransportRHS k vx C0 i p +
                ((1 - imexDelta) * dt) • m.kineticTransportRHS k vx C1 i p) +
          ((1 - imexGamma) * dt / (eps + imexGamma * dt)) •
            discreteMoments hv vx vy (M1 i p - C1 i p) +
          (imexGamma * dt / (eps + imexGamma * dt)) • discreteMoments hv vx vy (M2 i p) := by
          rw [hStage2, discreteMoments_add, discreteMoments_add,
            discreteMoments_smul, discreteMoments_smul, discreteMoments_smul]
    _ = (eps / (eps + imexGamma * dt) + imexGamma * dt / (eps + imexGamma * dt)) •
          m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p := by
          rw [hA1, hcol1, smul_zero, add_zero, hM2, add_smul]
    _ = m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p := by rw [hsum, one_smul]

/-- QCM-corrected specialization of `discreteMoments_imexStage1_eq_momentStage1`. -/
theorem discreteMoments_imexStage1_eq_of_isQCM {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 : Fin nx → Fin (k + 1) → ℝ)
    (i : Fin nx) (p : Fin (k + 1))
    (hU0 : U0 i p = discreteMoments hv vx vy (C0 i p))
    (hQCM1 : IsQCMCorrected hv vx vy (m.imexMomentStage1 k hv vx vy dt U0 C0 i p)
      (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
    (hStage1 : IsIMEXKineticStage1 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)) :
    discreteMoments hv vx vy (C1 i p) = m.imexMomentStage1 k hv vx vy dt U0 C0 i p :=
  discreteMoments_imexStage1_eq_momentStage1 m k hv vx vy hdt heps U0 C0 C1
    (fun j q ↦ qcmDiscreteMaxwellian vx vy (nM1 j q) (uxM1 j q) (uyM1 j q) (TM1 j q)) i p
    hU0 (discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM hQCM1) hStage1

/-- QCM-corrected specialization of `discreteMoments_imexStage2_eq_momentStage2`. -/
theorem discreteMoments_imexStage2_eq_of_isQCM {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt eps : ℝ} (hdt : 0 < dt) (heps : 0 < eps)
    (U0 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C0 C1 C2 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : Fin nx → Fin (k + 1) → ℝ)
    (i : Fin nx) (p : Fin (k + 1))
    (hU0 : U0 i p = discreteMoments hv vx vy (C0 i p))
    (hQCM1 : IsQCMCorrected hv vx vy (m.imexMomentStage1 k hv vx vy dt U0 C0 i p)
      (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
    (hQCM2 : IsQCMCorrected hv vx vy (m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p)
      (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p))
    (hStage1 : IsIMEXKineticStage1 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p))
    (hStage2 : IsIMEXKineticStage2 dt eps (C0 i p) (m.kineticTransportRHS k vx C0 i p)
      (m.kineticTransportRHS k vx C1 i p)
      (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)
      (qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) (C2 i p)) :
    discreteMoments hv vx vy (C2 i p) = m.imexMomentStage2 k hv vx vy dt U0 C0 C1 i p :=
  discreteMoments_imexStage2_eq_momentStage2 m k hv vx vy hdt heps U0 C0 C1 C2
    (fun j q ↦ qcmDiscreteMaxwellian vx vy (nM1 j q) (uxM1 j q) (uyM1 j q) (TM1 j q))
    (fun j q ↦ qcmDiscreteMaxwellian vx vy (nM2 j q) (uxM2 j q) (uyM2 j q) (TM2 j q)) i p
    hU0 (discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM hQCM1)
    (discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM hQCM2) hStage1 hStage2

section Flowchart

/-- Post-processing minmod slope limiter applied componentwise across cells `i : Fin nx` and
moment components `c : Fin 4`: replaces nodal values on troubled cells by `minmodLimiterNodal`
while leaving non-troubled cells unchanged. -/
noncomputable def UniformMesh.postProcessMinmod {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (U : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (i : Fin nx) (p : Fin (k + 1)) (c : Fin 4) : ℝ := by
  classical
  let u : Fin (k + 1) → ℝ := fun q ↦ U i q c
  let uBarPrev : ℝ := m.cellAverage k (fun q ↦ U (m.prevCell i) q c)
  let uBar : ℝ := m.cellAverage k u
  let uBarNext : ℝ := m.cellAverage k (fun q ↦ U (m.nextCell i) q c)
  exact if IsTroubledCell (cellLeftTrace k u) (cellRightTrace k u) uBarPrev uBar uBarNext then
    minmodLimiterNodal k uBarPrev uBarNext u p
  else
    u p

/-- Evaluation of `UniformMesh.postProcessMinmod` on a troubled cell yields
`minmodLimiterNodal`. -/
theorem UniformMesh.postProcessMinmod_of_troubled {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (U : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (i : Fin nx) (p : Fin (k + 1)) (c : Fin 4)
    (h : IsTroubledCell
      (cellLeftTrace k (fun q ↦ U i q c))
      (cellRightTrace k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.prevCell i) q c))
      (m.cellAverage k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.nextCell i) q c))) :
    m.postProcessMinmod k U i p c =
      minmodLimiterNodal k
        (m.cellAverage k (fun q ↦ U (m.prevCell i) q c))
        (m.cellAverage k (fun q ↦ U (m.nextCell i) q c))
        (fun q ↦ U i q c) p := by
  dsimp only [UniformMesh.postProcessMinmod]
  split_ifs
  rfl

/-- Evaluation of `UniformMesh.postProcessMinmod` on a non-troubled cell leaves the nodal value
`U i p c` unchanged. -/
theorem UniformMesh.postProcessMinmod_of_not_troubled {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (U : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (i : Fin nx) (p : Fin (k + 1)) (c : Fin 4)
    (h : ¬ IsTroubledCell
      (cellLeftTrace k (fun q ↦ U i q c))
      (cellRightTrace k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.prevCell i) q c))
      (m.cellAverage k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.nextCell i) q c))) :
    m.postProcessMinmod k U i p c = U i p c := by
  dsimp only [UniformMesh.postProcessMinmod]
  split_ifs
  rfl

/-- Exact cell-average preservation of `UniformMesh.postProcessMinmod` on every cell `i` and
moment component `c`. -/
theorem UniformMesh.cellAverage_postProcessMinmod {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (U : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (i : Fin nx) (c : Fin 4) :
    m.cellAverage k (fun p ↦ m.postProcessMinmod k U i p c) =
      m.cellAverage k (fun p ↦ U i p c) := by
  by_cases h : IsTroubledCell
      (cellLeftTrace k (fun q ↦ U i q c))
      (cellRightTrace k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.prevCell i) q c))
      (m.cellAverage k (fun q ↦ U i q c))
      (m.cellAverage k (fun q ↦ U (m.nextCell i) q c))
  · have heq : (fun p ↦ m.postProcessMinmod k U i p c) =
        minmodLimiterNodal k
          (m.cellAverage k (fun q ↦ U (m.prevCell i) q c))
          (m.cellAverage k (fun q ↦ U (m.nextCell i) q c))
          (fun q ↦ U i q c) :=
      funext fun p ↦ m.postProcessMinmod_of_troubled k U i p c h
    rw [heq, m.cellAverage_minmodLimiterNodal]
  · have heq : (fun p ↦ m.postProcessMinmod k U i p c) = fun p ↦ U i p c :=
      funext fun p ↦ m.postProcessMinmod_of_not_troubled k U i p c h
    rw [heq]

/-- Cellwise mass-weighted integral conservation of `UniformMesh.postProcessMinmod`. -/
theorem UniformMesh.sum_mass_smul_postProcessMinmod {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (U : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (i : Fin nx) :
    ∑ p : Fin (k + 1), m.dgMassEntry k i p p • m.postProcessMinmod k U i p =
      ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U i p := by
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m.dgMassEntry_diag, mul_assoc,
    ← Finset.mul_sum]
  congr 1
  simpa only [UniformMesh.cellAverage_apply] using m.cellAverage_postProcessMinmod k U i c

/-- Coupled single-step ARS(2,2,2) flowchart predicate combining explicit moment stage 1,
post-processing minmod limiting, QCM correction, implicit kinetic stage 1, explicit moment
stage 2, post-processing minmod limiting, QCM correction, and implicit kinetic stage 2. -/
def UniformMesh.IsIMEXQCMFlowchartStep {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ) (epsNode : Fin nx → Fin (k + 1) → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (U0 U1 U2 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C1 C2 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : Fin nx → Fin (k + 1) → ℝ) : Prop :=
  let U1Star := m.imexMomentStage1 k hv vx vy dt U0 C0
  let U2Star := m.imexMomentStage2 k hv vx vy dt U0 C0 C1
  (∀ i : Fin nx, ∀ p : Fin (k + 1), U0 i p = discreteMoments hv vx vy (C0 i p)) ∧
    U1 = m.postProcessMinmod k U1Star ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      IsQCMCorrected hv vx vy (U1 i p) (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      IsIMEXKineticStage1 dt (epsNode i p) (C0 i p) (m.kineticTransportRHS k vx C0 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)) ∧
    U2 = m.postProcessMinmod k U2Star ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      IsQCMCorrected hv vx vy (U2 i p) (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      IsIMEXKineticStage2 dt (epsNode i p) (C0 i p) (m.kineticTransportRHS k vx C0 i p)
        (m.kineticTransportRHS k vx C1 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)
        (qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) (C2 i p))

/-- Characterization of `UniformMesh.IsIMEXQCMFlowchartStep`. -/
theorem UniformMesh.isIMEXQCMFlowchartStep_iff {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) (dt : ℝ) (epsNode : Fin nx → Fin (k + 1) → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (U0 U1 U2 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C1 C2 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : Fin nx → Fin (k + 1) → ℝ) :
    m.IsIMEXQCMFlowchartStep k hv vx vy dt epsNode C0 U0 U1 U2 C1 C2
        nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 ↔
      (∀ i : Fin nx, ∀ p : Fin (k + 1), U0 i p = discreteMoments hv vx vy (C0 i p)) ∧
        U1 = m.postProcessMinmod k (m.imexMomentStage1 k hv vx vy dt U0 C0) ∧
        (∀ i : Fin nx, ∀ p : Fin (k + 1),
          IsQCMCorrected hv vx vy (U1 i p) (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) ∧
        (∀ i : Fin nx, ∀ p : Fin (k + 1),
          IsIMEXKineticStage1 dt (epsNode i p) (C0 i p) (m.kineticTransportRHS k vx C0 i p)
            (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)) ∧
        U2 = m.postProcessMinmod k (m.imexMomentStage2 k hv vx vy dt U0 C0 C1) ∧
        (∀ i : Fin nx, ∀ p : Fin (k + 1),
          IsQCMCorrected hv vx vy (U2 i p) (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) ∧
        (∀ i : Fin nx, ∀ p : Fin (k + 1),
          IsIMEXKineticStage2 dt (epsNode i p) (C0 i p) (m.kineticTransportRHS k vx C0 i p)
            (m.kineticTransportRHS k vx C1 i p)
            (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 i p)
            (qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) (C2 i p)) := by
  rfl

/-- **Flowchart conservation and stage-resolution properties**: along any
`UniformMesh.IsIMEXQCMFlowchartStep`, both post-processed macroscopic moment stages `U1` and `U2`
conserve global mass, momentum, and energy under periodic boundary conditions, agree cellwise in
cell average with the unlimited explicit stages, and satisfy the explicit resolved kinetic formulas
together with exact convex/shifted discrete-moment relations. -/
theorem UniformMesh.imexQCMFlowchartStep_properties {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (epsNode : Fin nx → Fin (k + 1) → ℝ)
    (hEpsPos : ∀ i : Fin nx, ∀ p : Fin (k + 1), 0 < epsNode i p)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (U0 U1 U2 : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (C1 C2 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : Fin nx → Fin (k + 1) → ℝ)
    (hFlow : m.IsIMEXQCMFlowchartStep k hv vx vy dt epsNode C0 U0 U1 U2 C1 C2
      nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2) :
    let U1Star := m.imexMomentStage1 k hv vx vy dt U0 C0
    let U2Star := m.imexMomentStage2 k hv vx vy dt U0 C0 C1
    let M1 := fun i p ↦ qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)
    let M2 := fun i p ↦ qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)
    (∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U1 i p =
      ∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U0 i p) ∧
    (∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U2 i p =
      ∑ i : Fin nx, ∑ p : Fin (k + 1), m.dgMassEntry k i p p • U0 i p) ∧
    (∀ i : Fin nx, ∀ c : Fin 4,
      m.cellAverage k (fun p ↦ U1 i p c) = m.cellAverage k (fun p ↦ U1Star i p c)) ∧
    (∀ i : Fin nx, ∀ c : Fin 4,
      m.cellAverage k (fun p ↦ U2 i p c) = m.cellAverage k (fun p ↦ U2Star i p c)) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      C1 i p = imexResolvedStage1 dt (epsNode i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (M1 i p)) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      C2 i p = imexSubstitutedStage2 dt (epsNode i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (m.kineticTransportRHS k vx C1 i p)
        (M1 i p) (M2 i p)) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      discreteMoments hv vx vy (C1 i p) =
        (epsNode i p / (epsNode i p + imexGamma * dt)) • U1Star i p +
          (imexGamma * dt / (epsNode i p + imexGamma * dt)) • U1 i p) ∧
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      discreteMoments hv vx vy (C2 i p) =
        (epsNode i p / (epsNode i p + imexGamma * dt)) • U2Star i p +
          ((1 - imexGamma) * dt / (epsNode i p + imexGamma * dt)) •
            (U1 i p - discreteMoments hv vx vy (C1 i p)) +
          (imexGamma * dt / (epsNode i p + imexGamma * dt)) • U2 i p) := by
  intro U1Star U2Star M1 M2
  rcases (m.isIMEXQCMFlowchartStep_iff k hv vx vy dt epsNode C0 U0 U1 U2 C1 C2
    nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2).mp hFlow with
    ⟨hU0, hU1_eq, hQCM1, hStage1, hU2_eq, hQCM2, hStage2⟩
  have hC1_res : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      C1 i p = imexResolvedStage1 dt (epsNode i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (M1 i p) := fun i p ↦
    (isIMEXKineticStage1_iff hdt (hEpsPos i p) _ _ _ _).mp (hStage1 i p)
  have hC2_res : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      C2 i p = imexResolvedStage2 dt (epsNode i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (m.kineticTransportRHS k vx C1 i p)
        (M1 i p) (C1 i p) (M2 i p) := fun i p ↦
    (isIMEXKineticStage2_iff hdt (hEpsPos i p) _ _ _ _ _ _ _).mp (hStage2 i p)
  refine ⟨?_, ?_, ?_, ?_, hC1_res, ?_, ?_, ?_⟩
  · simp_rw [hU1_eq, m.sum_mass_smul_postProcessMinmod]
    exact m.sum_mass_smul_imexMomentStage1_eq k hv vx vy dt U0 C0
  · simp_rw [hU2_eq, m.sum_mass_smul_postProcessMinmod]
    exact m.sum_mass_smul_imexMomentStage2_eq k hv vx vy dt U0 C0 C1
  · intro i c
    simp_rw [hU1_eq]
    exact m.cellAverage_postProcessMinmod k U1Star i c
  · intro i c
    simp_rw [hU2_eq]
    exact m.cellAverage_postProcessMinmod k U2Star i c
  · intro i p
    rw [hC2_res i p, hC1_res i p]
    exact imexResolvedStage2_eq_substituted hdt (hEpsPos i p) _ _ _ _ _
  · intro i p
    rw [hC1_res i p, imexResolvedStage1_apply, imexAuxStage0_apply, discreteMoments_add,
      discreteMoments_smul, discreteMoments_smul, discreteMoments_add, discreteMoments_smul,
      m.discreteMoments_kineticTransportRHS_eq, ← hU0 i p,
      ← UniformMesh.imexMomentStage1_apply, discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM
        (hQCM1 i p)]
  · intro i p
    rw [hC2_res i p, imexResolvedStage2_apply, imexAuxStage1_apply, discreteMoments_add,
      discreteMoments_add, discreteMoments_smul, discreteMoments_smul, discreteMoments_smul,
      discreteMoments_add, discreteMoments_add, discreteMoments_smul, discreteMoments_smul,
      m.discreteMoments_kineticTransportRHS_eq, m.discreteMoments_kineticTransportRHS_eq,
      ← hU0 i p, ← UniformMesh.imexMomentStage2_apply, discreteMoments_sub,
      discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM (hQCM1 i p),
      discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM (hQCM2 i p)]

end Flowchart

end IMEXKineticStages

section Witness

private lemma upwindNegFluxScalar_const {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (vx : ℝ)
    (p : Fin (k + 1)) (c : ℝ) :
    m.upwindNegFluxScalar k vx p (fun _ ↦ c) (fun _ ↦ c) = 0 := by
  rw [UniformMesh.upwindNegFluxScalar_apply]
  have hsum : ∑ q : Fin (k + 1),
      (c * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2) -
        c * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2) -
        c * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ q : Fin (k + 1),
        c * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (1 / 2)) =
        c * (refLagrangePoly k p).eval (1 / 2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
    have h2 : (∑ q : Fin (k + 1),
        c * (refLagrangePoly k q).eval (-1 / 2) * (refLagrangePoly k p).eval (-1 / 2)) =
        c * (refLagrangePoly k p).eval (-1 / 2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
    have h3 : (∑ q : Fin (k + 1), c * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) =
        c * ((refLagrangePoly k p).eval (1 / 2) - (refLagrangePoly k p).eval (-1 / 2)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, diffMatrix1D_apply, ← refLagrangePoly_apply,
        sum_glRefWeights_mul_deriv_eq]
    rw [h1, h2, h3]; ring
  rw [hsum, mul_zero]

private lemma kineticTransportRHS_const {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) (A : Matrix (Fin nv) (Fin nv) ℝ) (i : Fin nx) (p : Fin (k + 1)) :
    m.kineticTransportRHS k vx (fun _ _ ↦ A) i p = 0 := by
  ext mv ny
  rw [UniformMesh.kineticTransportRHS_apply, Matrix.add_apply,
    UniformMesh.nodalUpwindPosFlux_apply, UniformMesh.nodalUpwindNegFlux_apply,
    m.upwindPosFluxScalar_const, upwindNegFluxScalar_const m, add_zero, Matrix.zero_apply]

private lemma postProcessMinmod_const {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (v : Fin 4 → ℝ) :
    m.postProcessMinmod k (fun _ _ ↦ v) = fun _ _ ↦ v := by
  ext i p c
  have havg : m.cellAverage k (fun _ ↦ v c) = v c := by
    rw [UniformMesh.cellAverage_apply, ← Finset.sum_mul, sum_glRefWeights, one_mul]
  have hl : cellLeftTrace k (fun _ ↦ v c) = v c := by
    rw [cellLeftTrace_apply, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have hr : cellRightTrace k (fun _ ↦ v c) = v c := by
    rw [cellRightTrace_apply, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have hnt : ¬ IsTroubledCell (cellLeftTrace k fun _ ↦ v c) (cellRightTrace k fun _ ↦ v c)
      (m.cellAverage k fun _ ↦ v c) (m.cellAverage k fun _ ↦ v c)
      (m.cellAverage k fun _ ↦ v c) := by
    rw [hl, hr, havg]
    simp [sub_self]
  exact m.postProcessMinmod_of_not_troubled k (fun _ _ ↦ v) i p c hnt

/-- **Intended-domain non-vacuity witness for the coupled IMEX–QCM flowchart**: on
`ndg2WitnessMesh`, a non-equilibrium initial matrix `C0` evolved by `IsIMEXQCMFlowchartStep` with
`eps = 1 / 10` and CFL time step `dt > 0` simultaneously satisfies `C0 ≠ M_QCM`, exact QCM
correction, exact post-processed stage moments, and exact discrete moment invariance. -/
theorem exists_imex_ars222_flowchart_witness :
    let vx : Fin 2 → ℝ := ![-1, 1]
    let vy : Fin 2 → ℝ := ![-1, 1]
    let C0mat : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 1 / 2]
    let C0 : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ C0mat
    let U0 : Fin 4 → Fin 2 → Fin 4 → ℝ := fun _ _ ↦ ![1, 0, 0, 1]
    let nM : ℝ := (Real.pi / 2) * Real.exp 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := qcmDiscreteMaxwellian vx vy nM 0 0 1
    let dt : ℝ := cflTimeStep 1 ndg2WitnessMesh.meshWidth 1
    let eps : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
    let C1mat : Matrix (Fin 2) (Fin 2) ℝ := imexResolvedStage1 dt (1 / 10) C0mat 0 M
    let C1 : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ C1mat
    let C2mat : Matrix (Fin 2) (Fin 2) ℝ := imexResolvedStage2 dt (1 / 10) C0mat 0 0 M C1mat M
    let C2 : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ C2mat
    0 < dt ∧ C0mat ≠ M ∧
      ndg2WitnessMesh.IsIMEXQCMFlowchartStep 1 1 vx vy dt eps C0 U0 U0 U0 C1 C2
        (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) ∧
      discreteMoments 1 vx vy C2mat = ![1, 0, 0, 1] := by
  intro vx vy C0mat C0 U0 nM M dt eps C1mat C1 C2mat C2
  have hdt : 0 < dt := cflTimeStep_pos 1 ndg2WitnessMesh.meshWidth_pos one_pos
  have heps : ∀ i : Fin 4, ∀ p : Fin 2, 0 < eps i p := fun _ _ ↦ by norm_num
  have hC0_mom : discreteMoments 1 vx vy C0mat = ![1, 0, 0, 1] := by
    ext comp
    fin_cases comp <;>
      simp [C0mat, discreteMoments_apply_zero, discreteMoments_apply_one,
        discreteMoments_apply_two, discreteMoments_apply_three,
        gridDoubleIntegral_def, Fin.sum_univ_two, vx, vy] <;> norm_num
  have hM_entry : ∀ m n : Fin 2, M m n = 1 / 4 := fun m n ↦ by
    have hvx_sq : (vx m - 0) ^ 2 = 1 := by fin_cases m <;> simp [vx]
    have hvy_sq : (vy n - 0) ^ 2 = 1 := by fin_cases n <;> simp [vy]
    simp only [M, nM, qcmDiscreteMaxwellian_apply, qcmNormalization_apply, qcmFactorX_apply,
      qcmFactorY_apply, hvx_sq, hvy_sq]
    rw [← Real.exp_add, show -(1 : ℝ) / (2 * 1) + -1 / (2 * (1 : ℝ)) = -1 by ring]
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.pi / 2 * Real.exp 1) / (2 * Real.pi * 1) * Real.exp (-1)
        = (Real.pi / (4 * Real.pi)) * (Real.exp 1 * Real.exp (-1)) := by ring
      _ = 1 / 4 := by rw [he1, mul_one]; field_simp [Real.pi_ne_zero]
  have hC0_ne : C0mat ≠ M := by
    intro h0
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h0
    simp only [hM_entry 0 0, C0mat, Matrix.of_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hM_mom : discreteMoments 1 vx vy M = ![1, 0, 0, 1] := by
    ext comp
    fin_cases comp <;>
      simp [gridDoubleIntegral_def, Fin.sum_univ_two, hM_entry, vx, vy,
        discreteMoments_apply_zero, discreteMoments_apply_one,
        discreteMoments_apply_two, discreteMoments_apply_three] <;> norm_num
  have hQCM : IsQCMCorrected 1 vx vy ![1, 0, 0, 1] nM 0 0 1 := by
    rw [isQCMCorrected_iff, qcmResidual_def, hM_mom, sub_self]
  have hK0 : ∀ i : Fin 4, ∀ p : Fin 2, ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p = 0 :=
    kineticTransportRHS_const ndg2WitnessMesh 1 vx C0mat
  have hK1 : ∀ i : Fin 4, ∀ p : Fin 2, ndg2WitnessMesh.kineticTransportRHS 1 vx C1 i p = 0 :=
    kineticTransportRHS_const ndg2WitnessMesh 1 vx C1mat
  have hM0 : ∀ i : Fin 4, ∀ p : Fin 2,
      ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C0 i p = 0 := fun i p ↦ by
    rw [← ndg2WitnessMesh.discreteMoments_kineticTransportRHS_eq, hK0 i p, discreteMoments_zero]
  have hM1 : ∀ i : Fin 4, ∀ p : Fin 2,
      ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C1 i p = 0 := fun i p ↦ by
    rw [← ndg2WitnessMesh.discreteMoments_kineticTransportRHS_eq, hK1 i p, discreteMoments_zero]
  have hU1Star : ndg2WitnessMesh.imexMomentStage1 1 1 vx vy dt U0 C0 = U0 := by
    ext i p c
    rw [UniformMesh.imexMomentStage1_apply, hM0 i p, smul_zero, add_zero]
  have hU2Star : ndg2WitnessMesh.imexMomentStage2 1 1 vx vy dt U0 C0 C1 = U0 := by
    ext i p c
    rw [UniformMesh.imexMomentStage2_apply, hM0 i p, hM1 i p, smul_zero, smul_zero,
      add_zero, add_zero]
  have hFlow : ndg2WitnessMesh.IsIMEXQCMFlowchartStep 1 1 vx vy dt eps C0 U0 U0 U0 C1 C2
      (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) := by
    rw [ndg2WitnessMesh.isIMEXQCMFlowchartStep_iff]
    refine ⟨fun _ _ ↦ hC0_mom.symm, ?_, fun _ _ ↦ hQCM, fun i p ↦ ?_, ?_, fun _ _ ↦ hQCM,
      fun i p ↦ ?_⟩
    · rw [hU1Star, postProcessMinmod_const]
    · rw [isIMEXKineticStage1_iff hdt (heps i p), hK0 i p]; simp only [Pi.zero_apply]; rfl
    · rw [hU2Star, postProcessMinmod_const]
    · rw [isIMEXKineticStage2_iff hdt (heps i p), hK0 i p, hK1 i p]; simp only [Pi.zero_apply]; rfl
  have hC2_mom : discreteMoments 1 vx vy C2mat = ![1, 0, 0, 1] := by
    have hprop := ndg2WitnessMesh.imexQCMFlowchartStep_properties 1 1 vx vy hdt eps heps
      C0 U0 U0 U0 C1 C2 (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) (fun _ _ ↦ nM) 0 0 (fun _ _ ↦ 1) hFlow
    have hden : (1 / 10 : ℝ) + imexGamma * dt ≠ 0 :=
      (add_pos (by norm_num) (mul_pos imexGamma_pos hdt)).ne'
    have hsum : (1 / 10 : ℝ) / ((1 / 10 : ℝ) + imexGamma * dt) +
        imexGamma * dt / ((1 / 10 : ℝ) + imexGamma * dt) = 1 := by
      rw [← add_div, div_self hden]
    have hC1_mom : discreteMoments 1 vx vy C1mat = ![1, 0, 0, 1] := by
      have h1 := hprop.2.2.2.2.2.2.1 0 0
      simpa only [C1, U0, eps, hU1Star, ← add_smul, hsum, one_smul] using h1
    have h2 := hprop.2.2.2.2.2.2.2 0 0
    simpa only [C2, C1, U0, eps, hU2Star, hC1_mom, sub_self, smul_zero, add_zero,
      ← add_smul, hsum, one_smul] using h2
  exact ⟨hdt, hC0_ne, hFlow, hC2_mom⟩

end Witness

end Papers.arxiv_2508_16564
