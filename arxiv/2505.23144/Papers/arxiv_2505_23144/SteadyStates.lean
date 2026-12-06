module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangyang Cao, Qian Huang, Julian
   Koellermeier, Alexander Kurganov, Yongle Liu, "Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Shallow Water Linearized Moment Equations",
   arXiv:2505.23144, https://arxiv.org/abs/2505.23144. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23144.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady States and Equilibrium Variables for the HSWLME System

This module formalizes Section 2 of Cao, Huang, Koellermeier, Kurganov, and Liu
(`arXiv:2505.23144`), establishing the componentwise steady-state equations, lake-at-rest
equilibria, friction potential integrals, equilibrium variables $\bm E$, the equilibrium
transformation matrix $M(\bm U)$ with exact determinant $h^{2N+1} u^N$, the differential
factorization $\bm F(\bm U)_x - Q(\bm U)\bm U_x - \bm S(\bm U) - \bm P(\bm U) =
M(\bm U)\bm E(\bm U)_x$, and the characterization of moving-water steady states in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2505_23144.IsLakeAtRest`, `isHSWLMESteadyState_iff_expanded`,
  `isHSWLMESteadyState_of_isLakeAtRest`: componentwise steady-state PDE system and proof that
  all lake-at-rest states satisfy `IsHSWLMESteadyState`.
- `Papers.arxiv_2505_23144.frictionPotential0Integrand`, `frictionPotential0`,
  `frictionPotentialMomentIntegrand`, `frictionPotentialMoment`, `eqEnergyPrim`, `eqMomentPrim`,
  `eqVarsPrim`, `eqVars`, `eqVarsProfile`: friction potential integrals $\mathcal{P},
  \mathcal{P}_i$ and equilibrium variables $\bm E = (q, E, E_1, \dots, E_N)^\top$.
- `Papers.arxiv_2505_23144.eqMatrixPrim`, `eqMatrix`, `eqMatrixPrim_det`,
  `eqMatrixPrim_isUnit`, `eqMatrixPrim_mulVec_eq_zero_iff`: equilibrium transformation matrix
  $M(\bm U)$, its determinant $h^{2N+1} u^N$, and nonsingularity for $h \neq 0, u \neq 0$.
- `Papers.arxiv_2505_23144.IsMovingWaterSteadyState`,
  `deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile`,
  `isHSWLMESteadyState_of_isMovingWaterSteadyState`,
  `isHSWLMESteadyState_iff_isMovingWaterSteadyState`: exact differential factorization and
  characterization of moving-water steady states as constant equilibrium-variable profiles.

## Source correspondence

- `\label{sec2}` (`arXiv:2505.23144`, lines 267–312):
  - Componentwise steady-state system (lines 270–278): `isHSWLMESteadyState_iff_expanded`.
  - Eq. `(2.1)`: `IsLakeAtRest`, `isHSWLMESteadyState_of_isLakeAtRest`.
  - Eq. `(2.2)`–`(2.3)`: `frictionPotential0Integrand`, `frictionPotential0`,
    `frictionPotentialMomentIntegrand`, `frictionPotentialMoment`, `eqEnergyPrim`,
    `eqMomentPrim`, `eqVarsPrim`, `eqVars`, `eqVarsProfile`, `IsMovingWaterSteadyState`,
    `isHSWLMESteadyState_iff_isMovingWaterSteadyState`.
  - Eq. `(2.4)`–`(2.5)`: `eqMatrixPrim`, `eqMatrix`, `eqMatrixPrim_det`,
    `deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile`.

## Formalization Notes

- None in Section 2 itself; Eq. `(2.4)` (line 303) confirms the sign `- \bm P(\bm U)` on the
  left-hand side of the steady-state equation (formalized in `IsHSWLMESteadyState`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix

namespace Papers.arxiv_2505_23144

/-! ### 1. Componentwise Steady States and Lake-at-Rest Equilibria -/

section LakeAtRest

/-- Lake-at-rest equilibrium predicate: zero discharge ($U_1 \equiv 0$), zero higher moments
($U_{i+2} \equiv 0$), and constant free-surface elevation ($U_0 + Z \equiv C$). -/
def IsLakeAtRest {N : ℕ} (Z : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ) : Prop :=
  (∀ x : ℝ, U x 1 = 0) ∧
  (∀ x : ℝ, ∀ i : Fin N, U x i.succ.succ = 0) ∧
  (∃ C : ℝ, ∀ x : ℝ, U x 0 + Z x = C)

theorem isLakeAtRest_iff {N : ℕ} (Z : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ) :
    IsLakeAtRest Z U ↔
      (∀ x : ℝ, U x 1 = 0) ∧ (∀ x : ℝ, ∀ i : Fin N, U x i.succ.succ = 0) ∧
      (∃ C : ℝ, ∀ x : ℝ, U x 0 + Z x = C) := Iff.rfl

private theorem differentiableAt_fin2_iff {N : ℕ} {U : ℝ → Fin (N + 2) → ℝ} {x : ℝ} :
    DifferentiableAt ℝ U x ↔
      DifferentiableAt ℝ (fun y ↦ U y 0) x ∧ DifferentiableAt ℝ (fun y ↦ U y 1) x ∧
      ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ U y i.succ.succ) x := by
  rw [differentiableAt_pi]
  refine ⟨fun h ↦ ⟨h 0, h 1, fun i ↦ h i.succ.succ⟩, fun ⟨h0, h1, hs⟩ j ↦ ?_⟩
  refine Fin.cases h0 (fun j1 ↦ Fin.cases ?_ hs j1) j
  rw [Fin.succ_zero_eq_one]; exact h1

private theorem fun_eq_conserved_coords {N : ℕ} {U : ℝ → Fin (N + 2) → ℝ}
    (h0 : ∀ x : ℝ, U x 0 ≠ 0) :
    (fun y ↦ U y 0 * velocityOfConserved (U y)) = (fun y ↦ U y 1) ∧
    (∀ i : Fin N, (fun y ↦ U y 0 * momentCoeffOfConserved (U y) i) =
      (fun y ↦ U y i.succ.succ)) :=
  ⟨funext fun y ↦ mul_div_cancel₀ _ (h0 y), fun _ ↦ funext fun y ↦ mul_div_cancel₀ _ (h0 y)⟩

/-- When depth $U_0$ never vanishes, `IsHSWLMESteadyState` is equivalent to the explicit
componentwise steady-state differential system for $(h, u, \alpha)$. -/
theorem isHSWLMESteadyState_iff_expanded {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (h0 : ∀ x : ℝ, U x 0 ≠ 0) :
    IsHSWLMESteadyState g ν lam Z' U ↔
      let h : ℝ → ℝ := fun y ↦ U y 0
      let u : ℝ → ℝ := fun y ↦ velocityOfConserved (U y)
      let α : ℝ → Fin N → ℝ := fun y ↦ momentCoeffOfConserved (U y)
      let P : ℝ → Fin (N + 2) → ℝ := fun y ↦ frictionSource ν lam (U y)
      (∀ x : ℝ, DifferentiableAt ℝ h x) ∧ (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ h y * u y) x) ∧
      (∀ x : ℝ, ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ h y * α y i) x) ∧
      (∀ x : ℝ, deriv (fun y ↦ h y * u y) x = 0) ∧
      (∀ x : ℝ, deriv (fun y ↦ h y * u y ^ 2 + (1 / 2 : ℝ) * g * h y ^ 2 +
        ∑ i : Fin N, h y * (α y i) ^ 2 / (2 * (i : ℝ) + 3)) x = -g * h x * Z' x + P x 1) ∧
      (∀ x : ℝ, ∀ i : Fin N, deriv (fun y ↦ 2 * h y * u y * α y i) x =
        u x * deriv (fun y ↦ h y * α y i) x + P x i.succ.succ) := by
  obtain ⟨hEq1, hEqi⟩ := fun_eq_conserved_coords h0
  have hfl : ∀ y : ℝ, flux g (U y) = fluxPrim g (U y 0) (velocityOfConserved (U y))
      (momentCoeffOfConserved (U y)) := fun y ↦ by
    conv_lhs => rw [← conservedOfPrim_of_conserved (h0 y)]
    exact flux_conservedOfPrim g (h0 y) _ _
  have hF0 : (fun y ↦ flux g (U y) 0) = fun y ↦ U y 0 * velocityOfConserved (U y) :=
    funext fun y ↦ by rw [hfl y, fluxPrim_zero]
  have hF1 : (fun y ↦ flux g (U y) 1) = fun y ↦
      U y 0 * velocityOfConserved (U y) ^ 2 + (1 / 2 : ℝ) * g * U y 0 ^ 2 +
        ∑ i : Fin N, U y 0 * (momentCoeffOfConserved (U y) i) ^ 2 / (2 * (i : ℝ) + 3) :=
    funext fun y ↦ by rw [hfl y, fluxPrim_one]
  have hFi : ∀ i : Fin N, (fun y ↦ flux g (U y) i.succ.succ) = fun y ↦
      2 * U y 0 * velocityOfConserved (U y) * momentCoeffOfConserved (U y) i := fun i ↦
    funext fun y ↦ by rw [hfl y, fluxPrim_succ_succ]
  have hDiffF : ∀ x, DifferentiableAt ℝ U x → DifferentiableAt ℝ (fun y ↦ flux g (U y)) x :=
    fun x hUx ↦ (by
      rw [← conservedOfPrim_of_conserved (h0 x)]
      exact differentiableAt_flux g (h0 x) _ _ : DifferentiableAt ℝ (flux g) (U x)).comp x hUx
  constructor
  · rintro ⟨hU, hF, hEq⟩; dsimp only
    have hd : ∀ x, DifferentiableAt ℝ (fun y ↦ U y 0) x ∧
        DifferentiableAt ℝ (fun y ↦ U y 1) x ∧
        ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ U y i.succ.succ) x :=
      fun x ↦ differentiableAt_fin2_iff.mp (hU x)
    refine ⟨fun x ↦ (hd x).1, fun x ↦ by rw [hEq1]; exact (hd x).2.1,
      fun x i ↦ by rw [hEqi i]; exact (hd x).2.2 i, ?_, ?_, ?_⟩
    · intro x; have h0d := congrFun (hEq x) 0
      rw [deriv_pi (fun j ↦ differentiableAt_pi.mp (hF x) j)] at h0d
      dsimp only at h0d; rw [hF0] at h0d; simpa [ncMatrixOfConserved_def] using h0d
    · intro x; have h1d := congrFun (hEq x) 1
      rw [deriv_pi (fun j ↦ differentiableAt_pi.mp (hF x) j)] at h1d
      dsimp only at h1d; rw [hF1] at h1d; simpa [ncMatrixOfConserved_def] using h1d
    · intro x i; have hid := congrFun (hEq x) i.succ.succ
      rw [deriv_pi (fun j ↦ differentiableAt_pi.mp (hF x) j)] at hid
      dsimp only at hid; rw [hFi i] at hid
      have hpiU := congrFun (deriv_pi (fun j ↦ differentiableAt_pi.mp (hU x) j)) i.succ.succ
      rw [← hEqi i] at hpiU; simpa [ncMatrixOfConserved_def, hpiU, add_assoc] using hid
  · rintro ⟨hd0, hd1, hdi, he0, he1, hei⟩; dsimp only at hd0 hd1 hdi he0 he1 hei
    have hU : ∀ x, DifferentiableAt ℝ U x := fun x ↦ differentiableAt_fin2_iff.mpr
      ⟨hd0 x, by rw [← hEq1]; exact hd1 x, fun i ↦ by rw [← hEqi i]; exact hdi x i⟩
    have hF : ∀ x, DifferentiableAt ℝ (fun y ↦ flux g (U y)) x := fun x ↦ hDiffF x (hU x)
    refine ⟨hU, hF, fun x ↦ ?_⟩
    rw [deriv_pi (fun j ↦ differentiableAt_pi.mp (hF x) j)]
    have hpiU : ∀ i : Fin N, deriv U x i.succ.succ =
        deriv (fun y ↦ U y 0 * momentCoeffOfConserved (U y) i) x := fun i ↦ by
      rw [hEqi i]; exact congrFun (deriv_pi (fun j ↦ differentiableAt_pi.mp (hU x) j)) i.succ.succ
    ext j
    refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · rw [hF0]; simpa [ncMatrixOfConserved_def] using he0 x
    · rw [Fin.succ_zero_eq_one, hF1]; simpa [ncMatrixOfConserved_def] using he1 x
    · rw [hFi i]; simpa [ncMatrixOfConserved_def, hpiU i, add_assoc] using hei x i

/-- Every lake-at-rest profile over a differentiable bottom topography `Z` (with `HasDerivAt Z Z'`)
satisfies the classical steady-state HSWLME equation `IsHSWLMESteadyState`, even without
requiring positive water depth everywhere. -/
theorem isHSWLMESteadyState_of_isLakeAtRest {N : ℕ} (g ν lam : ℝ)
    {Z Z' : ℝ → ℝ} {U : ℝ → Fin (N + 2) → ℝ}
    (hLake : IsLakeAtRest Z U) (hZ : ∀ x : ℝ, HasDerivAt Z (Z' x) x) :
    IsHSWLMESteadyState g ν lam Z' U := by
  rcases hLake with ⟨hq, hw, C, hC⟩
  have hU0 : ∀ x : ℝ, HasDerivAt (fun y ↦ U y 0) (-Z' x) x := fun x ↦ by
    simpa using ((hasDerivAt_const x C).sub (hZ x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ eq_sub_of_add_eq (hC y))
  have hU : ∀ x : ℝ, DifferentiableAt ℝ U x := fun x ↦
    differentiableAt_fin2_iff.mpr
      ⟨(hU0 x).differentiableAt,
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hq),
        fun i ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ hw y i)⟩
  have hF_eq : ∀ y : ℝ, flux g (U y) =
      Fin.cons 0 (Fin.cons ((1 / 2 : ℝ) * g * U y 0 ^ 2) (fun _ : Fin N ↦ 0)) := fun y ↦ by
    ext j; refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simp [flux_zero, hq y]
    · rw [Fin.succ_zero_eq_one]; simp [flux_one, hq y, hw y]
    · simp [flux_succ_succ, hq y, hw y]
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ flux g (U y))
      (topoSource g (U x 0) (Z' x)) x := fun x ↦ by
    refine (hasDerivAt_pi.mpr fun j ↦ ?_).congr_of_eventuallyEq (Eventually.of_forall hF_eq)
    refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simpa using hasDerivAt_const x (0 : ℝ)
    · rw [Fin.succ_zero_eq_one]
      have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * g * U y 0 ^ 2)
          ((1 / 2 : ℝ) * g * (2 * U x 0 ^ (2 - 1) * (-Z' x))) x :=
        ((hU0 x).pow 2).const_mul ((1 / 2 : ℝ) * g)
      convert hsq using 1
      · ext y; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
      · rw [topoSource_one]; ring
    · simpa using hasDerivAt_const x (0 : ℝ)
  refine ⟨hU, fun x ↦ (hF_deriv x).differentiableAt, fun x ↦ ?_⟩
  rw [(hF_deriv x).deriv]
  have hvel : velocityOfConserved (U x) = 0 := by simp [velocityOfConserved_def, hq x]
  have hmom : momentCoeffOfConserved (U x) = 0 := by
    ext i; simp [momentCoeffOfConserved_def, hw x i]
  simp [ncMatrixOfConserved_def, hvel, frictionSource_def, hmom]

/-- Nontrivial non-flat lake-at-rest witness over $Z(x) = \frac{1}{1 + x^2}$ with positive depth
$h(x) = 2 - Z(x) \ge 1$. -/
theorem isLakeAtRest_nonflat_witness {N : ℕ} :
    IsLakeAtRest (fun x : ℝ ↦ 1 / (1 + x ^ 2))
      (fun x ↦ conservedOfPrim (2 - 1 / (1 + x ^ 2)) 0 (0 : Fin N → ℝ)) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, ⟨2, fun x ↦ by simp⟩⟩

/-- Classical steady-state witness for the non-flat lake-at-rest profile over
$Z(x) = \frac{1}{1 + x^2}$ across all $N, g, \nu, \lambda$. -/
theorem isHSWLMESteadyState_lakeAtRest_nonflat_witness {N : ℕ} (g ν lam : ℝ) :
    IsHSWLMESteadyState g ν lam (fun x : ℝ ↦ -2 * x / (1 + x ^ 2) ^ 2)
      (fun x ↦ conservedOfPrim (2 - 1 / (1 + x ^ 2)) 0 (0 : Fin N → ℝ)) := by
  refine isHSWLMESteadyState_of_isLakeAtRest g ν lam isLakeAtRest_nonflat_witness fun x ↦ ?_
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  convert (hasDerivAt_const x (1 : ℝ)).div hd hden using 1
  field_simp [hden]; ring

end LakeAtRest

/-! ### 2. Friction Potential Integrals and Equilibrium Variables -/

section EquilibriumVariables

/-- Integrand of the energy friction potential $\mathcal{P}(x) = \int_{\widehat{x}}^x \dots$:
$\frac{P_0}{h} + \sum_{i=1}^N \frac{P_i \alpha_i}{(2i + 1) q}$ (0-indexed `i : Fin N`). -/
noncomputable def frictionPotential0Integrand {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (ξ : ℝ) : ℝ :=
  let P := frictionSource ν lam (U ξ); let h := U ξ 0; let q := U ξ 1
  P 1 / h +
    ∑ i : Fin N, (P i.succ.succ * momentCoeffOfConserved (U ξ) i) / ((2 * (i : ℝ) + 3) * q)

theorem frictionPotential0Integrand_def {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (ξ : ℝ) :
    frictionPotential0Integrand ν lam U ξ =
      let P := frictionSource ν lam (U ξ); let h := U ξ 0; let q := U ξ 1
      P 1 / h + ∑ i : Fin N,
        (P i.succ.succ * momentCoeffOfConserved (U ξ) i) / ((2 * (i : ℝ) + 3) * q) := rfl

@[simp] theorem frictionPotential0Integrand_zero_viscosity {N : ℕ} (lam : ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (ξ : ℝ) : frictionPotential0Integrand 0 lam U ξ = 0 := by
  simp [frictionPotential0Integrand]

/-- Energy friction potential $\mathcal{P}(x) = \int_{\widehat{x}}^x
\left(\frac{P_0}{h} + \sum_{i=1}^N \frac{P_i \alpha_i}{(2i+1)q}\right) \mathrm{d}\xi$. -/
noncomputable def frictionPotential0 {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) : ℝ :=
  ∫ ξ in xHat..x, frictionPotential0Integrand ν lam U ξ

theorem frictionPotential0_def {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ) :
    frictionPotential0 ν lam U xHat x =
      ∫ ξ in xHat..x, frictionPotential0Integrand ν lam U ξ := rfl

@[simp] theorem frictionPotential0_self {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat : ℝ) : frictionPotential0 ν lam U xHat xHat = 0 := by simp [frictionPotential0]

@[simp] theorem frictionPotential0_zero_viscosity {N : ℕ} (lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) : frictionPotential0 0 lam U xHat x = 0 := by simp [frictionPotential0]

theorem hasDerivAt_frictionPotential0 {N : ℕ} {ν lam : ℝ} {U : ℝ → Fin (N + 2) → ℝ}
    {xHat x : ℝ} (hc : Continuous (frictionPotential0Integrand ν lam U)) :
    HasDerivAt (frictionPotential0 ν lam U xHat) (frictionPotential0Integrand ν lam U x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Integrand of the $i$-th moment friction potential $\mathcal{P}_i(x)$:
$\frac{P_i}{h q}$ (0-indexed `i : Fin N`). -/
noncomputable def frictionPotentialMomentIntegrand {N : ℕ} (ν lam : ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (i : Fin N) (ξ : ℝ) : ℝ :=
  frictionSource ν lam (U ξ) i.succ.succ / (U ξ 0 * U ξ 1)

theorem frictionPotentialMomentIntegrand_def {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (i : Fin N) (ξ : ℝ) :
    frictionPotentialMomentIntegrand ν lam U i ξ =
      frictionSource ν lam (U ξ) i.succ.succ / (U ξ 0 * U ξ 1) := rfl

@[simp] theorem frictionPotentialMomentIntegrand_zero_viscosity {N : ℕ} (lam : ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (i : Fin N) (ξ : ℝ) :
    frictionPotentialMomentIntegrand 0 lam U i ξ = 0 := by
  simp [frictionPotentialMomentIntegrand]

/-- Moment friction potential $\mathcal{P}_i(x) = \int_{\widehat{x}}^x \frac{P_i}{h q}\,
\mathrm{d}\xi$. -/
noncomputable def frictionPotentialMoment {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) (i : Fin N) : ℝ :=
  ∫ ξ in xHat..x, frictionPotentialMomentIntegrand ν lam U i ξ

theorem frictionPotentialMoment_def {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) (i : Fin N) :
    frictionPotentialMoment ν lam U xHat x i =
      ∫ ξ in xHat..x, frictionPotentialMomentIntegrand ν lam U i ξ := rfl

@[simp] theorem frictionPotentialMoment_self {N : ℕ} (ν lam : ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat : ℝ) (i : Fin N) : frictionPotentialMoment ν lam U xHat xHat i = 0 := by
  simp [frictionPotentialMoment]

@[simp] theorem frictionPotentialMoment_zero_viscosity {N : ℕ} (lam : ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ) (i : Fin N) :
    frictionPotentialMoment 0 lam U xHat x i = 0 := by simp [frictionPotentialMoment]

theorem hasDerivAt_frictionPotentialMoment {N : ℕ} {ν lam : ℝ} {U : ℝ → Fin (N + 2) → ℝ}
    {xHat x : ℝ} {i : Fin N} (hc : Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    HasDerivAt (fun y ↦ frictionPotentialMoment ν lam U xHat y i)
      (frictionPotentialMomentIntegrand ν lam U i x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Equilibrium energy variable $E = \frac{u^2}{2} + g(h + Z) +
\frac{3}{2}\sum_{i=1}^N \frac{\alpha_i^2}{2i+1} - \mathcal{P}$ in primitive variables. -/
noncomputable def eqEnergyPrim {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (Zval calP : ℝ) : ℝ :=
  u ^ 2 / 2 + g * (h + Zval) + (3 / 2 : ℝ) * ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3) - calP

theorem eqEnergyPrim_def {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (Zval calP : ℝ) :
    eqEnergyPrim g h u α Zval calP = u ^ 2 / 2 + g * (h + Zval) +
      (3 / 2 : ℝ) * ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3) - calP := rfl

/-- Equilibrium moment variable $E_i = \alpha_i / h - \mathcal{P}_i$. -/
noncomputable def eqMomentPrim (h αi calPi : ℝ) : ℝ := αi / h - calPi

theorem eqMomentPrim_def (h αi calPi : ℝ) : eqMomentPrim h αi calPi = αi / h - calPi := rfl

/-- Full equilibrium vector $\bm E = (h u, E, E_1, \dots, E_N)^\top$ in primitive variables for
given bottom elevation `Zval` and friction potentials `calP`, `calPi`. -/
noncomputable def eqVarsPrim {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (Zval calP : ℝ)
    (calPi : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons (h * u)
    (Fin.cons (eqEnergyPrim g h u α Zval calP) (fun i : Fin N ↦ eqMomentPrim h (α i) (calPi i)))

theorem eqVarsPrim_def {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ) (Zval calP : ℝ) (calPi : Fin N → ℝ) :
    eqVarsPrim g h u α Zval calP calPi = Fin.cons (h * u)
      (Fin.cons (eqEnergyPrim g h u α Zval calP)
        (fun i : Fin N ↦ eqMomentPrim h (α i) (calPi i))) := rfl

@[simp, grind =] theorem eqVarsPrim_zero {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (Zval calP : ℝ) (calPi : Fin N → ℝ) : eqVarsPrim g h u α Zval calP calPi 0 = h * u := rfl

@[simp, grind =] theorem eqVarsPrim_one {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (Zval calP : ℝ) (calPi : Fin N → ℝ) :
    eqVarsPrim g h u α Zval calP calPi 1 = eqEnergyPrim g h u α Zval calP := by
  rw [eqVarsPrim, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem eqVarsPrim_succ_succ {N : ℕ} (g h u : ℝ) (α : Fin N → ℝ)
    (Zval calP : ℝ) (calPi : Fin N → ℝ) (i : Fin N) :
    eqVarsPrim g h u α Zval calP calPi i.succ.succ = eqMomentPrim h (α i) (calPi i) := by
  simp [eqVarsPrim]

/-- Equilibrium vector $\bm E(\bm U)$ evaluated on conserved variables `U` for given bottom
elevation `Zval` and friction potentials `calP`, `calPi`. -/
noncomputable def eqVars {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (Zval calP : ℝ)
    (calPi : Fin N → ℝ) : Fin (N + 2) → ℝ :=
  eqVarsPrim g (U 0) (velocityOfConserved U) (momentCoeffOfConserved U) Zval calP calPi

theorem eqVars_def {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (Zval calP : ℝ) (calPi : Fin N → ℝ) :
    eqVars g U Zval calP calPi =
      eqVarsPrim g (U 0) (velocityOfConserved U) (momentCoeffOfConserved U)
        Zval calP calPi := rfl

@[simp, grind =] theorem eqVars_zero {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (Zval calP : ℝ)
    (calPi : Fin N → ℝ) : eqVars g U Zval calP calPi 0 = U 0 * velocityOfConserved U := rfl

theorem eqVars_zero_of_ne_zero {N : ℕ} (g : ℝ) {U : Fin (N + 2) → ℝ} (h0 : U 0 ≠ 0)
    (Zval calP : ℝ) (calPi : Fin N → ℝ) : eqVars g U Zval calP calPi 0 = U 1 := by
  simp [eqVars, velocityOfConserved_def, mul_div_cancel₀ _ h0]

@[simp, grind =] theorem eqVars_one {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (Zval calP : ℝ)
    (calPi : Fin N → ℝ) : eqVars g U Zval calP calPi 1 =
      eqEnergyPrim g (U 0) (velocityOfConserved U) (momentCoeffOfConserved U) Zval calP := by
  simp [eqVars]

@[simp, grind =] theorem eqVars_succ_succ {N : ℕ} (g : ℝ) (U : Fin (N + 2) → ℝ) (Zval calP : ℝ)
    (calPi : Fin N → ℝ) (i : Fin N) : eqVars g U Zval calP calPi i.succ.succ =
      eqMomentPrim (U 0) (momentCoeffOfConserved U i) (calPi i) := by simp [eqVars]

@[simp] theorem eqVars_conservedOfPrim {N : ℕ} (g : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ)
    (α : Fin N → ℝ) (Zval calP : ℝ) (calPi : Fin N → ℝ) :
    eqVars g (conservedOfPrim h u α) Zval calP calPi = eqVarsPrim g h u α Zval calP calPi := by
  have hm : momentCoeffOfConserved (conservedOfPrim h u α) = α :=
    funext (momentCoeffOfConserved_conservedOfPrim hh u α)
  simp [eqVars, hh, hm]

/-- Equilibrium variable profile $\bm E(\bm U(x))$ evaluated along a spatial profile `U` with
reference point `xHat`. -/
noncomputable def eqVarsProfile {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) : Fin (N + 2) → ℝ :=
  eqVars g (U x) (Z x) (frictionPotential0 ν lam U xHat x) (frictionPotentialMoment ν lam U xHat x)

theorem eqVarsProfile_def {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ)
    (xHat x : ℝ) : eqVarsProfile g ν lam Z U xHat x = eqVars g (U x) (Z x)
      (frictionPotential0 ν lam U xHat x) (frictionPotentialMoment ν lam U xHat x) := rfl

@[simp, grind =] theorem eqVarsProfile_zero {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ) :
    eqVarsProfile g ν lam Z U xHat x 0 = U x 0 * velocityOfConserved (U x) := rfl

theorem eqVarsProfile_zero_of_ne_zero {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    {U : ℝ → Fin (N + 2) → ℝ} (xHat : ℝ) {x : ℝ} (h0 : U x 0 ≠ 0) :
    eqVarsProfile g ν lam Z U xHat x 0 = U x 1 :=
  eqVars_zero_of_ne_zero g h0 _ _ _

@[simp, grind =] theorem eqVarsProfile_one {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ) : eqVarsProfile g ν lam Z U xHat x 1 =
      eqEnergyPrim g (U x 0) (velocityOfConserved (U x)) (momentCoeffOfConserved (U x)) (Z x)
        (frictionPotential0 ν lam U xHat x) := eqVars_one g (U x) (Z x) _ _

@[simp, grind =] theorem eqVarsProfile_succ_succ {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ) (i : Fin N) :
    eqVarsProfile g ν lam Z U xHat x i.succ.succ =
      eqMomentPrim (U x 0) (momentCoeffOfConserved (U x) i)
        (frictionPotentialMoment ν lam U xHat x i) := eqVars_succ_succ g (U x) (Z x) _ _ i

end EquilibriumVariables

/-! ### 3. Equilibrium Transformation Matrix `M(U)` and Determinant -/

section EquilibriumMatrix

/-- Equilibrium transformation matrix $M(h, u, \alpha)$ relating steady-state flux/source
residuals to $\bm E(\bm U)_x$: $\bm F(\bm U)_x - Q(\bm U)\bm U_x - \bm S(\bm U) - \bm P(\bm U) =
M(\bm U)\bm E(\bm U)_x$. -/
noncomputable def eqMatrixPrim {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of <|
    Fin.cons (Fin.cons 1 (Fin.cons 0 (fun _ : Fin N ↦ 0)))
      (Fin.cons (Fin.cons u (Fin.cons h (fun j : Fin N ↦ -h ^ 2 * α j / (2 * (j : ℝ) + 3))))
        (fun i : Fin N ↦
          Fin.cons (2 * α i) (Fin.cons 0 (fun j : Fin N ↦ if i = j then h ^ 2 * u else 0))))

theorem eqMatrixPrim_def {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) : eqMatrixPrim h u α =
    Matrix.of (Fin.cons (Fin.cons 1 (Fin.cons 0 (fun _ : Fin N ↦ 0)))
      (Fin.cons (Fin.cons u (Fin.cons h (fun j : Fin N ↦ -h ^ 2 * α j / (2 * (j : ℝ) + 3))))
        (fun i : Fin N ↦
          Fin.cons (2 * α i) (Fin.cons 0 (fun j : Fin N ↦ if i = j then h ^ 2 * u else 0))))) :=
  rfl

@[simp, grind =] theorem eqMatrixPrim_zero_zero {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    eqMatrixPrim h u α 0 0 = 1 := rfl

@[simp, grind =] theorem eqMatrixPrim_zero_one {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    eqMatrixPrim h u α 0 1 = 0 := by
  rw [eqMatrixPrim, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_zero]

@[simp, grind =] theorem eqMatrixPrim_zero_succ_succ {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (j : Fin N) : eqMatrixPrim h u α 0 j.succ.succ = 0 := by simp [eqMatrixPrim]

@[simp, grind =] theorem eqMatrixPrim_one_zero {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    eqMatrixPrim h u α 1 0 = u := by
  rw [eqMatrixPrim, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_zero]

@[simp, grind =] theorem eqMatrixPrim_one_one {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    eqMatrixPrim h u α 1 1 = h := by
  rw [eqMatrixPrim, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem eqMatrixPrim_one_succ_succ {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (j : Fin N) : eqMatrixPrim h u α 1 j.succ.succ = -h ^ 2 * α j / (2 * (j : ℝ) + 3) := by
  rw [eqMatrixPrim, Matrix.of_apply, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.cons_succ]

@[simp, grind =] theorem eqMatrixPrim_succ_succ_zero {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) : eqMatrixPrim h u α i.succ.succ 0 = 2 * α i := by simp [eqMatrixPrim]

@[simp, grind =] theorem eqMatrixPrim_succ_succ_one {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (i : Fin N) : eqMatrixPrim h u α i.succ.succ 1 = 0 := by
  rw [eqMatrixPrim, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, ← Fin.succ_zero_eq_one,
    Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem eqMatrixPrim_succ_succ_succ_succ {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (i j : Fin N) : eqMatrixPrim h u α i.succ.succ j.succ.succ =
      if i = j then h ^ 2 * u else 0 := by simp [eqMatrixPrim]

@[simp, grind =] theorem eqMatrixPrim_mulVec_zero {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (v : Fin (N + 2) → ℝ) : (eqMatrixPrim h u α *ᵥ v) 0 = v 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Fin.succ_zero_eq_one]

@[simp, grind =] theorem eqMatrixPrim_mulVec_one {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (v : Fin (N + 2) → ℝ) : (eqMatrixPrim h u α *ᵥ v) 1 = u * v 0 + h * v 1 +
      ∑ j : Fin N, (-h ^ 2 * α j / (2 * (j : ℝ) + 3)) * v j.succ.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, ← Fin.succ_zero_eq_one]
  simp [add_assoc]

@[simp, grind =] theorem eqMatrixPrim_mulVec_succ_succ {N : ℕ} (h u : ℝ) (α : Fin N → ℝ)
    (v : Fin (N + 2) → ℝ) (i : Fin N) :
    (eqMatrixPrim h u α *ᵥ v) i.succ.succ = 2 * α i * v 0 + h ^ 2 * u * v i.succ.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [eqMatrixPrim_succ_succ_zero, eqMatrixPrim_succ_succ_one, zero_mul, zero_add,
    eqMatrixPrim_succ_succ_succ_succ, Fin.succ_zero_eq_one]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Equilibrium transformation matrix $M(\bm U)$ evaluated on conserved variables `U`. -/
noncomputable def eqMatrix {N : ℕ} (U : Fin (N + 2) → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  eqMatrixPrim (U 0) (velocityOfConserved U) (momentCoeffOfConserved U)

theorem eqMatrix_def {N : ℕ} (U : Fin (N + 2) → ℝ) :
    eqMatrix U = eqMatrixPrim (U 0) (velocityOfConserved U) (momentCoeffOfConserved U) := rfl

@[simp] theorem eqMatrix_conservedOfPrim {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u : ℝ) (α : Fin N → ℝ) :
    eqMatrix (conservedOfPrim h u α) = eqMatrixPrim h u α := by
  have hm : momentCoeffOfConserved (conservedOfPrim h u α) = α :=
    funext (momentCoeffOfConserved_conservedOfPrim hh u α)
  simp [eqMatrix, hh, hm]

@[simp, grind =] theorem eqMatrix_mulVec_zero {N : ℕ} (U v : Fin (N + 2) → ℝ) :
    (eqMatrix U *ᵥ v) 0 = v 0 := eqMatrixPrim_mulVec_zero _ _ _ v

@[simp, grind =] theorem eqMatrix_mulVec_one {N : ℕ} (U v : Fin (N + 2) → ℝ) :
    (eqMatrix U *ᵥ v) 1 = velocityOfConserved U * v 0 + U 0 * v 1 +
      ∑ j : Fin N, (-U 0 ^ 2 * momentCoeffOfConserved U j / (2 * (j : ℝ) + 3)) * v j.succ.succ :=
  eqMatrixPrim_mulVec_one _ _ _ v

@[simp, grind =] theorem eqMatrix_mulVec_succ_succ {N : ℕ} (U v : Fin (N + 2) → ℝ) (i : Fin N) :
    (eqMatrix U *ᵥ v) i.succ.succ =
      2 * momentCoeffOfConserved U i * v 0 + U 0 ^ 2 * velocityOfConserved U * v i.succ.succ :=
  eqMatrixPrim_mulVec_succ_succ _ _ _ v i

/-- Exact determinant of the equilibrium transformation matrix: $\det M(h, u, \alpha) =
h^{2N + 1} u^N$. -/
theorem eqMatrixPrim_det {N : ℕ} (h u : ℝ) (α : Fin N → ℝ) :
    (eqMatrixPrim h u α).det = h ^ (2 * N + 1) * u ^ N := by
  let M := eqMatrixPrim h u α
  let p : Fin (N + 2) → Prop := fun i ↦ i.val < 1
  have hp_blk : ∀ i, p i → ∀ j, ¬p j → M i j = 0 := by
    intro i hi j hj
    have hi0 : i = 0 := Fin.ext (by simp [p] at hi; omega)
    subst hi0
    refine Fin.cases (fun h0 ↦ absurd (by simp [p]) h0)
      (fun j1 _ ↦ Fin.cases ?_ (fun l ↦ ?_) j1) j hj
    · rw [Fin.succ_zero_eq_one]; exact eqMatrixPrim_zero_one h u α
    · exact eqMatrixPrim_zero_succ_succ h u α l
  have hblk := Matrix.twoBlockTriangular_det' M p hp_blk
  let e : Fin (N + 1) ≃ {i : Fin (N + 2) // ¬p i} :=
    { toFun := fun k ↦ ⟨k.succ, by simp [p]⟩
      invFun := fun ⟨i, hi⟩ ↦ i.pred (fun h0 ↦ hi (by subst h0; simp [p]))
      left_inv := fun k ↦ Fin.pred_succ k
      right_inv := fun ⟨i, hi⟩ ↦
        Subtype.ext (Fin.succ_pred i (fun h0 ↦ hi (by subst h0; simp [p]))) }
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.reindex e.symm e.symm (M.toSquareBlockProp fun i ↦ ¬p i)
  have hB_upper : B.IsUpperTriangular := by
    intro i j hij; change j.val < i.val at hij; change M i.succ j.succ = 0
    induction j using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero => simp at hij
      | succ k => rw [Fin.succ_zero_eq_one]; exact eqMatrixPrim_succ_succ_one h u α k
    | succ j1 =>
      induction i using Fin.cases with
      | zero => simp at hij
      | succ l =>
        have hne : l ≠ j1 := fun h ↦ by subst h; simp at hij
        simp [M, hne]
  have hdiag0 : B 0 0 = h := by
    change M (0 : Fin (N + 1)).succ (0 : Fin (N + 1)).succ = h
    rw [Fin.succ_zero_eq_one]; exact eqMatrixPrim_one_one h u α
  have hdiagk : ∀ k : Fin N, B k.succ k.succ = h ^ 2 * u := fun k ↦ by
    change M k.succ.succ k.succ.succ = h ^ 2 * u; simp [M]
  let e0 : Fin 1 ≃ {i : Fin (N + 2) // p i} :=
    { toFun := fun _ ↦ ⟨0, by simp [p]⟩, invFun := fun _ ↦ 0
      left_inv := fun k ↦ Fin.ext (by omega)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
        simp [p] at hi; change (0 : ℕ) = i.val; omega)) }
  rw [hblk, ← Matrix.det_reindex_self e0.symm, Matrix.det_unique]
  change M 0 0 * (M.toSquareBlockProp fun i ↦ ¬p i).det = h ^ (2 * N + 1) * u ^ N
  dsimp only [M]; rw [eqMatrixPrim_zero_zero, one_mul, ← Matrix.det_reindex_self e.symm]
  change B.det = h ^ (2 * N + 1) * u ^ N
  rw [Matrix.det_of_isUpperTriangular hB_upper, Fin.prod_univ_succ]; simp [hdiag0, hdiagk]; ring

theorem eqMatrixPrim_isUnit {N : ℕ} {h u : ℝ} (hh : h ≠ 0) (hu : u ≠ 0) (α : Fin N → ℝ) :
    IsUnit (eqMatrixPrim h u α) :=
  (eqMatrixPrim h u α).isUnit_iff_isUnit_det.mpr
    (Ne.isUnit (by rw [eqMatrixPrim_det]; exact mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hu)))

theorem eqMatrixPrim_mulVec_eq_zero_iff {N : ℕ} {h u : ℝ} (hh : h ≠ 0) (hu : u ≠ 0)
    (α : Fin N → ℝ) (v : Fin (N + 2) → ℝ) : eqMatrixPrim h u α *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hdet : IsUnit (eqMatrixPrim h u α).det :=
      (eqMatrixPrim h u α).isUnit_iff_isUnit_det.mp (eqMatrixPrim_isUnit hh hu α)
    have hinv := congrArg ((eqMatrixPrim h u α)⁻¹ *ᵥ ·) hv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hinv
  · rintro rfl; simp

theorem eqMatrix_det {N : ℕ} (U : Fin (N + 2) → ℝ) :
    (eqMatrix U).det = U 0 ^ (2 * N + 1) * velocityOfConserved U ^ N := eqMatrixPrim_det _ _ _

theorem eqMatrix_isUnit {N : ℕ} {U : Fin (N + 2) → ℝ} (h0 : U 0 ≠ 0) (h1 : U 1 ≠ 0) :
    IsUnit (eqMatrix U) := eqMatrixPrim_isUnit h0 (div_ne_zero h1 h0) _

theorem eqMatrix_mulVec_eq_zero_iff {N : ℕ} {U : Fin (N + 2) → ℝ} (h0 : U 0 ≠ 0) (h1 : U 1 ≠ 0)
    (v : Fin (N + 2) → ℝ) : eqMatrix U *ᵥ v = 0 ↔ v = 0 :=
  eqMatrixPrim_mulVec_eq_zero_iff h0 (div_ne_zero h1 h0) _ v

end EquilibriumMatrix

/-! ### 4. Differential Factorization and Moving-Water Steady States -/

section MovingWaterSteadyStates

/-- Moving-water steady-state predicate: non-vanishing water depth ($U_0 \neq 0$), non-zero
discharge ($U_1 \neq 0$), and constant equilibrium variable profile $\bm E(\bm U(x)) \equiv \bm c$
with $c_0 \neq 0$. -/
def IsMovingWaterSteadyState {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat : ℝ) : Prop :=
  (∀ x : ℝ, U x 0 ≠ 0) ∧
  (∀ x : ℝ, U x 1 ≠ 0) ∧
  (∃ c : Fin (N + 2) → ℝ, c 0 ≠ 0 ∧ ∀ x : ℝ, eqVarsProfile g ν lam Z U xHat x = c)

theorem isMovingWaterSteadyState_iff {N : ℕ} (g ν lam : ℝ) (Z : ℝ → ℝ)
    (U : ℝ → Fin (N + 2) → ℝ) (xHat : ℝ) :
    IsMovingWaterSteadyState g ν lam Z U xHat ↔
      (∀ x : ℝ, U x 0 ≠ 0) ∧
      (∀ x : ℝ, U x 1 ≠ 0) ∧
      (∃ c : Fin (N + 2) → ℝ, c 0 ≠ 0 ∧ ∀ x : ℝ, eqVarsProfile g ν lam Z U xHat x = c) :=
  Iff.rfl

/-- Spatial derivative of `y ↦ flux g (U y)` at `x` when `U x 0 ≠ 0` and `U` is differentiable
at `x`. -/
theorem hasDerivAt_flux_comp {N : ℕ} (g : ℝ) {U : ℝ → Fin (N + 2) → ℝ} {x : ℝ}
    (h0 : U x 0 ≠ 0) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (fun y ↦ flux g (U y))
      ((hswlmeSystemMatrix g (U x 0) (velocityOfConserved (U x))
        (momentCoeffOfConserved (U x)) + ncMatrixOfConserved (U x)) *ᵥ deriv U x) x := by
  have hf := hasFDerivAt_flux g h0 (velocityOfConserved (U x)) (momentCoeffOfConserved (U x))
  rw [conservedOfPrim_of_conserved h0] at hf
  have hc := hf.comp_hasDerivAt x hU.hasDerivAt
  rw [hasDerivAt_pi]
  intro j
  simpa [ncMatrixOfConserved_def, Matrix.add_mulVec] using hasDerivAt_pi.mp hc j

private theorem hasDerivAt_velocityOfConserved {N : ℕ} {U : ℝ → Fin (N + 2) → ℝ} {x : ℝ}
    (h0 : U x 0 ≠ 0) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (fun y ↦ velocityOfConserved (U y))
      ((deriv U x 1 - velocityOfConserved (U x) * deriv U x 0) / U x 0) x := by
  have hq : HasDerivAt (fun y ↦ U y 1) (deriv U x 1) x := hasDerivAt_pi.mp hU.hasDerivAt 1
  have hh : HasDerivAt (fun y ↦ U y 0) (deriv U x 0) x := hasDerivAt_pi.mp hU.hasDerivAt 0
  simp only [velocityOfConserved_def]
  convert hq.div hh h0 using 1
  field_simp [h0]

private theorem hasDerivAt_momentCoeffOfConserved {N : ℕ} {U : ℝ → Fin (N + 2) → ℝ} {x : ℝ}
    (h0 : U x 0 ≠ 0) (hU : DifferentiableAt ℝ U x) (i : Fin N) :
    HasDerivAt (fun y ↦ momentCoeffOfConserved (U y) i)
      ((deriv U x i.succ.succ - momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0) x := by
  have hw : HasDerivAt (fun y ↦ U y i.succ.succ) (deriv U x i.succ.succ) x :=
    hasDerivAt_pi.mp hU.hasDerivAt i.succ.succ
  have hh : HasDerivAt (fun y ↦ U y 0) (deriv U x 0) x := hasDerivAt_pi.mp hU.hasDerivAt 0
  simp only [momentCoeffOfConserved_def]
  convert hw.div hh h0 using 1
  field_simp [h0]

/-- Exact spatial derivative of the equilibrium variable profile `eqVarsProfile` at `x` when
`U x 0 ≠ 0`, `U` is differentiable at `x`, `HasDerivAt Z (Z' x) x`, and the friction potential
integrands are continuous. -/
theorem hasDerivAt_eqVarsProfile {N : ℕ} (g ν lam : ℝ) {Z Z' : ℝ → ℝ}
    {U : ℝ → Fin (N + 2) → ℝ} {xHat x : ℝ} (h0 : U x 0 ≠ 0) (hU : DifferentiableAt ℝ U x)
    (hZ : HasDerivAt Z (Z' x) x) (hc0 : Continuous (frictionPotential0Integrand ν lam U))
    (hci : ∀ i : Fin N, Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    HasDerivAt (eqVarsProfile g ν lam Z U xHat)
      (Fin.cons (deriv U x 1)
        (Fin.cons
          (velocityOfConserved (U x) *
              ((deriv U x 1 - velocityOfConserved (U x) * deriv U x 0) / U x 0) +
            g * (deriv U x 0 + Z' x) +
            (3 / 2 : ℝ) * ∑ i : Fin N,
              2 * momentCoeffOfConserved (U x) i *
                ((deriv U x i.succ.succ - momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0) /
                (2 * (i : ℝ) + 3) -
            frictionPotential0Integrand ν lam U x)
          (fun i : Fin N ↦
            (U x 0 * ((deriv U x i.succ.succ -
                momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0) -
              momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0 ^ 2 -
              frictionPotentialMomentIntegrand ν lam U i x))) x := by
  have hh : HasDerivAt (fun y ↦ U y 0) (deriv U x 0) x := hasDerivAt_pi.mp hU.hasDerivAt 0
  have hu : HasDerivAt (fun y ↦ velocityOfConserved (U y))
      ((deriv U x 1 - velocityOfConserved (U x) * deriv U x 0) / U x 0) x :=
    hasDerivAt_velocityOfConserved h0 hU
  have hα : ∀ i : Fin N, HasDerivAt (fun y ↦ momentCoeffOfConserved (U y) i)
      ((deriv U x i.succ.succ - momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0) x :=
    hasDerivAt_momentCoeffOfConserved h0 hU
  rw [hasDerivAt_pi]
  intro j
  refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · simp only [eqVarsProfile_zero, Fin.cons_zero]
    convert hh.mul hu using 1
    simp only [velocityOfConserved_def]; field_simp [h0]; ring
  · rw [Fin.succ_zero_eq_one]
    simp only [eqVarsProfile_one, eqEnergyPrim]
    have hu2 : HasDerivAt (fun y ↦ velocityOfConserved (U y) ^ 2 / 2)
        (velocityOfConserved (U x) *
          ((deriv U x 1 - velocityOfConserved (U x) * deriv U x 0) / U x 0)) x := by
      convert (hu.pow 2).div_const 2 using 1; ring
    have hg : HasDerivAt (fun y ↦ g * (U y 0 + Z y)) (g * (deriv U x 0 + Z' x)) x :=
      (hh.add hZ).const_mul g
    have hsum : HasDerivAt
        (fun y ↦ (3 / 2 : ℝ) * ∑ i : Fin N,
          momentCoeffOfConserved (U y) i ^ 2 / (2 * (i : ℝ) + 3))
        ((3 / 2 : ℝ) * ∑ i : Fin N,
          2 * momentCoeffOfConserved (U x) i *
            ((deriv U x i.succ.succ - momentCoeffOfConserved (U x) i * deriv U x 0) / U x 0) /
            (2 * (i : ℝ) + 3)) x := by
      refine HasDerivAt.const_mul (3 / 2 : ℝ) (HasDerivAt.fun_sum fun i _ ↦ ?_)
      convert ((hα i).pow 2).div_const (2 * (i : ℝ) + 3) using 1; ring
    exact ((hu2.add hg).add hsum).sub (hasDerivAt_frictionPotential0 hc0)
  · simp only [eqVarsProfile_succ_succ, eqMomentPrim, Fin.cons_succ]
    convert ((hα i).div hh h0).sub (hasDerivAt_frictionPotentialMoment (xHat := xHat) (hci i))
      using 1; ring

/-- Differentiability of `eqVarsProfile` at `x` under the hypotheses of
`hasDerivAt_eqVarsProfile`. -/
theorem differentiableAt_eqVarsProfile {N : ℕ} (g ν lam : ℝ) {Z Z' : ℝ → ℝ}
    {U : ℝ → Fin (N + 2) → ℝ} {xHat x : ℝ} (h0 : U x 0 ≠ 0) (hU : DifferentiableAt ℝ U x)
    (hZ : HasDerivAt Z (Z' x) x) (hc0 : Continuous (frictionPotential0Integrand ν lam U))
    (hci : ∀ i : Fin N, Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    DifferentiableAt ℝ (eqVarsProfile g ν lam Z U xHat) x :=
  (hasDerivAt_eqVarsProfile g ν lam h0 hU hZ hc0 hci).differentiableAt

/-- Exact differential factorization of the HSWLME steady-state residual:
$$\bm F(\bm U)_x - Q(\bm U)\bm U_x - \bm S(\bm U) - \bm P(\bm U) = M(\bm U)\bm E(\bm U)_x.$$ -/
theorem deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile {N : ℕ} (g ν lam : ℝ)
    (Z Z' : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ) (xHat x : ℝ)
    (h0 : U x 0 ≠ 0) (h1 : U x 1 ≠ 0)
    (hU : DifferentiableAt ℝ U x) (hZ : HasDerivAt Z (Z' x) x)
    (hc0 : Continuous (frictionPotential0Integrand ν lam U))
    (hci : ∀ i : Fin N, Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    deriv (fun y ↦ flux g (U y)) x - ncMatrixOfConserved (U x) *ᵥ deriv U x -
        topoSource g (U x 0) (Z' x) - frictionSource ν lam (U x) =
      eqMatrix (U x) *ᵥ deriv (eqVarsProfile g ν lam Z U xHat) x := by
  have hF := hasDerivAt_flux_comp g h0 hU
  have hE := hasDerivAt_eqVarsProfile g ν lam (xHat := xHat) h0 hU hZ hc0 hci
  rw [hF.deriv, hE.deriv, Matrix.add_mulVec, add_sub_cancel_right]
  let h := U x 0; let q := U x 1; let u := velocityOfConserved (U x)
  let α := momentCoeffOfConserved (U x); let h' := deriv U x 0; let q' := deriv U x 1
  let w' := fun i : Fin N ↦ deriv U x i.succ.succ; let P := frictionSource ν lam (U x)
  have hh : h ≠ 0 := h0; have hq : q ≠ 0 := h1
  ext j
  refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · rw [eqMatrix_mulVec_zero, Fin.cons_zero]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [Fin.succ_zero_eq_one]
    simp only [Pi.sub_apply, topoSource_one, eqMatrix_mulVec_one, Fin.cons_zero, Fin.cons_succ]
    rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero, Fin.succ_zero_eq_one]
    have hLHS : (hswlmeSystemMatrix g h u α *ᵥ deriv U x) 1 =
        (g * h - u ^ 2 - ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3)) * h' +
          (2 * u) * q' + ∑ i : Fin N, (2 * α i / (2 * (i : ℝ) + 3)) * w' i := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, ← Fin.succ_zero_eq_one]
      simp [h, u, α, h', q', w', add_assoc]
    rw [hLHS]
    have hRHS_frict :
        h * frictionPotential0Integrand ν lam U x +
          ∑ i : Fin N, (-h ^ 2 * α i / (2 * (i : ℝ) + 3)) *
            frictionPotentialMomentIntegrand ν lam U i x = P 1 := by
      simp only [frictionPotential0Integrand, frictionPotentialMomentIntegrand, P, h, α]
      rw [mul_add, mul_div_cancel₀ _ hh, Finset.mul_sum]
      have hsum : (∑ i : Fin N, h * (frictionSource ν lam (U x) i.succ.succ *
            momentCoeffOfConserved (U x) i / ((2 * (i : ℝ) + 3) * U x 1))) +
          ∑ i : Fin N, (-U x 0 ^ 2 * momentCoeffOfConserved (U x) i / (2 * (i : ℝ) + 3)) *
            (frictionSource ν lam (U x) i.succ.succ / (U x 0 * U x 1)) = 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : (2 * (i : ℝ) + 3) ≠ 0 := by positivity
        dsimp only [h]; field_simp [h0, hq, hi]; ring
      linear_combination hsum
    have hRHS_mom :
        h * ((3 / 2 : ℝ) * ∑ i : Fin N, 2 * α i * ((w' i - α i * h') / h) / (2 * (i : ℝ) + 3)) +
          ∑ i : Fin N, (-h ^ 2 * α i / (2 * (i : ℝ) + 3)) *
            ((h * ((w' i - α i * h') / h) - α i * h') / h ^ 2) =
        -(∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3)) * h' +
          ∑ i : Fin N, (2 * α i / (2 * (i : ℝ) + 3)) * w' i := by
      rw [← mul_assoc, Finset.mul_sum, neg_mul, Finset.sum_mul, neg_add_eq_sub,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (2 * (i : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hh, hi]; ring
    have hsplit_sum :
        (∑ i : Fin N, (-h ^ 2 * α i / (2 * (i : ℝ) + 3)) *
          ((h * ((w' i - α i * h') / h) - α i * h') / h ^ 2 -
            frictionPotentialMomentIntegrand ν lam U i x)) =
        (∑ i : Fin N, (-h ^ 2 * α i / (2 * (i : ℝ) + 3)) *
          ((h * ((w' i - α i * h') / h) - α i * h') / h ^ 2)) -
        (∑ i : Fin N, (-h ^ 2 * α i / (2 * (i : ℝ) + 3)) *
          frictionPotentialMomentIntegrand ν lam U i x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hvel : h * (u * ((q' - u * h') / h)) + u * q' = 2 * u * q' - u ^ 2 * h' := by
      field_simp [hh]; ring
    dsimp only [h, q, u, α, h', q', w', P] at hRHS_frict hRHS_mom hsplit_sum hvel
    rw [hsplit_sum]; linear_combination -hvel - hRHS_mom + hRHS_frict
  · simp only [Pi.sub_apply, topoSource_succ_succ, sub_zero, eqMatrix_mulVec_succ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hLHS : (hswlmeSystemMatrix g h u α *ᵥ deriv U x) i.succ.succ =
        (-2 * u * α i) * h' + (2 * α i) * q' + u * w' i := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hswlmeSystemMatrix_succ_succ_zero, hswlmeSystemMatrix_succ_succ_one,
        hswlmeSystemMatrix_succ_succ_succ_succ, Fin.succ_zero_eq_one, h', q', w', α, u]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp; ring
    rw [hLHS]
    simp only [frictionPotentialMomentIntegrand, u, α, h', q', w', velocityOfConserved_def]
    field_simp [h0, h1]; ring

/-- Every moving-water equilibrium profile (that is spatially differentiable, over a
differentiable bottom `Z` with continuous friction potential integrands) satisfies
`IsHSWLMESteadyState`. -/
theorem isHSWLMESteadyState_of_isMovingWaterSteadyState {N : ℕ} (g ν lam : ℝ)
    (Z Z' : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ) (xHat : ℝ)
    (hMW : IsMovingWaterSteadyState g ν lam Z U xHat)
    (hU : ∀ x : ℝ, DifferentiableAt ℝ U x) (hZ : ∀ x : ℝ, HasDerivAt Z (Z' x) x)
    (hc0 : Continuous (frictionPotential0Integrand ν lam U))
    (hci : ∀ i : Fin N, Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    IsHSWLMESteadyState g ν lam Z' U := by
  rcases hMW with ⟨h0, h1, c, _, hc⟩
  refine ⟨hU, fun x ↦ (hasDerivAt_flux_comp g (h0 x) (hU x)).differentiableAt, fun x ↦ ?_⟩
  have hfac := deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile g ν lam Z Z' U xHat x
    (h0 x) (h1 x) (hU x) (hZ x) hc0 hci
  have hderiv0 : deriv (eqVarsProfile g ν lam Z U xHat) x = 0 := by
    rw [show eqVarsProfile g ν lam Z U xHat = fun _ ↦ c from funext hc, deriv_const]
  rw [hderiv0, Matrix.mulVec_zero] at hfac
  exact eq_of_sub_eq_zero (by linear_combination hfac)

/-- Characterization of moving-water steady states: under non-vanishing depth ($U_0 \neq 0$),
nonzero discharge ($U_1 \neq 0$), differentiability of $U$ and $Z$, and continuity of the
friction potential integrands, $U$ satisfies `IsHSWLMESteadyState` if and only if its
equilibrium variables `eqVarsProfile` are spatially constant with $q \neq 0$. -/
theorem isHSWLMESteadyState_iff_isMovingWaterSteadyState {N : ℕ} (g ν lam : ℝ)
    (Z Z' : ℝ → ℝ) (U : ℝ → Fin (N + 2) → ℝ) (xHat : ℝ)
    (h0 : ∀ x : ℝ, U x 0 ≠ 0) (h1 : ∀ x : ℝ, U x 1 ≠ 0)
    (hU : ∀ x : ℝ, DifferentiableAt ℝ U x) (hZ : ∀ x : ℝ, HasDerivAt Z (Z' x) x)
    (hc0 : Continuous (frictionPotential0Integrand ν lam U))
    (hci : ∀ i : Fin N, Continuous (frictionPotentialMomentIntegrand ν lam U i)) :
    IsHSWLMESteadyState g ν lam Z' U ↔ IsMovingWaterSteadyState g ν lam Z U xHat := by
  constructor
  · rintro ⟨_, _, hEq⟩
    refine ⟨h0, h1, eqVarsProfile g ν lam Z U xHat xHat, ?_, ?_⟩
    · rw [eqVarsProfile_zero_of_ne_zero g ν lam Z xHat (h0 xHat)]; exact h1 xHat
    · refine fun x ↦ _root_.is_const_of_deriv_eq_zero
        (fun y ↦ differentiableAt_eqVarsProfile g ν lam (h0 y) (hU y) (hZ y) hc0 hci)
        (fun y ↦ ?_) x xHat
      have hfac := deriv_flux_sub_eq_eqMatrix_mulVec_deriv_eqVarsProfile g ν lam Z Z' U xHat y
        (h0 y) (h1 y) (hU y) (hZ y) hc0 hci
      have hres0 : deriv (fun z ↦ flux g (U z)) y - ncMatrixOfConserved (U y) *ᵥ deriv U y -
          topoSource g (U y 0) (Z' y) - frictionSource ν lam (U y) = 0 := by rw [hEq y]; abel
      rw [hres0] at hfac
      exact (eqMatrix_mulVec_eq_zero_iff (h0 y) (h1 y) _).mp hfac.symm
  · intro hMW
    exact isHSWLMESteadyState_of_isMovingWaterSteadyState g ν lam Z Z' U xHat hMW hU hZ hc0 hci

/-- Frictionless ($\nu = 0$) constant moving-water profiles over a flat bottom ($Z \equiv 0$) are
moving-water steady states for any nonzero $h_0, u_0$ and arbitrary moment profile $\alpha_0$. -/
theorem isMovingWaterSteadyState_const_inviscid {N : ℕ} (g lam xHat : ℝ)
    {h₀ u₀ : ℝ} (hh₀ : h₀ ≠ 0) (hu₀ : u₀ ≠ 0) (α₀ : Fin N → ℝ) :
    IsMovingWaterSteadyState g 0 lam (fun _ ↦ 0) (fun _ ↦ conservedOfPrim h₀ u₀ α₀) xHat := by
  have hm : momentCoeffOfConserved (conservedOfPrim h₀ u₀ α₀) = α₀ :=
    funext (momentCoeffOfConserved_conservedOfPrim hh₀ u₀ α₀)
  have hpm : ∀ x : ℝ,
      frictionPotentialMoment 0 lam (fun _ ↦ conservedOfPrim h₀ u₀ α₀) xHat x = 0 :=
    fun x ↦ funext fun i ↦ frictionPotentialMoment_zero_viscosity _ _ _ _ i
  refine ⟨fun _ ↦ hh₀, fun _ ↦ mul_ne_zero hh₀ hu₀, eqVarsPrim g h₀ u₀ α₀ 0 0 0, ?_, fun x ↦ ?_⟩
  · simp [mul_ne_zero hh₀ hu₀]
  · simp [eqVarsProfile, eqVars, hh₀, hm, hpm x]

/-- Frictionless ($\nu = 0$) constant moving-water profiles over a flat bottom satisfy
`IsHSWLMESteadyState`. -/
theorem isHSWLMESteadyState_const_inviscid {N : ℕ} (g lam : ℝ)
    {h₀ u₀ : ℝ} (hh₀ : h₀ ≠ 0) (hu₀ : u₀ ≠ 0) (α₀ : Fin N → ℝ) :
    IsHSWLMESteadyState g 0 lam (fun _ ↦ 0) (fun _ ↦ conservedOfPrim h₀ u₀ α₀) :=
  isHSWLMESteadyState_of_isMovingWaterSteadyState g 0 lam (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ conservedOfPrim h₀ u₀ α₀) 0
    (isMovingWaterSteadyState_const_inviscid g lam 0 hh₀ hu₀ α₀)
    (fun _ ↦ differentiableAt_const _) (fun x ↦ hasDerivAt_const x (0 : ℝ))
    (by rw [show frictionPotential0Integrand 0 lam (fun _ ↦ conservedOfPrim h₀ u₀ α₀) =
        fun _ ↦ 0 from funext fun _ ↦ by simp]; exact continuous_const)
    (fun _ ↦ by
      rw [show frictionPotentialMomentIntegrand 0 lam (fun _ ↦ conservedOfPrim h₀ u₀ α₀) _ =
        fun _ ↦ 0 from funext fun _ ↦ by simp]; exact continuous_const)

/-- Concrete frictionless moving-water steady-state witness with positive depth $h_0 = 2$,
nonzero velocity $u_0 = 3$, and nonzero moment coefficients $\alpha_i \equiv 1$ ($N = 2$). -/
theorem isMovingWaterSteadyState_inviscid_witness :
    IsMovingWaterSteadyState (N := 2) 9.81 0 1 (fun _ ↦ 0)
      (fun _ ↦ conservedOfPrim 2 3 (fun _ ↦ 1)) 0 ∧
    IsHSWLMESteadyState (N := 2) 9.81 0 1 (fun _ ↦ 0)
      (fun _ ↦ conservedOfPrim 2 3 (fun _ ↦ 1)) :=
  ⟨isMovingWaterSteadyState_const_inviscid 9.81 1 0 (by norm_num) (by norm_num) _,
   isHSWLMESteadyState_const_inviscid 9.81 1 (by norm_num) (by norm_num) _⟩

/-- Non-constant, non-flat frictionless moving-water steady-state witness for arbitrary moment
order `N`: spatially varying depth $h(x) = 2 + (1 + x^2)^{-1}$, velocity $u(x) = 2 / h(x)$,
moments $\alpha_i(x) = h(x)$, and bottom topography $Z(x)$ chosen so $(q, E, E_i) \equiv
(2, 10, 1)$. -/
theorem isMovingWaterSteadyState_nonflat_witness {N : ℕ} :
    let h : ℝ → ℝ := fun x ↦ 2 + 1 / (1 + x ^ 2)
    let Z : ℝ → ℝ := fun x ↦
      10 - h x - 2 / h x ^ 2 - (3 / 2 : ℝ) * (∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)) * h x ^ 2
    let U : ℝ → Fin (N + 2) → ℝ := fun x ↦ conservedOfPrim (h x) (2 / h x) (fun _ ↦ h x)
    IsMovingWaterSteadyState 1 0 1 Z U 0 ∧
      ∃ Z' : ℝ → ℝ, (∀ x, HasDerivAt Z (Z' x) x) ∧ IsHSWLMESteadyState 1 0 1 Z' U := by
  intro h Z U
  have hpos : ∀ x : ℝ, 0 < h x := fun x ↦ by dsimp [h]; positivity
  have hne : ∀ x : ℝ, h x ≠ 0 := fun x ↦ (hpos x).ne'
  have hMW : IsMovingWaterSteadyState 1 0 1 Z U 0 := by
    refine ⟨fun x ↦ hne x, fun x ↦ ?_,
      Fin.cons 2 (Fin.cons 10 (fun _ : Fin N ↦ 1)), by norm_num, fun x ↦ ?_⟩
    · simp only [U, conservedOfPrim_one]
      exact mul_ne_zero (hne x) (div_ne_zero (by norm_num) (hne x))
    · ext j
      refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
      · simp only [U, eqVarsProfile_zero, velocityOfConserved_conservedOfPrim (hne x),
          conservedOfPrim_zero]; exact mul_div_cancel₀ _ (hne x)
      · rw [Fin.succ_zero_eq_one]
        simp only [U, eqVarsProfile_one, velocityOfConserved_conservedOfPrim (hne x),
          momentCoeffOfConserved_conservedOfPrim (hne x), frictionPotential0_zero_viscosity,
          eqEnergyPrim]
        rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
        have hsum : (∑ i : Fin N, h x ^ 2 / (2 * (i : ℝ) + 3)) =
            (∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)) * h x ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]; dsimp [Z]; generalize (∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)) = S
        field_simp [hne x]; ring
      · simp [U, eqVarsProfile_succ_succ, eqMomentPrim,
          momentCoeffOfConserved_conservedOfPrim (hne x), hne x]
  have hd_h : ∀ x : ℝ, HasDerivAt h (-2 * x / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
    convert (hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_const x (1 : ℝ)).div hd hden) using 1
    field_simp [hden]; ring
  have hZ_diff : ∀ x : ℝ, DifferentiableAt ℝ Z x := fun x ↦ by
    have h1 : DifferentiableAt ℝ h x := (hd_h x).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y ↦ 2 / h y ^ 2) x :=
      (differentiableAt_const 2).div (h1.pow 2) (pow_ne_zero 2 (hne x))
    have h3 : DifferentiableAt ℝ (fun y ↦
        (3 / 2 : ℝ) * (∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)) * h y ^ 2) x := (h1.pow 2).const_mul _
    exact (((differentiableAt_const 10).sub h1).sub h2).sub h3
  have hU_diff : ∀ x : ℝ, DifferentiableAt ℝ U x := fun x ↦ by
    have h1 : DifferentiableAt ℝ h x := (hd_h x).differentiableAt
    refine differentiableAt_fin2_iff.mpr ⟨h1, ?_, fun i ↦ ?_⟩
    · refine (differentiableAt_const (2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
      simp only [U, conservedOfPrim_one]; exact mul_div_cancel₀ _ (hne y)
    · refine (h1.mul h1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [U, conservedOfPrim_succ_succ]; rfl
  exact ⟨hMW, fun x ↦ deriv Z x, fun x ↦ (hZ_diff x).hasDerivAt,
    isHSWLMESteadyState_of_isMovingWaterSteadyState 1 0 1 Z (deriv Z) U 0 hMW hU_diff
      (fun x ↦ (hZ_diff x).hasDerivAt)
      (by rw [show frictionPotential0Integrand 0 1 U = fun _ ↦ 0 from funext fun _ ↦ by simp]
          exact continuous_const)
      (fun _ ↦ by
        rw [show frictionPotentialMomentIntegrand 0 1 U _ = fun _ ↦ 0 from
          funext fun _ ↦ by simp]
        exact continuous_const)⟩

end MovingWaterSteadyStates

end Papers.arxiv_2505_23144
