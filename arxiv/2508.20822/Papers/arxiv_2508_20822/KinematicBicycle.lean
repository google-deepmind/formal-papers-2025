module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.ActivatedBackstepping
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kinematic Bicycle Model and Obstacle-Avoidance Safe Control

Formalizes Section IV (`lines 769-934`, `Eq. (47)`, `Eq. (49)`, lane-keeping controller
`k_d`, and Table I) of Gacsi, Cohen, and Molnar (`arXiv:2508.20822v1`):

1. **Kinematic bicycle model and obstacle constraint** (`bicycleVec`, `bicyclePos`, `bicycleF`,
   `bicycleG`, `bicycleY`, `bicycleObstaclePsi`, `bicycleDomain`, `bicycleObstacleYDomain`,
   `bicycleConstraintSet`, `mem_bicycleConstraintSet_iff`):
   four-state bicycle dynamics (`Eq. (47)`) on `{x | x 3 ≠ 0}` and circular obstacle
   avoidance constraint `ψ(y(x)) = (x 0 - ξ_O)^2 + (x 1 - η_O)^2 - R_O^2`.
2. **Smoothness and relative-degree-two / single-integrator verification**
   (`contDiff_bicycleF`, `contDiff_bicycleG`, `contDiff_bicycleY`, `contDiff_bicycleObstaclePsi`,
   `contDiff_bicycle_dotY`, `bicycle_dotY`, `bicycle_fderiv_y_comp_g`, `bicycle_decouplingMap`,
   `bicycle_relDegTwo`, `bicycle_singleInt`, `bicycle_singleInt_output`):
   verification of Assumption 1 for `L ≠ 0, v ≠ 0` via an explicit right inverse
   and of Assumption 2 on `{(ξ, η) ≠ (ξ_O, η_O)}`.
3. **Smooth virtual controller and Activated Backstepping CBF** (`bicycleDesiredVirtualControl`,
   `bicycleVirtualControl`, `bicycleVirtualControl_topdyn`, `contDiffOn_bicycleVirtualControl`,
   `bicycleABC`, `bicycleABC_eq`, `bicycleABC_isCBF`, `bicycleCBFDominanceDomain`,
   `bicycleABC_isCBF_of_le`):
   constructive smooth half-Sontag single-integrator virtual controller (`Eq. (49)`),
   closed-form ReQU-activated CBF (`Θ(s) = ReQU(s) / (2 * μ)`), CBF validity with virtual gain
   `α_hat` on `bicycleDomain ξ_O η_O`, and CBF validity with outer gain `α_c ≥ α_hat` on the open
   neighborhood `bicycleCBFDominanceDomain` of `bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h`.
4. **Lane-keeping desired controller, weighted QP safety filter, safety invariance, and Table I**
   (`bicycleLaneKeepingDesiredControl`, `contDiff_bicycleLaneKeepingDesiredControl`,
   `bicycleSafeController`, `bicycleSafeController_eq_desired_of_nonneg`,
   `bicycleSafeController_feasible`, `locallyLipschitzOn_bicycleSafeController`,
   `bicycleSafeController_isSafeOn`, `bicycleTableI_cbf_and_witnesses`):
   nominal lane-keeping feedback (`line 829`), weighted QP safety filter (`Γ = ![1, 3/20]`),
   local Lipschitz continuity, closed-loop forward invariance via `isSafeOn_of_cbf_on`,
   nominal-controller preservation on `0 ≤ switchingFun`, and Table I witnesses (`α_c = 5`).

## Main declarations

* `Papers.arxiv_2508_20822.bicycleVec`, `Papers.arxiv_2508_20822.bicyclePos`,
  `Papers.arxiv_2508_20822.bicycleF`, `Papers.arxiv_2508_20822.bicycleG`,
  `Papers.arxiv_2508_20822.bicycleY`, `Papers.arxiv_2508_20822.bicycleObstaclePsi`
* `Papers.arxiv_2508_20822.bicycleDomain`, `Papers.arxiv_2508_20822.bicycleObstacleYDomain`,
  `Papers.arxiv_2508_20822.bicycleConstraintSet`,
  `Papers.arxiv_2508_20822.mem_bicycleConstraintSet_iff`
* `Papers.arxiv_2508_20822.bicycle_dotY`, `Papers.arxiv_2508_20822.bicycle_fderiv_y_comp_g`,
  `Papers.arxiv_2508_20822.bicycle_decouplingMap`, `Papers.arxiv_2508_20822.bicycle_relDegTwo`,
  `Papers.arxiv_2508_20822.bicycle_singleInt`,
  `Papers.arxiv_2508_20822.bicycle_singleInt_output`
* `Papers.arxiv_2508_20822.bicycleDesiredVirtualControl`,
  `Papers.arxiv_2508_20822.bicycleVirtualControl`,
  `Papers.arxiv_2508_20822.bicycleVirtualControl_topdyn`,
  `Papers.arxiv_2508_20822.contDiffOn_bicycleVirtualControl`
* `Papers.arxiv_2508_20822.bicycleABC`, `Papers.arxiv_2508_20822.bicycleABC_eq`,
  `Papers.arxiv_2508_20822.bicycleABC_isCBF`,
  `Papers.arxiv_2508_20822.bicycleCBFDominanceDomain`,
  `Papers.arxiv_2508_20822.bicycleABC_isCBF_of_le`
* `Papers.arxiv_2508_20822.bicycleLaneKeepingDesiredControl`,
  `Papers.arxiv_2508_20822.contDiff_bicycleLaneKeepingDesiredControl`,
  `Papers.arxiv_2508_20822.bicycleSafeController`,
  `Papers.arxiv_2508_20822.bicycleSafeController_eq_desired_of_nonneg`,
  `Papers.arxiv_2508_20822.bicycleSafeController_feasible`,
  `Papers.arxiv_2508_20822.locallyLipschitzOn_bicycleSafeController`,
  `Papers.arxiv_2508_20822.bicycleSafeController_isSafeOn`,
  `Papers.arxiv_2508_20822.bicycleTableI_cbf_and_witnesses`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section IV):
  - `Eq. (47)` (`lines 774-801`): `bicycleVec`, `bicyclePos`, `bicycleF`, `bicycleG`.
  - Obstacle output & constraint (`lines 803-808`): `bicycleY`, `bicycleObstaclePsi`,
    `bicycleDomain`, `bicycleObstacleYDomain`, `bicycleConstraintSet`, `bicycle_relDegTwo`,
    `bicycle_singleInt`, `bicycle_singleInt_output`.
  - `Eq. (49)` (`lines 815-823`): `bicycleDesiredVirtualControl`,
    `bicycleVirtualControl`, `bicycleVirtualControl_topdyn`, `contDiffOn_bicycleVirtualControl`.
  - Activated Backstepping CBF & lane-keeping controller (`lines 825-834`): `bicycleABC`,
    `bicycleABC_eq`, `bicycleABC_isCBF`, `bicycleCBFDominanceDomain`, `bicycleABC_isCBF_of_le`,
    `bicycleLaneKeepingDesiredControl`, `bicycleSafeController`,
    `bicycleSafeController_eq_desired_of_nonneg`, `bicycleSafeController_feasible`,
    `locallyLipschitzOn_bicycleSafeController`, `bicycleSafeController_isSafeOn`.
  - Table I (`lines 903-933`): `bicycleTableI_cbf_and_witnesses`.

## Formalization Notes

The virtual controller `bicycleVirtualControl` uses gain `α_hat = 1`, whereas the outer QP safety
filter `bicycleSafeController` uses Table I gain `α_c = 5`. Inside the obstacle (`ψ < 0`),
`bicycleABC` need not satisfy the CBF inequality with `α_c > α_hat` everywhere on `bicycleDomain`,
so `bicycleABC_isCBF_of_le` and `bicycleSafeController_isSafeOn` establish CBF validity and
closed-loop forward invariance for any `α_c ≥ α_hat` on the open neighborhood
`bicycleCBFDominanceDomain` of `bicycleDomain ∩ Dynamics.safeSet h`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2508_20822

/-! ### State, Output, Dynamics, and Obstacle Constraint (`Eq. (47)`) -/

section BicycleModel

/-- Four-dimensional bicycle state vector `(ξ, η, ϑ, v)` in `EuclideanSpace ℝ (Fin 4)`. -/
@[nolint defsWithUnderscore]
def bicycleVec (ξ η ϑ v : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![ξ, η, ϑ, v]

theorem bicycleVec_def (ξ η ϑ v : ℝ) :
    bicycleVec ξ η ϑ v = WithLp.toLp 2 ![ξ, η, ϑ, v] := by rfl

@[simp, grind =]
theorem bicycleVec_apply (ξ η ϑ v : ℝ) (i : Fin 4) :
    bicycleVec ξ η ϑ v i = ![ξ, η, ϑ, v] i := by rfl

/-- Two-dimensional planar position or input vector `(ξ, η)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def bicyclePos (ξ η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ, η]

theorem bicyclePos_def (ξ η : ℝ) :
    bicyclePos ξ η = WithLp.toLp 2 ![ξ, η] := by rfl

@[simp, grind =]
theorem bicyclePos_apply (ξ η : ℝ) (i : Fin 2) :
    bicyclePos ξ η i = ![ξ, η] i := by rfl

private def coord4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 4 ↦ ℝ) i

private def coord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) i

private lemma bicycleVec_eq_sum (ξ η ϑ v : ℝ) :
    bicycleVec ξ η ϑ v =
      ξ • EuclideanSpace.single 0 1 +
      η • EuclideanSpace.single 1 1 +
      ϑ • EuclideanSpace.single 2 1 +
      v • EuclideanSpace.single 3 1 := by
  ext i
  fin_cases i <;> simp

private lemma bicyclePos_eq_sum (ξ η : ℝ) :
    bicyclePos ξ η =
      ξ • EuclideanSpace.single 0 1 +
      η • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- Kinematic bicycle drift vector field `f(x) = (v cos ϑ, v sin ϑ, 0, 0)` (`Eq. (47)`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleF (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  bicycleVec (x 3 * Real.cos (x 2)) (x 3 * Real.sin (x 2)) 0 0

theorem bicycleF_def (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleF x = bicycleVec (x 3 * Real.cos (x 2)) (x 3 * Real.sin (x 2)) 0 0 := by rfl

@[simp, grind =]
theorem bicycleF_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    bicycleF x i = ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), 0, 0] i := by rfl

/-- Kinematic bicycle control input map `g(x) u = (0, 0, (v / L) u_1, u_2)` (`Eq. (47)`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleG (L : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((x 3 / L) • PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single 2 1) +
    (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single 3 1)

theorem bicycleG_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleG L x =
      ((x 3 / L) • PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single 2 1) +
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single 3 1) := by rfl

@[simp, grind =]
theorem bicycleG_apply (L : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    bicycleG L x u = bicycleVec 0 0 ((x 3 / L) * u 0) (u 1) := by
  ext i
  fin_cases i <;> simp [bicycleG_def]

/-- Rear-wheel position output `y(x) = (x 0, x 1)` (`line 804`). -/
@[nolint defsWithUnderscore]
def bicycleY (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  bicyclePos (x 0) (x 1)

theorem bicycleY_def (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleY x = bicyclePos (x 0) (x 1) := by rfl

@[simp, grind =]
theorem bicycleY_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    bicycleY x i = ![x 0, x 1] i := by rfl

/-- Circular obstacle constraint function `ψ(z) = (z 0 - ξ_O)^2 + (z 1 - η_O)^2 - R_O^2`
(`line 806`). -/
@[nolint defsWithUnderscore]
def bicycleObstaclePsi (ξ_O η_O R_O : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0 - ξ_O) ^ 2 + (z 1 - η_O) ^ 2 - R_O ^ 2

theorem bicycleObstaclePsi_def (ξ_O η_O R_O : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bicycleObstaclePsi ξ_O η_O R_O z = (z 0 - ξ_O) ^ 2 + (z 1 - η_O) ^ 2 - R_O ^ 2 := by rfl

@[simp, grind =]
theorem bicycleObstaclePsi_apply (ξ_O η_O R_O : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bicycleObstaclePsi ξ_O η_O R_O z = (z 0 - ξ_O) ^ 2 + (z 1 - η_O) ^ 2 - R_O ^ 2 := by rfl

/-- Regularity state domain `{x | x 3 ≠ 0 ∧ (x 0 ≠ ξ_O ∨ x 1 ≠ η_O)}` (`lines 801, 808`). -/
@[nolint defsWithUnderscore]
def bicycleDomain (ξ_O η_O : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 3 ≠ 0 ∧ (x 0 ≠ ξ_O ∨ x 1 ≠ η_O)}

theorem bicycleDomain_def (ξ_O η_O : ℝ) :
    bicycleDomain ξ_O η_O = {x | x 3 ≠ 0 ∧ (x 0 ≠ ξ_O ∨ x 1 ≠ η_O)} := by rfl

@[simp, grind =]
theorem mem_bicycleDomain_iff (ξ_O η_O : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ bicycleDomain ξ_O η_O ↔ x 3 ≠ 0 ∧ (x 0 ≠ ξ_O ∨ x 1 ≠ η_O) := by rfl

/-- Regularity output domain `{z | z 0 ≠ ξ_O ∨ z 1 ≠ η_O}` (`line 808`). -/
@[nolint defsWithUnderscore]
def bicycleObstacleYDomain (ξ_O η_O : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ≠ ξ_O ∨ z 1 ≠ η_O}

theorem bicycleObstacleYDomain_def (ξ_O η_O : ℝ) :
    bicycleObstacleYDomain ξ_O η_O = {z | z 0 ≠ ξ_O ∨ z 1 ≠ η_O} := by rfl

@[simp, grind =]
theorem mem_bicycleObstacleYDomain_iff (ξ_O η_O : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ bicycleObstacleYDomain ξ_O η_O ↔ z 0 ≠ ξ_O ∨ z 1 ≠ η_O := by rfl

/-- Output-defined obstacle avoidance constraint set `C` (`line 806`). -/
@[nolint defsWithUnderscore]
def bicycleConstraintSet (ξ_O η_O R_O : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  constraintSet bicycleY (bicycleObstaclePsi ξ_O η_O R_O)

theorem bicycleConstraintSet_def (ξ_O η_O R_O : ℝ) :
    bicycleConstraintSet ξ_O η_O R_O =
      constraintSet bicycleY (bicycleObstaclePsi ξ_O η_O R_O) := by rfl

@[simp, grind =]
theorem mem_bicycleConstraintSet_iff (ξ_O η_O R_O : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ bicycleConstraintSet ξ_O η_O R_O ↔
      0 ≤ (x 0 - ξ_O) ^ 2 + (x 1 - η_O) ^ 2 - R_O ^ 2 := by
  rw [bicycleConstraintSet_def, mem_constraintSet_iff, bicycleY_def, bicycleObstaclePsi_apply]
  simp

/-- `bicycleDomain ξ_O η_O` is open in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_bicycleDomain (ξ_O η_O : ℝ) : IsOpen (bicycleDomain ξ_O η_O) :=
  (isOpen_ne_fun (coord4 3).continuous continuous_const).inter
    ((isOpen_ne_fun (coord4 0).continuous continuous_const).union
      (isOpen_ne_fun (coord4 1).continuous continuous_const))

/-- `bicycleObstacleYDomain ξ_O η_O` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_bicycleObstacleYDomain (ξ_O η_O : ℝ) : IsOpen (bicycleObstacleYDomain ξ_O η_O) :=
  (isOpen_ne_fun (coord2 0).continuous continuous_const).union
    (isOpen_ne_fun (coord2 1).continuous continuous_const)

/-- `bicycleY` maps `bicycleDomain ξ_O η_O` into `bicycleObstacleYDomain ξ_O η_O`. -/
theorem mapsTo_bicycleY_bicycleDomain (ξ_O η_O : ℝ) :
    MapsTo bicycleY (bicycleDomain ξ_O η_O) (bicycleObstacleYDomain ξ_O η_O) :=
  fun _ hx ↦ hx.2

end BicycleModel

/-! ### Smoothness and Derivatives of the Bicycle Model -/

section BicycleDerivatives

/-- `bicycleF` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_bicycleF : ContDiff ℝ ⊤ bicycleF := by
  have heq : bicycleF = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 3 * Real.cos (x 2)) • EuclideanSpace.single 0 1 +
      (x 3 * Real.sin (x 2)) • EuclideanSpace.single 1 1 +
      (0 : ℝ) • EuclideanSpace.single 2 1 +
      (0 : ℝ) • EuclideanSpace.single 3 1 :=
    funext fun x ↦ bicycleVec_eq_sum _ _ _ _
  rw [heq]
  have hc3 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) := (coord4 3).contDiff
  have hc2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) := (coord4 2).contDiff
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 3 * Real.cos (x 2)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) :=
    (hc3.mul (Real.contDiff_cos.comp hc2)).smul contDiff_const
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 3 * Real.sin (x 2)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) :=
    (hc3.mul (Real.contDiff_sin.comp hc2)).smul contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := contDiff_const
  have h3 : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      (0 : ℝ) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) := contDiff_const
  exact ((h0.add h1).add h2).add h3

/-- `bicycleG L` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_bicycleG (L : ℝ) : ContDiff ℝ ⊤ (bicycleG L) := by
  have heq : bicycleG L = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 3 / L) • ((coord2 0).smulRight (EuclideanSpace.single 2 1)) +
        (coord2 1).smulRight (EuclideanSpace.single 3 1) := by
    ext x u
    simp [bicycleG_def, coord2]
  rw [heq]
  exact (((coord4 3).contDiff.div_const L).smul contDiff_const).add contDiff_const

/-- `bicycleY` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_bicycleY : ContDiff ℝ ⊤ bicycleY := by
  have heq : bicycleY = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 0) • EuclideanSpace.single 0 1 + (x 1) • EuclideanSpace.single 1 1 :=
    funext fun x ↦ bicyclePos_eq_sum (x 0) (x 1)
  rw [heq]
  exact ((coord4 0).contDiff.smul contDiff_const).add ((coord4 1).contDiff.smul contDiff_const)

/-- `bicycleObstaclePsi ξ_O η_O R_O` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_bicycleObstaclePsi (ξ_O η_O R_O : ℝ) :
    ContDiff ℝ ⊤ (bicycleObstaclePsi ξ_O η_O R_O) :=
  (((coord2 0).contDiff.sub contDiff_const).pow 2 |>.add
    (((coord2 1).contDiff.sub contDiff_const).pow 2)).sub contDiff_const

private lemma hasFDerivAt_bicycleY (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt bicycleY
      ((coord4 0).smulRight (EuclideanSpace.single 0 1) +
        (coord4 1).smulRight (EuclideanSpace.single 1 1)) x := by
  have heq : bicycleY = fun z : EuclideanSpace ℝ (Fin 4) ↦
      (z 0) • EuclideanSpace.single 0 1 + (z 1) • EuclideanSpace.single 1 1 :=
    funext fun z ↦ bicyclePos_eq_sum (z 0) (z 1)
  rw [heq]
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) (coord4 0) x :=
    (coord4 0).hasFDerivAt
  have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) (coord4 1) x :=
    (coord4 1).hasFDerivAt
  exact (hc0.smul_const (EuclideanSpace.single 0 1)).add
    (hc1.smul_const (EuclideanSpace.single 1 1))

private lemma fderiv_bicycleY_apply (x w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ bicycleY x w = bicyclePos (w 0) (w 1) := by
  rw [(hasFDerivAt_bicycleY x).fderiv]
  ext i
  fin_cases i <;> simp [coord4]

/-- First Lie derivative of output `y`: `L_f y(x) = (v cos ϑ, v sin ϑ)`. -/
theorem bicycle_dotY (x : EuclideanSpace ℝ (Fin 4)) :
    dotY bicycleF bicycleY x = bicyclePos (x 3 * Real.cos (x 2)) (x 3 * Real.sin (x 2)) := by
  rw [dotY_def, Dynamics.lieDeriv_def, fderiv_bicycleY_apply]
  rfl

/-- `dotY bicycleF bicycleY` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_bicycle_dotY : ContDiff ℝ ⊤ (dotY bicycleF bicycleY) := by
  have heq : dotY bicycleF bicycleY = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x 3 * Real.cos (x 2)) • EuclideanSpace.single 0 1 +
      (x 3 * Real.sin (x 2)) • EuclideanSpace.single 1 1 :=
    funext fun x ↦ by rw [bicycle_dotY, bicyclePos_eq_sum]
  rw [heq]
  have hc3 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) := (coord4 3).contDiff
  have hc2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) := (coord4 2).contDiff
  exact ((hc3.mul (Real.contDiff_cos.comp hc2)).smul contDiff_const).add
    ((hc3.mul (Real.contDiff_sin.comp hc2)).smul contDiff_const)

/-- Relative-degree-one vanishing: `(Dy(x) ∘ g(x)) = 0` everywhere (Assumption 1). -/
theorem bicycle_fderiv_y_comp_g (L : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ bicycleY x).comp (bicycleG L x) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_bicycleY_apply, bicycleG_apply, zero_apply]
  ext i
  fin_cases i <;> rfl

private lemma hasFDerivAt_bicycle_dotY (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (dotY bicycleF bicycleY)
      (((Real.cos (x 2)) • coord4 3 + (-(x 3 * Real.sin (x 2))) • coord4 2).smulRight
          (EuclideanSpace.single 0 1) +
        ((Real.sin (x 2)) • coord4 3 + (x 3 * Real.cos (x 2)) • coord4 2).smulRight
          (EuclideanSpace.single 1 1)) x := by
  have heq : dotY bicycleF bicycleY = fun z : EuclideanSpace ℝ (Fin 4) ↦
      (z 3 * Real.cos (z 2)) • EuclideanSpace.single 0 1 +
      (z 3 * Real.sin (z 2)) • EuclideanSpace.single 1 1 :=
    funext fun z ↦ by rw [bicycle_dotY, bicyclePos_eq_sum]
  rw [heq]
  have hc2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) (coord4 2) x :=
    (coord4 2).hasFDerivAt
  have hc3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3) (coord4 3) x :=
    (coord4 3).hasFDerivAt
  have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (z 2))
      ((-Real.sin (x 2)) • coord4 2) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hc2
  have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (z 2))
      ((Real.cos (x 2)) • coord4 2) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hc2
  have hprod1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3 * Real.cos (z 2))
      ((Real.cos (x 2)) • coord4 3 + (-(x 3 * Real.sin (x 2))) • coord4 2) x :=
    (hc3.mul hcos).congr_fderiv (by ext w; simp [coord4]; ring)
  have hprod2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3 * Real.sin (z 2))
      ((Real.sin (x 2)) • coord4 3 + (x 3 * Real.cos (x 2)) • coord4 2) x :=
    (hc3.mul hsin).congr_fderiv (by ext w; simp [coord4]; ring)
  exact (hprod1.smul_const (EuclideanSpace.single 0 1)).add
    (hprod2.smul_const (EuclideanSpace.single 1 1))

/-- Explicit decoupling map `L_g L_f y(x) u` for the kinematic bicycle (Assumption 1). -/
theorem bicycle_decouplingMap (L : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) :
    decouplingMap bicycleF (bicycleG L) bicycleY x u =
      bicyclePos
        (-(x 3 ^ 2 / L) * Real.sin (x 2) * u 0 + Real.cos (x 2) * u 1)
        ((x 3 ^ 2 / L) * Real.cos (x 2) * u 0 + Real.sin (x 2) * u 1) := by
  rw [decouplingMap_def, ContinuousLinearMap.comp_apply, (hasFDerivAt_bicycle_dotY x).fderiv]
  ext i
  fin_cases i <;> · simp [coord4]; ring

/-- **Assumption 1**: for `L ≠ 0`, the kinematic bicycle satisfies
`HasRelDegTwoAssumption` on `bicycleDomain ξ_O η_O` (`line 808`). -/
theorem bicycle_relDegTwo {L : ℝ} (hL : L ≠ 0) (ξ_O η_O : ℝ) :
    HasRelDegTwoAssumption bicycleF (bicycleG L) bicycleY (bicycleDomain ξ_O η_O) := by
  rw [hasRelDegTwoAssumption_iff]
  intro x hx
  refine ⟨bicycle_fderiv_y_comp_g L x, ?_⟩
  rw [decouplingMatrix_rank_eq_iff_surjective]
  intro w
  have hv : x 3 ≠ 0 := hx.1
  let u : EuclideanSpace ℝ (Fin 2) :=
    bicyclePos
      ((L / x 3 ^ 2) * (-w 0 * Real.sin (x 2) + w 1 * Real.cos (x 2)))
      (w 0 * Real.cos (x 2) + w 1 * Real.sin (x 2))
  refine ⟨u, ?_⟩
  rw [bicycle_decouplingMap]
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  ext i
  fin_cases i
  · change -(x 3 ^ 2 / L) * Real.sin (x 2) * (u 0) + Real.cos (x 2) * (u 1) = w 0
    dsimp only [u]; simp only [bicyclePos_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : -(x 3 ^ 2 / L) * Real.sin (x 2) *
        ((L / x 3 ^ 2) * (-w 0 * Real.sin (x 2) + w 1 * Real.cos (x 2))) +
        Real.cos (x 2) * (w 0 * Real.cos (x 2) + w 1 * Real.sin (x 2)) =
        w 0 * (Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) := by field_simp [hL, hv]; ring
    rw [h1, hsc, mul_one]
  · change (x 3 ^ 2 / L) * Real.cos (x 2) * (u 0) + Real.sin (x 2) * (u 1) = w 1
    dsimp only [u]; simp only [bicyclePos_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (x 3 ^ 2 / L) * Real.cos (x 2) *
        ((L / x 3 ^ 2) * (-w 0 * Real.sin (x 2) + w 1 * Real.cos (x 2))) +
        Real.sin (x 2) * (w 0 * Real.cos (x 2) + w 1 * Real.sin (x 2)) =
        w 1 * (Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) := by field_simp [hL, hv]; ring
    rw [h2, hsc, mul_one]

private lemma hasFDerivAt_bicycleObstaclePsi (ξ_O η_O R_O : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (bicycleObstaclePsi ξ_O η_O R_O)
      ((2 * (z 0 - ξ_O)) • coord2 0 + (2 * (z 1 - η_O)) • coord2 1) z := by
  have hc0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 - ξ_O) (coord2 0) z :=
    ((coord2 0).hasFDerivAt (x := z)).sub_const ξ_O
  have hc1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 - η_O) (coord2 1) z :=
    ((coord2 1).hasFDerivAt (x := z)).sub_const η_O
  exact (((hc0.pow 2).add (hc1.pow 2)).sub_const (R_O ^ 2)).congr_fderiv
    (by ext w; simp [coord2])

private lemma fderiv_bicycleObstaclePsi_apply (ξ_O η_O R_O : ℝ)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (bicycleObstaclePsi ξ_O η_O R_O) z w =
      2 * (z 0 - ξ_O) * w 0 + 2 * (z 1 - η_O) * w 1 := by
  rw [(hasFDerivAt_bicycleObstaclePsi ξ_O η_O R_O z).fderiv]
  simp [coord2]

private lemma fderiv_bicycleObstaclePsi_ne_zero {ξ_O η_O : ℝ} (R_O : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bicycleObstacleYDomain ξ_O η_O) :
    fderiv ℝ (bicycleObstaclePsi ξ_O η_O R_O) z ≠ 0 := by
  intro h0
  have he0 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 1)
  have he1 := DFunLike.congr_fun h0 (EuclideanSpace.single 1 1)
  rw [fderiv_bicycleObstaclePsi_apply, zero_apply] at he0 he1
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, one_ne_zero, mul_one,
    mul_zero, add_zero, zero_add, zero_ne_one] at he0 he1
  rcases hz with hz0 | hz1
  · exact hz0 (by linarith)
  · exact hz1 (by linarith)

/-- **Assumption 2 on output domain**: `∂ψ/∂z(z) ≠ 0` everywhere on
`bicycleObstacleYDomain ξ_O η_O` (`line 808`). -/
theorem bicycle_singleInt_output (ξ_O η_O R_O : ℝ) :
    HasSingleIntAssumption (fun z : EuclideanSpace ℝ (Fin 2) ↦ z)
      (bicycleObstaclePsi ξ_O η_O R_O) (bicycleObstacleYDomain ξ_O η_O) := by
  rw [hasSingleIntAssumption_iff]
  intro z hz h0
  exact absurd h0 (fderiv_bicycleObstaclePsi_ne_zero R_O hz)

/-- **Assumption 2 on state domain**: `bicycleObstaclePsi` satisfies
`HasSingleIntAssumption` along `bicycleY` on `bicycleDomain ξ_O η_O` (`line 808`). -/
theorem bicycle_singleInt (ξ_O η_O R_O : ℝ) :
    HasSingleIntAssumption bicycleY (bicycleObstaclePsi ξ_O η_O R_O)
      (bicycleDomain ξ_O η_O) := by
  rw [hasSingleIntAssumption_iff]
  intro x hx h0
  exact absurd h0 (fderiv_bicycleObstaclePsi_ne_zero R_O (mapsTo_bicycleY_bicycleDomain ξ_O η_O hx))

end BicycleDerivatives

/-! ### Smooth Virtual Controller (`Eq. (49)`) and Obstacle-Avoidance ABC -/

section BicycleABC

/-- Constant desired virtual velocity `κ_d(y) = (v_d_hat, 0)` (`line 823`). -/
@[nolint defsWithUnderscore]
def bicycleDesiredVirtualControl (v_d_hat : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ bicyclePos v_d_hat 0

theorem bicycleDesiredVirtualControl_def (v_d_hat : ℝ) :
    bicycleDesiredVirtualControl v_d_hat = fun _ ↦ bicyclePos v_d_hat 0 := by rfl

@[simp, grind =]
theorem bicycleDesiredVirtualControl_apply (v_d_hat : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bicycleDesiredVirtualControl v_d_hat z = bicyclePos v_d_hat 0 := by rfl

/-- Constructive smooth single-integrator virtual controller `κ(y)` (`Eq. (49)`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleVirtualControl (ξ_O η_O R_O α_hat σ v_d_hat : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  smoothSafetyFilter 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (bicycleObstaclePsi ξ_O η_O R_O) (fun _ ↦ 1) (fun r ↦ α_hat * r) σ
    (bicycleDesiredVirtualControl v_d_hat)

theorem bicycleVirtualControl_def (ξ_O η_O R_O α_hat σ v_d_hat : ℝ) :
    bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat =
      smoothSafetyFilter 0 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (bicycleObstaclePsi ξ_O η_O R_O) (fun _ ↦ 1) (fun r ↦ α_hat * r) σ
        (bicycleDesiredVirtualControl v_d_hat) := by rfl

/-- Top-dynamics CBF condition (`Eq. (19)`) for `bicycleVirtualControl` on
`bicycleDomain ξ_O η_O` when `0 < α_hat` and `0 < σ`. -/
theorem bicycleVirtualControl_topdyn {ξ_O η_O R_O α_hat σ v_d_hat : ℝ}
    (hα_hat : 0 < α_hat) (hσ : 0 < σ) :
    ∀ x ∈ bicycleDomain ξ_O η_O,
      -(α_hat * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x)) <
        dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
          (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x)) :=
  singleIntSmoothVirtualControl_topdyn (Dynamics.IsExtendedClassK.linear hα_hat) hσ
    (bicycleDesiredVirtualControl v_d_hat) (bicycle_singleInt_output ξ_O η_O R_O)
    (mapsTo_bicycleY_bicycleDomain ξ_O η_O)

theorem contDiffOn_bicycleVirtualControl {ξ_O η_O R_O α_hat σ v_d_hat : ℝ}
    (hα_hat : 0 < α_hat) (hσ : 0 < σ) :
    ContDiffOn ℝ ⊤ (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat)
      (bicycleObstacleYDomain ξ_O η_O) :=
  contDiffOn_singleIntSmoothVirtualControl (n := ⊤)
    (Dynamics.IsExtendedClassK.linear hα_hat) hσ (contDiff_const.mul contDiff_id)
    ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
    contDiff_const.contDiffOn (bicycle_singleInt_output ξ_O η_O R_O)

/-- Obstacle-avoidance Activated Backstepping CBF with `Θ(s) = ReQU(s) / (2 * μ)`
(`line 825`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleABC (ξ_O η_O R_O α_hat σ v_d_hat μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  activatedBacksteppingCBF bicycleF bicycleY (bicycleObstaclePsi ξ_O η_O R_O)
    (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat) (signedSq (1 / (2 * μ))) x

theorem bicycleABC_def (ξ_O η_O R_O α_hat σ v_d_hat μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ x =
      activatedBacksteppingCBF bicycleF bicycleY (bicycleObstaclePsi ξ_O η_O R_O)
        (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat) (signedSq (1 / (2 * μ))) x := by rfl

/-- Closed-form ReQU expansion of `bicycleABC` (`line 825`):
`h(x) = ψ(y(x)) - (1 / (2 * μ)) * requ (-s(x))`. -/
theorem bicycleABC_eq (ξ_O η_O R_O α_hat σ v_d_hat : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ x =
      bicycleObstaclePsi ξ_O η_O R_O (bicycleY x) -
        (1 / (2 * μ)) *
          requ (-switchingFun bicycleF bicycleY (bicycleObstaclePsi ξ_O η_O R_O)
            (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat) x) := by
  rw [bicycleABC_def, activatedBacksteppingCBF_def,
    rectifiedExtClassK_signedSq (div_nonneg zero_le_one (by linarith))]

/-- **CBF validity for the kinematic bicycle obstacle-avoidance ABC**: on the open state-space
domain `bicycleDomain ξ_O η_O` (`v ≠ 0` and `(ξ, η) ≠ (ξ_O, η_O)`), `bicycleABC` is a valid
control barrier function with linear class-$\mathcal{K}$ gain `α_hat > 0`. -/
theorem bicycleABC_isCBF {L ξ_O η_O R_O α_hat σ v_d_hat μ : ℝ}
    (hL : L ≠ 0) (hα_hat : 0 < α_hat) (hσ : 0 < σ) (hμ : 0 < μ) :
    IsControlBarrierFunctionWithOn bicycleF (bicycleG L)
      (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) (fun r ↦ α_hat * r)
      (bicycleDomain ξ_O η_O) (bicycleDomain ξ_O η_O) := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  exact isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on
    (isOpen_bicycleDomain ξ_O η_O) (isOpen_bicycleDomain ξ_O η_O)
    (isOpen_bicycleObstacleYDomain ξ_O η_O)
    (mapsTo_bicycleY_bicycleDomain ξ_O η_O)
    inter_subset_left
    (continuous_const.mul continuous_id) (Dynamics.IsExtendedClassK.linear hα_hat)
    (isExtendedClassK_signedSq hc) ((contDiff_signedSq _).of_le le_rfl)
    (deriv_signedSq_eq_zero_iff hc)
    (contDiff_bicycleY.contDiffOn.of_le le_top)
    (contDiff_bicycle_dotY.contDiffOn.of_le le_top)
    ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
    ((contDiffOn_bicycleVirtualControl hα_hat hσ).of_le le_top)
    (bicycle_relDegTwo hL ξ_O η_O)
    (bicycleVirtualControl_topdyn hα_hat hσ)

/-- Open state-space neighborhood of `bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h` on which
`bicycleVirtualControl` dominates the outer CBF decay rate `α_c` (`lines 818, 825`, Table I). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleCBFDominanceDomain (ξ_O η_O R_O α_hat σ v_d_hat α_c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x ∈ bicycleDomain ξ_O η_O |
    -(α_c * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x)) <
      dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
        (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x))}

theorem bicycleCBFDominanceDomain_def (ξ_O η_O R_O α_hat σ v_d_hat α_c : ℝ) :
    bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c =
      {x ∈ bicycleDomain ξ_O η_O |
        -(α_c * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x)) <
          dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
            (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x))} := by rfl

@[simp, grind =]
theorem mem_bicycleCBFDominanceDomain_iff (ξ_O η_O R_O α_hat σ v_d_hat α_c : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c ↔
      x ∈ bicycleDomain ξ_O η_O ∧
        -(α_c * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x)) <
          dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
            (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x)) := by rfl

theorem bicycleCBFDominanceDomain_subset_bicycleDomain
    (ξ_O η_O R_O α_hat σ v_d_hat α_c : ℝ) :
    bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c ⊆ bicycleDomain ξ_O η_O :=
  fun _ hx ↦ hx.1

/-- `bicycleCBFDominanceDomain` is open in `EuclideanSpace ℝ (Fin 4)` for `0 < α_hat, 0 < σ`. -/
theorem isOpen_bicycleCBFDominanceDomain {ξ_O η_O R_O α_hat σ v_d_hat α_c : ℝ}
    (hα_hat : 0 < α_hat) (hσ : 0 < σ) :
    IsOpen (bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c) := by
  have heq : bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c =
      bicycleDomain ξ_O η_O ∩
        (fun x ↦ dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
            (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x)) +
          α_c * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x)) ⁻¹' Ioi 0 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_bicycleCBFDominanceDomain_iff]
    constructor <;> rintro ⟨hx1, hx2⟩ <;> exact ⟨hx1, by linarith⟩
  rw [heq]
  have hfψ : Continuous (fderiv ℝ (bicycleObstaclePsi ξ_O η_O R_O)) :=
    ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).fderiv_right (m := 0) (by norm_num)).continuous
  have hκ_cont : ContinuousOn (fun x ↦ bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat
      (bicycleY x)) (bicycleDomain ξ_O η_O) :=
    (contDiffOn_bicycleVirtualControl hα_hat hσ).continuousOn.comp
      contDiff_bicycleY.continuous.continuousOn (mapsTo_bicycleY_bicycleDomain ξ_O η_O)
  have hdot_cont : ContinuousOn
      (fun x ↦ dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
        (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x)))
      (bicycleDomain ξ_O η_O) := by
    have hdot_eq : (fun x ↦ dotPsi (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
        (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x))) =
        fun x ↦ fderiv ℝ (bicycleObstaclePsi ξ_O η_O R_O) (bicycleY x)
          (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat (bicycleY x)) := by
      funext x
      rw [dotPsi_def]
    rw [hdot_eq]
    exact (hfψ.comp contDiff_bicycleY.continuous).continuousOn.clm_apply hκ_cont
  have hψ_cont : ContinuousOn (fun x ↦ α_c * bicycleObstaclePsi ξ_O η_O R_O (bicycleY x))
      (bicycleDomain ξ_O η_O) :=
    (continuous_const.mul ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).continuous.comp
      contDiff_bicycleY.continuous)).continuousOn
  exact (hdot_cont.add hψ_cont).isOpen_inter_preimage (isOpen_bicycleDomain ξ_O η_O) isOpen_Ioi

/-- For `α_hat ≤ α_c`, `bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h` lies inside
`bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c`. -/
theorem bicycleSafeSet_subset_bicycleCBFDominanceDomain
    {ξ_O η_O R_O α_hat σ v_d_hat μ α_c : ℝ}
    (hα_hat : 0 < α_hat) (hα_le : α_hat ≤ α_c) (hσ : 0 < σ) :
    bicycleDomain ξ_O η_O ∩
        Dynamics.safeSet (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) ⊆
      bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hψ_nn : 0 ≤ bicycleObstaclePsi ξ_O η_O R_O (bicycleY x) :=
    ((Dynamics.mem_safeSet_iff _ x).mp hx.2).trans
      (activatedBacksteppingCBF_le_psi_comp_y _ _ _ _ _ x)
  have htop := bicycleVirtualControl_topdyn (R_O := R_O) (v_d_hat := v_d_hat) hα_hat hσ x hx.1
  nlinarith

/-- **CBF validity for the kinematic bicycle obstacle-avoidance ABC with outer gain
`α_c ≥ α_hat`**: on `bicycleDomain ξ_O η_O`, `bicycleABC` is a valid control barrier function
witnessed by `(fun r ↦ α_c * r)` on the open neighborhood `bicycleCBFDominanceDomain` of
`bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h` (`lines 818, 825`, Table I). -/
theorem bicycleABC_isCBF_of_le {L ξ_O η_O R_O α_hat σ v_d_hat μ α_c : ℝ}
    (hL : L ≠ 0) (hα_hat : 0 < α_hat) (hα_le : α_hat ≤ α_c) (hσ : 0 < σ) (hμ : 0 < μ) :
    IsControlBarrierFunctionWithOn bicycleF (bicycleG L)
      (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) (fun r ↦ α_c * r)
      (bicycleDomain ξ_O η_O)
      (bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c) := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  have hα_c : 0 < α_c := lt_of_lt_of_le hα_hat hα_le
  have hsub : bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c ⊆
      bicycleDomain ξ_O η_O :=
    bicycleCBFDominanceDomain_subset_bicycleDomain _ _ _ _ _ _ _
  exact isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on
    (isOpen_bicycleDomain ξ_O η_O)
    (isOpen_bicycleCBFDominanceDomain hα_hat hσ)
    (isOpen_bicycleObstacleYDomain ξ_O η_O)
    (fun _ hx ↦ mapsTo_bicycleY_bicycleDomain ξ_O η_O (hsub hx))
    (bicycleSafeSet_subset_bicycleCBFDominanceDomain hα_hat hα_le hσ)
    (continuous_const.mul continuous_id) (Dynamics.IsExtendedClassK.linear hα_c)
    (isExtendedClassK_signedSq hc) ((contDiff_signedSq _).of_le le_rfl)
    (deriv_signedSq_eq_zero_iff hc)
    ((contDiff_bicycleY.contDiffOn.of_le le_top).mono hsub)
    ((contDiff_bicycle_dotY.contDiffOn.of_le le_top).mono hsub)
    ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
    ((contDiffOn_bicycleVirtualControl hα_hat hσ).of_le le_top)
    ((hasRelDegTwoAssumption_iff _ _ _ _).mpr fun x hx ↦
      (hasRelDegTwoAssumption_iff _ _ _ _).mp (bicycle_relDegTwo hL ξ_O η_O) x (hsub hx))
    (fun _ hx ↦ hx.2)

end BicycleABC

/-! ### Lane-Keeping Desired Controller, Weighted QP Safety Filter, and Table I -/

section LaneKeepingAndTableI

private lemma contDiffOn_locallyLipschitzOn_loc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {φ : E → F} (hs : IsOpen s) (hφ : ContDiffOn ℝ 1 φ s) :
    LocallyLipschitzOn s φ := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := (hφ.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

/-- Nominal lane-keeping controller `k_d(x) = (-K_η η - K_ϑ sin ϑ, K_v (v_d - v))`
(`line 829`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleLaneKeepingDesiredControl (K_η K_ϑ K_v v_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  bicyclePos (-K_η * x 1 - K_ϑ * Real.sin (x 2)) (K_v * (v_d - x 3))

theorem bicycleLaneKeepingDesiredControl_def (K_η K_ϑ K_v v_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d x =
      bicyclePos (-K_η * x 1 - K_ϑ * Real.sin (x 2)) (K_v * (v_d - x 3)) := by rfl

@[simp, grind =]
theorem bicycleLaneKeepingDesiredControl_apply (K_η K_ϑ K_v v_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 2) :
    bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d x i =
      ![-K_η * x 1 - K_ϑ * Real.sin (x 2), K_v * (v_d - x 3)] i := by rfl

/-- `bicycleLaneKeepingDesiredControl` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_bicycleLaneKeepingDesiredControl (K_η K_ϑ K_v v_d : ℝ) :
    ContDiff ℝ ⊤ (bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d) := by
  have heq : bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d =
      fun x : EuclideanSpace ℝ (Fin 4) ↦
        (-K_η * x 1 - K_ϑ * Real.sin (x 2)) • EuclideanSpace.single 0 1 +
        (K_v * (v_d - x 3)) • EuclideanSpace.single 1 1 :=
    funext fun x ↦ bicyclePos_eq_sum _ _
  rw [heq]
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ -K_η * x 1) :=
    contDiff_const.mul (coord4 1).contDiff
  have hc2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ K_ϑ * Real.sin (x 2)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (coord4 2).contDiff)
  have hc3 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ K_v * (v_d - x 3)) :=
    contDiff_const.mul (contDiff_const.sub (coord4 3).contDiff)
  exact ((hc1.sub hc2).smul contDiff_const).add (hc3.smul contDiff_const)

/-- Weighted QP safety-filtered controller for the kinematic bicycle (`line 825`). -/
@[nolint defsWithUnderscore]
noncomputable def bicycleSafeController (L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ)
    (Γ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  qpSafetyFilter bicycleF (bicycleG L) (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) Γ
    (fun r ↦ α_c * r) (bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d) x

theorem bicycleSafeController_def (L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ)
    (Γ : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    bicycleSafeController L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c Γ x =
      qpSafetyFilter bicycleF (bicycleG L) (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) Γ
        (fun r ↦ α_c * r) (bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d) x := by rfl

/-- On `0 ≤ switchingFun`, `bicycleSafeController` equals the nominal lane-keeping controller
`bicycleLaneKeepingDesiredControl` without needing `fderiv κ` (Remark 1). -/
theorem bicycleSafeController_eq_desired_of_nonneg
    {L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ} {Γ : Fin 2 → ℝ}
    (hα_hat : 0 < α_hat) (hσ : 0 < σ) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ bicycleDomain ξ_O η_O)
    (hs : 0 ≤ switchingFun bicycleF bicycleY (bicycleObstaclePsi ξ_O η_O R_O)
      (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat) x) :
    bicycleSafeController L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c Γ x =
      bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d x := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  have hκ_diff : DifferentiableAt ℝ (bicycleVirtualControl ξ_O η_O R_O α_hat σ v_d_hat)
      (bicycleY x) :=
    ((contDiffOn_bicycleVirtualControl hα_hat hσ).contDiffAt
      ((isOpen_bicycleObstacleYDomain ξ_O η_O).mem_nhds
        (mapsTo_bicycleY_bicycleDomain ξ_O η_O hx))).differentiableAt WithTop.top_ne_zero
  exact qpSafetyFilter_activatedBacksteppingCBF_of_nonneg
    (contDiff_bicycleY.differentiable WithTop.top_ne_zero x)
    (contDiff_bicycle_dotY.differentiable WithTop.top_ne_zero x)
    ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top) hκ_diff
    (isExtendedClassK_signedSq hc) ((contDiff_signedSq _).of_le le_rfl)
    (deriv_signedSq_eq_zero_iff hc) (bicycle_fderiv_y_comp_g L x) hs

/-- Pointwise CBF feasibility of `bicycleSafeController` everywhere on
`bicycleCBFDominanceDomain` for `α_hat ≤ α_c` (`line 825`). -/
theorem bicycleSafeController_feasible
    {L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ} {Γ : Fin 2 → ℝ}
    (hL : L ≠ 0) (hα_hat : 0 < α_hat) (hα_le : α_hat ≤ α_c) (hσ : 0 < σ) (hμ : 0 < μ)
    (hΓ : ∀ i, 0 < Γ i) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c) :
    -(α_c * bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ x) ≤
      dotH bicycleF (bicycleG L) (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) x
        (bicycleSafeController L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c Γ x) := by
  have hcbf := bicycleABC_isCBF_of_le (L := L) (ξ_O := ξ_O) (η_O := η_O) (R_O := R_O)
    (α_hat := α_hat) (σ := σ) (v_d_hat := v_d_hat) (μ := μ) (α_c := α_c)
    hL hα_hat hα_le hσ hμ
  have hpt := (cbf_lemma_with_on.mp hcbf).2.2.2.2 x hx
  rw [bicycleSafeController_def]
  by_cases hcomp0 :
      (fderiv ℝ (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) x).comp (bicycleG L x) = 0
  · refine qpSafetyFilter_feasible bicycleF (bicycleG L)
      (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) hΓ (fun r ↦ α_c * r)
      (bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d) x (Or.inl ?_)
    have hlt := hpt hcomp0
    simpa only [dotH_def, hcomp0, zero_apply, add_zero] using hlt.le
  · exact qpSafetyFilter_feasible bicycleF (bicycleG L)
      (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) hΓ (fun r ↦ α_c * r)
      (bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d) x (Or.inr hcomp0)

/-- Local Lipschitz continuity of `bicycleSafeController` on `bicycleCBFDominanceDomain` for
`α_hat ≤ α_c` (`line 825`). -/
theorem locallyLipschitzOn_bicycleSafeController
    {L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ} {Γ : Fin 2 → ℝ}
    (hL : L ≠ 0) (hα_hat : 0 < α_hat) (hα_le : α_hat ≤ α_c) (hσ : 0 < σ) (hμ : 0 < μ)
    (hΓ : ∀ i, 0 < Γ i) :
    LocallyLipschitzOn (bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c)
      (bicycleSafeController L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c Γ) := by
  let E_dom := bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c
  have hE_open : IsOpen E_dom := isOpen_bicycleCBFDominanceDomain hα_hat hσ
  have hY_open : IsOpen (bicycleObstacleYDomain ξ_O η_O) := isOpen_bicycleObstacleYDomain ξ_O η_O
  have hsub : E_dom ⊆ bicycleDomain ξ_O η_O :=
    bicycleCBFDominanceDomain_subset_bicycleDomain _ _ _ _ _ _ _
  have hy_mem : MapsTo bicycleY E_dom (bicycleObstacleYDomain ξ_O η_O) :=
    fun _ hx ↦ mapsTo_bicycleY_bicycleDomain ξ_O η_O (hsub hx)
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  have hh_c1 : ContDiffOn ℝ 1 (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ) E_dom :=
    contDiffOn_activatedBacksteppingCBF_on hy_mem
      (contDiff_bicycleY.contDiffOn.of_le le_top)
      (contDiff_bicycle_dotY.contDiffOn.of_le le_top)
      ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
      ((contDiffOn_bicycleVirtualControl hα_hat hσ).of_le le_top)
      (isExtendedClassK_signedSq hc) ((contDiff_signedSq _).of_le le_rfl)
      (deriv_signedSq_eq_zero_iff hc)
  have hdh : LocallyLipschitzOn E_dom
      (fderiv ℝ (bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ)) :=
    locallyLipschitzOn_fderiv_activatedBacksteppingCBF_signedSq hE_open hY_open hy_mem hc
      (contDiff_bicycleY.contDiffOn.of_le le_top)
      (contDiff_bicycle_dotY.contDiffOn.of_le le_top)
      ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
      ((contDiffOn_bicycleVirtualControl hα_hat hσ).of_le le_top)
  have hcbf := bicycleABC_isCBF_of_le (L := L) (ξ_O := ξ_O) (η_O := η_O) (R_O := R_O)
    (α_hat := α_hat) (σ := σ) (v_d_hat := v_d_hat) (μ := μ) (α_c := α_c)
    hL hα_hat hα_le hσ hμ
  exact locallyLipschitzOn_qpSafetyFilter hE_open hΓ
    (contDiffOn_locallyLipschitzOn_loc hE_open (contDiff_bicycleF.contDiffOn.of_le le_top))
    (contDiffOn_locallyLipschitzOn_loc hE_open ((contDiff_bicycleG L).contDiffOn.of_le le_top))
    (contDiffOn_locallyLipschitzOn_loc hE_open hh_c1)
    hdh
    (contDiffOn_locallyLipschitzOn_loc hE_open
      ((contDiff_bicycleLaneKeepingDesiredControl K_η K_ϑ K_v v_d).contDiffOn.of_le le_top))
    (contDiffOn_locallyLipschitzOn_loc isOpen_univ
      ((contDiff_const.mul contDiff_id).contDiffOn.of_le le_top))
    (cbf_lemma_with_on.mp hcbf).2.2.2.2

/-- **Closed-loop safety invariance for the kinematic bicycle (`lines 818, 825`, Table I)**:
the weighted QP safety-filtered controller `bicycleSafeController` with `α_c ≥ α_hat` renders
`bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h ⊆ bicycleConstraintSet ξ_O η_O R_O` forward invariant
along all trajectories in `bicycleCBFDominanceDomain` via `isSafeOn_of_cbf_on`. -/
theorem bicycleSafeController_isSafeOn
    {L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c : ℝ} {Γ : Fin 2 → ℝ}
    (hL : L ≠ 0) (hα_hat : 0 < α_hat) (hα_le : α_hat ≤ α_c) (hσ : 0 < σ) (hμ : 0 < μ)
    (hΓ : ∀ i, 0 < Γ i) :
    let h := bicycleABC ξ_O η_O R_O α_hat σ v_d_hat μ
    let u := bicycleSafeController L ξ_O η_O R_O α_hat σ v_d_hat μ K_η K_ϑ K_v v_d α_c Γ
    let E_dom := bicycleCBFDominanceDomain ξ_O η_O R_O α_hat σ v_d_hat α_c
    IsSafeOn (closedLoopField bicycleF (bicycleG L) u) E_dom
      (bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h) ∧
    bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h ⊆ bicycleConstraintSet ξ_O η_O R_O := by
  intro h u E_dom
  have hE_open : IsOpen E_dom := isOpen_bicycleCBFDominanceDomain hα_hat hσ
  have hsub : E_dom ⊆ bicycleDomain ξ_O η_O :=
    bicycleCBFDominanceDomain_subset_bicycleDomain _ _ _ _ _ _ _
  have hy_mem : MapsTo bicycleY E_dom (bicycleObstacleYDomain ξ_O η_O) :=
    fun _ hx ↦ mapsTo_bicycleY_bicycleDomain ξ_O η_O (hsub hx)
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  have hh_c1 : ContDiffOn ℝ 1 h E_dom :=
    contDiffOn_activatedBacksteppingCBF_on hy_mem
      (contDiff_bicycleY.contDiffOn.of_le le_top)
      (contDiff_bicycle_dotY.contDiffOn.of_le le_top)
      ((contDiff_bicycleObstaclePsi ξ_O η_O R_O).of_le le_top)
      ((contDiffOn_bicycleVirtualControl hα_hat hσ).of_le le_top)
      (isExtendedClassK_signedSq hc) ((contDiff_signedSq _).of_le le_rfl)
      (deriv_signedSq_eq_zero_iff hc)
  have hsafe_set : ∀ x ∈ bicycleDomain ξ_O η_O ∩ Dynamics.safeSet h,
      -(α_c * h x) ≤ dotH bicycleF (bicycleG L) h x (u x) := fun x hx ↦
    bicycleSafeController_feasible hL hα_hat hα_le hσ hμ hΓ
      (bicycleSafeSet_subset_bicycleCBFDominanceDomain hα_hat hα_le hσ hx)
  have hisSafe := isSafeOn_of_cbf_on
    (bicycleABC_isCBF_of_le (L := L) (ξ_O := ξ_O) (η_O := η_O) (R_O := R_O)
      (α_hat := α_hat) (σ := σ) (v_d_hat := v_d_hat) (μ := μ) (α_c := α_c)
      hL hα_hat hα_le hσ hμ)
    hh_c1
    (contDiffOn_locallyLipschitzOn_loc hE_open (contDiff_bicycleF.contDiffOn.of_le le_top))
    (contDiffOn_locallyLipschitzOn_loc hE_open ((contDiff_bicycleG L).contDiffOn.of_le le_top))
    (locallyLipschitzOn_bicycleSafeController hL hα_hat hα_le hσ hμ hΓ)
    hsafe_set
  rw [inter_eq_left.mpr hsub] at hisSafe
  exact ⟨hisSafe,
    inter_subset_right.trans (activatedBacksteppingCBF_safeSet_subset_constraintSet _ _ _ _ _)⟩

private lemma tableI_switchingFun_eval {ξ η : ℝ} (hxy : ξ ≠ 20 ∨ η ≠ -1 / 10) (v : ℝ) :
    switchingFun bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4) (bicycleVec ξ η 0 v) =
      2 * (ξ - 20) * (v - 4) -
        ((-(2 * (ξ - 20) * 4 + 1 * ((ξ - 20) ^ 2 + (η - (-1 / 10)) ^ 2 - 4 ^ 2)) +
          Real.sqrt ((2 * (ξ - 20) * 4 + 1 * ((ξ - 20) ^ 2 + (η - (-1 / 10)) ^ 2 - 4 ^ 2)) ^ 2 +
            (1 / 1000) * ((2 * (ξ - 20)) ^ 2 + (2 * (η - (-1 / 10))) ^ 2) ^ 2)) / 2) := by
  let x := bicycleVec ξ η 0 v
  let z := bicycleY x
  let ψ := bicycleObstaclePsi 20 (-1 / 10) 4
  let κ_d := bicycleDesiredVirtualControl 4
  let gId : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b := cbfGradientVec gId ψ (fun _ ↦ 1) z
  let B := weightedNormSq (fun _ ↦ 1) b
  let a := dotH (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) gId ψ z (κ_d z) +
    1 * ψ z
  have hb0 : b 0 = 2 * (ξ - 20) := by
    dsimp only [b]; rw [cbfGradientVec_apply]; dsimp only [ψ, gId, z, x, bicycleY_def]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fderiv_bicycleObstaclePsi_apply]
    simp
  have hb1 : b 1 = 2 * (η - (-1 / 10)) := by
    dsimp only [b]; rw [cbfGradientVec_apply]; dsimp only [ψ, gId, z, x, bicycleY_def]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fderiv_bicycleObstaclePsi_apply]
    simp
  have hB : B = (2 * (ξ - 20)) ^ 2 + (2 * (η - (-1 / 10))) ^ 2 := by
    simp [B, weightedNormSq_def, Fin.sum_univ_two, hb0, hb1]
  have ha : a = 2 * (ξ - 20) * 4 + 1 * ((ξ - 20) ^ 2 + (η - (-1 / 10)) ^ 2 - 4 ^ 2) := by
    dsimp only [a]; rw [dotH_def, Dynamics.lieDeriv_zero_field]
    dsimp only [ψ, gId, κ_d, z, x, bicycleY_def]
    rw [ContinuousLinearMap.comp_id, fderiv_bicycleObstaclePsi_apply]; simp
  rw [switchingFun_def, dotPsi_def, dotPsi_def, fderiv_bicycleObstaclePsi_apply,
    fderiv_bicycleObstaclePsi_apply]
  have hdy0 : dotY bicycleF bicycleY x 0 = v := by simp [bicycle_dotY, x]
  have hdy1 : dotY bicycleF bicycleY x 1 = 0 := by simp [bicycle_dotY, x]
  have hκ_eq : bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4 z =
      κ_d z + lambdaSmooth (1 / 1000) a B • b :=
    smoothSafetyFilter_def _ _ _ _ _ _ _ z
  rw [hκ_eq, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, hdy0, hdy1]
  change 2 * (ξ - 20) * v + 2 * (η - (-1 / 10)) * 0 -
    (2 * (ξ - 20) * (4 + lambdaSmooth (1 / 1000) a B * b 0) +
      2 * (η - (-1 / 10)) * (0 + lambdaSmooth (1 / 1000) a B * b 1)) = _
  have hlin : 2 * (ξ - 20) * (4 + lambdaSmooth (1 / 1000) a B * b 0) +
      2 * (η - (-1 / 10)) * (0 + lambdaSmooth (1 / 1000) a B * b 1) =
      2 * (ξ - 20) * 4 + lambdaSmooth (1 / 1000) a B * B := by
    rw [hb0, hb1, hB]; ring
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hsq0 : (2 * (ξ - 20)) ^ 2 + (2 * (η - (-1 / 10))) ^ 2 = 0 := hB ▸ hB0
    rcases hxy with hξ | hη
    · exact hξ (by nlinarith)
    · exact hη (by nlinarith)
  rw [hlin, lambdaSmooth_of_ne_zero hB_ne]
  have hcancel : ((-a + Real.sqrt (a ^ 2 + (1 / 1000) * B ^ 2)) / (2 * B)) * B =
      (-a + Real.sqrt (a ^ 2 + (1 / 1000) * B ^ 2)) / 2 := by field_simp [hB_ne]
  rw [hcancel, ha, hB]; ring

/-- **Table I parameter instantiation, closed-loop safety, and state witnesses (Table I)**:
under the Table I parameters (`L = 5/2`, `v_d = 10`, `v_d_hat = 4`, `ξ_O = 20`, `K_η = 2/5`,
`α_hat = 1`, `η_O = -1/10`, `K_ϑ = 7/4`, `σ = 1/1000`, `R_O = 4`, `K_v = 3/10`, `μ = 1`,
`Γ = ![1, 3/20]`, `α_c = 5`), the obstacle-avoidance ABC is unconditionally a valid CBF on
`bicycleDomain 20 (-1/10)` with the Table I controller gain `α_c = 5` on the open neighborhood
`E_dom = bicycleCBFDominanceDomain ... 5`, `u` renders
`bicycleDomain 20 (-1/10) ∩ Dynamics.safeSet h` forward invariant in
`bicycleConstraintSet 20 (-1/10) 4`, `x_safe = (25, 0, 0, 10)` lies in
`bicycleDomain ∩ Dynamics.safeSet ⊆ E_dom` with `0 ≤ switchingFun` (so `h = ψ` and `u = k_d`),
while `x_crit = (15, -1/10, 0, 10)` and `x_init = (0, 0, 0, 10)` lie in `bicycleDomain` with
`switchingFun < 0` (`h < ψ`). -/
theorem bicycleTableI_cbf_and_witnesses :
    let h := bicycleABC 20 (-1 / 10) 4 1 (1 / 1000) 4 1
    let s := switchingFun bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4)
    let u := bicycleSafeController (5 / 2) 20 (-1 / 10) 4 1 (1 / 1000) 4 1
      (2 / 5) (7 / 4) (3 / 10) 10 5 ![1, 3 / 20]
    let E_dom := bicycleCBFDominanceDomain 20 (-1 / 10) 4 1 (1 / 1000) 4 5
    let k_d := bicycleLaneKeepingDesiredControl (2 / 5) (7 / 4) (3 / 10) 10
    let x_safe := bicycleVec 25 0 0 10
    let x_crit := bicycleVec 15 (-1 / 10) 0 10
    let x_init := bicycleVec 0 0 0 10
    IsControlBarrierFunctionWithOn bicycleF (bicycleG (5 / 2)) h (fun r ↦ 5 * r)
        (bicycleDomain 20 (-1 / 10)) E_dom ∧
      IsSafeOn (closedLoopField bicycleF (bicycleG (5 / 2)) u) E_dom
        (bicycleDomain 20 (-1 / 10) ∩ Dynamics.safeSet h) ∧
      bicycleDomain 20 (-1 / 10) ∩ Dynamics.safeSet h ⊆
        bicycleConstraintSet 20 (-1 / 10) 4 ∧
      (x_safe ∈ bicycleDomain 20 (-1 / 10) ∧ x_safe ∈ Dynamics.safeSet h ∧
        0 ≤ s x_safe ∧ h x_safe = bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_safe) ∧
        u x_safe = k_d x_safe) ∧
      (x_crit ∈ bicycleDomain 20 (-1 / 10) ∧ s x_crit < 0 ∧
        h x_crit < bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_crit)) ∧
      (x_init ∈ bicycleDomain 20 (-1 / 10) ∧ s x_init < 0 ∧
        h x_init < bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_init)) := by
  intro h s u E_dom k_d x_safe x_crit x_init
  have hΓ : ∀ i : Fin 2, (0 : ℝ) < (![1, 3 / 20] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hcbf := bicycleABC_isCBF_of_le (L := 5 / 2) (ξ_O := 20) (η_O := -1 / 10) (R_O := 4)
    (α_hat := 1) (σ := 1 / 1000) (v_d_hat := 4) (μ := 1) (α_c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsafe := bicycleSafeController_isSafeOn (L := 5 / 2) (ξ_O := 20) (η_O := -1 / 10)
    (R_O := 4) (α_hat := 1) (σ := 1 / 1000) (v_d_hat := 4) (μ := 1)
    (K_η := 2 / 5) (K_ϑ := 7 / 4) (K_v := 3 / 10) (v_d := 10) (α_c := 5)
    (Γ := ![1, 3 / 20])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΓ
  have hs_safe_pos : 0 < s x_safe := by
    change 0 < switchingFun bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4) (bicycleVec 25 0 0 10)
    rw [tableI_switchingFun_eval (Or.inl (by norm_num))]
    have hsqrt_le : Real.sqrt
        ((2 * (25 - 20) * 4 + 1 * ((25 - 20) ^ 2 + (0 - (-1 / 10)) ^ 2 - 4 ^ 2)) ^ 2 +
          (1 / 1000) * ((2 * (25 - 20)) ^ 2 + (2 * (0 - (-1 / 10))) ^ 2) ^ 2) ≤ 50 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hh_safe : h x_safe = bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_safe) :=
    activatedBacksteppingCBF_eq_of_nonneg bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4)
      (isExtendedClassK_signedSq (by norm_num)) hs_safe_pos.le
  have hx_safe_dom : x_safe ∈ bicycleDomain 20 (-1 / 10) := by
    simp only [x_safe, mem_bicycleDomain_iff, bicycleVec_apply]; norm_num
  have hx_safe_set : x_safe ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff, hh_safe]
    simp only [x_safe, bicycleY_def, bicycleObstaclePsi_apply, bicyclePos_apply,
      bicycleVec_apply]; norm_num
  have hu_safe : u x_safe = k_d x_safe :=
    bicycleSafeController_eq_desired_of_nonneg (by norm_num) (by norm_num) (by norm_num)
      hx_safe_dom hs_safe_pos.le
  have hx_crit_dom : x_crit ∈ bicycleDomain 20 (-1 / 10) := by
    simp only [x_crit, mem_bicycleDomain_iff, bicycleVec_apply]; norm_num
  have hs_crit_neg : s x_crit < 0 := by
    change switchingFun bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4) (bicycleVec 15 (-1 / 10) 0 10) < 0
    rw [tableI_switchingFun_eval (Or.inl (by norm_num))]
    have hsqrt_nn : 0 ≤ Real.sqrt
        ((2 * (15 - 20) * 4 + 1 * ((15 - 20) ^ 2 + (-1 / 10 - (-1 / 10)) ^ 2 - 4 ^ 2)) ^ 2 +
          (1 / 1000) * ((2 * (15 - 20)) ^ 2 + (2 * (-1 / 10 - (-1 / 10))) ^ 2) ^ 2) :=
      Real.sqrt_nonneg _
    linarith
  have hh_crit_lt : h x_crit < bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_crit) := by
    have heq := bicycleABC_eq 20 (-1 / 10) 4 1 (1 / 1000) 4 (μ := 1) (by norm_num) x_crit
    change h x_crit = _ at heq
    rw [heq, requ_of_pos (neg_pos.mpr hs_crit_neg)]
    have hsq : 0 < (-s x_crit) ^ 2 := sq_pos_of_pos (neg_pos.mpr hs_crit_neg)
    linarith
  have hx_init_dom : x_init ∈ bicycleDomain 20 (-1 / 10) := by
    simp only [x_init, mem_bicycleDomain_iff, bicycleVec_apply]; norm_num
  have hs_init_neg : s x_init < 0 := by
    change switchingFun bicycleF bicycleY (bicycleObstaclePsi 20 (-1 / 10) 4)
      (bicycleVirtualControl 20 (-1 / 10) 4 1 (1 / 1000) 4) (bicycleVec 0 0 0 10) < 0
    rw [tableI_switchingFun_eval (Or.inl (by norm_num))]
    have hsqrt_nn : 0 ≤ Real.sqrt
        ((2 * (0 - 20) * 4 + 1 * ((0 - 20) ^ 2 + (0 - (-1 / 10)) ^ 2 - 4 ^ 2)) ^ 2 +
          (1 / 1000) * ((2 * (0 - 20)) ^ 2 + (2 * (0 - (-1 / 10))) ^ 2) ^ 2) :=
      Real.sqrt_nonneg _
    linarith
  have hh_init_lt : h x_init < bicycleObstaclePsi 20 (-1 / 10) 4 (bicycleY x_init) := by
    have heq := bicycleABC_eq 20 (-1 / 10) 4 1 (1 / 1000) 4 (μ := 1) (by norm_num) x_init
    change h x_init = _ at heq
    rw [heq, requ_of_pos (neg_pos.mpr hs_init_neg)]
    have hsq : 0 < (-s x_init) ^ 2 := sq_pos_of_pos (neg_pos.mpr hs_init_neg)
    linarith
  exact ⟨hcbf, hsafe.1, hsafe.2,
    ⟨hx_safe_dom, hx_safe_set, hs_safe_pos.le, hh_safe, hu_safe⟩,
    ⟨hx_crit_dom, hs_crit_neg, hh_crit_lt⟩, ⟨hx_init_dom, hs_init_neg, hh_init_lt⟩⟩

end LaneKeepingAndTableI

end Papers.arxiv_2508_20822
