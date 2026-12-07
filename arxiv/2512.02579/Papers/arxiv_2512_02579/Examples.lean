module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2512_02579.Example2CARE
public import Papers.arxiv_2512_02579.GalerkinPwLinear
public import Papers.arxiv_2512_02579.ProblemAndDiscretization
public import Papers.arxiv_2512_02579.Table1CertificatesEx12
public import Papers.arxiv_2512_02579.Table1CertificatesEx3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Benchmark Examples and Reference-Tracking Dynamic Smith Predictor

This module formalizes Section V of Toledo-Zucco, Gouaisbaut, and Chapput
(arXiv:2512.02579v1), including the reference-tracking extension of the finite-dimensional dynamic
state-feedback controller $\Sigma_c$, the three unstable input-delayed benchmark plants from the
literature, their exact symbolic, CARE/LQR, and numerical controller realizations, and the certified
Table I closed-loop LMI stability results.

## Main declarations

* `trackedOutput`, `referenceGainH`, `trackingControlLaw`, `trackingControllerInputVec`,
  `IsTrackingDynamicControllerSol`: Reference-tracking extension of the dynamic controller
  $\Sigma_c$ with feedforward gain $H = -(C(A + B K)^{-1} B)^{-1}$, equivalence with the
  homogeneous controller when $r = 0$ (`isTrackingDynamicControllerSol_zero_ref_iff`), and unit
  steady-state DC gain (`steadyState_trackedOutput_eq_ref`).
* `example1A`, `example1B`, `example1C`, `example1K`, `example1D`: Benchmark plant and feedback
  parameters for the unstable first-order system with delay $D = 1$, proof of open-loop
  instability (`example1_openLoop_not_isHurwitzStable`), controllability
  (`example1_isControllable`), closed-loop Hurwitz stability
  (`example1_closedLoop_isHurwitzStable`), exact feedforward gain $H = 1$
  (`example1_referenceGainH`), exact closed-form $N = 2$ controller matrices in terms of
  $e = \exp(1)$ (`example1_gainK1_eq`, `example1_gainK2_eq`, `example1_tildeAd_eq`,
  `example1_tildeBd_eq`), and 4-decimal numerical verification (`example1_numerical_bounds`).
* `example2A`, `example2B`, `example2C`, `example2D`: Unstable third-order benchmark plant from
  Krstic (2008) with delay $D = 0.5$, proof of positive determinant (`example2A_det`), Kalman
  controllability (`example2_isControllable`), exact $N = 2$ mass-matrix inverse
  (`example2_matrixEd_inv_eq`), structural row-proportionality of $\tilde{B}_d$
  (`example2_tildeBd_row_relation`), unique positive-definite stabilizing CARE LQR solution and
  gain (`example2_lqr_care_unique`, `example2_lqr_gain_stabilizing`), and certified $< 10^{-4}$
  bounds against the reported 4-decimal $N = 2$ controller matrices
  (`example2_reported_matrices_certified`).
* `example3A`, `example3B`, `example3C`, `example3D`, `example3K`: Unstable continuous stirred tank
  reactor (CSTR) benchmark from Marquez-Rubio et al. (2024) with delay $D = 1.65$, proof of
  positive determinant (`example3A_det_pos`), Kalman controllability (`example3_isControllable`),
  exact pole-placement gain $K$ placing the eigenvalues of $A + B K$ at $\{-0.5 \pm i, -2\}$
  (`example3_closedLoop_charpoly_roots`), closed-loop Hurwitz stability
  (`example3_closedLoop_isHurwitzStable`), and exact reference gain (`example3_referenceGainH`).
* `table1Example1Order`, `table1Example2Order`, `table1Example3Order`,
  `table1_hierarchy_order_bounds`, `table1_example1_lmi_feasible`, `table1_example2_lmi_feasible`,
  `table1_example3_lmi_feasible`, `table1_lmi_feasible_all`: The required Legendre polynomial
  hierarchy orders $l$ from Table I together with certified Theorem 1 closed-loop LMI feasibility
  (`∃ P α, P.PosDef ∧ 0 < α ∧ (-matrixLambda ...).PosDef`) across all nine benchmark
  configurations.

## Source correspondence

* Section V preamble (unnumbered equation $\Sigma_c$):
  `trackedOutput`, `referenceGainH`, `trackingControlLaw`, `trackingControllerInputVec`,
  `IsTrackingDynamicControllerSol`, `isTrackingDynamicControllerSol_zero_ref_iff`,
  `steadyState_trackedOutput_eq_ref`.
* Section V.A (equations `(40)`–`(41)` and Figure 1):
  `example1A`, `example1B`, `example1C`, `example1K`, `example1D`,
  `example1_openLoop_not_isHurwitzStable`, `example1_isControllable`, `example1_closedLoop_eq`,
  `example1_closedLoop_isHurwitzStable`, `example1_referenceGainH`, `exp_smul_example1A`,
  `example1_gainK2_eq`, `example1_gainK1_eq`, `example1_matrixEd_inv_eq`, `example1_tildeAd_eq`,
  `example1_tildeBd_eq`, `example1_numerical_bounds`, `example1_openLoop_divergence_on_delay`.
* Section V.B (equations `(42)`–`(45)` and Figure 2):
  `example2A`, `example2B`, `example2C`, `example2D`, `example2A_det`,
  `example2_isControllable`, `example2_matrixEd_inv_eq`, `example2_tildeBd_row_relation`,
  `example2ReportedK1`, `example2ReportedK2`, `example2ReportedH`,
  `example2ReportedTildeAd`, `example2ReportedTildeBd`, `example2_reported_matrices_consistency`,
  `example2_lqr_care_unique`, `example2_lqr_gain_stabilizing`,
  `example2_reported_matrices_certified`.
* Section V.C (Figure 3 and Table I):
  `example3A`, `example3B`, `example3C`, `example3D`, `example3K`,
  `example3A_det_pos`, `example3_isControllable`, `example3_closedLoop_eq`,
  `example3_closedLoop_charpoly_roots`, `example3_closedLoop_isHurwitzStable`,
  `example3_referenceGainH`, `table1Example1Order`, `table1Example2Order`, `table1Example3Order`,
  `table1_hierarchy_order_bounds`, `table1_example1_lmi_feasible`, `table1_example2_lmi_feasible`,
  `table1_example3_lmi_feasible`, `table1_lmi_feasible_all`.
-/

public section

namespace Papers.arxiv_2512_02579

open Matrix intervalIntegral

/-! ### Section V Preamble: Reference-Tracking Dynamic Controller Extension -/

/-- The scalar tracked output $y(t) = C X(t)$ associated with a row output matrix
$C \in \mathbb{R}^{1 \times n}$. -/
@[expose] def trackedOutput {n : ℕ} (C : Matrix (Fin 1) (Fin n) ℝ) (X : ℝ → Fin n → ℝ)
    (t : ℝ) : ℝ :=
  (C *ᵥ X t) 0

/-- Definitional unfolding of `trackedOutput`. -/
theorem trackedOutput_def {n : ℕ} (C : Matrix (Fin 1) (Fin n) ℝ)
    (X : ℝ → Fin n → ℝ) (t : ℝ) :
    trackedOutput C X t = (C *ᵥ X t) 0 :=
  rfl

/-- Pointwise evaluation of `trackedOutput`. -/
@[simp, grind =]
theorem trackedOutput_apply {n : ℕ} (C : Matrix (Fin 1) (Fin n) ℝ)
    (X : ℝ → Fin n → ℝ) (t : ℝ) :
    trackedOutput C X t = (C *ᵥ X t) 0 :=
  rfl

/-- The scalar feedforward reference gain
$$H = -\bigl(C (A + B K)^{-1} B\bigr)^{-1}$$
Normalizing the steady-state DC gain from the reference signal $r(t)$ to the tracked output
$y(t) = C X(t)$ in the desired closed-loop system. -/
@[expose] noncomputable def referenceGainH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) : ℝ :=
  -((C * (A + B * K)⁻¹ * B) 0 0)⁻¹

/-- Definitional unfolding of `referenceGainH`. -/
theorem referenceGainH_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) :
    referenceGainH A B C K = -((C * (A + B * K)⁻¹ * B) 0 0)⁻¹ :=
  rfl

/-- The reference-tracking finite-dimensional dynamic control law
$$U(t) = K_1 \hat{u}_d(t) + K_2 X(t) + H r(t).$$ -/
@[expose] noncomputable def trackingControlLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (ud : ℝ → Fin N → ℝ) (X : ℝ → Fin n → ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  dynamicControlLaw A B K D N ud X t + referenceGainH A B C K * r t

/-- Definitional unfolding of `trackingControlLaw`. -/
theorem trackingControlLaw_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (ud : ℝ → Fin N → ℝ) (X : ℝ → Fin n → ℝ) (r : ℝ → ℝ) (t : ℝ) :
    trackingControlLaw A B C K D N ud X r t =
      dynamicControlLaw A B K D N ud X t + referenceGainH A B C K * r t :=
  rfl

/-- The reference-input coupling vector $E_d^{-1} B_d H \in \mathbb{R}^N$ entering the internal
state ODE of the reference-tracking dynamic controller $\Sigma_c$. -/
@[expose] noncomputable def trackingControllerInputVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i ↦ ((matrixEd D N)⁻¹ * matrixBd N) i 0 * referenceGainH A B C K

/-- Definitional unfolding of `trackingControllerInputVec`. -/
theorem trackingControllerInputVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) :
    trackingControllerInputVec A B C K D N =
      fun i ↦ ((matrixEd D N)⁻¹ * matrixBd N) i 0 * referenceGainH A B C K :=
  rfl

/-- Coordinate evaluation of `trackingControllerInputVec`. -/
@[simp, grind =]
theorem trackingControllerInputVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) (i : Fin N) :
    trackingControllerInputVec A B C K D N i =
      ((matrixEd D N)⁻¹ * matrixBd N) i 0 * referenceGainH A B C K :=
  rfl

/-- Solution predicate for the reference-tracking finite-dimensional dynamic state-feedback
controller $\Sigma_c$ driven by a reference signal $r : \mathbb{R} \to \mathbb{R}$:
$$\Sigma_c \begin{cases}
  U(t) = K_1 \hat{u}_d(t) + K_2 X(t) + H r(t), \\
  \dot{\hat{u}}_d(t) = \tilde{A}_d \hat{u}_d(t) + \tilde{B}_d X(t) + E_d^{-1} B_d H r(t).
\end{cases}$$ -/
def IsTrackingDynamicControllerSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (r : ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, U t = trackingControlLaw A B C K D N ud X r t) ∧
  (∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun s ↦ ud s i)
      ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i +
        trackingControllerInputVec A B C K D N i * r t) t)

/-- Definitional unfolding of `IsTrackingDynamicControllerSol`. -/
theorem isTrackingDynamicControllerSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (r : ℝ → ℝ) (U : ℝ → ℝ) :
    IsTrackingDynamicControllerSol A B C K D N X ud r U =
      ((∀ t ≥ 0, U t = trackingControlLaw A B C K D N ud X r t) ∧
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ ud s i)
          ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i +
            trackingControllerInputVec A B C K D N i * r t) t)) := by
  unfold IsTrackingDynamicControllerSol; rfl

/-- Logical equivalence unfolding `IsTrackingDynamicControllerSol`. -/
@[grind =]
theorem isTrackingDynamicControllerSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (r : ℝ → ℝ) (U : ℝ → ℝ) :
    IsTrackingDynamicControllerSol A B C K D N X ud r U ↔
      (∀ t ≥ 0, U t = trackingControlLaw A B C K D N ud X r t) ∧
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ ud s i)
          ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i +
            trackingControllerInputVec A B C K D N i * r t) t) := by
  rw [isTrackingDynamicControllerSol_def]

/-- When the reference signal is identically zero ($r = 0$), the reference-tracking dynamic
controller $\Sigma_c$ reduces to the homogeneous dynamic controller `IsDynamicControllerSol`. -/
theorem isTrackingDynamicControllerSol_zero_ref_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (U : ℝ → ℝ) :
    IsTrackingDynamicControllerSol A B C K D N X ud 0 U ↔
      IsDynamicControllerSol A B K D N X ud U := by
  rw [isTrackingDynamicControllerSol_iff, isDynamicControllerSol_iff]
  simp [trackingControlLaw, and_comm]

/-- Steady-state unit DC gain theorem: if $A + B K$ is invertible, the closed-loop transfer
scalar $C (A + B K)^{-1} B$ is nonzero, and $X_{\mathrm{eq}} \in \mathbb{R}^n$ satisfies the
target closed-loop equilibrium equation
$(A + B K) X_{\mathrm{eq}} + B H r_{\mathrm{eq}} = 0$ under constant reference $r_{\mathrm{eq}}$,
then the steady-state tracked output equals the reference:
$C X_{\mathrm{eq}} = r_{\mathrm{eq}}$. -/
theorem steadyState_trackedOutput_eq_ref {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (X_eq : Fin n → ℝ) (r_eq : ℝ)
    (hDet : IsUnit (A + B * K).det)
    (hDC : (C * (A + B * K)⁻¹ * B) 0 0 ≠ 0)
    (hEq : (A + B * K) *ᵥ X_eq +
      (fun i ↦ B i 0 * (referenceGainH A B C K * r_eq)) = 0) :
    (C *ᵥ X_eq) 0 = r_eq := by
  let u_eq : Fin 1 → ℝ := fun _ ↦ referenceGainH A B C K * r_eq
  have hBu : (fun i ↦ B i 0 * (referenceGainH A B C K * r_eq)) = B *ᵥ u_eq := by
    ext i
    simp [u_eq, mulVec, dotProduct]
  have hABK : (A + B * K) *ᵥ X_eq = -(B *ᵥ u_eq) := by
    rw [hBu] at hEq
    exact eq_neg_of_add_eq_zero_left hEq
  have hX : X_eq = -((A + B * K)⁻¹ *ᵥ (B *ᵥ u_eq)) := by
    calc
      X_eq = ((A + B * K)⁻¹ * (A + B * K)) *ᵥ X_eq := by
        rw [nonsing_inv_mul _ hDet, one_mulVec]
      _ = (A + B * K)⁻¹ *ᵥ ((A + B * K) *ᵥ X_eq) := (mulVec_mulVec _ _ _).symm
      _ = -((A + B * K)⁻¹ *ᵥ (B *ᵥ u_eq)) := by rw [hABK, mulVec_neg]
  have hCX : C *ᵥ X_eq = -((C * (A + B * K)⁻¹ * B) *ᵥ u_eq) := by
    rw [hX, mulVec_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hCX]
  simp only [Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, u_eq,
    referenceGainH]
  have hCancel :
      -((C * (A + B * K)⁻¹ * B) 0 0 * (-((C * (A + B * K)⁻¹ * B) 0 0)⁻¹ * r_eq)) =
        ((C * (A + B * K)⁻¹ * B) 0 0 * ((C * (A + B * K)⁻¹ * B) 0 0)⁻¹) * r_eq := by
    ring
  rw [hCancel, mul_inv_cancel₀ hDC, one_mul]

/-! ### Closed-Form Inverse of the $N = 2$ FEM Mass Matrix -/

private theorem meshStep_eq (D : ℝ) (N : ℕ) :
    meshStep D N = D / ((N : ℝ) - 1) :=
  rfl

private theorem matrixEd_apply (D : ℝ) (N : ℕ) (i j : Fin N) :
    matrixEd D N i j =
      (meshStep D N / 6) *
        if i.val = j.val then
          if i.val = 0 ∨ i.val + 1 = N then 2 else 4
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
        else 0 :=
  rfl

private theorem matrixAd_apply (N : ℕ) (i j : Fin N) :
    matrixAd N i j =
      (1 / 2 : ℝ) *
        if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨ i.val = j.val + 1 then -1
        else if j.val = i.val + 1 then 1
        else 0 :=
  rfl

private theorem matrixBd_apply (N : ℕ) (i : Fin N) (k : Fin 1) :
    matrixBd N i k = if i.val + 1 = N then 1 else 0 :=
  rfl

private theorem gainK1_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (i : Fin 1) (j : Fin N) :
    gainK1 A B K D N i j =
      ∫ ζ in (0 : ℝ)..D,
        (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 * pwLinearBasis D N j ζ :=
  rfl

private theorem gainK2_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) :
    gainK2 A K D = K * NormedSpace.exp (D • A) :=
  rfl

private theorem tildeAd_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) :
    tildeAd A B K D N =
      (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * gainK1 A B K D N) :=
  rfl

private theorem tildeBd_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) :
    tildeBd A B K D N =
      (matrixEd D N)⁻¹ * (matrixBd N * gainK2 A K D) :=
  rfl

/-- Closed-form inverse of the $2 \times 2$ FEM mass matrix $E_d$ for any delay $D \neq 0$:
$$E_d^{-1} =
  \begin{bmatrix} \frac{4}{D} & -\frac{2}{D} \\ -\frac{2}{D} & \frac{4}{D} \end{bmatrix}.$$ -/
theorem matrixEd_two_inv {D : ℝ} (hD : D ≠ 0) :
    (matrixEd D 2)⁻¹ = Matrix.of ![![4 / D, -2 / D], ![-2 / D, 4 / D]] := by
  refine Matrix.inv_eq_left_inv ?_
  have hStep : meshStep D 2 = D := by
    rw [meshStep_eq]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, matrixEd_apply, hStep]
      field_simp
      ring

/-! ### Section V.A: Example 1 — Unstable First-Order System with Input Delay -/

/-- Open-loop state matrix $A = [1] \in \mathbb{R}^{1 \times 1}$ of Example 1. -/
@[expose] def example1A : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Input matrix $B = [1] \in \mathbb{R}^{1 \times 1}$ of Example 1. -/
@[expose] def example1B : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Output matrix $C = [1] \in \mathbb{R}^{1 \times 1}$ of Example 1. -/
@[expose] def example1C : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- State-feedback gain $K = [-2] \in \mathbb{R}^{1 \times 1}$ of Example 1 placing the target
closed-loop eigenvalue at $\lambda = -1$. -/
@[expose] def example1K : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -2

/-- Input delay $D = 1$ of Example 1. -/
@[expose] def example1D : ℝ := 1

/-- The open-loop plant matrix `example1A` of Example 1 is not Hurwitz stable (it has the
unstable eigenvalue $\lambda = 1 > 0$). -/
theorem example1_openLoop_not_isHurwitzStable : ¬example1A.IsHurwitzStable := by
  intro hH
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector example1A).1 hH
    (1 : ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) ?_ ?_
  · norm_num at hre
  · intro h0
    have h00 := congr_fun h0 0
    norm_num at h00
  · ext i
    fin_cases i
    simp [example1A, mulVec, dotProduct]

/-- The pair `(example1A, example1B)` of Example 1 is Kalman controllable. -/
theorem example1_isControllable : Matrix.IsControllable example1A example1B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hMem := Matrix.mulVec_mem_reachableSubmodule example1A example1B x
  have hEq : example1B *ᵥ x = x := by
    ext i
    fin_cases i
    simp [example1B, mulVec, dotProduct]
  rwa [hEq] at hMem

/-- The target closed-loop matrix of Example 1 equals $A + B K = [-1]$. -/
theorem example1_closedLoop_eq :
    example1A + example1B * example1K = Matrix.of fun _ _ ↦ -1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [example1A, example1B, example1K, Matrix.mul_apply]
  norm_num

/-- The target closed-loop matrix $A + B K = [-1]$ of Example 1 is Hurwitz stable. -/
theorem example1_closedLoop_isHurwitzStable :
    (example1A + example1B * example1K).IsHurwitzStable := by
  rw [example1_closedLoop_eq, Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hEig
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have hEq0 := congr_fun hEig 0
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, map_apply, of_apply, map_neg,
    map_one, neg_mul, one_mul, Pi.smul_apply, smul_eq_mul] at hEq0
  have hFactor : (z + 1) * v 0 = 0 := by
    linear_combination -hEq0
  rcases mul_eq_zero.mp hFactor with hz | h0
  · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hz_eq]
    norm_num
  · exact False.elim (hv0 h0)

/-- The feedforward reference gain of Example 1 is $H = 1$. -/
theorem example1_referenceGainH :
    referenceGainH example1A example1B example1C example1K = 1 := by
  unfold referenceGainH
  rw [example1_closedLoop_eq]
  have hInv : (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ))⁻¹ = Matrix.of fun _ _ ↦ -1 := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  rw [hInv]
  simp [example1B, example1C, Matrix.mul_apply]

/-- Matrix exponential of $s \cdot A$ for the $1 \times 1$ matrix $A = [1]$ of Example 1:
$\exp(s A) = [\exp(s)]$. -/
theorem exp_smul_example1A (s : ℝ) :
    NormedSpace.exp (s • example1A) = Matrix.of fun _ _ ↦ Real.exp s := by
  have hDiag : s • example1A = Matrix.diagonal (fun _ : Fin 1 ↦ s) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [example1A]
  rw [hDiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i
  fin_cases j
  simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- Exact symbolic evaluation of the state-feedback gain $K_2 = K e^{A D} = [-2 e]$ for
Example 1. -/
theorem example1_gainK2_eq :
    gainK2 example1A example1K example1D = Matrix.of fun _ _ ↦ -2 * Real.exp 1 := by
  rw [gainK2_eq]
  unfold example1D
  rw [exp_smul_example1A]
  ext i j
  fin_cases i
  fin_cases j
  simp [example1K, Matrix.mul_apply]

private theorem pwLinearBasis_apply (D : ℝ) (N : ℕ) (j : Fin N) (ζ : ℝ) :
    pwLinearBasis D N j ζ =
      let h := meshStep D N
      if j.val = 0 then
        if ζ ∈ Set.Icc 0 h then -(1 / h) * (ζ - h) else 0
      else if j.val + 1 = N then
        if ζ ∈ Set.Icc (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) then
          (1 / h) * (ζ - ((N : ℝ) - 2) * h)
        else 0
      else
        if ζ ∈ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) then
          (1 / h) * (ζ - ((j.val : ℝ) - 1) * h)
        else if ζ ∈ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) then
          -(1 / h) * (ζ - ((j.val : ℝ) + 1) * h)
        else 0 :=
  rfl

/-- Exact symbolic evaluation of the $N = 2$ dynamic feedback gain $K_1 = [-2,\ 4 - 2 e]$ for
Example 1. -/
theorem example1_gainK1_eq :
    gainK1 example1A example1B example1K example1D 2 0 0 = -2 ∧
      gainK1 example1A example1B example1K example1D 2 0 1 = 4 - 2 * Real.exp 1 := by
  have hStep : meshStep example1D 2 = 1 := by
    rw [meshStep_eq, example1D]
    norm_num
  have hKernel : ∀ ζ : ℝ,
      (example1K * NormedSpace.exp ((example1D - ζ) • example1A) * example1B) 0 0 =
        -2 * Real.exp (1 - ζ) := by
    intro ζ
    unfold example1D
    rw [exp_smul_example1A]
    simp [example1K, example1B, Matrix.mul_apply]
  constructor
  · rw [gainK1_apply]
    have hCongr :
        (∫ ζ in (0 : ℝ)..example1D,
          (example1K * NormedSpace.exp ((example1D - ζ) • example1A) * example1B) 0 0 *
            pwLinearBasis example1D 2 0 ζ) =
          ∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * (1 - ζ) := by
      rw [show (∫ ζ in (0 : ℝ)..example1D,
            (example1K * NormedSpace.exp ((example1D - ζ) • example1A) * example1B) 0 0 *
              pwLinearBasis example1D 2 0 ζ) =
          ∫ ζ in (0 : ℝ)..example1D, -2 * Real.exp (1 - ζ) * pwLinearBasis example1D 2 0 ζ from
        intervalIntegral.integral_congr fun ζ _ ↦ by rw [hKernel ζ]]
      change (∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * pwLinearBasis example1D 2 0 ζ) =
        ∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * (1 - ζ)
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hζ
      rw [pwLinearBasis_apply]
      dsimp
      rw [hStep]
      split_ifs
      · ring
      · contradiction
    rw [hCongr]
    let F0 : ℝ → ℝ := fun ζ ↦ (-2 * ζ) * Real.exp (1 - ζ)
    have hDeriv0 : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F0 (-2 * Real.exp (1 - ζ) * (1 - ζ)) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2 * 1) ζ :=
        (hasDerivAt_id ζ).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (1 - y)) (Real.exp (1 - ζ) * -1) ζ :=
        ((hasDerivAt_id ζ).const_sub (1 : ℝ)).exp
      exact (h1.mul h2).congr_deriv (by ring)
    have hInt0 : IntervalIntegrable
        (fun ζ ↦ -2 * Real.exp (1 - ζ) * (1 - ζ)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by continuity) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv0 hInt0]
    simp [F0]
  · rw [gainK1_apply]
    have hCongr :
        (∫ ζ in (0 : ℝ)..example1D,
          (example1K * NormedSpace.exp ((example1D - ζ) • example1A) * example1B) 0 0 *
            pwLinearBasis example1D 2 1 ζ) =
          ∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * ζ := by
      rw [show (∫ ζ in (0 : ℝ)..example1D,
            (example1K * NormedSpace.exp ((example1D - ζ) • example1A) * example1B) 0 0 *
              pwLinearBasis example1D 2 1 ζ) =
          ∫ ζ in (0 : ℝ)..example1D, -2 * Real.exp (1 - ζ) * pwLinearBasis example1D 2 1 ζ from
        intervalIntegral.integral_congr fun ζ _ ↦ by rw [hKernel ζ]]
      change (∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * pwLinearBasis example1D 2 1 ζ) =
        ∫ ζ in (0 : ℝ)..1, -2 * Real.exp (1 - ζ) * ζ
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hζ
      rw [pwLinearBasis_apply]
      dsimp
      rw [hStep]
      have hIn : ζ ∈ Set.Icc (((2 : ℝ) - 2) * 1) (((2 : ℝ) - 1) * 1) := by
        refine ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      split_ifs
      · ring
      · contradiction
    rw [hCongr]
    let F1 : ℝ → ℝ := fun ζ ↦ (2 * (1 + ζ)) * Real.exp (1 - ζ)
    have hDeriv1 : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F1 (-2 * Real.exp (1 - ζ) * ζ) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y)) (2 * 1) ζ :=
        ((hasDerivAt_id ζ).const_add (1 : ℝ)).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (1 - y)) (Real.exp (1 - ζ) * -1) ζ :=
        ((hasDerivAt_id ζ).const_sub (1 : ℝ)).exp
      exact (h1.mul h2).congr_deriv (by ring)
    have hInt1 : IntervalIntegrable
        (fun ζ ↦ -2 * Real.exp (1 - ζ) * ζ) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by continuity) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv1 hInt1]
    dsimp [F1]
    norm_num

/-- Exact inverse of the $N = 2$ FEM mass matrix $E_d$ for Example 1 ($D = 1$):
$$E_d^{-1} = \begin{bmatrix} 4 & -2 \\ -2 & 4 \end{bmatrix}.$$ -/
theorem example1_matrixEd_inv_eq :
    (matrixEd example1D 2)⁻¹ = Matrix.of ![![4, -2], ![-2, 4]] := by
  rw [matrixEd_two_inv (by unfold example1D; norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1D]

/-- Exact symbolic evaluation of the $N = 2$ dynamic controller drift matrix $\tilde{A}_d$ for
Example 1:
$$\tilde{A}_d = \begin{bmatrix} 3 & 4 e - 5 \\ -9 & 13 - 8 e \end{bmatrix}.$$ -/
theorem example1_tildeAd_eq :
    tildeAd example1A example1B example1K example1D 2 0 0 = 3 ∧
      tildeAd example1A example1B example1K example1D 2 0 1 = 4 * Real.exp 1 - 5 ∧
      tildeAd example1A example1B example1K example1D 2 1 0 = -9 ∧
      tildeAd example1A example1B example1K example1D 2 1 1 = 13 - 8 * Real.exp 1 := by
  obtain ⟨hK10, hK11⟩ := example1_gainK1_eq
  rw [tildeAd_eq, example1_matrixEd_inv_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, matrixAd_apply, matrixBd_apply, hK10, hK11]
      ring

/-- Exact symbolic evaluation of the $N = 2$ dynamic controller input matrix $\tilde{B}_d$ for
Example 1:
$$\tilde{B}_d = \begin{bmatrix} 4 e \\ -8 e \end{bmatrix}.$$ -/
theorem example1_tildeBd_eq :
    tildeBd example1A example1B example1K example1D 2 0 0 = 4 * Real.exp 1 ∧
      tildeBd example1A example1B example1K example1D 2 1 0 = -8 * Real.exp 1 := by
  rw [tildeBd_eq, example1_matrixEd_inv_eq, example1_gainK2_eq]
  constructor <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, matrixBd_apply]
      ring

/-- Four-decimal-place numerical agreement between the exact symbolic $N = 2$ controller matrices
of Example 1 and the decimal values reported in the paper:
$K_1 \approx [-2.0000,\ -1.4366]$, $K_2 \approx -5.4366$,
$\tilde{A}_d \approx \begin{bmatrix} 3.0000 & 5.8731 \\ -9.0000 & -8.7463 \end{bmatrix}$, and
$\tilde{B}_d \approx \begin{bmatrix} 10.8731 \\ -21.7463 \end{bmatrix}$ to within $10^{-4}$. -/
theorem example1_numerical_bounds :
    |gainK1 example1A example1B example1K example1D 2 0 1 - (-1.4366)| < 1 / 10000 ∧
      |gainK2 example1A example1K example1D 0 0 - (-5.4366)| < 1 / 10000 ∧
      |tildeAd example1A example1B example1K example1D 2 0 1 - 5.8731| < 1 / 10000 ∧
      |tildeAd example1A example1B example1K example1D 2 1 1 - (-8.7463)| < 1 / 10000 ∧
      |tildeBd example1A example1B example1K example1D 2 0 0 - 10.8731| < 1 / 10000 ∧
      |tildeBd example1A example1B example1K example1D 2 1 0 - (-21.7463)| < 1 / 10000 := by
  have hK11 := example1_gainK1_eq.2
  have hK2 : gainK2 example1A example1K example1D 0 0 = -2 * Real.exp 1 := by
    rw [example1_gainK2_eq]
    rfl
  obtain ⟨_, hAd01, _, hAd11⟩ := example1_tildeAd_eq
  obtain ⟨hBd00, hBd10⟩ := example1_tildeBd_eq
  have hGt := Real.exp_one_gt_d9
  have hLt := Real.exp_one_lt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK11, abs_lt]; constructor <;> linarith
  · rw [hK2, abs_lt]; constructor <;> linarith
  · rw [hAd01, abs_lt]; constructor <;> linarith
  · rw [hAd11, abs_lt]; constructor <;> linarith
  · rw [hBd00, abs_lt]; constructor <;> linarith
  · rw [hBd10, abs_lt]; constructor <;> linarith

/-- During the initial delay interval $t \in [0, D]$ ($D = 1$) with zero initial input history
$u(0, t) = 0$ and positive initial state $X_0 > 0$, the plant state $X(t) = X_0 e^t$ of Example 1
satisfies the open-loop dynamics $\dot{X}(t) = A X(t)$ and diverges strictly to
$X(D) = X_0 e > X_0$ before the delayed control action reaches the plant at $t = D$. -/
theorem example1_openLoop_divergence_on_delay (X0 : ℝ) (hX0 : 0 < X0) :
    let X : ℝ → Fin 1 → ℝ := fun t _ ↦ X0 * Real.exp t
    (∀ t ∈ Set.Icc 0 example1D, ∀ i : Fin 1,
      HasDerivAt (fun s ↦ X s i) ((example1A *ᵥ X t) i) t) ∧
      X 0 0 = X0 ∧ X0 < X example1D 0 := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro t _ i
    fin_cases i
    have hDeriv : HasDerivAt (fun s ↦ X0 * Real.exp s) (X0 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul X0
    convert hDeriv using 1
    simp [X, example1A, mulVec, dotProduct]
  · simp [X]
  · dsimp [X, example1D]
    have hExp : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith

/-! ### Section V.B: Example 2 — Unstable 3rd-Order System with Input Delay -/

/-- Open-loop state matrix
$$A = \begin{bmatrix} 2 & 0 & 1 \\ 1 & -2 & -2 \\ 0 & 1 & -1 \end{bmatrix}
  \in \mathbb{R}^{3 \times 3}$$
of Example 2 (from Krstic 2008, Section 4). -/
@[expose] def example2A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 1], ![1, -2, -2], ![0, 1, -1]]

/-- Input matrix $B = \begin{bmatrix} 0 & 0 & 1 \end{bmatrix}^\top \in \mathbb{R}^{3 \times 1}$ of
Example 2. -/
@[expose] def example2B : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![1]]

/-- Output matrix $C = \begin{bmatrix} 1 & 0 & 0 \end{bmatrix} \in \mathbb{R}^{1 \times 3}$ of
Example 2. -/
@[expose] def example2C : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0]]

/-- Input delay $D = 0.5 = 1 / 2$ of Example 2. -/
@[expose] noncomputable def example2D : ℝ := 1 / 2

/-- The open-loop plant matrix `example2A` of Example 2 has strictly positive determinant
$\det(A) = 9 > 0$, confirming open-loop instability in dimension $n = 3$. -/
theorem example2A_det : example2A.det = 9 ∧ 0 < example2A.det := by
  have hDet : example2A.det = 9 := by
    rw [Matrix.det_fin_three]
    simp [example2A]
    norm_num
  refine ⟨hDet, ?_⟩
  rw [hDet]
  norm_num

/-- The pair `(example2A, example2B)` of Example 2 is Kalman controllable: the controllability
columns $B = [0, 0, 1]^\top$, $A B = [1, -2, -1]^\top$, and $A^2 B = [1, 7, -1]^\top$ span
$\mathbb{R}^3$ (with determinant $-9 \neq 0$). -/
theorem example2_isControllable : Matrix.IsControllable example2A example2B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let c0 : ℝ := x 0 + x 2
  let c1 : ℝ := (7 * x 0 - x 1) / 9
  let c2 : ℝ := (2 * x 0 + x 1) / 9
  have hMem :
      (example2A ^ 0 * example2B) *ᵥ (fun _ ↦ c0) +
        (example2A ^ 1 * example2B) *ᵥ (fun _ ↦ c1) +
        (example2A ^ 2 * example2B) *ᵥ (fun _ ↦ c2) ∈
          Matrix.reachableSubmodule example2A example2B :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule example2A example2B 0 _)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule example2A example2B 1 _))
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule example2A example2B 2 _)
  have hEq :
      (example2A ^ 0 * example2B) *ᵥ (fun _ ↦ c0) +
        (example2A ^ 1 * example2B) *ᵥ (fun _ ↦ c1) +
        (example2A ^ 2 * example2B) *ᵥ (fun _ ↦ c2) = x := by
    rw [pow_zero, pow_one, sq]
    ext i
    fin_cases i <;>
      · simp [dotProduct, example2A, example2B, c0, c1, c2]
        ring
  rwa [hEq] at hMem

/-- Exact inverse of the $N = 2$ FEM mass matrix $E_d$ for Example 2 ($D = 1 / 2$):
$$E_d^{-1} = \begin{bmatrix} 8 & -4 \\ -4 & 8 \end{bmatrix}.$$ -/
theorem example2_matrixEd_inv_eq :
    (matrixEd example2D 2)⁻¹ = Matrix.of ![![8, -4], ![-4, 8]] := by
  rw [matrixEd_two_inv (by unfold example2D; norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [example2D]
      norm_num

/-- For Example 2 with $N = 2$ and any state-feedback gain $K \in \mathbb{R}^{1 \times 3}$, the
first row of $\tilde{B}_d = E_d^{-1} B_d K_2$ satisfies $(\tilde{B}_d)_{0, j} = -4 (K_2)_{0, j}$
and the second row satisfies $(\tilde{B}_d)_{1, j} = 8 (K_2)_{0, j} = -2 (\tilde{B}_d)_{0, j}$. -/
theorem example2_tildeBd_row_relation (K : Matrix (Fin 1) (Fin 3) ℝ) (j : Fin 3) :
    tildeBd example2A example2B K example2D 2 0 j =
      -4 * gainK2 example2A K example2D 0 j ∧
    tildeBd example2A example2B K example2D 2 1 j =
      -2 * tildeBd example2A example2B K example2D 2 0 j := by
  rw [tildeBd_eq, example2_matrixEd_inv_eq]
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, matrixBd_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, matrixBd_apply]
    ring

/-- The 4-decimal LQR-based dynamic feedback gain $K_1 \in \mathbb{R}^{1 \times 2}$ reported for
Example 2 ($D = 0.5, N = 2$). -/
@[expose] noncomputable def example2ReportedK1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-2.4026, -1.6969]]

/-- The 4-decimal LQR-based state-feedback gain $K_2 \in \mathbb{R}^{1 \times 3}$ reported for
Example 2 ($D = 0.5, N = 2$). -/
@[expose] noncomputable def example2ReportedK2 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![-47.0112, -3.1933, -13.2171]]

/-- The 4-decimal feedforward reference gain $H = 5.6125$ reported for Example 2. -/
@[expose] noncomputable def example2ReportedH : ℝ := 5.6125

/-- The 4-decimal controller internal state matrix $\tilde{A}_d \in \mathbb{R}^{2 \times 2}$
reported for Example 2 ($D = 0.5, N = 2$). -/
@[expose] noncomputable def example2ReportedTildeAd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![7.6103, 12.7876], ![-21.2206, -19.5753]]

/-- The 4-decimal controller plant-coupling matrix $\tilde{B}_d \in \mathbb{R}^{2 \times 3}$
reported for Example 2 ($D = 0.5, N = 2$). -/
@[expose] noncomputable def example2ReportedTildeBd : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![188.0448, 12.7732, 52.8685], ![-376.0896, -25.5463, -105.7369]]

/-- Consistency of the reported 4-decimal matrices $\tilde{A}_d$ and $\tilde{B}_d$ in Example 2
with the structural formulas $\tilde{A}_d = E_d^{-1}(A_d + B_d K_1)$ and
$\tilde{B}_d = E_d^{-1} B_d K_2$ to within rounding tolerance $10^{-3}$. -/
theorem example2_reported_matrices_consistency :
    (∀ i j : Fin 2,
      |example2ReportedTildeAd i j -
        ((matrixEd example2D 2)⁻¹ * (matrixAd 2 + matrixBd 2 * example2ReportedK1)) i j| <
          1 / 1000) ∧
    (∀ (i : Fin 2) (j : Fin 3),
      |example2ReportedTildeBd i j -
        ((matrixEd example2D 2)⁻¹ * (matrixBd 2 * example2ReportedK2)) i j| <
          1 / 1000) := by
  rw [example2_matrixEd_inv_eq]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [example2ReportedTildeAd, example2ReportedK1, Matrix.mul_apply,
          Fin.sum_univ_two, matrixAd_apply, matrixBd_apply]
        norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · simp [example2ReportedTildeBd, example2ReportedK2, Matrix.mul_apply,
          Fin.sum_univ_two, matrixBd_apply]
        norm_num

/-- Unique positive-definite stabilizing CARE solution existence for Example 2 (`Q = I₃`, `R = 1`).
-/
theorem example2_lqr_care_unique :
    (∃! P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef ∧
      Matrix.IsContinuousARE example2A example2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P) ∧
      ∀ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef →
        Matrix.IsContinuousARE example2A example2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P →
        Matrix.IsStabilizingCARE example2A example2B 1 ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) P :=
  ex2_care_existsUnique

/-- The LQR feedback gain `example2K = -Matrix.careGain example2B 1 example2CARESol` solves the
continuous-time algebraic Riccati equation with `Q = I₃, R = 1` and stabilizes `example2A`. -/
theorem example2_lqr_gain_stabilizing :
    Matrix.IsContinuousARE example2A example2B 1 1 example2CARESol ∧
      Matrix.IsStabilizingCARE example2A example2B 1 1 example2CARESol ∧
      (example2A + example2B * example2K).IsHurwitzStable :=
  ⟨example2CARESol_isContinuousARE, example2CARESol_isStabilizingCARE,
    example2_closedLoop_isHurwitzStable⟩

private theorem example2A_eq_ex2A : example2A = ex2A := rfl
private theorem example2B_eq_ex2B : example2B = ex2B := rfl
private theorem example2C_eq_ex2C : example2C = ex2C := rfl
private theorem example2D_eq_ex2D : example2D = ex2D := rfl

/-- Entrywise certification (< 10⁻⁴) of the true CARE-derived `N = 2` dynamic controller matrices
and feedforward gain against the 4-decimal values `(42)–(45)` reported in Section V.B. -/
theorem example2_reported_matrices_certified :
    (∀ j : Fin 2,
      |gainK1 example2A example2B example2K example2D 2 0 j - example2ReportedK1 0 j| <
        1 / 10000) ∧
    (∀ b : Fin 3,
      |gainK2 example2A example2K example2D 0 b - example2ReportedK2 0 b| < 1 / 10000) ∧
    |referenceGainH example2A example2B example2C example2K - example2ReportedH| < 1 / 10000 ∧
    (∀ i j : Fin 2,
      |tildeAd example2A example2B example2K example2D 2 i j - example2ReportedTildeAd i j| <
        1 / 10000) ∧
    (∀ (i : Fin 2) (j : Fin 3),
      |tildeBd example2A example2B example2K example2D 2 i j - example2ReportedTildeBd i j| <
        1 / 10000) := by
  rw [example2A_eq_ex2A, example2B_eq_ex2B, example2C_eq_ex2C, example2D_eq_ex2D]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simpa [example2ReportedK1] using ex2_N2_gainK1_reported_abs_lt.1
    · simpa [example2ReportedK1] using ex2_N2_gainK1_reported_abs_lt.2
  · intro b
    fin_cases b
    · simpa [example2ReportedK2] using ex2_N2_gainK2_reported_abs_lt.1
    · simpa [example2ReportedK2] using ex2_N2_gainK2_reported_abs_lt.2.1
    · simpa [example2ReportedK2] using ex2_N2_gainK2_reported_abs_lt.2.2
  · rw [referenceGainH_def]
    exact ex2_dcGainInv_reported_abs_lt
  · intro i j
    exact ex2_N2_tildeAd_reported_abs_lt i j
  · intro i j
    exact ex2_N2_tildeBd_reported_abs_lt i j

/-! ### Section V.C: Example 3 — Unstable Continuous Stirred Tank Reactor (CSTR) -/

/-- Open-loop state matrix
$$A = \begin{bmatrix}
  -9.3310 & -4.2220 & 2.1521 \\
  4.0000 & 0 & 0 \\
  0 & 4.0000 & 0
\end{bmatrix} \in \mathbb{R}^{3 \times 3}$$
of the unstable CSTR in Example 3 (from Marquez-Rubio et al. 2024, Section 5.1). -/
@[expose] noncomputable def example3A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-9.3310, -4.2220, 2.1521], ![4, 0, 0], ![0, 4, 0]]

/-- Input matrix $B = \begin{bmatrix} 0.0625 & 0 & 0 \end{bmatrix}^\top \in \mathbb{R}^{3 \times 1}$
of Example 3. -/
@[expose] noncomputable def example3B : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![0.0625], ![0], ![0]]

/-- Output matrix $C = \begin{bmatrix} 0 & 0 & 0.0646 \end{bmatrix} \in \mathbb{R}^{1 \times 3}$
of Example 3. -/
@[expose] noncomputable def example3C : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0.0646]]

/-- Input delay $\tau = D = 1.65$ of Example 3. -/
@[expose] noncomputable def example3D : ℝ := 1.65

/-- Exact pole-placement state-feedback gain
$$K = \begin{bmatrix} 101.296 & 54.552 & -36.9336 \end{bmatrix} \in \mathbb{R}^{1 \times 3}$$
for Example 3 placing the eigenvalues of $A + B K$ at $\lambda = \{-0.5 + i,\ -0.5 - i,\ -2\}$. -/
@[expose] noncomputable def example3K : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![101.296, 54.552, -36.9336]]

/-- The open-loop CSTR matrix `example3A` has determinant $\det(A) = 34.4336 > 0$, confirming
open-loop instability in dimension $n = 3$. -/
theorem example3A_det_pos : example3A.det = 34.4336 ∧ 0 < example3A.det := by
  have hDet : example3A.det = 34.4336 := by
    rw [Matrix.det_fin_three]
    simp [example3A]
    norm_num
  refine ⟨hDet, ?_⟩
  rw [hDet]
  norm_num

/-- The CSTR pair `(example3A, example3B)` of Example 3 is Kalman controllable: since
$B = [1/16, 0, 0]^\top$ and the subdiagonal of $A$ has entries $A_{1, 0} = A_{2, 1} = 4$, the
controllability vectors $B, A B, A^2 B$ form an upper-left triangular basis of $\mathbb{R}^3$. -/
theorem example3_isControllable : Matrix.IsControllable example3A example3B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let c2 : ℝ := x 2
  let c1 : ℝ := 4 * x 1 + 9.3310 * x 2
  let c0 : ℝ := 16 * x 0 + 37.324 * x 1 + 4 * 4.2220 * x 2
  have hMem :
      (example3A ^ 0 * example3B) *ᵥ (fun _ ↦ c0) +
        (example3A ^ 1 * example3B) *ᵥ (fun _ ↦ c1) +
        (example3A ^ 2 * example3B) *ᵥ (fun _ ↦ c2) ∈
          Matrix.reachableSubmodule example3A example3B :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule example3A example3B 0 _)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule example3A example3B 1 _))
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule example3A example3B 2 _)
  have hEq :
      (example3A ^ 0 * example3B) *ᵥ (fun _ ↦ c0) +
        (example3A ^ 1 * example3B) *ᵥ (fun _ ↦ c1) +
        (example3A ^ 2 * example3B) *ᵥ (fun _ ↦ c2) = x := by
    rw [pow_zero, pow_one, sq]
    ext i
    fin_cases i <;>
      · simp [dotProduct, example3A, example3B, c0, c1, c2]
        ring
  rwa [hEq] at hMem

/-- Under the pole-placement gain `example3K`, the closed-loop CSTR state matrix equals the
companion-form matrix
$$A + B K = \begin{bmatrix} -3 & -13/16 & -5/32 \\ 4 & 0 & 0 \\ 0 & 4 & 0 \end{bmatrix}.$$ -/
theorem example3_closedLoop_eq :
    example3A + example3B * example3K =
      Matrix.of ![![-3, -3.25 / 4, -2.5 / 16], ![4, 0, 0], ![0, 4, 0]] := by
  ext i j
  (fin_cases i <;> fin_cases j <;> simp [example3A, example3B, example3K]) <;> norm_num

/-- Exact characteristic determinant factorization for the closed-loop CSTR matrix
$A + B K$ of Example 3:
$$\det\bigl(s I - (A + B K)\bigr) = (s + 2)\bigl((s + 0.5)^2 + 1\bigr)
  = (s - (-0.5 + i))(s - (-0.5 - i))(s + 2),$$
so its complex eigenvalues are precisely $\{-0.5 + i,\ -0.5 - i,\ -2\}$. -/
theorem example3_closedLoop_charpoly_roots (s : ℂ) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (example3A + example3B * example3K).map (algebraMap ℝ ℂ)).det = 0 ↔
      s = -0.5 + Complex.I ∨ s = -0.5 - Complex.I ∨ s = -2 := by
  have hDet :
      (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (example3A + example3B * example3K).map (algebraMap ℝ ℂ)).det =
        (s - (-0.5 + Complex.I)) * (s - (-0.5 - Complex.I)) * (s + 2) := by
    rw [example3_closedLoop_eq, Matrix.det_fin_three]
    simp
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (s + 2) * hI2
  rw [hDet, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg,
    or_assoc]

/-- The closed-loop CSTR matrix $A + B K$ of Example 3 is Hurwitz stable, with all eigenvalues
having strictly negative real parts ($-0.5 < 0$ and $-2 < 0$). -/
theorem example3_closedLoop_isHurwitzStable :
    (example3A + example3B * example3K).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hEval :
      Polynomial.aeval z (example3A + example3B * example3K).charpoly =
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (example3A + example3B * example3K).map (algebraMap ℝ ℂ)).det := by
    have haeval :
        Polynomial.aeval z (example3A + example3B * example3K).charpoly =
          ((example3A + example3B * example3K).map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hEval, example3_closedLoop_charpoly_roots] at hz
  rcases hz with rfl | rfl | rfl <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.I_re]

/-- Exact inverse of the closed-loop CSTR matrix $A + B K$ and evaluation of the feedforward
reference gain $H = 2.5 / 0.0646 = 1250 / 323 \approx 3.86997$ for Example 3. -/
theorem example3_referenceGainH :
    referenceGainH example3A example3B example3C example3K = 2.5 / 0.0646 := by
  unfold referenceGainH
  rw [example3_closedLoop_eq]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-3, -3.25 / 4, -2.5 / 16], ![4, 0, 0], ![0, 4, 0]]
  let Minv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1 / 4, 0], ![0, 0, 1 / 4], ![-16 / 2.5, -12 / 2.5, -3.25 / 2.5]]
  have hInv : M⁻¹ = Minv := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]) <;>
      norm_num
  change -((example3C * M⁻¹ * example3B) 0 0)⁻¹ = 2.5 / 0.0646
  rw [hInv]
  simp [Minv, example3B, example3C, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-! ### Table I: Required Legendre Hierarchy Order $l$ for the LMI Stability Test -/

/-- The required Legendre polynomial hierarchy order $l$ reported in Table I for Example 1 at
discretization orders $N \in \{2, 3, 10\}$. -/
@[expose] def table1Example1Order : ℕ → Option ℕ
  | 2 => some 4
  | 3 => some 4
  | 10 => some 7
  | _ => none

/-- The required Legendre polynomial hierarchy order $l$ reported in Table I for Example 2 at
discretization orders $N \in \{2, 3, 4\}$. -/
@[expose] def table1Example2Order : ℕ → Option ℕ
  | 2 => some 5
  | 3 => some 6
  | 4 => some 5
  | _ => none

/-- The required Legendre polynomial hierarchy order $l$ reported in Table I for Example 3 at
discretization orders $N \in \{4, 5, 6\}$. -/
@[expose] def table1Example3Order : ℕ → Option ℕ
  | 4 => some 5
  | 5 => some 5
  | 6 => some 7
  | _ => none

/-- Exact values and uniform bounds ($4 \le l \le 7$) for the required Legendre polynomial
hierarchy orders $l$ across all nine benchmark configurations in Table I. -/
theorem table1_hierarchy_order_bounds :
    table1Example1Order 2 = some 4 ∧
      table1Example1Order 3 = some 4 ∧
      table1Example1Order 10 = some 7 ∧
      table1Example2Order 2 = some 5 ∧
      table1Example2Order 3 = some 6 ∧
      table1Example2Order 4 = some 5 ∧
      table1Example3Order 4 = some 5 ∧
      table1Example3Order 5 = some 5 ∧
      table1Example3Order 6 = some 7 ∧
      (∀ N l, table1Example1Order N = some l → 4 ≤ l ∧ l ≤ 7) ∧
      (∀ N l, table1Example2Order N = some l → 5 ≤ l ∧ l ≤ 6) ∧
      (∀ N l, table1Example3Order N = some l → 5 ≤ l ∧ l ≤ 7) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro N l h
    unfold table1Example1Order at h
    split at h <;> simp_all <;> omega
  · intro N l h
    unfold table1Example2Order at h
    split at h <;> simp_all <;> omega
  · intro N l h
    unfold table1Example3Order at h
    split at h <;> simp_all <;> omega

private theorem ex1A_apply (i j : Fin 1) : ex1A i j = 1 := by
  fin_cases i; fin_cases j; rfl

private theorem ex1B_apply (i j : Fin 1) : ex1B i j = 1 := by
  fin_cases i; fin_cases j; rfl

private theorem ex1K_apply (i j : Fin 1) : ex1K i j = -2 := by
  fin_cases i; fin_cases j; rfl

private theorem example1A_eq_ex1A : example1A = ex1A := by
  ext i j; rw [ex1A_apply]; rfl

private theorem example1B_eq_ex1B : example1B = ex1B := by
  ext i j; rw [ex1B_apply]; rfl

private theorem example1K_eq_ex1K : example1K = ex1K := by
  ext i j; rw [ex1K_apply]; rfl

private theorem example1D_eq_ex1D : example1D = ex1D := rfl

/-- Certified closed-loop LMI feasibility for every Table I configuration of Example 1
(`(N = 2, l = 4)`, `(N = 3, l = 4)`, `(N = 10, l = 7)`). -/
theorem table1_example1_lmi_feasible :
    ∀ N l, table1Example1Order N = some l →
      ∃ P : Matrix (AugIdx 1 N l) (AugIdx 1 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example1A example1B example1K example1D N l P α).PosDef := by
  intro N l h
  rw [example1A_eq_ex1A, example1B_eq_ex1B, example1K_eq_ex1K, example1D_eq_ex1D]
  unfold table1Example1Order at h
  split at h
  · cases h; exact table1_ex1_N2_l4_feasible
  · cases h; exact table1_ex1_N3_l4_feasible
  · cases h; exact table1_ex1_N10_l7_feasible
  · cases h

/-- Certified closed-loop LMI feasibility for every Table I configuration of Example 2
(`(N = 2, l = 5)`, `(N = 3, l = 6)`, `(N = 4, l = 5)`) with the CARE-derived LQR gain `example2K`.
-/
theorem table1_example2_lmi_feasible :
    ∀ N l, table1Example2Order N = some l →
      ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example2A example2B example2K example2D N l P α).PosDef := by
  intro N l h
  unfold table1Example2Order at h
  split at h
  · cases h; exact table1_ex2_N2_l5_feasible
  · cases h; exact table1_ex2_N3_l6_feasible
  · cases h; exact table1_ex2_N4_l5_feasible
  · cases h

/-- Certified closed-loop LMI feasibility for every Table I configuration of Example 3
(`(N = 4, l = 5)`, `(N = 5, l = 5)`, `(N = 6, l = 7)`). -/
theorem table1_example3_lmi_feasible :
    ∀ N l, table1Example3Order N = some l →
      ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example3A example3B example3K example3D N l P α).PosDef := by
  intro N l h
  unfold table1Example3Order at h
  split at h
  · cases h; exact table1_ex3_N4_l5_feasible
  · cases h; exact table1_ex3_N5_l5_feasible
  · cases h; exact table1_ex3_N6_l7_feasible
  · cases h

/-- Combined closed-loop LMI stability feasibility certificate across all nine configurations of
Table I (Examples 1–3). -/
theorem table1_lmi_feasible_all :
    (∀ N l, table1Example1Order N = some l →
      ∃ P : Matrix (AugIdx 1 N l) (AugIdx 1 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example1A example1B example1K example1D N l P α).PosDef) ∧
    (∀ N l, table1Example2Order N = some l →
      ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example2A example2B example2K example2D N l P α).PosDef) ∧
    (∀ N l, table1Example3Order N = some l →
      ∃ P : Matrix (AugIdx 3 N l) (AugIdx 3 N l) ℝ, ∃ α : ℝ,
        P.PosDef ∧ 0 < α ∧
          (-matrixLambda example3A example3B example3K example3D N l P α).PosDef) :=
  ⟨table1_example1_lmi_feasible, table1_example2_lmi_feasible, table1_example3_lmi_feasible⟩

end Papers.arxiv_2512_02579
