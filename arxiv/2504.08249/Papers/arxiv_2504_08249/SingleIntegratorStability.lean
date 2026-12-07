module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.SingleIntegratorScenario
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Scenario 1 Stability Analysis: Closed-Loop Jacobians, Saddle Equilibria, and Lyapunov Stability

Formalization in Lean under standard Lean axioms of the closed-loop Fréchet derivatives (Jacobians
$J_{h_1, \alpha}(x_{\mathrm{unde}}^*)$), spectral stability and hyperbolic saddle-point structure,
and nonlinear local exponential and asymptotic Lyapunov stability of the undesirable equilibria in
Section 4 (`Numerical Experiments`, Scenario 1) of Ajeyemi, Jafarpour, and Dall'Anese, *Neural
Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe
Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Closed-loop vector field and active smooth neighborhood**: `scen1ClosedLoopField`,
  `scen1ActiveSet`, `scen1ActiveField`, `scen1ActiveSet_isOpen`, `scen1EqRight_mem_activeSet`,
  `scen1EqUpper_mem_activeSet`, `scen1EqLower_mem_activeSet`,
  `scen1ClosedLoopField_eq_rational_of_mem`, `scen1ClosedLoopField_eq_activeField_of_mem`,
  `scen1ClosedLoopField_fderiv_eq_activeField`.
- **Jacobian, eigenvalues `(-1, -2)`, and nonlinear stability at `scen1EqRight = ![3, 0]`**:
  `scen1_fderiv_eqRight`, `scen1_fderiv_eqRight_eigvec0`, `scen1_fderiv_eqRight_eigvec1`,
  `scen1_jacobian_toMatrix_det_eqRight`, `scen1_jacobian_det_eqRight`,
  `scen1_jacobian_trace_eqRight`, `scen1EqRight_isExpStableOn`, `scen1EqRight_isAsympStableOn`.
- **Jacobians and hyperbolic saddle structure at `scen1EqUpper` and `scen1EqLower`
  (`![5 / 2, ±√3 / 2]`)**: `scen1_fderiv_eqHalf`, `scen1_fderiv_eqUpper`, `scen1_fderiv_eqLower`,
  `scen1_eqHalf_saddle`, `scen1EqUpper_saddle`, `scen1EqLower_saddle`,
  `scen1_jacobian_trace_eqUpper`, `scen1_jacobian_trace_eqLower`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 4 (Numerical
  Experiments, Scenario 1, line 332):
  - Evaluation of the closed-loop Jacobian $J_{h_1, \alpha}(x_{\mathrm{unde}}^*)$ at the three
    undesirable equilibria $x_{\mathrm{unde}}^* \in \{[3, 0]^\top,
    (\frac{5}{2}, \pm \frac{\sqrt{3}}{2})^\top\}$: `scen1_fderiv_eqRight`,
    `scen1_fderiv_eqUpper`, `scen1_fderiv_eqLower`.
  - Local exponential and asymptotic stability of $[3, 0]^\top$ (eigenvalues $-1, -2$ and exact
    nonlinear quadratic Lyapunov proof): `scen1_fderiv_eqRight_eigvec0`,
    `scen1_fderiv_eqRight_eigvec1`, `scen1EqRight_isExpStableOn`, `scen1EqRight_isAsympStableOn`.
  - Hyperbolic saddle-point structure of $(\frac{5}{2}, \pm \frac{\sqrt{3}}{2})^\top$ (eigenvalues
    $3 > 0$ and $-1 < 0$, determinant $-3 < 0$): `scen1EqUpper_saddle`, `scen1EqLower_saddle`.

-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. Closed-Loop Vector Field and Smooth Rational Representation on the Active Set -/

section ActiveNeighborhood

private lemma fin2_ext_iff (u v : Fin 2 → ℝ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

/-- Closed-loop vector field $\kappa(x) + v(x)$ of the Scenario 1 single-integrator system under
the circular-obstacle CBF safety filter `scen1H1` with $\alpha(s) = s$. -/
def scen1ClosedLoopField : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  filteredField scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0

/-- Definitional unfolding of `scen1ClosedLoopField`. -/
theorem scen1ClosedLoopField_def :
    scen1ClosedLoopField =
      filteredField scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 := by
  rfl

@[simp, grind =]
theorem scen1ClosedLoopField_apply (x : Fin 2 → ℝ) :
    scen1ClosedLoopField x =
      filteredField scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x := by
  rfl

/-- Open region on which the Scenario 1 safety filter is strictly active and nonsingular:
`x ≠ ![2, 0]` and `0 < (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3`. -/
def scen1ActiveSet : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x ≠ ![2, 0] ∧ 0 < (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3}

/-- Definitional unfolding of `scen1ActiveSet`. -/
theorem scen1ActiveSet_def :
    scen1ActiveSet = {x : Fin 2 → ℝ | x ≠ ![2, 0] ∧ 0 < (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3} := by
  rfl

@[grind =]
theorem mem_scen1ActiveSet_iff {x : Fin 2 → ℝ} :
    x ∈ scen1ActiveSet ↔ x ≠ ![2, 0] ∧ 0 < (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3 := Iff.rfl

/-- Smooth rational closed-loop vector field agreeing with `scen1ClosedLoopField` throughout the
open active region `scen1ActiveSet`. -/
def scen1ActiveField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 0 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
      (2 * (x 0 - 2)),
    -5 * x 1 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
      (2 * x 1)]

/-- Definitional unfolding of `scen1ActiveField`. -/
theorem scen1ActiveField_def (x : Fin 2 → ℝ) :
    scen1ActiveField x =
      ![-x 0 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
          (2 * (x 0 - 2)),
        -5 * x 1 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
          (2 * x 1)] := by rfl

@[simp, grind =]
theorem scen1ActiveField_zero (x : Fin 2 → ℝ) :
    scen1ActiveField x 0 =
      -x 0 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
        (2 * (x 0 - 2)) := by rfl

@[simp, grind =]
theorem scen1ActiveField_one (x : Fin 2 → ℝ) :
    scen1ActiveField x 1 =
      -5 * x 1 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
        (2 * x 1) := by rfl

/-- Openness of the active filter region `scen1ActiveSet`. -/
theorem scen1ActiveSet_isOpen : IsOpen scen1ActiveSet := by
  rw [scen1ActiveSet_def]
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) := by fun_prop
  exact isOpen_compl_singleton.inter (isOpen_Ioi.preimage hcont)

/-- Membership of `scen1EqRight = ![3, 0]` in the open active region `scen1ActiveSet`. -/
theorem scen1EqRight_mem_activeSet : scen1EqRight ∈ scen1ActiveSet := by
  rw [mem_scen1ActiveSet_iff, scen1EqRight_zero, scen1EqRight_one]
  refine ⟨fun h ↦ ?_, by norm_num⟩
  have h0 := congrFun h 0
  rw [scen1EqRight_zero] at h0
  norm_num at h0

private lemma eqHalf_mem_activeSet {y : ℝ} (hy : y ^ 2 = 3 / 4) :
    (![5 / 2, y] : Fin 2 → ℝ) ∈ scen1ActiveSet := by
  rw [mem_scen1ActiveSet_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Membership of `scen1EqUpper = ![5 / 2, √3 / 2]` in `scen1ActiveSet`. -/
theorem scen1EqUpper_mem_activeSet : scen1EqUpper ∈ scen1ActiveSet := by
  rw [scen1EqUpper_def]
  refine eqHalf_mem_activeSet ?_
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Membership of `scen1EqLower = ![5 / 2, -√3 / 2]` in `scen1ActiveSet`. -/
theorem scen1EqLower_mem_activeSet : scen1EqLower ∈ scen1ActiveSet := by
  rw [scen1EqLower_def]
  refine eqHalf_mem_activeSet ?_
  rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Pointwise agreement of `scen1ClosedLoopField` with the explicit rational vector field on
`scen1ActiveSet`. -/
theorem scen1ClosedLoopField_eq_rational_of_mem {x : Fin 2 → ℝ} (hx : x ∈ scen1ActiveSet) :
    scen1ClosedLoopField x =
      ![-x 0 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
          (2 * (x 0 - 2)),
        -5 * x 1 + (((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) / (4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2))) *
          (2 * x 1)] := by
  obtain ⟨hne, hψ_pos⟩ := mem_scen1ActiveSet_iff.mp hx
  have hψ_not : ¬ ((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3 ≤ 0) := not_le.mpr hψ_pos
  rw [scen1ClosedLoopField_apply, filteredField_apply, scen1Sys_nominalField,
    scen1Sys_inputMatrix, Matrix.one_mulVec, scen1_cbfFilter_eq_closedForm_of_ne hne,
    scen1FilterClosedForm_def, fin2_ext_iff]
  dsimp only
  rw [ite_eq_right hψ_not]
  simp only [Pi.add_apply, scen1Kappa_apply_zero, scen1Kappa_apply_one, ↓reduceIte, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, and_self]

/-- Pointwise agreement `scen1ClosedLoopField x = scen1ActiveField x` on `scen1ActiveSet`. -/
theorem scen1ClosedLoopField_eq_activeField_of_mem {x : Fin 2 → ℝ} (hx : x ∈ scen1ActiveSet) :
    scen1ClosedLoopField x = scen1ActiveField x :=
  scen1ClosedLoopField_eq_rational_of_mem hx

/-- Agreement of the Fréchet derivatives `fderiv ℝ scen1ClosedLoopField x` and
`fderiv ℝ scen1ActiveField x` at every point `x ∈ scen1ActiveSet`. -/
theorem scen1ClosedLoopField_fderiv_eq_activeField {x : Fin 2 → ℝ} (hx : x ∈ scen1ActiveSet) :
    fderiv ℝ scen1ClosedLoopField x = fderiv ℝ scen1ActiveField x :=
  (Filter.eventuallyEq_of_mem (scen1ActiveSet_isOpen.mem_nhds hx) fun _ hz ↦
    scen1ClosedLoopField_eq_activeField_of_mem hz).fderiv_eq

end ActiveNeighborhood

/-! ### 2. Fréchet Derivative Calculus for `scen1ActiveField` -/

section ActiveFieldJacobian

private lemma rad_pos_of_ne_center {x : Fin 2 → ℝ} (hx : x ≠ ![2, 0]) :
    0 < (x 0 - 2) ^ 2 + (x 1) ^ 2 := by
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun heq ↦ hx ?_
  have hx0 : x 0 = 2 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
  rw [fin2_ext_iff]
  exact ⟨hx0, hx1⟩

private lemma hasFDerivAt_div_real {p q : (Fin 2 → ℝ) → ℝ} {dp dq : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {x : Fin 2 → ℝ} (hp : HasFDerivAt p dp x) (hq : HasFDerivAt q dq x) (hqx : q x ≠ 0) :
    HasFDerivAt (fun z ↦ p z / q z)
      (p x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(q x ^ 2)⁻¹)).comp dq) +
        (q x)⁻¹ • dp) x := by
  have hinv : HasFDerivAt (fun z ↦ (q z)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(q x ^ 2)⁻¹)).comp dq) x :=
    (hasFDerivAt_inv hqx).comp x hq
  simpa only [div_eq_mul_inv] using hp.fun_mul hinv

private lemma hasFDerivAt_scen1Psi (x : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 + 9 * (z 1) ^ 2 - 3)
      ((x 0 • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          x 0 • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) +
        (9 : ℝ) • (x 1 • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          x 1 • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ))) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p₀ x := p₀.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p₁ x := p₁.hasFDerivAt
  have h0sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) (x 0 • p₀ + x 0 • p₀) x := by
    convert h0.mul h0 using 1
    ext z; simp [sq]
  have h1sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) (x 1 • p₁ + x 1 • p₁) x := by
    convert h1.mul h1 using 1
    ext z; simp [sq]
  exact (h0sq.add (h1sq.const_mul 9)).sub_const 3

private lemma hasFDerivAt_scen1Den (x : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ 4 * ((z 0 - 2) ^ 2 + (z 1) ^ 2))
      ((4 : ℝ) • (((x 0 - 2) • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (x 0 - 2) • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) +
        (x 1 • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          x 1 • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)))) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 - 2) p₀ x := p₀.hasFDerivAt.sub_const 2
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p₁ x := p₁.hasFDerivAt
  have h0sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0 - 2) ^ 2)
      ((x 0 - 2) • p₀ + (x 0 - 2) • p₀) x := by
    convert h0.mul h0 using 1
    ext z; simp [sq]
  have h1sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) (x 1 • p₁ + x 1 • p₁) x := by
    convert h1.mul h1 using 1
    ext z; simp [sq]
  exact (h0sq.add h1sq).const_mul 4

private lemma fderiv_scen1ActiveField_apply {x : Fin 2 → ℝ} (hx : x ≠ ![2, 0]) (v : Fin 2 → ℝ) :
    let ψ := (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3
    let den := 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
    let dq := (den * (2 * x 0 * v 0 + 18 * x 1 * v 1) -
        ψ * (8 * (x 0 - 2) * v 0 + 8 * x 1 * v 1)) / den ^ 2
    fderiv ℝ scen1ActiveField x v =
      ![-v 0 + (ψ / den) * (2 * v 0) + 2 * (x 0 - 2) * dq,
        -5 * v 1 + (ψ / den) * (2 * v 1) + 2 * x 1 * dq] := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p₀ x := p₀.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p₁ x := p₁.hasFDerivAt
  have hden_pos : 0 < 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2) := by linarith [rad_pos_of_ne_center hx]
  have hq := hasFDerivAt_div_real (hasFDerivAt_scen1Psi x) (hasFDerivAt_scen1Den x) hden_pos.ne'
  have hg0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * (z 0 - 2)) ((2 : ℝ) • p₀) x :=
    (hp0.sub_const 2).const_mul 2
  have hg1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 1) ((2 : ℝ) • p₁) x :=
    hp1.const_mul 2
  have hF0 : HasFDerivAt (fun z ↦ scen1ActiveField z 0) _ x := hp0.neg.add (hq.fun_mul hg0)
  have hF1 : HasFDerivAt (fun z ↦ scen1ActiveField z 1) _ x :=
    (hp1.const_mul (-5)).add (hq.fun_mul hg1)
  have hdiff : DifferentiableAt ℝ scen1ActiveField x :=
    differentiableAt_pi.mpr (fin2_cases
      (fun i ↦ DifferentiableAt ℝ (fun z ↦ scen1ActiveField z i) x)
      hF0.differentiableAt hF1.differentiableAt)
  have hc0 := DFunLike.congr_fun ((p₀.hasFDerivAt.comp x hdiff.hasFDerivAt).unique hF0) v
  have hc1 := DFunLike.congr_fun ((p₁.hasFDerivAt.comp x hdiff.hasFDerivAt).unique hF1) v
  change fderiv ℝ scen1ActiveField x v 0 = _ at hc0
  change fderiv ℝ scen1ActiveField x v 1 = _ at hc1
  dsimp only
  rw [fin2_ext_iff, hc0, hc1]
  dsimp only [p₀, p₁]
  have hD_ne : 4 * ((x 0 - 2) ^ 2 + x 1 ^ 2) ≠ 0 := hden_pos.ne'
  generalize 4 * ((x 0 - 2) ^ 2 + x 1 ^ 2) = D at hD_ne ⊢
  constructor
  · simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, smul_eq_mul, inv_eq_one_div]
    field_simp [hD_ne]
    ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, inv_eq_one_div]
    field_simp [hD_ne]
    ring

private lemma toMatrix_fin2_det (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) L).det =
      L ![1, 0] 0 * L ![0, 1] 1 - L ![0, 1] 0 * L ![1, 0] 1 := by
  have hb0 : (Pi.basisFun ℝ (Fin 2)) 0 = ![1, 0] := by
    rw [Pi.basisFun_apply, fin2_ext_iff]; simp
  have hb1 : (Pi.basisFun ℝ (Fin 2)) 1 = ![0, 1] := by
    rw [Pi.basisFun_apply, fin2_ext_iff]; simp
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, Pi.basisFun_repr]

private lemma linearMap_fin2_trace (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    LinearMap.trace ℝ (Fin 2 → ℝ) L = L ![1, 0] 0 + L ![0, 1] 1 := by
  have hb0 : (Pi.basisFun ℝ (Fin 2)) 0 = ![1, 0] := by
    rw [Pi.basisFun_apply, fin2_ext_iff]; simp
  have hb1 : (Pi.basisFun ℝ (Fin 2)) 1 = ![0, 1] := by
    rw [Pi.basisFun_apply, fin2_ext_iff]; simp
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)) L, Matrix.trace,
    Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb0, hb1, Pi.basisFun_repr]

end ActiveFieldJacobian

/-! ### 3. Closed-Loop Jacobian and Nonlinear Lyapunov Stability at `scen1EqRight = ![3, 0]` -/

section RightEquilibriumStability

/-- Exact closed-loop Fréchet derivative $J_{h_1, \alpha}([3, 0]^\top) v = [-v_1, -2 v_2]^\top$ at
the right boundary equilibrium `scen1EqRight`. -/
theorem scen1_fderiv_eqRight (v : Fin 2 → ℝ) :
    fderiv ℝ scen1ClosedLoopField scen1EqRight v = ![-v 0, -2 * v 1] := by
  have hmem := scen1EqRight_mem_activeSet
  rw [scen1ClosedLoopField_fderiv_eq_activeField hmem,
    fderiv_scen1ActiveField_apply (mem_scen1ActiveSet_iff.mp hmem).1 v,
    scen1EqRight_zero, scen1EqRight_one, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- First eigenvalue equation at `scen1EqRight`:
`fderiv ℝ scen1ClosedLoopField scen1EqRight ![1, 0] = (-1) • ![1, 0]`. -/
theorem scen1_fderiv_eqRight_eigvec0 :
    fderiv ℝ scen1ClosedLoopField scen1EqRight ![1, 0] = (-1 : ℝ) • ![1, 0] := by
  rw [scen1_fderiv_eqRight, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  constructor <;> norm_num

/-- Second eigenvalue equation at `scen1EqRight`:
`fderiv ℝ scen1ClosedLoopField scen1EqRight ![0, 1] = (-2) • ![0, 1]`. -/
theorem scen1_fderiv_eqRight_eigvec1 :
    fderiv ℝ scen1ClosedLoopField scen1EqRight ![0, 1] = (-2 : ℝ) • ![0, 1] := by
  rw [scen1_fderiv_eqRight, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  constructor <;> norm_num

/-- Standard-basis Jacobian matrix determinant at `scen1EqRight` equals `2`. -/
theorem scen1_jacobian_toMatrix_det_eqRight :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (fderiv ℝ scen1ClosedLoopField scen1EqRight).toLinearMap).det = 2 := by
  rw [toMatrix_fin2_det]
  simp only [ContinuousLinearMap.coe_coe, scen1_fderiv_eqRight, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Basis-free Jacobian determinant `LinearMap.det` at `scen1EqRight` equals `2`. -/
theorem scen1_jacobian_det_eqRight :
    LinearMap.det (fderiv ℝ scen1ClosedLoopField scen1EqRight).toLinearMap = 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), scen1_jacobian_toMatrix_det_eqRight]

/-- Jacobian trace `LinearMap.trace` at `scen1EqRight` equals `-3`. -/
theorem scen1_jacobian_trace_eqRight :
    LinearMap.trace ℝ (Fin 2 → ℝ)
      (fderiv ℝ scen1ClosedLoopField scen1EqRight).toLinearMap = -3 := by
  rw [linearMap_fin2_trace]
  simp only [ContinuousLinearMap.coe_coe, scen1_fderiv_eqRight, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

private lemma fin2_norm_sq_bounds (z : Fin 2 → ℝ) :
    ‖z‖ ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 ∧ (z 0) ^ 2 + (z 1) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  have hc0 : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 0) 2
  have hc1 : (z 1) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 1) 2
  refine ⟨?_, by linarith⟩
  rcases le_total |z 0| |z 1| with h01 | h10
  · have hle : ‖z‖ ≤ |z 1| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fin2_cases (fun j ↦ ‖z j‖ ≤ |z 1|) h01 le_rfl
    have hsq : ‖z‖ ^ 2 ≤ (z 1) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [sq_nonneg (z 0)]
  · have hle : ‖z‖ ≤ |z 0| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fin2_cases (fun j ↦ ‖z j‖ ≤ |z 0|) le_rfl h10
    have hsq : ‖z‖ ^ 2 ≤ (z 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [sq_nonneg (z 1)]

/-- Nonlinear local exponential stability of the spurious boundary equilibrium
`scen1EqRight = ![3, 0]` under the closed-loop filtered dynamics `scen1ClosedLoopField`. -/
theorem scen1EqRight_isExpStableOn :
    ODE.IsExpStableOn scen1ClosedLoopField Set.univ scen1EqRight := by
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0 - 3) ^ 2 + (z 1) ^ 2
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 2 → ℝ ↦ (z 0 - 3) ^ 2 + (z 1) ^ 2); fun_prop
  refine ODE.isExpStableOn_of_quadratic_lyapunov (V := V) (r₀ := 1 / 12)
    (c₁ := 1) (c₂ := 2) (c₃ := 1 / 2) (by norm_num) zero_lt_one zero_lt_two (by norm_num)
    hV_cont.continuousOn (fun z _ _ ↦ ?_) (fun x₀ _ x hx t ht hdist ↦ ?_)
  · have hdiff : V z = ((z - scen1EqRight) 0) ^ 2 + ((z - scen1EqRight) 1) ^ 2 := by
      dsimp only [V]
      simp only [Pi.sub_apply, scen1EqRight_zero, scen1EqRight_one, sub_zero]
    rw [dist_eq_norm, one_mul, hdiff]
    exact fin2_norm_sq_bounds (z - scen1EqRight)
  · let z : Fin 2 → ℝ := x t
    let u : ℝ := z 0 - 3
    let y : ℝ := z 1
    have hu_abs : |u| < 1 / 12 := by
      have h0 : dist (z 0) (scen1EqRight 0) ≤ dist z scen1EqRight :=
        dist_le_pi_dist z scen1EqRight 0
      rw [Real.dist_eq, scen1EqRight_zero] at h0
      exact h0.trans_lt hdist
    have hy_abs : |y| < 1 / 12 := by
      have h1 : dist (z 1) (scen1EqRight 1) ≤ dist z scen1EqRight :=
        dist_le_pi_dist z scen1EqRight 1
      rw [Real.dist_eq, scen1EqRight_one, sub_zero] at h1
      exact h1.trans_lt hdist
    obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu_abs
    obtain ⟨hy_lo, hy_hi⟩ := abs_lt.mp hy_abs
    have hz0 : z 0 = 3 + u := by dsimp only [u]; ring
    have hz1 : z 1 = y := rfl
    have hz_act : z ∈ scen1ActiveSet := by
      rw [mem_scen1ActiveSet_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hc := congrFun h 0
        simp only [Matrix.cons_val_zero] at hc
        linarith
      · rw [hz0, hz1]
        nlinarith [sq_nonneg y]
    have hfield := scen1ClosedLoopField_eq_activeField_of_mem hz_act
    have hd : HasDerivWithinAt x (scen1ClosedLoopField z) (Set.Ici t) t :=
      hx.hasDerivWithinAt_Ici ht
    let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have hd0 : HasDerivWithinAt (fun s ↦ x s 0 - 3) (scen1ClosedLoopField z 0) (Set.Ici t) t :=
      (p₀.hasFDerivAt.comp_hasDerivWithinAt t hd).sub_const 3
    have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (scen1ClosedLoopField z 1) (Set.Ici t) t :=
      p₁.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hsq0 : HasDerivWithinAt (fun s ↦ (x s 0 - 3) ^ 2)
        (2 * u * scen1ClosedLoopField z 0) (Set.Ici t) t := by
      convert hd0.pow 2 using 1; dsimp only [u, z]; ring
    have hsq1 : HasDerivWithinAt (fun s ↦ (x s 1) ^ 2)
        (2 * y * scen1ClosedLoopField z 1) (Set.Ici t) t := by
      convert hd1.pow 2 using 1; dsimp only [y, z]; ring
    refine ⟨2 * u * scen1ClosedLoopField z 0 + 2 * y * scen1ClosedLoopField z 1,
      hsq0.add hsq1, ?_⟩
    let r2 : ℝ := (1 + u) ^ 2 + y ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; nlinarith [sq_nonneg y]
    have hr2_le : r2 ≤ 2 := by dsimp only [r2]; nlinarith
    have hid : (2 * r2) * (2 * u * scen1ClosedLoopField z 0 + 2 * y * scen1ClosedLoopField z 1) =
        -4 * u ^ 2 - 8 * y ^ 2 - 6 * u ^ 3 - 22 * u * y ^ 2 - 2 * (u ^ 2 + y ^ 2) ^ 2 := by
      rw [hfield, scen1ActiveField_zero, scen1ActiveField_one]
      have hden_r2 : 4 * ((z 0 - 2) ^ 2 + (z 1) ^ 2) = 4 * r2 := by
        rw [hz0, hz1]; dsimp only [r2]; ring
      rw [hden_r2, hz0, hz1]
      field_simp [hr2_pos.ne']
      ring
    have hrhs : (2 * r2) * (-(1 / 2 : ℝ) * (u ^ 2 + y ^ 2)) = -r2 * (u ^ 2 + y ^ 2) := by ring
    have hmul_le : (2 * r2) *
        (2 * u * scen1ClosedLoopField z 0 + 2 * y * scen1ClosedLoopField z 1) ≤
        (2 * r2) * (-(1 / 2 : ℝ) * (u ^ 2 + y ^ 2)) := by
      rw [hid, hrhs]
      have hcube1 : -6 * u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      have hcube2 : -22 * u * y ^ 2 ≤ 2 * y ^ 2 := by nlinarith [sq_nonneg y]
      have hquart : -2 * (u ^ 2 + y ^ 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u ^ 2 + y ^ 2)]
      have hr2_prod : -2 * (u ^ 2 + y ^ 2) ≤ -r2 * (u ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg u, sq_nonneg y]
      linarith [sq_nonneg u, sq_nonneg y]
    have hd_le_V :
        2 * u * scen1ClosedLoopField z 0 + 2 * y * scen1ClosedLoopField z 1 ≤
          -(1 / 2 : ℝ) * (u ^ 2 + y ^ 2) :=
      le_of_mul_le_mul_left hmul_le (by positivity)
    have hdist_le : dist z scen1EqRight ^ 2 ≤ u ^ 2 + y ^ 2 := by
      have h0 := (fin2_norm_sq_bounds (z - scen1EqRight)).1
      simpa only [dist_eq_norm, Pi.sub_apply, scen1EqRight_zero, scen1EqRight_one,
        sub_zero] using h0
    linarith

/-- Nonlinear local asymptotic stability of the spurious boundary equilibrium
`scen1EqRight = ![3, 0]` under `scen1ClosedLoopField`. -/
theorem scen1EqRight_isAsympStableOn :
    ODE.IsAsympStableOn scen1ClosedLoopField Set.univ scen1EqRight :=
  scen1EqRight_isExpStableOn.isAsympStableOn

end RightEquilibriumStability

/-! ### 4. Closed-Loop Jacobians and Hyperbolic Saddle Equilibria at `![5 / 2, ±√3 / 2]` -/

section SaddleEquilibria

/-- Unified closed-loop Fréchet derivative formula at `![5 / 2, y]` for `y ^ 2 = 3 / 4`:
`fderiv ℝ scen1ClosedLoopField ![5 / 2, y] v = ![(11 / 4) * v 0 - (y / 2) * v 1,
-(5 / 2) * y * v 0 - (3 / 4) * v 1]`. -/
theorem scen1_fderiv_eqHalf {y : ℝ} (hy : y ^ 2 = 3 / 4) (v : Fin 2 → ℝ) :
    fderiv ℝ scen1ClosedLoopField ![5 / 2, y] v =
      ![(11 / 4 : ℝ) * v 0 - (y / 2) * v 1,
        -(5 / 2 : ℝ) * y * v 0 - (3 / 4 : ℝ) * v 1] := by
  have hmem := eqHalf_mem_activeSet hy
  rw [scen1ClosedLoopField_fderiv_eq_activeField hmem,
    fderiv_scen1ActiveField_apply (mem_scen1ActiveSet_iff.mp hmem).1 v, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hden : 4 * (((5 / 2 : ℝ) - 2) ^ 2 + y ^ 2) = 4 := by linarith
  have hψ : (5 / 2 : ℝ) ^ 2 + 9 * y ^ 2 - 3 = 10 := by linarith
  rw [hden, hψ]
  constructor
  · ring
  · linear_combination -v 1 * hy

/-- Closed-loop Fréchet derivative at the upper boundary equilibrium
`scen1EqUpper = ![5 / 2, √3 / 2]`. -/
theorem scen1_fderiv_eqUpper (v : Fin 2 → ℝ) :
    fderiv ℝ scen1ClosedLoopField scen1EqUpper v =
      ![(11 / 4 : ℝ) * v 0 - (Real.sqrt 3 / 4) * v 1,
        -(5 * Real.sqrt 3 / 4) * v 0 - (3 / 4 : ℝ) * v 1] := by
  have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [scen1EqUpper_def, scen1_fderiv_eqHalf hsqrt v, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- Closed-loop Fréchet derivative at the lower boundary equilibrium
`scen1EqLower = ![5 / 2, -√3 / 2]`. -/
theorem scen1_fderiv_eqLower (v : Fin 2 → ℝ) :
    fderiv ℝ scen1ClosedLoopField scen1EqLower v =
      ![(11 / 4 : ℝ) * v 0 + (Real.sqrt 3 / 4) * v 1,
        (5 * Real.sqrt 3 / 4) * v 0 - (3 / 4 : ℝ) * v 1] := by
  have hsqrt : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by
    rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [scen1EqLower_def, scen1_fderiv_eqHalf hsqrt v, fin2_ext_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- Unified hyperbolic saddle-point theorem at `![5 / 2, y]` for `y ^ 2 = 3 / 4`: unstable
eigenvector `![-2 * y, 1] ≠ 0` with eigenvalue `3 > 0`, stable eigenvector `![2 * y, 15] ≠ 0`
with eigenvalue `-1 < 0`, and Jacobian determinant `-3 < 0`. -/
theorem scen1_eqHalf_saddle {y : ℝ} (hy : y ^ 2 = 3 / 4) :
    (![-2 * y, 1] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField ![5 / 2, y] ![-2 * y, 1] = (3 : ℝ) • ![-2 * y, 1] ∧
      (![2 * y, 15] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField ![5 / 2, y] ![2 * y, 15] = (-1 : ℝ) • ![2 * y, 15] ∧
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ scen1ClosedLoopField ![5 / 2, y]).toLinearMap).det = -3 ∧
      LinearMap.det (fderiv ℝ scen1ClosedLoopField ![5 / 2, y]).toLinearMap = -3 := by
  have hdet_mat :
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ scen1ClosedLoopField ![5 / 2, y]).toLinearMap).det = -3 := by
    rw [toMatrix_fin2_det]
    simp only [ContinuousLinearMap.coe_coe, scen1_fderiv_eqHalf hy, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -(5 / 4 : ℝ) * hy
  refine ⟨fun h ↦ by have h1 := congrFun h 1; simp at h1, ?_,
    fun h ↦ by have h1 := congrFun h 1; simp at h1, ?_,
    hdet_mat, ?_⟩
  · rw [scen1_fderiv_eqHalf hy, fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    exact ⟨by ring, by linear_combination 5 * hy⟩
  · rw [scen1_fderiv_eqHalf hy, fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    exact ⟨by ring, by linear_combination -5 * hy⟩
  · rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), hdet_mat]

/-- Hyperbolic saddle-point structure of the upper boundary equilibrium
`scen1EqUpper = ![5 / 2, √3 / 2]`: unstable eigenvector `![-√3, 1] ≠ 0` with eigenvalue `3 > 0`,
stable eigenvector `![√3, 15] ≠ 0` with eigenvalue `-1 < 0`, and Jacobian determinant `-3 < 0`. -/
theorem scen1EqUpper_saddle :
    (![-Real.sqrt 3, 1] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField scen1EqUpper ![-Real.sqrt 3, 1] =
        (3 : ℝ) • ![-Real.sqrt 3, 1] ∧
      (![Real.sqrt 3, 15] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField scen1EqUpper ![Real.sqrt 3, 15] =
        (-1 : ℝ) • ![Real.sqrt 3, 15] ∧
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ scen1ClosedLoopField scen1EqUpper).toLinearMap).det = -3 ∧
      LinearMap.det (fderiv ℝ scen1ClosedLoopField scen1EqUpper).toLinearMap = -3 := by
  have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs := scen1_eqHalf_saddle hsqrt
  have hv_pos : (![-2 * (Real.sqrt 3 / 2), 1] : Fin 2 → ℝ) = ![-Real.sqrt 3, 1] := by
    rw [fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; ring
  have hv_neg : (![2 * (Real.sqrt 3 / 2), 15] : Fin 2 → ℝ) = ![Real.sqrt 3, 15] := by
    rw [fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; ring
  rw [scen1EqUpper_def]
  rwa [hv_pos, hv_neg] at hs

/-- Hyperbolic saddle-point structure of the lower boundary equilibrium
`scen1EqLower = ![5 / 2, -√3 / 2]`: unstable eigenvector `![√3, 1] ≠ 0` with eigenvalue `3 > 0`,
stable eigenvector `![-√3, 15] ≠ 0` with eigenvalue `-1 < 0`, and Jacobian determinant `-3 < 0`. -/
theorem scen1EqLower_saddle :
    (![Real.sqrt 3, 1] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField scen1EqLower ![Real.sqrt 3, 1] =
        (3 : ℝ) • ![Real.sqrt 3, 1] ∧
      (![-Real.sqrt 3, 15] : Fin 2 → ℝ) ≠ 0 ∧
      fderiv ℝ scen1ClosedLoopField scen1EqLower ![-Real.sqrt 3, 15] =
        (-1 : ℝ) • ![-Real.sqrt 3, 15] ∧
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ scen1ClosedLoopField scen1EqLower).toLinearMap).det = -3 ∧
      LinearMap.det (fderiv ℝ scen1ClosedLoopField scen1EqLower).toLinearMap = -3 := by
  have hsqrt : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by
    rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs := scen1_eqHalf_saddle hsqrt
  have hv_pos : (![-2 * -(Real.sqrt 3 / 2), 1] : Fin 2 → ℝ) = ![Real.sqrt 3, 1] := by
    rw [fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; ring
  have hv_neg : (![2 * -(Real.sqrt 3 / 2), 15] : Fin 2 → ℝ) = ![-Real.sqrt 3, 15] := by
    rw [fin2_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; ring
  rw [scen1EqLower_def]
  rwa [hv_pos, hv_neg] at hs

/-- Jacobian trace `LinearMap.trace` at `scen1EqUpper` equals `2`. -/
theorem scen1_jacobian_trace_eqUpper :
    LinearMap.trace ℝ (Fin 2 → ℝ)
      (fderiv ℝ scen1ClosedLoopField scen1EqUpper).toLinearMap = 2 := by
  rw [linearMap_fin2_trace]
  simp only [ContinuousLinearMap.coe_coe, scen1_fderiv_eqUpper, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Jacobian trace `LinearMap.trace` at `scen1EqLower` equals `2`. -/
theorem scen1_jacobian_trace_eqLower :
    LinearMap.trace ℝ (Fin 2 → ℝ)
      (fderiv ℝ scen1ClosedLoopField scen1EqLower).toLinearMap = 2 := by
  rw [linearMap_fin2_trace]
  simp only [ContinuousLinearMap.coe_coe, scen1_fderiv_eqLower, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

end SaddleEquilibria

end Papers.arxiv_2504_08249
