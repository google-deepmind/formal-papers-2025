module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.CostateHamiltonian
public import Papers.arxiv_2509_09075.ReproductiveRatio
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.PlanarStability

/-!
# Behavioral SIS Dynamics and Jacobian Block Factorization at DFEs

Decoupled compliant/noncompliant SIS subpopulation dynamics remark, exact $6 \times 6$ linearization
`dfeJacobianMatrix` at any DFE $(s, 0, 0, s^*, 0, 0)$, block-triangular characteristic polynomial
factorization, block Hurwitz threshold equivalences, and positive real eigenvector lift for
Section 2 (`\label{sec:OurModel}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`), formalized
under standard Lean axioms.

## Main declarations

* `compliantPop`, `compliantPopCLM`, `noncompliantPopCLM`, `hasDerivWithinAt_behavioralSIS_of_ode`,
  `behavioralSIS_threshold_iff`: decoupled behavioral SIS subpopulation remark.
* `dfeInfectiousMatrix`, `dfeRecoveredMatrix`, `dfeBehavMatrix`, `dfeJacobianMatrix`,
  `hasFDerivAt_autonomousBehavioralSIRDrift_dfeState`, `behavioralSIRStateFDeriv_dfeState`,
  `dfeJacobianMatrix_charpoly`, `dfeJacobianMatrix_charpoly_eq`: Jacobian and block factorization.
* `isHurwitzStable_dfeBehavMatrix_dfe1`, `isHurwitzStable_dfeBehavMatrix_dfe2`,
  `isHurwitzStable_dfeBehavMatrix_dfe3`, `isHurwitzStable_dfeInfectiousMatrix_iff`,
  `isHurwitzStable_dfeJacobianMatrix_iff`, `isSpectrallyHyperbolic_dfeJacobianMatrix`,
  `exists_pos_eigenpair_dfeJacobianMatrix`: spectral stability and instability criteria.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 2
  (`\label{sec:OurModel}`): Theorem 2.3 preliminaries (lines 284–290) and behavioral SIS remark
  (lines 294–302).
-/

public section

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2509_09075

local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-! ### 1. Behavioral SIS Subpopulation Dynamics Remark -/

/-- Total compliant subpopulation $N = S + I + R$ on `EuclideanSpace ℝ (Fin 6)`. -/
def compliantPop (x : E₆) : ℝ := x 0 + x 1 + x 2
theorem compliantPop_def (x : E₆) : compliantPop x = x 0 + x 1 + x 2 := by rfl
@[simp] theorem compliantPop_zero : compliantPop 0 = 0 := by simp [compliantPop]
theorem compliantPop_nonneg {x : E₆} (hx : x ∈ ODE.nonnegOrthant (Fin 6)) :
    0 ≤ compliantPop x := add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)
theorem compliantPop_add_noncompliantPop (x : E₆) :
    compliantPop x + noncompliantPop x = totalPop x := by
  rw [compliantPop_def, noncompliantPop_def, totalPop_eq_sum_coords]; ring

/-- `compliantPop` as a continuous linear functional on `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def compliantPopCLM : E₆ →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2
@[simp] theorem compliantPopCLM_apply (x : E₆) : compliantPopCLM x = compliantPop x := by
  simp [compliantPopCLM, compliantPop]

/-- `noncompliantPop` as a continuous linear functional on `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def noncompliantPopCLM : E₆ →L[ℝ] ℝ :=
  EuclideanSpace.proj 3 + EuclideanSpace.proj 4 + EuclideanSpace.proj 5
@[simp] theorem noncompliantPopCLM_apply (x : E₆) : noncompliantPopCLM x = noncompliantPop x := by
  rw [noncompliantPop_def]; simp [noncompliantPopCLM]

/-- Summing compliant compartments cancels disease terms `(β, γ, α, η)` completely. -/
theorem compliantPop_autonomousBehavioralSIRDrift (b δ β γ ξ μStar α η μ ν : ℝ) (x : E₆) :
    compliantPop (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x) =
      (1 - ξ) * b - (μStar - μ) * compliantPop x * noncompliantPop x +
        ν * noncompliantPop x - δ * compliantPop x := by
  simp only [compliantPop_def, noncompliantPop_def, autonomousBehavioralSIRDrift_apply,
    behavioralSIRDrift_apply_0, behavioralSIRDrift_apply_1, behavioralSIRDrift_apply_2,
    constControl_apply_0, constControl_apply_1, constControl_apply_2, constControl_apply_3]; ring

/-- Summing noncompliant compartments cancels disease terms `(β, γ, α, η)` completely. -/
theorem noncompliantPop_autonomousBehavioralSIRDrift (b δ β γ ξ μStar α η μ ν : ℝ) (x : E₆) :
    noncompliantPop (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x) =
      ξ * b + (μStar - μ) * compliantPop x * noncompliantPop x - (ν + δ) * noncompliantPop x := by
  simp only [compliantPop_def, noncompliantPop_def, autonomousBehavioralSIRDrift_apply,
    behavioralSIRDrift_apply_3, behavioralSIRDrift_apply_4, behavioralSIRDrift_apply_5,
    constControl_apply_0, constControl_apply_2, constControl_apply_3]; ring

/-- Any ODE trajectory of `autonomousBehavioralSIRDrift` induces closed SIS-type dynamics for
`(N, N^*) = (compliantPop, noncompliantPop)`, decoupled from `(β, γ, α, η)`. -/
theorem hasDerivWithinAt_behavioralSIS_of_ode {b δ β γ ξ μStar α η μ ν : ℝ} {x : ℝ → E₆}
    {J : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν (x t)) J t) :
    HasDerivWithinAt (fun s ↦ compliantPop (x s))
        ((1 - ξ) * b - (μStar - μ) * compliantPop (x t) * noncompliantPop (x t) +
          ν * noncompliantPop (x t) - δ * compliantPop (x t)) J t ∧
      HasDerivWithinAt (fun s ↦ noncompliantPop (x s))
        (ξ * b + (μStar - μ) * compliantPop (x t) * noncompliantPop (x t) -
          (ν + δ) * noncompliantPop (x t)) J t ∧
      HasDerivWithinAt (fun s ↦ totalPop (x s)) (b - δ * totalPop (x t)) J t :=
  ⟨by simpa only [comp_def, compliantPopCLM_apply, compliantPop_autonomousBehavioralSIRDrift] using
      compliantPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx,
   by simpa only [comp_def, noncompliantPopCLM_apply, noncompliantPop_autonomousBehavioralSIRDrift]
      using noncompliantPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx,
   by simpa only [comp_def, totalPopCLM_apply, totalPop_autonomousBehavioralSIRDrift] using
      totalPopCLM.hasFDerivAt.comp_hasDerivWithinAt t hx⟩

/-- Behavioral SIS threshold characterization when $\xi = 0$: positivity of $s_2^*$ is equivalent
to $(b / \delta)(\mu^* - \mu)/(\nu + \delta) > 1$. -/
theorem behavioralSIS_threshold_iff {b δ μStar μ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ < μStar) :
    0 < dfe2Noncompliant b δ μStar μ ν ↔ 1 < (b / δ) * ((μStar - μ) / (ν + δ)) := by
  have hm : 0 < μStar - μ := sub_pos.mpr hμ; have hνδ : 0 < ν + δ := by linarith
  rw [dfe2Noncompliant_def, sub_pos, div_lt_div_iff₀ hm hδ, div_mul_div_comm,
    one_lt_div (mul_pos hδ hνδ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Exact Jacobian at a Disease-Free Equilibrium and Block Factorization -/

/-- Infectious $2 \times 2$ Jacobian block $F - V$ on $(I, I^*)$ at `(dfeState s sStar)`. -/
def dfeInfectiousMatrix (β γ δ μStar α η μ ν s sStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  nextGenF β α s sStar - nextGenV γ δ μStar η μ ν sStar
theorem dfeInfectiousMatrix_def (β γ δ μStar α η μ ν s sStar : ℝ) :
    dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar =
      nextGenF β α s sStar - nextGenV γ δ μStar η μ ν sStar := by rfl
@[simp] theorem dfeInfectiousMatrix_apply_00 (β γ δ μStar α η μ ν s sStar : ℝ) :
    dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 0 0 =
      β * (1 - α) ^ 2 * s - (γ + η + δ + (μStar - μ) * sStar) := by simp [dfeInfectiousMatrix]
@[simp] theorem dfeInfectiousMatrix_apply_01 (β γ δ μStar α η μ ν s sStar : ℝ) :
    dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 0 1 =
      β * (1 - α) * s + ν := by simp [dfeInfectiousMatrix]
@[simp] theorem dfeInfectiousMatrix_apply_10 (β γ δ μStar α η μ ν s sStar : ℝ) :
    dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 1 0 =
      β * (1 - α) * sStar + (μStar - μ) * sStar := by simp [dfeInfectiousMatrix]; ring
@[simp] theorem dfeInfectiousMatrix_apply_11 (β γ δ μStar α η μ ν s sStar : ℝ) :
    dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 1 1 =
      β * sStar - (γ + ν + δ) := by simp [dfeInfectiousMatrix]

/-- Recovered $2 \times 2$ Jacobian block on $(R, R^*)$ at `(dfeState s sStar)`. -/
def dfeRecoveredMatrix (δ μStar μ ν sStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(μStar - μ) * sStar - δ, ν], ![(μStar - μ) * sStar, -(ν + δ)]]

@[simp] theorem charpoly_dfeRecoveredMatrix (δ μStar μ ν sStar : ℝ) :
    (dfeRecoveredMatrix δ μStar μ ν sStar).charpoly =
      (X + C δ) * (X + C (δ + ν + (μStar - μ) * sStar)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [dfeRecoveredMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_add, map_sub, map_mul, map_neg]; ring

/-- The $(R, R^*)$ Jacobian block is Hurwitz stable for $\delta > 0, \nu \ge 0, \mu \le \mu^*,
s^* \ge 0$. -/
theorem isHurwitzStable_dfeRecoveredMatrix {δ μStar μ ν sStar : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hsStar : 0 ≤ sStar) :
    (dfeRecoveredMatrix δ μStar μ ν sStar).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [dfeRecoveredMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hms : 0 ≤ (μStar - μ) * sStar := mul_nonneg (sub_nonneg.mpr hμ) hsStar
  exact ⟨by linarith, by nlinarith⟩

/-- Behavioral $2 \times 2$ Jacobian block on $(S, S^*)$ at `(dfeState s sStar)`. -/
def dfeBehavMatrix (δ μStar μ ν s sStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(μStar - μ) * sStar - δ, -(μStar - μ) * s + ν],
    ![(μStar - μ) * sStar, (μStar - μ) * s - (ν + δ)]]

private def dfeJacEntry (δ β γ μStar α η μ ν s sStar : ℝ) (i j : Fin 6) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => -(μStar - μ) * sStar - δ | 0, 1 => -β * (1 - α) ^ 2 * s
  | 0, 3 => -(μStar - μ) * s + ν | 0, 4 => -β * (1 - α) * s - (μStar - μ) * s
  | 0, 5 => -(μStar - μ) * s | 1, 1 => β * (1 - α) ^ 2 * s - (γ + η + δ + (μStar - μ) * sStar)
  | 1, 4 => β * (1 - α) * s + ν | 2, 1 => γ + η | 2, 2 => -(μStar - μ) * sStar - δ
  | 2, 5 => ν | 3, 0 => (μStar - μ) * sStar | 3, 1 => -β * (1 - α) * sStar
  | 3, 3 => (μStar - μ) * s - (ν + δ) | 3, 4 => -β * sStar + (μStar - μ) * s
  | 3, 5 => (μStar - μ) * s | 4, 1 => β * (1 - α) * sStar + (μStar - μ) * sStar
  | 4, 4 => β * sStar - (γ + ν + δ) | 5, 2 => (μStar - μ) * sStar | 5, 4 => γ | 5, 5 => -(ν + δ)
  | _, _ => 0

/-- Exact $6 \times 6$ Jacobian matrix of `autonomousBehavioralSIRDrift` at `(dfeState s sStar)`. -/
def dfeJacobianMatrix (δ β γ μStar α η μ ν s sStar : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (dfeJacEntry δ β γ μStar α η μ ν s sStar)

/-- Exact Fréchet derivative of `autonomousBehavioralSIRDrift` at `(dfeState s sStar)`. -/
theorem hasFDerivAt_autonomousBehavioralSIRDrift_dfeState
    (b δ β γ ξ μStar α η μ ν s sStar : ℝ) :
    HasFDerivAt (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar))
      (dfeState s sStar) := by
  let x₀ : E₆ := dfeState s sStar; let p (j : Fin 6) : E₆ →L[ℝ] ℝ := EuclideanSpace.proj j
  have hp (j : Fin 6) : HasFDerivAt (fun x : E₆ ↦ x j) (p j) x₀ := (p j).hasFDerivAt
  have hn : HasFDerivAt noncompliantPop (p 3 + p 4 + p 5) x₀ :=
    noncompliantPopCLM.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (noncompliantPopCLM_apply x).symm)
  have hinf : HasFDerivAt (fun x : E₆ ↦ (1 - α) * x 1 + x 4) ((1 - α) • p 1 + p 4) x₀ :=
    ((hp 1).const_mul (1 - α)).add (hp 4)
  have hL (i : Fin 6) : HasFDerivAt
      (fun x : E₆ ↦ autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x i)
      (∑ j : Fin 6, dfeJacobianMatrix δ β γ μStar α η μ ν s sStar i j • p j) x₀ := by
    have hcongr {g : E₆ → ℝ} {L₀ : E₆ →L[ℝ] ℝ} (hg : HasFDerivAt g L₀ x₀)
        (heq : ∀ x, autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x i = g x)
        (hL_eq : ∀ v : E₆, L₀ v =
          (∑ j : Fin 6, dfeJacobianMatrix δ β γ μStar α η μ ν s sStar i j • p j) v) :=
      (hg.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_fderiv
        (ContinuousLinearMap.ext hL_eq)
    fin_cases i <;> [
      refine hcongr ((hasFDerivAt_const ((1 - ξ) * b) x₀).sub
        (((hp 0).const_mul (β * (1 - α))).mul hinf) |>.sub (((hp 0).const_mul (μStar - μ)).mul hn)
        |>.add ((hp 3).const_mul ν) |>.sub ((hp 0).const_mul δ)) (fun x ↦ by simp) ?_;
      refine hcongr ((((hp 0).const_mul (β * (1 - α))).mul hinf).sub ((hp 1).const_mul (γ + η))
        |>.sub (((hp 1).const_mul (μStar - μ)).mul hn)
        |>.add (((hp 4).const_mul ν).sub ((hp 1).const_mul δ))) (fun x ↦ by simp; ring) ?_;
      refine hcongr (((hp 1).const_mul (γ + η)).sub (((hp 2).const_mul (μStar - μ)).mul hn)
        |>.add ((hp 5).const_mul ν) |>.sub ((hp 2).const_mul δ)) (fun x ↦ by simp) ?_;
      refine hcongr ((hasFDerivAt_const (ξ * b) x₀).sub (((hp 3).const_mul β).mul hinf)
        |>.add (((hp 0).const_mul (μStar - μ)).mul hn)
        |>.sub ((hp 3).const_mul ν) |>.sub ((hp 3).const_mul δ)) (fun x ↦ by simp) ?_;
      refine hcongr ((((hp 3).const_mul β).mul hinf).sub ((hp 4).const_mul γ)
        |>.add (((hp 1).const_mul (μStar - μ)).mul hn)
        |>.sub (((hp 4).const_mul ν).add ((hp 4).const_mul δ))) (fun x ↦ by simp; ring) ?_;
      refine hcongr (((hp 4).const_mul γ).add (((hp 2).const_mul (μStar - μ)).mul hn)
        |>.sub ((hp 5).const_mul ν) |>.sub ((hp 5).const_mul δ)) (fun x ↦ by simp) ?_] <;>
      exact fun v ↦ by simp [Fin.sum_univ_six, dfeJacobianMatrix, dfeJacEntry, p, x₀]; ring
  refine ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x₀
    (hasFDerivAt_pi.mpr hL)).congr_fderiv ?_
  ext h i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, p]

/-- Identification of `behavioralSIRStateFDeriv` at `(dfeState s sStar, constControl α η μ ν)`
with `Matrix.toEuclideanCLM (𝕜 := ℝ) (dfeJacobianMatrix ...)`. -/
theorem behavioralSIRStateFDeriv_dfeState (b δ β γ ξ μStar α η μ ν s sStar : ℝ) :
    behavioralSIRStateFDeriv b δ β γ ξ μStar (dfeState s sStar) (constControl α η μ ν) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar) :=
  (hasFDerivAt_behavioralSIRDrift_state b δ β γ ξ μStar (dfeState s sStar)
    (constControl α η μ ν)).unique ((hasFDerivAt_autonomousBehavioralSIRDrift_dfeState
    b δ β γ ξ μStar α η μ ν s sStar).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (autonomousBehavioralSIRDrift_def b δ β γ ξ μStar α η μ ν y).symm))

private def dfeBlockEquiv : Fin 6 ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin 2) where
  toFun | 0 => Sum.inr (Sum.inr 0) | 1 => Sum.inl 0 | 2 => Sum.inr (Sum.inl 0)
        | 3 => Sum.inr (Sum.inr 1) | 4 => Sum.inl 1 | 5 => Sum.inr (Sum.inl 1)
  invFun | Sum.inl 0 => 1 | Sum.inl 1 => 4 | Sum.inr (Sum.inl 0) => 2
         | Sum.inr (Sum.inl 1) => 5 | Sum.inr (Sum.inr 0) => 0 | Sum.inr (Sum.inr 1) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with a | (a | a) <;> fin_cases a <;> rfl

/-- Exact block-triangular characteristic polynomial factorization of `dfeJacobianMatrix`. -/
theorem dfeJacobianMatrix_charpoly (δ β γ μStar α η μ ν s sStar : ℝ) :
    (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar).charpoly =
      (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).charpoly *
        (dfeRecoveredMatrix δ μStar μ ν sStar).charpoly *
        (dfeBehavMatrix δ μStar μ ν s sStar).charpoly := by
  let J := dfeJacobianMatrix δ β γ μStar α η μ ν s sStar
  let JR := Matrix.reindex dfeBlockEquiv dfeBlockEquiv J
  let C₁ := Matrix.submatrix J (fun i ↦ dfeBlockEquiv.symm (Sum.inr i))
    (fun j ↦ dfeBlockEquiv.symm (Sum.inl j))
  let C₂ := Matrix.submatrix J (fun i ↦ dfeBlockEquiv.symm (Sum.inr (Sum.inr i)))
    (fun j ↦ dfeBlockEquiv.symm (Sum.inr (Sum.inl j)))
  have hJR : JR = Matrix.fromBlocks (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar) 0 C₁
      (Matrix.fromBlocks (dfeRecoveredMatrix δ μStar μ ν sStar) 0 C₂
        (dfeBehavMatrix δ μStar μ ν s sStar)) := by
    ext a b; rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      fin_cases a <;> fin_cases b <;> simp [JR, J, C₁, C₂, dfeBlockEquiv, dfeJacobianMatrix,
        dfeJacEntry, dfeInfectiousMatrix, dfeRecoveredMatrix, dfeBehavMatrix]; ring
  rw [← Matrix.charpoly_reindex dfeBlockEquiv J, show Matrix.reindex dfeBlockEquiv dfeBlockEquiv J =
    JR from rfl, hJR, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    mul_assoc]

/-- Explicit factored form of `(dfeJacobianMatrix ...).charpoly` displaying the two stable
recovered roots $-\delta$ and $-(\delta + \nu + (\mu^* - \mu) s^*)$. -/
theorem dfeJacobianMatrix_charpoly_eq (δ β γ μStar α η μ ν s sStar : ℝ) :
    (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar).charpoly =
      (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).charpoly *
        (dfeBehavMatrix δ μStar μ ν s sStar).charpoly *
        (X + C δ) * (X + C (δ + ν + (μStar - μ) * sStar)) := by
  rw [dfeJacobianMatrix_charpoly, charpoly_dfeRecoveredMatrix]; ring

/-! ### 3. Block Hurwitz Stability, Spectral Hyperbolicity, and Positive Eigenvector Lift -/

/-- `dfeBehavMatrix` is Hurwitz stable at `(dfe1Susceptible b δ, 0)` when
$(b / \delta)(\mu^* - \mu)/(\nu + \delta) < 1$. -/
theorem isHurwitzStable_dfeBehavMatrix_dfe1 {b δ μStar μ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hbehav : (b / δ) * ((μStar - μ) / (ν + δ)) < 1) :
    (dfeBehavMatrix δ μStar μ ν (dfe1Susceptible b δ) 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [dfeBehavMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, dfe1Susceptible_def, mul_zero, zero_sub]
  have hνδ : 0 < ν + δ := by linarith
  have hlt : (μStar - μ) * (b / δ) < ν + δ := by
    have h1 := mul_lt_mul_of_pos_right hbehav hνδ
    rwa [mul_assoc, div_mul_cancel₀ _ hνδ.ne', mul_comm (b / δ), one_mul] at h1
  exact ⟨by linarith, by nlinarith⟩

/-- `dfeBehavMatrix` is Hurwitz stable at `(dfe2Compliant, dfe2Noncompliant)` when
$(b / \delta)(\mu^* - \mu)/(\nu + \delta) > 1$ and $\mu \le \mu^*$. -/
theorem isHurwitzStable_dfeBehavMatrix_dfe2 {b δ μStar μ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar)
    (hbehav : 1 < (b / δ) * ((μStar - μ) / (ν + δ))) :
    (dfeBehavMatrix δ μStar μ ν (dfe2Compliant δ μStar μ ν)
      (dfe2Noncompliant b δ μStar μ ν)).IsHurwitzStable := by
  have hm : 0 < μStar - μ := hμ.eq_or_lt.elim (fun h ↦ by
    subst h; simp only [sub_self, zero_div, mul_zero] at hbehav; linarith) sub_pos.mpr
  have hsStar := (behavioralSIS_threshold_iff hδ hν (sub_pos.mp hm)).mpr hbehav
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [dfeBehavMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, dfe2Compliant_def, neg_mul, mul_div_cancel₀ _ hm.ne']
  have hms : 0 < (μStar - μ) * dfe2Noncompliant b δ μStar μ ν := mul_pos hm hsStar
  exact ⟨by linarith, by nlinarith⟩

/-- `dfeBehavMatrix` is Hurwitz stable at `(dfe3Compliant, dfe3Noncompliant)` for all $\xi > 0$
and $\mu \le \mu^*$. -/
theorem isHurwitzStable_dfeBehavMatrix_dfe3 {b δ μStar μ ν ξ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : 0 < ξ) :
    (dfeBehavMatrix δ μStar μ ν (dfe3Compliant b δ μStar μ ν ξ)
      (dfe3Noncompliant b δ μStar μ ν ξ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [dfeBehavMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · simp only [sub_self, zero_mul, neg_zero, zero_sub, zero_add]; exact ⟨by linarith, by nlinarith⟩
  · have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    have hR := Real.sqrt_pos.mpr (dfe3Discriminant_pos δ ν hb hμ_lt hξ)
    have hdiff : (μStar - μ) * dfe3Noncompliant b δ μStar μ ν ξ -
        (μStar - μ) * dfe3Compliant b δ μStar μ ν ξ + (ν + δ) =
        (μStar - μ) * √(dfe3Discriminant b δ μStar μ ν ξ) := by
      rw [dfe3Compliant_of_lt hμ_lt, dfe3Noncompliant_of_lt hμ_lt]; field_simp [hm.ne']; ring
    have htr : -(μStar - μ) * dfe3Noncompliant b δ μStar μ ν ξ - δ +
        ((μStar - μ) * dfe3Compliant b δ μStar μ ν ξ - (ν + δ)) =
        -δ - (μStar - μ) * √(dfe3Discriminant b δ μStar μ ν ξ) := by linarith
    have hdet : (-(μStar - μ) * dfe3Noncompliant b δ μStar μ ν ξ - δ) *
          ((μStar - μ) * dfe3Compliant b δ μStar μ ν ξ - (ν + δ)) -
        (-(μStar - μ) * dfe3Compliant b δ μStar μ ν ξ + ν) *
          ((μStar - μ) * dfe3Noncompliant b δ μStar μ ν ξ) =
        δ * ((μStar - μ) * √(dfe3Discriminant b δ μStar μ ν ξ)) := by linear_combination δ * hdiff
    rw [htr, hdet]; exact ⟨by nlinarith, mul_pos hδ (mul_pos hm hR)⟩

/-- Exact determinant identity $\det(F - V) = (\det V)(1 - \mathscr{R}_0(s, s^*))$. -/
theorem dfeInfectiousMatrix_det_eq {β γ δ μStar α η μ ν s sStar : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hsStar : 0 ≤ sStar) :
    (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).det =
      (nextGenV γ δ μStar η μ ν sStar).det * (1 - reprodRatio β γ δ μStar α η μ ν s sStar) := by
  have hV := det_nextGenV_pos hγ hδ hη hμ hν hsStar
  rw [Matrix.det_fin_two, reprodRatio_def, det_nextGenV]
  simp only [dfeInfectiousMatrix_apply_00, dfeInfectiousMatrix_apply_01,
    dfeInfectiousMatrix_apply_10, dfeInfectiousMatrix_apply_11]
  have hV' : (γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν ≠ 0 :=
    det_nextGenV γ δ μStar η μ ν sStar ▸ hV.ne'
  field_simp [hV']; ring

/-- Exact Hurwitz equivalence for `dfeInfectiousMatrix`:
$F - V$ is Hurwitz stable iff $\mathscr{R}_0(s, s^*) < 1$. -/
theorem isHurwitzStable_dfeInfectiousMatrix_iff {β γ δ μStar α η μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η) (hμ : μ ≤ μStar)
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).IsHurwitzStable ↔
      reprodRatio β γ δ μStar α η μ ν s sStar < 1 := by
  have hV := det_nextGenV_pos hγ hδ hη hμ hν hsStar
  have hdet_eq := dfeInfectiousMatrix_det_eq (β := β) (α := α) (s := s) hγ hδ hη hμ hν hsStar
  rw [Matrix.isHurwitzStable_fin_two_iff]
  refine ⟨fun ⟨_, hdet⟩ ↦ by rwa [hdet_eq, mul_pos_iff_of_pos_left hV, sub_pos] at hdet,
    fun hR ↦ ?_⟩
  have hdet : 0 < (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).det := by
    rw [hdet_eq]; exact mul_pos hV (sub_pos.mpr hR)
  have hms : 0 ≤ (μStar - μ) * sStar := mul_nonneg (sub_nonneg.mpr hμ) hsStar
  have hV00 : 0 < γ + η + δ + (μStar - μ) * sStar := by linarith
  have hV11 : 0 < γ + ν + δ := by linarith
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hdetV_lt : (nextGenV γ δ μStar η μ ν sStar).det ≤
      (γ + η + δ + (μStar - μ) * sStar) * (γ + ν + δ) := by rw [det_nextGenV]; nlinarith
  have hnum : (nextGenV γ δ μStar η μ ν sStar).det *
      reprodRatio β γ δ μStar α η μ ν s sStar =
      (β * (1 - α) ^ 2 * s) * (γ + ν + δ) + (β * sStar) * (γ + η + δ + (μStar - μ) * sStar) +
        β * (1 - α) * s * ((μStar - μ) * sStar) + β * (1 - α) * ν * sStar := by
    rw [reprodRatio_def, det_nextGenV]
    have hV' : (γ + δ) * (γ + η + ν + δ + (μStar - μ) * sStar) + η * ν ≠ 0 :=
      det_nextGenV γ δ μStar η μ ν sStar ▸ hV.ne'
    field_simp [hV']; ring
  have hprod_lt := ((mul_lt_mul_of_pos_left hR hV).trans_eq (mul_one _)).trans_le hdetV_lt
  have hrem : 0 ≤ β * (1 - α) * s * ((μStar - μ) * sStar) + β * (1 - α) * ν * sStar := by
    positivity
  have hF00 : 0 ≤ β * (1 - α) ^ 2 * s := by positivity
  have h00_lt : β * (1 - α) ^ 2 * s < γ + η + δ + (μStar - μ) * sStar :=
    lt_of_mul_lt_mul_right (by linarith [mul_nonneg (mul_nonneg hβ hsStar) hV00.le]) hV11.le
  have h11_lt : β * sStar < γ + ν + δ :=
    lt_of_mul_lt_mul_right (by linarith [mul_nonneg hF00 hV11.le]) hV00.le
  exact ⟨by simp [Matrix.trace_fin_two]; linarith, hdet⟩

/-- Whenever `dfeBehavMatrix` is Hurwitz stable (plus biological parameter signs),
`dfeJacobianMatrix` is Hurwitz stable iff $\mathscr{R}_0(s, s^*) < 1$. -/
theorem isHurwitzStable_dfeJacobianMatrix_iff {β γ δ μStar α η μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η) (hμ : μ ≤ μStar)
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar)
    (hB : (dfeBehavMatrix δ μStar μ ν s sStar).IsHurwitzStable) :
    (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar).IsHurwitzStable ↔
      reprodRatio β γ δ μStar α η μ ν s sStar < 1 := by
  have hRrec := isHurwitzStable_dfeRecoveredMatrix hδ hν hμ hsStar
  rw [← isHurwitzStable_dfeInfectiousMatrix_iff hβ hγ hδ hα hη hμ hν hs hsStar]
  simp only [Matrix.isHurwitzStable_iff, dfeJacobianMatrix_charpoly, map_mul,
    mul_eq_zero] at hRrec hB ⊢
  exact ⟨fun h z hz ↦ h z (Or.inl (Or.inl hz)),
    fun hI z hz ↦ hz.elim (fun hz' ↦ hz'.elim (hI z) (hRrec z)) (hB z)⟩

/-- Whenever `dfeBehavMatrix` is Hurwitz stable and $\mathscr{R}_0(s, s^*) > 1$, the full
$6 \times 6$ Jacobian `dfeJacobianMatrix` is spectrally hyperbolic. -/
theorem isSpectrallyHyperbolic_dfeJacobianMatrix {β γ δ μStar α η μ ν s sStar : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 ≤ η) (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hsStar : 0 ≤ sStar)
    (hB : (dfeBehavMatrix δ μStar μ ν s sStar).IsHurwitzStable)
    (hR : 1 < reprodRatio β γ δ μStar α η μ ν s sStar) :
    (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar).IsSpectrallyHyperbolic := by
  have hdet_neg : (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).det < 0 := by
    rw [dfeInfectiousMatrix_det_eq hγ hδ hη hμ hν hsStar]
    exact mul_neg_of_pos_of_neg (det_nextGenV_pos hγ hδ hη hμ hν hsStar) (sub_neg.mpr hR)
  have hI_hyp : (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).IsSpectrallyHyperbolic := by
    rw [Matrix.isSpectrallyHyperbolic_iff]; intro z hz hre
    have hev : ((dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).map Complex.ofReal).charpoly.eval
        z = 0 := by
      have hmap : (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).map Complex.ofReal =
          (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).map (algebraMap ℝ ℂ) := rfl
      simpa [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap] using hz
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff] at hev
    have hre_eq := congrArg Complex.re hev
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, hre, zero_mul, sub_zero, mul_zero, zero_sub] at hre_eq
    have hdet_eq := Matrix.det_fin_two (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar)
    nlinarith [sq_nonneg z.im]
  have hR_hyp := (isHurwitzStable_dfeRecoveredMatrix hδ hν hμ hsStar).isSpectrallyHyperbolic
  have hB_hyp := hB.isSpectrallyHyperbolic
  rw [Matrix.isSpectrallyHyperbolic_iff] at hI_hyp hR_hyp hB_hyp ⊢
  intro z hz; rw [dfeJacobianMatrix_charpoly, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hz
  exact hz.elim (fun hz' ↦ hz'.elim (hI_hyp z) (hR_hyp z)) (hB_hyp z)

private lemma exists_nonneg_eigenvector_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 ≤ M 0 1) (h10 : 0 ≤ M 1 0) (hdet : M.det < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ (w₀ ≠ 0 ∨ w₁ ≠ 0) ∧
      M 0 0 * w₀ + M 0 1 * w₁ = lam * w₀ ∧ M 1 0 * w₀ + M 1 1 * w₁ = lam * w₁ ∧
      (M 1 0 = 0 → M 1 1 < 0 → w₁ = 0) := by
  let D : ℝ := M.trace ^ 2 - 4 * M.det; have hD_gt : M.trace ^ 2 < D := by dsimp [D]; linarith
  let lam : ℝ := (M.trace + √D) / 2
  have hlam : 0 < lam := by
    have hlt : |M.trace| < √D :=
      (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
    dsimp [lam]; linarith [neg_le_abs M.trace]
  have hquad : lam ^ 2 - M.trace * lam + M.det = 0 := by
    have hsq := Real.sq_sqrt (by linarith [sq_nonneg M.trace] : 0 ≤ D)
    dsimp [lam, D] at *; linear_combination (1 / 4 : ℝ) * hsq
  have hprod : (lam - M 0 0) * (lam - M 1 1) = M 0 1 * M 1 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hquad; linear_combination hquad
  have hsum : 0 < (lam - M 0 0) + (lam - M 1 1) := by
    rw [show (lam - M 0 0) + (lam - M 1 1) = 2 * lam - M.trace by rw [Matrix.trace_fin_two]; ring]
    dsimp [lam]; linarith [Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hD_gt)]
  have h00_le : 0 ≤ lam - M 0 0 := by by_contra h; rw [not_le] at h; nlinarith [mul_nonneg h01 h10]
  have h11_le : 0 ≤ lam - M 1 1 := by by_contra h; rw [not_le] at h; nlinarith [mul_nonneg h01 h10]
  refine ⟨lam, hlam, ?_⟩
  by_cases h01_pos : 0 < M 0 1
  · refine ⟨M 0 1, lam - M 0 0, h01_pos.le, h00_le, Or.inl h01_pos.ne', by ring,
      by linear_combination -hprod, fun h10_0 _ ↦ ?_⟩
    rw [h10_0, mul_zero] at hprod; exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
  · have h01_eq : M 0 1 = 0 := le_antisymm (not_lt.mp h01_pos) h01
    by_cases h10_pos : 0 < M 1 0
    · refine ⟨lam - M 1 1, M 1 0, h11_le, h10_pos.le, Or.inr h10_pos.ne', ?_, by ring,
        fun h10_0 _ ↦ False.elim (h10_pos.ne' h10_0)⟩
      rw [h01_eq, zero_mul] at hprod; rw [h01_eq, zero_mul, add_zero]; linear_combination -hprod
    · have h10_eq : M 1 0 = 0 := le_antisymm (not_lt.mp h10_pos) h10
      rw [h01_eq, zero_mul] at hprod
      rcases mul_eq_zero.mp hprod with h0 | h1
      · exact ⟨1, 0, zero_le_one, le_rfl, Or.inl one_ne_zero, by simp; linarith,
          by simp [h10_eq], fun _ _ ↦ rfl⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, Or.inr one_ne_zero, by simp [h01_eq],
          by simp; linarith, fun _ h11 ↦ False.elim (by linarith)⟩

private lemma exists_hurwitz_solve_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsHurwitzStable) {lam : ℝ} (hlam : 0 < lam) (r₀ r₃ : ℝ) :
    ∃ v₀ v₃ : ℝ,
      B 0 0 * v₀ + B 0 1 * v₃ + r₀ = lam * v₀ ∧ B 1 0 * v₀ + B 1 1 * v₃ + r₃ = lam * v₃ ∧
      (r₀ = 0 → B 0 1 = 0 → v₀ = 0) ∧ (r₃ = 0 → B 1 0 = 0 → v₃ = 0) ∧
      (0 ≤ B 0 1 → 0 ≤ B 1 0 → B 0 0 < 0 → B 1 1 < 0 → 0 ≤ r₀ → 0 ≤ r₃ → 0 ≤ v₀ ∧ 0 ≤ v₃) := by
  rw [Matrix.isHurwitzStable_fin_two_iff] at hB; rcases hB with ⟨hB_tr, hB_det⟩
  let D : ℝ := lam ^ 2 - B.trace * lam + B.det; have hD : 0 < D := by dsimp [D]; nlinarith
  let v₀ : ℝ := ((lam - B 1 1) * r₀ + B 0 1 * r₃) / D
  let v₃ : ℝ := (B 1 0 * r₀ + (lam - B 0 0) * r₃) / D
  refine ⟨v₀, v₃, ?_, ?_, fun h0 h01 ↦ by simp [v₀, h0, h01], fun h3 h10 ↦ by simp [v₃, h3, h10],
    fun h01 h10 h00 h11 hr0 hr3 ↦
      ⟨div_nonneg (add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg h01 hr3)) hD.le,
       div_nonneg (add_nonneg (mul_nonneg h10 hr0) (mul_nonneg (by linarith) hr3)) hD.le⟩⟩ <;>
    · dsimp [v₀, v₃]; field_simp [hD.ne']
      dsimp [D]; rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring

/-- Explicit positive real eigenvalue and eigenvector lift for `dfeJacobianMatrix` whenever
`dfeBehavMatrix` is Hurwitz stable and $\mathscr{R}_0(s, s^*) > 1$. -/
theorem exists_pos_eigenpair_dfeJacobianMatrix {β γ δ μStar α η μ ν s sStar : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hμ : μ ≤ μStar) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar)
    (hB : (dfeBehavMatrix δ μStar μ ν s sStar).IsHurwitzStable)
    (hR : 1 < reprodRatio β γ δ μStar α η μ ν s sStar) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ v : E₆, v ≠ 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (dfeJacobianMatrix δ β γ μStar α η μ ν s sStar) v =
        lam • v ∧
      (∀ j : Fin 6, j ≠ 0 → j ≠ 3 → 0 ≤ v j) ∧
      (s = 0 → ν = 0 → v 0 = 0) ∧ (sStar = 0 → v 3 = 0) := by
  have hm : 0 ≤ μStar - μ := sub_nonneg.mpr hμ; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hdet : (dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar).det < 0 := by
    rw [dfeInfectiousMatrix_det_eq hγ hδ hη hμ hν hsStar]
    exact mul_neg_of_pos_of_neg (det_nextGenV_pos hγ hδ hη hμ hν hsStar) (sub_neg.mpr hR)
  have hM01 : 0 ≤ dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 0 1 := by
    rw [dfeInfectiousMatrix_apply_01]; positivity
  have hM10 : 0 ≤ dfeInfectiousMatrix β γ δ μStar α η μ ν s sStar 1 0 := by
    rw [dfeInfectiousMatrix_apply_10]; positivity
  obtain ⟨lam, hlam, w₀, w₁, hw₀, hw₁, hw_ne, heq_I, heq_IStar, hw₁_0⟩ :=
    exists_nonneg_eigenvector_fin_two hM01 hM10 hdet
  have hw₁_sStar : sStar = 0 → w₁ = 0 := fun hs0 ↦
    hw₁_0 (by rw [dfeInfectiousMatrix_apply_10, hs0, mul_zero, mul_zero, add_zero])
      (by rw [dfeInfectiousMatrix_apply_11, hs0, mul_zero, zero_sub]; linarith)
  obtain ⟨v₂, v₅, heq_R, heq_RStar, _, hv₅_0, hv₂₅_nn⟩ :=
    exists_hurwitz_solve_fin_two (isHurwitzStable_dfeRecoveredMatrix hδ hν hμ hsStar) hlam
      ((γ + η) * w₀) (γ * w₁)
  have hv₂₅ : 0 ≤ v₂ ∧ 0 ≤ v₅ := by
    simp only [dfeRecoveredMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hv₂₅_nn
    exact hv₂₅_nn hν (mul_nonneg hm hsStar) (by linarith [mul_nonneg hm hsStar])
      (by linarith) (by positivity) (by positivity)
  have hv₅_sStar : sStar = 0 → v₅ = 0 := fun hs0 ↦
    hv₅_0 (by rw [hw₁_sStar hs0, mul_zero]) (by simp [dfeRecoveredMatrix, hs0])
  let r₀ : ℝ := -β * (1 - α) ^ 2 * s * w₀ +
    (-β * (1 - α) * s - (μStar - μ) * s) * w₁ - (μStar - μ) * s * v₅
  let r₃ : ℝ := -β * (1 - α) * sStar * w₀ +
    (-β * sStar + (μStar - μ) * s) * w₁ + (μStar - μ) * s * v₅
  obtain ⟨v₀, v₃, heq_S, heq_SStar, hv₀_0, hv₃_0, _⟩ := exists_hurwitz_solve_fin_two hB hlam r₀ r₃
  let v : E₆ := WithLp.toLp 2 ![v₀, w₀, v₂, v₃, w₁, v₅]
  have hv0 : v.ofLp 0 = v₀ := rfl; have hv1 : v.ofLp 1 = w₀ := rfl; have hv2 : v.ofLp 2 = v₂ := rfl
  have hv3 : v.ofLp 3 = v₃ := rfl; have hv4 : v.ofLp 4 = w₁ := rfl; have hv5 : v.ofLp 5 = v₅ := rfl
  refine ⟨lam, hlam, v, fun h0 ↦ hw_ne.elim (fun h ↦ h (hv1 ▸ by simp [h0]))
    (fun h ↦ h (hv4 ▸ by simp [h0])), ?_, ?_,
    fun hs0 hν0 ↦ hv₀_0 (by dsimp [r₀]; rw [hs0]; ring) (by simp [dfeBehavMatrix, hs0, hν0]),
    fun hs0 ↦ hv₃_0 (by dsimp [r₃]; rw [hs0, hw₁_sStar hs0, hv₅_sStar hs0]; ring)
      (by simp [dfeBehavMatrix, hs0])⟩
  · ext i
    rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_six,
      dfeJacobianMatrix]
    rw [dfeInfectiousMatrix_apply_00, dfeInfectiousMatrix_apply_01] at heq_I
    rw [dfeInfectiousMatrix_apply_10, dfeInfectiousMatrix_apply_11] at heq_IStar
    simp only [dfeRecoveredMatrix, dfeBehavMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, r₀, r₃] at heq_R heq_RStar heq_S heq_SStar
    fin_cases i <;> simp only [Matrix.of_apply, hv0, hv1, hv2, hv3, hv4, hv5, dfeJacEntry,
      Fin.isValue, Fin.reduceFinMk, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zero_mul, add_zero,
      zero_add] <;> linarith
  · intro j hj0 hj3; fin_cases j <;>
      [exact absurd rfl hj0; exact hw₀; exact hv₂₅.1;
       exact absurd rfl hj3; exact hw₁; exact hv₂₅.2]

end Papers.arxiv_2509_09075
