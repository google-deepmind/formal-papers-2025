module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v2), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.ExogenousTrace
public import Papers.arxiv_2509_00956.GelbrichAmbiguity
public import Papers.arxiv_2509_00956.PurifiedLQG
public import Papers.arxiv_2509_00956.SinkhornGelbrich
public import Papers.arxiv_2509_00956.TraceReformulation

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Conic SDP Reformulation of the Finite-Dimensional Trace Lower Bound

This module formalizes the inner dual linear matrix inequality (Eq. (16)), the
repaired Schur-complement / log-determinant reformulation of the entropy-regularized Gelbrich
divergence constraint, and the full conic semidefinite reformulation of the finite-dimensional
trace lower bound (Proposition 5) from Appendix Proposition 5 of
arXiv:2509.00956v2, under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2509.00956».innerDualFeasible` and
  `Papers.«arxiv-2509.00956».innerDualObjective`: feasible set and objective of the inner dual
  semidefinite program (Eq. (16)).
* `Papers.«arxiv-2509.00956».ConicProgramFeasible` and
  `Papers.«arxiv-2509.00956».conicProgramValue`: feasible predicate and optimal value of the
  repaired conic SDP reformulation (Proposition 5).

## Main statements

* `Papers.«arxiv-2509.00956».inner_dual_weak_duality`,
  `Papers.«arxiv-2509.00956».inner_dual_strong_duality`, and
  `Papers.«arxiv-2509.00956».isGreatest_innerDualObjective`: weak duality, strong duality, and
  explicit dual attainment for Eq. (16).
* `Papers.«arxiv-2509.00956».entropyRegGelbrich_le_iff_lmi`: exact LMI equivalence for the
  entropy-regularized Gelbrich ball constraint `G_ε(S₁, M) ≤ ρ` (`0 < ε`).
* `Papers.«arxiv-2509.00956».conicProgramFeasible_iff` and
  `Papers.«arxiv-2509.00956».traceLowerValue_eq_conicProgramValue`: exact equivalence between
  the finite-dimensional maximin trace program and the conic SDP
  (Proposition 5).

## Source correspondence

* Appendix (Eq. (16)): `innerDualFeasible`, `innerDualObjective`,
  `inner_dual_weak_duality`, `inner_dual_strong_duality`, `isGreatest_innerDualObjective`.
* Appendix (Proposition 5): `entropyRegGelbrich_le_iff_lmi`,
  `ConicProgramFeasible`, `conicProgramFeasible_iff`, `conicProgramValue`,
  `traceLowerValue_eq_conicProgramValue`.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open Matrix Real Filter Topology
open scoped MatrixOrder RealInnerProductSpace

section InnerDualLMI

variable {T d m p : ℕ}

/-- Feasible set of `(Γ, F)` in the inner dual semidefinite program (Eq. (16)) at
noise covariances `(Wmat, Vmat)`. -/
def innerDualFeasible (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    Set (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ×
      Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) :=
  { x | x.1 ∈ strictUpperSubmodule T m p ∧ x.2.PosSemidef ∧
    (Matrix.fromBlocks x.2
      ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
        (1 / 2 : ℝ) • x.1)
      ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
        (1 / 2 : ℝ) • x.1)ᵀ
      (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)).PosSemidef }

/-- Definitional unfolding of `innerDualFeasible`. -/
theorem innerDualFeasible_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    innerDualFeasible plant Q Wmat Vmat =
      { x | x.1 ∈ strictUpperSubmodule T m p ∧ x.2.PosSemidef ∧
        (Matrix.fromBlocks x.2
          ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
            (1 / 2 : ℝ) • x.1)
          ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
            (1 / 2 : ℝ) • x.1)ᵀ
          (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)).PosSemidef } := by
  let _ := plant; rw [innerDualFeasible]

/-- Membership characterization for `innerDualFeasible`. -/
@[simp]
theorem mem_innerDualFeasible (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)
    (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) :
    (Γ, F) ∈ innerDualFeasible plant Q Wmat Vmat ↔
      Γ ∈ strictUpperSubmodule T m p ∧ F.PosSemidef ∧
        (Matrix.fromBlocks F
          ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
            (1 / 2 : ℝ) • Γ)
          ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
            (1 / 2 : ℝ) • Γ)ᵀ
          (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)).PosSemidef := by
  rw [innerDualFeasible_def (plant := plant)]; rfl

/-- Objective function `\mathrm{Tr}(G^\top Q G W) - \mathrm{Tr}(M^{-1} F)` of the inner dual
semidefinite program (Eq. (16)). -/
def innerDualObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) : ℝ :=
  ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
    ((traceMatrixM plant Q R)⁻¹ * F).trace

/-- Definitional unfolding of `innerDualObjective`. -/
theorem innerDualObjective_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) :
    innerDualObjective plant Q R Wmat F =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
        ((traceMatrixM plant Q R)⁻¹ * F).trace := by
  let _ := plant; rw [innerDualObjective]

private lemma trace_quad_expansion (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ} (hW : Wmat.IsHermitian)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    let B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
    (traceMatrixF1 plant Q R U * Wmat).trace + (traceMatrixF2 plant Q R U * Vmat).trace =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
        (Uᵀ * M * U * S).trace + 2 * (Uᵀ * B).trace := by
  intro M S B
  have hQtr : (stackedQ Q)ᵀ = stackedQ Q := (posSemidef_stackedQ hQ).isHermitian.eq
  have hWtr : Wmatᵀ = Wmat := hW.eq
  have h1 : ((stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant * Wmat).trace =
      (Uᵀ * stackedR R * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
    calc ((stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Uᵀ * stackedR R * U * stackedD plant * Wmat)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᵀ * stackedR R * U * stackedD plant * Wmat * (stackedD plant)ᵀ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Uᵀ * stackedR R * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
  have h2a : ((stackedD plant)ᵀ * Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
      stackedG plant * Wmat).trace = (Uᵀ * B).trace := by
    calc ((stackedD plant)ᵀ * Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedG plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat)).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat *
            (stackedD plant)ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Uᵀ * B).trace := by dsimp only [B]; simp only [Matrix.mul_assoc]
  have h2b : ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * U *
      stackedD plant * Wmat).trace = (Uᵀ * B).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQtr, hWtr, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Wmat _]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
    dsimp only [B]; simp only [Matrix.mul_assoc]
  have hF1 : (traceMatrixF1 plant Q R U * Wmat).trace =
      (Uᵀ * M * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      2 * (Uᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
    have h2 : ((stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * U * stackedD plant + stackedG plant) * Wmat).trace =
        (Uᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * U *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        2 * (Uᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
      have hquadH : ((stackedD plant)ᵀ * Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedH plant * U * stackedD plant * Wmat).trace =
          (Uᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * U *
            (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
        simp only [Matrix.mul_assoc]
      have hexp : ((stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          (stackedH plant * U * stackedD plant + stackedG plant) * Wmat).trace =
          ((stackedD plant)ᵀ * Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedH plant * U * stackedD plant * Wmat).trace +
          ((stackedD plant)ᵀ * Uᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * U *
            stackedD plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.trace_add, Matrix.mul_assoc]
        ring
      rw [hexp, hquadH, h2a, h2b]; ring
    have hMsum : (Uᵀ * M * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace =
        (Uᵀ * stackedR R * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        (Uᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * U *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
      simp only [M, traceMatrixM_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
        Matrix.mul_assoc]
    rw [traceMatrixF1_def, Matrix.add_mul, Matrix.trace_add, h1, h2, hMsum]
    ring
  have hF2 : (traceMatrixF2 plant Q R U * Vmat).trace = (Uᵀ * M * U * Vmat).trace := by
    rw [traceMatrixF2_def]
    simp only [M, traceMatrixM_def, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_assoc]
  have hSsum : (Uᵀ * M * U * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      (Uᵀ * M * U * Vmat).trace = (Uᵀ * M * U * S).trace := by
    simp only [S, Matrix.mul_add, Matrix.trace_add]
  linarith

private lemma posDef_schurSum {T d p : ℕ} (plant : LtvPlant T d m p)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef) :
    (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat).PosDef := by
  have hDWD : (stackedD plant * Wmat * (stackedD plant)ᵀ).PosSemidef := by
    simpa [Matrix.transpose_transpose] using
      posSemidef_conj_transpose hW.posSemidef (stackedD (T := T) plant)ᵀ
  have h := hV.add_posSemidef hDWD
  rwa [add_comm Vmat _] at h

private lemma traceObjective_eq_innerDual_completion (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef)
    {Γ U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hΓ : Γ ∈ strictUpperSubmodule T m p) (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    let B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
    let X := B + (1 / 2 : ℝ) • Γ
    let UΓ := -M⁻¹ * X * S⁻¹
    traceObjective plant Q R U q Wmat Vmat =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
        (M⁻¹ * X * S⁻¹ * Xᵀ).trace +
        ((U - UΓ)ᵀ * M * (U - UΓ) * S).trace + ⟪q, M.toEuclideanLin q⟫ := by
  intro M S B X UΓ
  have hM : M.PosDef := posDef_traceMatrixM plant Q R hQ hR
  have hS : S.PosDef := posDef_schurSum plant hW hV
  have hMtr : Mᵀ = M := hM.isHermitian.eq
  have hStr : Sᵀ = S := hS.isHermitian.eq
  have hMinv_tr : (M⁻¹)ᵀ = M⁻¹ := hM.inv.isHermitian.eq
  have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.eq
  have hMmul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hSinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have horth : (Uᵀ * Γ).trace = 0 := by
    have h0 := trace_mul_transpose_eq_zero_of_mem_causalLin_of_mem_strictUpper hU hΓ
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rwa [Matrix.trace_mul_comm]
  have hXB : (Uᵀ * B).trace = (Uᵀ * X).trace := by
    dsimp only [X]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      horth, mul_zero, add_zero]
  have hMUΓS : M * UΓ * S = -X := by
    calc M * UΓ * S
        = -(M * M⁻¹) * X * (S⁻¹ * S) := by
          dsimp only [UΓ]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -X := by rw [hMmul, hSinv, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one]
  have hUΓtr : UΓᵀ = -S⁻¹ * Xᵀ * M⁻¹ := by
    dsimp only [UΓ]
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, hMinv_tr, hSinv_tr, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hquadUΓ : (UΓᵀ * M * UΓ * S).trace = (M⁻¹ * X * S⁻¹ * Xᵀ).trace := by
    calc (UΓᵀ * M * UΓ * S).trace
        = (UΓᵀ * (M * UΓ * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((-S⁻¹ * Xᵀ * M⁻¹) * (-X)).trace := by rw [hUΓtr, hMUΓS]
      _ = ((S⁻¹ * Xᵀ) * (M⁻¹ * X)).trace := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = ((M⁻¹ * X) * (S⁻¹ * Xᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (M⁻¹ * X * S⁻¹ * Xᵀ).trace := by simp only [Matrix.mul_assoc]
  have hcross1 : (Uᵀ * X).trace = -(Uᵀ * M * UΓ * S).trace := by
    calc (Uᵀ * X).trace
        = (-(Uᵀ * (-X))).trace := by simp only [Matrix.mul_neg, neg_neg]
      _ = -(Uᵀ * (M * UΓ * S)).trace := by rw [← hMUΓS, Matrix.trace_neg]
      _ = -(Uᵀ * M * UΓ * S).trace := by simp only [Matrix.mul_assoc]
  have hcross2 : (UΓᵀ * M * U * S).trace = (Uᵀ * M * UΓ * S).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMtr, hStr, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S _]
    simp only [Matrix.mul_assoc]
  have hcomp : ((U - UΓ)ᵀ * M * (U - UΓ) * S).trace =
      (Uᵀ * M * U * S).trace - 2 * (Uᵀ * M * UΓ * S).trace + (UΓᵀ * M * UΓ * S).trace := by
    rw [Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc] at hcross2
    linarith [hcross2]
  rw [traceObjective_def,
    trace_quad_expansion plant Q R hQ hW.isHermitian U Vmat, hXB, hcross1]
  linarith [hcomp, hquadUΓ]

/-- Weak duality for the inner dual LMI (Eq. (16)): every dual-feasible `(Γ, F)`
lower-bounds `traceObjective plant Q R U q Wmat Vmat` for every causal `U` and offset `q`. -/
theorem inner_dual_weak_duality (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef)
    {Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    {F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ}
    (hfeas : (Γ, F) ∈ innerDualFeasible plant Q Wmat Vmat)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    innerDualObjective plant Q R Wmat F ≤ traceObjective plant Q R U q Wmat Vmat := by
  obtain ⟨hΓ, _, hblock⟩ := (mem_innerDualFeasible plant Q Wmat Vmat Γ F).mp hfeas
  have hM : (traceMatrixM plant Q R).PosDef := posDef_traceMatrixM plant Q R hQ hR
  have hS : (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat).PosDef :=
    posDef_schurSum plant hW hV
  have hschur := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp
    hblock).2.2
  rw [Matrix.hermitianPseudoInverse_of_posDef hS] at hschur
  have htr : 0 ≤ ((traceMatrixM plant Q R)⁻¹ *
      (F - ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
          (1 / 2 : ℝ) • Γ) *
        (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)⁻¹ *
        ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ +
          (1 / 2 : ℝ) • Γ)ᵀ)).trace :=
    trace_mul_nonneg_of_posSemidef hM.inv.posSemidef hschur
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc] at htr
  set S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
  set B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
  set X := B + (1 / 2 : ℝ) • Γ
  set UΓ := -(traceMatrixM plant Q R)⁻¹ * X * S⁻¹
  have h1 : 0 ≤ ((U - UΓ)ᵀ * traceMatrixM plant Q R * (U - UΓ) * S).trace :=
    trace_mul_nonneg_of_posSemidef
      (posSemidef_conj_transpose hM.posSemidef (U - UΓ)) hS.posSemidef
  have h2 : 0 ≤ ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hM.posSemidef q
  have hcomp := traceObjective_eq_innerDual_completion plant Q R hQ hR hW hV hΓ hU q
  rw [innerDualObjective_def]
  dsimp only [UΓ, S, X, B] at h1
  simp only [Matrix.mul_assoc] at hcomp htr h1 ⊢
  linarith

/-- Attainment of the inner dual supremum (`IsGreatest`) at the KKT multiplier `(Γopt, Fopt)`. -/
theorem isGreatest_innerDualObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef) :
    ∃ Γ F, (Γ, F) ∈ innerDualFeasible plant Q Wmat Vmat ∧
      IsGreatest
        { val : ℝ | ∃ Γ' F', (Γ', F') ∈ innerDualFeasible plant Q Wmat Vmat ∧
          val = innerDualObjective plant Q R Wmat F' }
        (innerDualObjective plant Q R Wmat F) ∧
      innerDualObjective plant Q R Wmat F =
        sInf { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
          ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
            c = traceObjective plant Q R U q Wmat Vmat } := by
  obtain ⟨Uopt, hUopt, _, hmin, Γ, hΓ, _, hval⟩ :=
    exists_kkt_multiplier_of_posDef plant Q R hQ hR hW hV
  set S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
  set B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
  set X := B + (1 / 2 : ℝ) • Γ
  set F := X * S⁻¹ * Xᵀ
  have hS : S.PosDef := posDef_schurSum plant hW hV
  have hF : F.PosSemidef := by
    simpa only [F, Matrix.transpose_transpose] using
      posSemidef_conj_transpose hS.inv.posSemidef Xᵀ
  have hblock : (Matrix.fromBlocks F X Xᵀ S).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
    refine ⟨hS.posSemidef, ?_, ?_⟩
    · rw [Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef hS, Matrix.mul_zero]
    · rw [Matrix.hermitianPseudoInverse_of_posDef hS]
      simp only [F, sub_self, Matrix.PosSemidef.zero]
  have hfeas : (Γ, F) ∈ innerDualFeasible plant Q Wmat Vmat :=
    (mem_innerDualFeasible plant Q Wmat Vmat Γ F).mpr ⟨hΓ, hF, hblock⟩
  have hobj_eq : innerDualObjective plant Q R Wmat F =
      traceObjective plant Q R Uopt 0 Wmat Vmat := by
    rw [innerDualObjective_def, hval]
    simp only [F, Matrix.mul_assoc]
  have hglb : IsGLB
      { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
        ∃ q : EuclideanSpace ℝ (Fin T × Fin m), c = traceObjective plant Q R U q Wmat Vmat }
      (traceObjective plant Q R Uopt 0 Wmat Vmat) := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro c ⟨U, hU, q, rfl⟩
      exact hmin U hU q
    · exact hc ⟨Uopt, hUopt, 0, rfl⟩
  have hlub : IsGreatest
      { val : ℝ | ∃ Γ' F', (Γ', F') ∈ innerDualFeasible plant Q Wmat Vmat ∧
        val = innerDualObjective plant Q R Wmat F' }
      (innerDualObjective plant Q R Wmat F) := by
    refine ⟨⟨Γ, F, hfeas, rfl⟩, ?_⟩
    rintro val ⟨Γ', F', hfeas', rfl⟩
    rw [hobj_eq]
    exact inner_dual_weak_duality plant Q R hQ hR hW hV hfeas' hUopt 0
  exact ⟨Γ, F, hfeas, hlub, hobj_eq.trans (hglb.csInf_eq ⟨_, Uopt, hUopt, 0, rfl⟩).symm⟩

/-- Strong duality between the inner LQG minimization and the inner dual LMI
(Eq. (16)) at positive-definite noise covariances `(Wmat, Vmat)`. -/
theorem inner_dual_strong_duality (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef) :
    sInf { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
        ∃ q : EuclideanSpace ℝ (Fin T × Fin m), c = traceObjective plant Q R U q Wmat Vmat } =
      sSup { val : ℝ | ∃ Γ F, (Γ, F) ∈ innerDualFeasible plant Q Wmat Vmat ∧
        val = innerDualObjective plant Q R Wmat F } := by
  obtain ⟨_, _, _, hgreat, hinf⟩ :=
    isGreatest_innerDualObjective plant Q R hQ hR hW hV
  exact hinf.symm.trans hgreat.csSup_eq.symm

end InnerDualLMI

section GelbrichLMI

open scoped ContinuousFunctionalCalculus

private lemma posDef_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨CFC.sqrt_nonneg A, hA.isStrictlyPositive.isUnit_cfcSqrt A⟩

private lemma loewner_le_of_sq_le {n : ℕ} {E D : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosSemidef) (hD : D.PosDef) (hsq : E * E ≤ D * D) : E ≤ D := by
  rw [Matrix.le_iff]
  have hH : (D - E).IsHermitian := hD.isHermitian.sub hE.isHermitian
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra! hlt
  simp only [Pi.zero_apply] at hlt
  let v : Fin n → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv_eig : (D - E) *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have h0 : hH.eigenvectorBasis i = 0 := by
      ext k
      exact congrFun hv0 k
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hDpE : (D + E).PosDef := hD.add_posSemidef hE
  have hquad_pos : 0 < star v ⬝ᵥ (D + E) *ᵥ v := hDpE.dotProduct_mulVec_pos hv_ne
  have hdiff_nonneg : 0 ≤ star v ⬝ᵥ (D * D - E * E) *ᵥ v :=
    (Matrix.le_iff.mp hsq).dotProduct_mulVec_nonneg v
  have hid : (D + E) * (D - E) + (D - E) * (D + E) = (2 : ℝ) • (D * D - E * E) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  have hDpE_T : (D + E)ᵀ = D + E := by simpa using hDpE.isHermitian.eq
  have hH_T : (D - E)ᵀ = D - E := by simpa using hH.eq
  have h1 : star v ⬝ᵥ ((D + E) * (D - E)) *ᵥ v =
      hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    calc star v ⬝ᵥ ((D + E) * (D - E)) *ᵥ v
        = (v ᵥ* (D + E)) ⬝ᵥ ((D - E) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
      _ = ((D + E) *ᵥ v) ⬝ᵥ (hH.eigenvalues i • v) := by
          rw [← Matrix.mulVec_transpose, hDpE_T, hv_eig]
      _ = hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
          rw [dotProduct_smul, dotProduct_comm, smul_eq_mul, star_trivial]
  have h2 : star v ⬝ᵥ ((D - E) * (D + E)) *ᵥ v =
      hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    calc star v ⬝ᵥ ((D - E) * (D + E)) *ᵥ v
        = (v ᵥ* (D - E)) ⬝ᵥ ((D + E) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
      _ = (hH.eigenvalues i • v) ⬝ᵥ ((D + E) *ᵥ v) := by
          rw [← Matrix.mulVec_transpose, hH_T, hv_eig]
      _ = hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
          rw [smul_dotProduct, smul_eq_mul, star_trivial]
  have hsum : 2 * (star v ⬝ᵥ (D * D - E * E) *ᵥ v) =
      2 * hH.eigenvalues i * (star v ⬝ᵥ (D + E) *ᵥ v) := by
    have hcongr := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ star v ⬝ᵥ M *ᵥ v) hid
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hcongr
    linarith [hcongr, h1, h2]
  nlinarith

private lemma gelbrichD_props {n : ℕ} {S₁ M : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hM : M.PosDef) {ε : ℝ} (hε : 0 < ε) :
    let D := gelbrichD S₁ M ε
    D.PosDef ∧
      D * D = CFC.sqrt S₁ * M * CFC.sqrt S₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) = CFC.sqrt S₁ * M * CFC.sqrt S₁ := by
  intro D
  have hR₁ : (CFC.sqrt S₁).PosDef := posDef_cfcSqrt hS₁
  have hstar : star (CFC.sqrt S₁) = CFC.sqrt S₁ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR₁.isHermitian.eq
  have hsand : (CFC.sqrt S₁ * M * CFC.sqrt S₁).PosDef := by
    simpa only [hstar] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hR₁.isUnit).mpr hM
  have hX : (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    hsand.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
  have hD : D.PosDef := by
    dsimp only [D]
    rw [gelbrichD_def]
    exact posDef_cfcSqrt hX
  have hD_sq : D * D = CFC.sqrt S₁ * M * CFC.sqrt S₁ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [D]
    rw [gelbrichD_def]
    exact CFC.sqrt_mul_sqrt_self _ hX.posSemidef.nonneg
  have hdiff_mul : (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      CFC.sqrt S₁ * M * CFC.sqrt S₁ := by
    calc (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ))
        = D * D - (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          module
      _ = CFC.sqrt S₁ * M * CFC.sqrt S₁ := by rw [hD_sq, add_sub_cancel_right]
  have hle_in : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (ε ^ 2 / 16) ≤
      CFC.sqrt S₁ * M * CFC.sqrt S₁ + (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact le_add_of_nonneg_left hsand.posSemidef.nonneg
  have hle_D : (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ D := by
    have hsqrt_eq : √(ε ^ 2 / 16) = ε / 4 := by
      rw [show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← Algebra.algebraMap_eq_smul_one, ← hsqrt_eq]
    dsimp only [D]
    rw [gelbrichD_def]
    exact CFC.algebraMap_le_sqrt hle_in
  have hdet_ne : (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
    intro hzero
    have hprod : (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det *
        (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
        (CFC.sqrt S₁ * M * CFC.sqrt S₁).det := by
      rw [← Matrix.det_mul, hdiff_mul]
    rw [hzero, zero_mul] at hprod
    exact hsand.det_pos.ne' hprod.symm
  have hD_sub : (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨sub_nonneg.mpr hle_D,
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)⟩
  have hD_add : (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    hD.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))
  exact ⟨hD, hD_sq, hD_sub, hD_add, hdiff_mul⟩

private lemma entropyRegGelbrich_eq_trace_sub_log_det {n : ℕ}
    {S S₁ M : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hM : M.PosDef) {ε : ℝ} (hε : 0 < ε) :
    let D := gelbrichD S₁ M ε
    entropyRegGelbrich S S₁ M ε =
      S₁.trace + (M - (2 : ℝ) • D + (ε / 2) • (S⁻¹ * M)).trace -
        (ε / 2) * Real.log (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det -
        (ε / 2) * ((n : ℝ) * Real.log (ε / 2) - Real.log (S₁ * S).det) := by
  intro D
  obtain ⟨_, _, hD_sub, hD_add, hdiff_mul⟩ := gelbrichD_props hS₁ hM hε
  have hR₁sq : CFC.sqrt S₁ * CFC.sqrt S₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hdet_prod : (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det *
      (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = S₁.det * M.det := by
    rw [← Matrix.det_mul, hdiff_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, hR₁sq]
  have hlog_prod :
      Real.log (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det +
        Real.log (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      Real.log S₁.det + Real.log M.det := by
    rw [← Real.log_mul hD_sub.det_pos.ne' hD_add.det_pos.ne', hdet_prod,
      Real.log_mul hS₁.det_pos.ne' hM.det_pos.ne']
  have hlog_S : Real.log (S.det / M.det) = Real.log S.det - Real.log M.det :=
    Real.log_div hS.det_pos.ne' hM.det_pos.ne'
  have hlog_S1S : Real.log (S₁ * S).det = Real.log S₁.det + Real.log S.det := by
    rw [Matrix.det_mul, Real.log_mul hS₁.det_pos.ne' hS.det_pos.ne']
  have hlog_pow :
      Real.log ((2 / ε) ^ n * (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det) =
        -(n : ℝ) * Real.log (ε / 2) +
          Real.log (D + (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    rw [Real.log_mul (pow_pos (div_pos two_pos hε) n).ne' hD_add.det_pos.ne', Real.log_pow,
      show (2 / ε : ℝ) = (ε / 2)⁻¹ by ring, Real.log_inv]
    ring
  have htr_eq : (M - (2 : ℝ) • D + (ε / 2) • (S⁻¹ * M)).trace =
      M.trace - 2 * D.trace + (ε / 2) * (S⁻¹ * M).trace := by
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [entropyRegGelbrich_def, htr_eq, hlog_S, hlog_pow, hlog_S1S]
  linear_combination (ε / 2) * hlog_prod

/-- Exact Schur-complement and log-determinant LMI reformulation of `G_ε(S₁, M) ≤ ρ` for
`0 < ε`, including the repaired strict positive-definiteness constraint `E - (ε / 4) • 1 ≻ 0`. -/
theorem entropyRegGelbrich_le_iff_lmi {n : ℕ}
    {S S₁ M : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hS₁ : S₁.PosDef) (hM : M.PosDef)
    {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    entropyRegGelbrich S S₁ M ε ≤ ρ ↔
      ∃ E : Matrix (Fin n) (Fin n) ℝ,
        E.PosSemidef ∧
        (E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
        (Matrix.fromBlocks
          (CFC.sqrt S₁ * M * CFC.sqrt S₁ +
            (ε ^ 2 / 16) • (1 : Matrix (Fin n) (Fin n) ℝ))
          E E 1).PosSemidef ∧
        (M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M)).trace -
            (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤
          ρ - S₁.trace +
            (ε / 2) * ((n : ℝ) * Real.log (ε / 2) - Real.log (S₁ * S).det) := by
  set D := gelbrichD S₁ M ε
  obtain ⟨hD, hD_sq, hD_sub, _, _⟩ := gelbrichD_props hS₁ hM hε
  have hEq := entropyRegGelbrich_eq_trace_sub_log_det hS hS₁ hM hε
  constructor
  · intro hle
    refine ⟨D, hD.posSemidef, hD_sub, ?_, by linarith⟩
    have hDT : Dᵀ = D := by simpa using hD.isHermitian.eq
    rw [← hD_sq]
    nth_rw 2 [← hDT]
    rw [Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂]
    refine ⟨Matrix.PosDef.one.posSemidef, ?_, ?_⟩
    · rw [Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef Matrix.PosDef.one, Matrix.mul_zero]
    · rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one, Matrix.mul_one,
        hDT, sub_self]
      exact Matrix.PosSemidef.zero
  · rintro ⟨E, hE, hEsub, hblock, hineq⟩
    have hET : Eᵀ = E := by simpa using hE.isHermitian.eq
    have hblock' : (Matrix.fromBlocks (D * D) E Eᵀ 1).PosSemidef := by
      rw [hD_sq]
      simpa only [hET] using hblock
    have hschur := (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp
      hblock').2.2
    rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one, Matrix.mul_one,
      hET] at hschur
    have hsq : E * E ≤ D * D := Matrix.le_iff.mpr hschur
    have hED : E ≤ D := loewner_le_of_sq_le hE hD hsq
    have htr_le : E.trace ≤ D.trace := by
      have h := (Matrix.le_iff.mp hED).trace_nonneg
      rw [Matrix.trace_sub] at h
      linarith
    have hsub_le : E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      sub_le_sub_right hED _
    have hdet_le : (E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤
        (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      hEsub.posSemidef.det_le_det hsub_le
    have hlog_le : Real.log (E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤
        Real.log (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      Real.log_le_log hEsub.det_pos hdet_le
    have hmul : (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≤
        (ε / 2) * Real.log (D - (ε / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have htrE : (M - (2 : ℝ) • E + (ε / 2) • (S⁻¹ * M)).trace =
        M.trace - 2 * E.trace + (ε / 2) * (S⁻¹ * M).trace := by
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htrD : (M - (2 : ℝ) • D + (ε / 2) • (S⁻¹ * M)).trace =
        M.trace - 2 * D.trace + (ε / 2) * (S⁻¹ * M).trace := by
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    linarith

end GelbrichLMI

section Prop5ConicReformulation

open scoped ContinuousFunctionalCalculus

variable {T d m p : ℕ}

/-- Feasible predicate for the repaired conic SDP reformulation (Proposition 5)
of the finite-dimensional trace lower bound (Eq. (10)). -/
def ConicProgramFeasible (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
    (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (Ex₀ : Matrix (Fin d) (Fin d) ℝ) (Ew : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Ev : Fin T → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Γ ∈ strictUpperSubmodule T m p ∧
  F.PosSemidef ∧
  X₀.PosDef ∧
  (∀ t, (W t).PosDef) ∧
  (∀ t, (V t).PosDef) ∧
  Ex₀.PosSemidef ∧
  (Ex₀ - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
  (Matrix.fromBlocks
    (CFC.sqrt Xhat₀ * X₀ * CFC.sqrt Xhat₀ +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))
    Ex₀ Ex₀ 1).PosSemidef ∧
  ((X₀ - (2 : ℝ) • Ex₀ + (ε / 2) • (Sx⁻¹ * X₀)).trace -
      (ε / 2) * Real.log (Ex₀ - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
    ρ₀ - Xhat₀.trace +
      (ε / 2) * ((d : ℝ) * Real.log (ε / 2) - Real.log (Xhat₀ * Sx).det)) ∧
  (∀ t, (Ew t).PosSemidef) ∧
  (∀ t, (Ew t - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) ∧
  (∀ t, (Matrix.fromBlocks
    (CFC.sqrt (What t) * W t * CFC.sqrt (What t) +
      (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Ew t) (Ew t) 1).PosSemidef) ∧
  (∀ t, (W t - (2 : ℝ) • Ew t + (ε / 2) • (Sw⁻¹ * W t)).trace -
      (ε / 2) * Real.log (Ew t - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
    ρw t - (What t).trace +
      (ε / 2) * ((d : ℝ) * Real.log (ε / 2) - Real.log (What t * Sw).det)) ∧
  (∀ t, (Ev t).PosSemidef) ∧
  (∀ t, (Ev t - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef) ∧
  (∀ t, (Matrix.fromBlocks
    (CFC.sqrt (Vhat t) * V t * CFC.sqrt (Vhat t) +
      (ε ^ 2 / 16) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (Ev t) (Ev t) 1).PosSemidef) ∧
  (∀ t, (V t - (2 : ℝ) • Ev t + (ε / 2) • (Sv⁻¹ * V t)).trace -
      (ε / 2) * Real.log (Ev t - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).det ≤
    ρv t - (Vhat t).trace +
      (ε / 2) * ((p : ℝ) * Real.log (ε / 2) - Real.log (Vhat t * Sv).det)) ∧
  (Matrix.fromBlocks F
    ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * stackedCovW X₀ W * (stackedD plant)ᵀ +
      (1 / 2 : ℝ) • Γ)
    ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * stackedCovW X₀ W * (stackedD plant)ᵀ +
      (1 / 2 : ℝ) • Γ)ᵀ
    (stackedD plant * stackedCovW X₀ W * (stackedD plant)ᵀ + stackedCovV V)).PosSemidef

/-- Definitional unfolding of `ConicProgramFeasible`. -/
theorem ConicProgramFeasible_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
    (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (Ex₀ : Matrix (Fin d) (Fin d) ℝ) (Ew : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Ev : Fin T → Matrix (Fin p) (Fin p) ℝ) :
    ConicProgramFeasible plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
        Γ F X₀ W V Ex₀ Ew Ev ↔
      Γ ∈ strictUpperSubmodule T m p ∧
      F.PosSemidef ∧
      X₀.PosDef ∧
      (∀ t, (W t).PosDef) ∧
      (∀ t, (V t).PosDef) ∧
      Ex₀.PosSemidef ∧
      (Ex₀ - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
      (Matrix.fromBlocks
        (CFC.sqrt Xhat₀ * X₀ * CFC.sqrt Xhat₀ +
          (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))
        Ex₀ Ex₀ 1).PosSemidef ∧
      ((X₀ - (2 : ℝ) • Ex₀ + (ε / 2) • (Sx⁻¹ * X₀)).trace -
          (ε / 2) * Real.log (Ex₀ - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
        ρ₀ - Xhat₀.trace +
          (ε / 2) * ((d : ℝ) * Real.log (ε / 2) - Real.log (Xhat₀ * Sx).det)) ∧
      (∀ t, (Ew t).PosSemidef) ∧
      (∀ t, (Ew t - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) ∧
      (∀ t, (Matrix.fromBlocks
        (CFC.sqrt (What t) * W t * CFC.sqrt (What t) +
          (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (Ew t) (Ew t) 1).PosSemidef) ∧
      (∀ t, (W t - (2 : ℝ) • Ew t + (ε / 2) • (Sw⁻¹ * W t)).trace -
          (ε / 2) * Real.log (Ew t - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
        ρw t - (What t).trace +
          (ε / 2) * ((d : ℝ) * Real.log (ε / 2) - Real.log (What t * Sw).det)) ∧
      (∀ t, (Ev t).PosSemidef) ∧
      (∀ t, (Ev t - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef) ∧
      (∀ t, (Matrix.fromBlocks
        (CFC.sqrt (Vhat t) * V t * CFC.sqrt (Vhat t) +
          (ε ^ 2 / 16) • (1 : Matrix (Fin p) (Fin p) ℝ))
        (Ev t) (Ev t) 1).PosSemidef) ∧
      (∀ t, (V t - (2 : ℝ) • Ev t + (ε / 2) • (Sv⁻¹ * V t)).trace -
          (ε / 2) * Real.log (Ev t - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).det ≤
        ρv t - (Vhat t).trace +
          (ε / 2) * ((p : ℝ) * Real.log (ε / 2) - Real.log (Vhat t * Sv).det)) ∧
      (Matrix.fromBlocks F
        ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * stackedCovW X₀ W * (stackedD plant)ᵀ +
          (1 / 2 : ℝ) • Γ)
        ((stackedH plant)ᵀ * stackedQ Q * stackedG plant * stackedCovW X₀ W * (stackedD plant)ᵀ +
          (1 / 2 : ℝ) • Γ)ᵀ
        (stackedD plant * stackedCovW X₀ W * (stackedD plant)ᵀ + stackedCovV V)).PosSemidef := by
  rw [ConicProgramFeasible]

private lemma stackedCovW_inj {X₀ X₀' : Matrix (Fin d) (Fin d) ℝ}
    {W W' : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (h : stackedCovW X₀ W = stackedCovW X₀' W') : X₀ = X₀' ∧ W = W' := by
  refine ⟨?_, ?_⟩
  · ext i j
    have h0 := congrArg (fun M ↦ M (0, i) (0, j)) h
    simp only [stackedCovW_apply, ↓reduceIte] at h0
    exact h0
  · ext t i j
    have ht := congrArg (fun M ↦ M (t.succ, i) (t.succ, j)) h
    simp only [stackedCovW_apply, ↓reduceIte] at ht
    exact ht

private lemma stackedCovV_inj {V V' : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (h : stackedCovV V = stackedCovV V') : V = V' := by
  ext t i j
  have ht := congrArg (fun M ↦ M (t, i) (t, j)) h
  simpa [stackedCovV_apply] using ht

/-- Equivalence between feasibility of the conic SDP (`∃ Ex₀ Ew Ev, ConicProgramFeasible ...`)
and membership of `(stackedCovW X₀ W, stackedCovV V, Γ, F)` in `covMatrixSetW`, `covMatrixSetV`,
and `innerDualFeasible`. -/
theorem conicProgramFeasible_iff (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε : ℝ} (hε : 0 < ε) (ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
    (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin T → Matrix (Fin p) (Fin p) ℝ) :
    (∃ Ex₀ Ew Ev, ConicProgramFeasible plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
        Γ F X₀ W V Ex₀ Ew Ev) ↔
      stackedCovW X₀ W ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ∧
        stackedCovV V ∈ covMatrixSetV Sv Vhat ε ρv ∧
        (Γ, F) ∈ innerDualFeasible plant Q (stackedCovW X₀ W) (stackedCovV V) := by
  constructor
  · rintro ⟨Ex₀, Ew, Ev, hfeas⟩
    rcases (ConicProgramFeasible_def plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      Γ F X₀ W V Ex₀ Ew Ev).mp hfeas with
      ⟨hΓ, hF, hX₀, hW, hV, hEx₀, hEx₀_sub, hEx₀_blk, hEx₀_in,
        hEw, hEw_sub, hEw_blk, hEw_in, hEv, hEv_sub, hEv_blk, hEv_in, hblock⟩
    refine ⟨?_, ?_, ?_⟩
    · refine (mem_covMatrixSetW).mpr ⟨X₀, W, ?_, ?_, rfl⟩
      · exact mem_gelbrichMatrixSet.mpr ⟨hX₀,
          (entropyRegGelbrich_le_iff_lmi hSx hXhat₀ hX₀ hε ρ₀).mpr
            ⟨Ex₀, hEx₀, hEx₀_sub, hEx₀_blk, hEx₀_in⟩⟩
      · intro t
        exact mem_gelbrichMatrixSet.mpr ⟨hW t,
          (entropyRegGelbrich_le_iff_lmi hSw (hWhat t) (hW t) hε (ρw t)).mpr
            ⟨Ew t, hEw t, hEw_sub t, hEw_blk t, hEw_in t⟩⟩
    · refine (mem_covMatrixSetV).mpr ⟨V, fun t ↦ ?_, rfl⟩
      exact mem_gelbrichMatrixSet.mpr ⟨hV t,
        (entropyRegGelbrich_le_iff_lmi hSv (hVhat t) (hV t) hε (ρv t)).mpr
          ⟨Ev t, hEv t, hEv_sub t, hEv_blk t, hEv_in t⟩⟩
    · exact (mem_innerDualFeasible plant Q (stackedCovW X₀ W) (stackedCovV V) Γ F).mpr
        ⟨hΓ, hF, hblock⟩
  · rintro ⟨hWmat, hVmat, hinner⟩
    obtain ⟨X₀', W', hX₀', hW', heqW⟩ := mem_covMatrixSetW.mp hWmat
    obtain ⟨rfl, rfl⟩ := stackedCovW_inj heqW
    obtain ⟨V', hV', heqV⟩ := mem_covMatrixSetV.mp hVmat
    obtain rfl := stackedCovV_inj heqV
    obtain ⟨hX₀, hGX₀⟩ := mem_gelbrichMatrixSet.mp hX₀'
    obtain ⟨Ex₀, hEx₀, hEx₀_sub, hEx₀_blk, hEx₀_in⟩ :=
      (entropyRegGelbrich_le_iff_lmi hSx hXhat₀ hX₀ hε ρ₀).mp hGX₀
    have hW : ∀ t, (W t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hW' t)).1
    have hEw_ex : ∀ t, ∃ E : Matrix (Fin d) (Fin d) ℝ,
        E.PosSemidef ∧
        (E - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        (Matrix.fromBlocks
          (CFC.sqrt (What t) * W t * CFC.sqrt (What t) +
            (ε ^ 2 / 16) • (1 : Matrix (Fin d) (Fin d) ℝ))
          E E 1).PosSemidef ∧
        (W t - (2 : ℝ) • E + (ε / 2) • (Sw⁻¹ * W t)).trace -
            (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤
          ρw t - (What t).trace +
            (ε / 2) * ((d : ℝ) * Real.log (ε / 2) - Real.log (What t * Sw).det) := fun t ↦
      (entropyRegGelbrich_le_iff_lmi hSw (hWhat t) (hW t) hε (ρw t)).mp
        (mem_gelbrichMatrixSet.mp (hW' t)).2
    have hV : ∀ t, (V t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hV' t)).1
    have hEv_ex : ∀ t, ∃ E : Matrix (Fin p) (Fin p) ℝ,
        E.PosSemidef ∧
        (E - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef ∧
        (Matrix.fromBlocks
          (CFC.sqrt (Vhat t) * V t * CFC.sqrt (Vhat t) +
            (ε ^ 2 / 16) • (1 : Matrix (Fin p) (Fin p) ℝ))
          E E 1).PosSemidef ∧
        (V t - (2 : ℝ) • E + (ε / 2) • (Sv⁻¹ * V t)).trace -
            (ε / 2) * Real.log (E - (ε / 4) • (1 : Matrix (Fin p) (Fin p) ℝ)).det ≤
          ρv t - (Vhat t).trace +
            (ε / 2) * ((p : ℝ) * Real.log (ε / 2) - Real.log (Vhat t * Sv).det) := fun t ↦
      (entropyRegGelbrich_le_iff_lmi hSv (hVhat t) (hV t) hε (ρv t)).mp
        (mem_gelbrichMatrixSet.mp (hV' t)).2
    obtain ⟨hΓ, hF, hblock⟩ :=
      (mem_innerDualFeasible plant Q (stackedCovW X₀ W) (stackedCovV V) Γ F).mp hinner
    refine ⟨Ex₀, fun t ↦ (hEw_ex t).choose, fun t ↦ (hEv_ex t).choose, ?_⟩
    exact (ConicProgramFeasible_def plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      Γ F X₀ W V Ex₀ _ _).mpr
      ⟨hΓ, hF, hX₀, hW, hV, hEx₀, hEx₀_sub, hEx₀_blk, hEx₀_in,
        fun t ↦ (hEw_ex t).choose_spec.1,
        fun t ↦ (hEw_ex t).choose_spec.2.1,
        fun t ↦ (hEw_ex t).choose_spec.2.2.1,
        fun t ↦ (hEw_ex t).choose_spec.2.2.2,
        fun t ↦ (hEv_ex t).choose_spec.1,
        fun t ↦ (hEv_ex t).choose_spec.2.1,
        fun t ↦ (hEv_ex t).choose_spec.2.2.1,
        fun t ↦ (hEv_ex t).choose_spec.2.2.2,
        hblock⟩

/-- Optimal value of the repaired conic SDP reformulation (Proposition 5). -/
def conicProgramValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ :=
  sSup { val : ℝ |
    ∃ (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
      (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
      (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
      (V : Fin T → Matrix (Fin p) (Fin p) ℝ)
      (Ex₀ : Matrix (Fin d) (Fin d) ℝ) (Ew : Fin T → Matrix (Fin d) (Fin d) ℝ)
      (Ev : Fin T → Matrix (Fin p) (Fin p) ℝ),
      ConicProgramFeasible plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
        Γ F X₀ W V Ex₀ Ew Ev ∧
      val = innerDualObjective plant Q R (stackedCovW X₀ W) F }

/-- Definitional unfolding of `conicProgramValue`. -/
theorem conicProgramValue_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    conicProgramValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sSup { val : ℝ |
        ∃ (Γ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
          (F : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
          (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
          (V : Fin T → Matrix (Fin p) (Fin p) ℝ)
          (Ex₀ : Matrix (Fin d) (Fin d) ℝ) (Ew : Fin T → Matrix (Fin d) (Fin d) ℝ)
          (Ev : Fin T → Matrix (Fin p) (Fin p) ℝ),
          ConicProgramFeasible plant Q Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
            Γ F X₀ W V Ex₀ Ew Ev ∧
          val = innerDualObjective plant Q R (stackedCovW X₀ W) F } := by
  let _ := plant; rw [conicProgramValue]

private lemma sSup_eq_of_subset_of_cofinal {S₁ S₂ : Set ℝ}
    (hsub : S₁ ⊆ S₂) (hcof : ∀ x ∈ S₂, ∃ y ∈ S₁, x ≤ y) :
    sSup S₁ = sSup S₂ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁
  · have h2 : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      let ⟨_, hy, _⟩ := hcof x hx
      hy
    rw [h2]
  · have hne₂ : S₂.Nonempty := hne₁.mono hsub
    by_cases hbdd₂ : BddAbove S₂
    · have hbdd₁ : BddAbove S₁ := hbdd₂.mono hsub
      refine le_antisymm (csSup_le_csSup hbdd₂ hne₁ hsub) ?_
      refine csSup_le hne₂ fun x hx ↦ ?_
      obtain ⟨y, hy, hxy⟩ := hcof x hx
      exact hxy.trans (le_csSup hbdd₁ hy)
    · have hbdd₁ : ¬ BddAbove S₁ := by
        rintro ⟨M, hM⟩
        apply hbdd₂
        refine ⟨M, fun x hx ↦ ?_⟩
        obtain ⟨y, hy, hxy⟩ := hcof x hx
        exact hxy.trans (hM hy)
      rw [Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hbdd₂]

/-- Appendix Proposition 5: for `0 < ε` and positive-definite
reference and nominal covariances and control weights, the finite-dimensional trace lower bound
`traceLowerValue` equals the optimal value `conicProgramValue` of the repaired conic SDP. -/
theorem traceLowerValue_eq_conicProgramValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hε : 0 < ε) :
    traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      conicProgramValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  rw [traceLowerValue_def, conicProgramValue_def]
  refine sSup_eq_of_subset_of_cofinal ?_ ?_
  · rintro val ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩
    have hW_pd : Wmat.PosDef := posDef_of_mem_covMatrixSetW hWmat
    have hV_pd : Vmat.PosDef := posDef_of_mem_covMatrixSetV hVmat
    obtain ⟨X₀, W, _, _, rfl⟩ := mem_covMatrixSetW.mp hWmat
    obtain ⟨V, _, rfl⟩ := mem_covMatrixSetV.mp hVmat
    obtain ⟨Γ, F, hinner, _, hval⟩ :=
      isGreatest_innerDualObjective plant Q R hQ hR hW_pd hV_pd
    obtain ⟨Ex₀, Ew, Ev, hfeas⟩ :=
      (conicProgramFeasible_iff plant Q hSx hSw hSv hXhat₀ hWhat hVhat hε ρ₀ ρw ρv
        Γ F X₀ W V).mpr ⟨hWmat, hVmat, hinner⟩
    exact ⟨Γ, F, X₀, W, V, Ex₀, Ew, Ev, hfeas, hval.symm⟩
  · rintro val ⟨Γ, F, X₀, W, V, Ex₀, Ew, Ev, hfeas, rfl⟩
    obtain ⟨hWmat, hVmat, hinner⟩ :=
      (conicProgramFeasible_iff plant Q hSx hSw hSv hXhat₀ hWhat hVhat hε ρ₀ ρw ρv
        Γ F X₀ W V).mp ⟨Ex₀, Ew, Ev, hfeas⟩
    have hW_pd : (stackedCovW X₀ W).PosDef := posDef_of_mem_covMatrixSetW hWmat
    have hV_pd : (stackedCovV V).PosDef := posDef_of_mem_covMatrixSetV hVmat
    refine ⟨_, ⟨stackedCovW X₀ W, hWmat, stackedCovV V, hVmat, rfl⟩, ?_⟩
    refine le_csInf ⟨_, 0, Submodule.zero_mem _, 0, rfl⟩ ?_
    rintro c ⟨U, hU, q, rfl⟩
    exact inner_dual_weak_duality plant Q R hQ hR hW_pd hV_pd hinner hU q

end Prop5ConicReformulation

end

attribute [nolint defsWithUnderscore] innerDualFeasible innerDualObjective ConicProgramFeasible
  conicProgramValue

end Papers.arxiv_2509_00956
