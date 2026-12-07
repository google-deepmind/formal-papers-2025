/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.OperatorFunctionBase

import Papers.arxiv_2508_13742.OperatorFunctionInvert
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fréchet Derivatives of Operator Pencils

Formalizes Proposition 6.2 of Agler--Evans--Lykova--Young, *Boundary behavior of functions in the
Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`):

* **Section 6 (Proposition 6.2, `propforIbeinganalytic`)**: complex differentiability and explicit
  Fréchet derivatives of `z ↦ z_T`, `z ↦ (z⁻¹)_T`, `z ↦ ((z⁻¹)_T)⁻¹`, and
  `z ↦ (((1 - z)⁻¹)_T)⁻¹`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2508_13742

/-! ### Section 6: Proposition 6.2 — Analyticity and Fréchet Derivatives -/

section Proposition62

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Auxiliary continuous linear map `x ↦ A ∘L aglerTupleOp T (fun j ↦ c j * x j) ∘L A` expressing
the Fréchet derivatives of inverted pencils in Propositions 6.2 and 7.1. -/
def sandwichTupleCLM (T : Fin d → (H →L[ℂ] H)) (A : H →L[ℂ] H) (c : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℂ] (H →L[ℂ] H) :=
  aglerTupleOpCLM (fun j ↦ c j • (A ∘L T j ∘L A))

@[simp]
theorem sandwichTupleCLM_apply (T : Fin d → (H →L[ℂ] H)) (A : H →L[ℂ] H) (c x : Fin d → ℂ) :
    sandwichTupleCLM T A c x = A ∘L aglerTupleOp T (fun j ↦ c j * x j) ∘L A := by
  ext v
  simp only [sandwichTupleCLM, aglerTupleOpCLM_apply, aglerTupleOp_apply, comp_apply, map_sum,
    map_smul, smul_apply, smul_smul, mul_comm]

/-- Proposition 6.2 (1): Fréchet derivative of `z ↦ z_T`. -/
theorem hasFDerivAt_aglerTupleOp (T : Fin d → (H →L[ℂ] H)) (z : Fin d → ℂ) :
    HasFDerivAt (aglerTupleOp T) (aglerTupleOpCLM T) z :=
  (aglerTupleOpCLM T).hasFDerivAt

/-- Proposition 6.2 (1): `z ↦ z_T` is complex differentiable on
`ℂ^d`. -/
theorem differentiable_aglerTupleOp (T : Fin d → (H →L[ℂ] H)) :
    Differentiable ℂ (aglerTupleOp T) :=
  fun z ↦ (hasFDerivAt_aglerTupleOp T z).differentiableAt

/-- Proposition 6.2 (2): explicit Fréchet derivative of
`z ↦ (z⁻¹)_T` at any `z` with `∀ j, z j ≠ 0`. -/
theorem hasFDerivAt_aglerTupleOp_inv (T : Fin d → (H →L[ℂ] H)) {z : Fin d → ℂ}
    (hz : ∀ j, z j ≠ 0) :
    HasFDerivAt (fun w ↦ aglerTupleOp T (fun j ↦ (w j)⁻¹))
      (-aglerTupleOpCLM (fun j ↦ (z j ^ 2)⁻¹ • T j)) z := by
  have hterm : ∀ j : Fin d, HasFDerivAt (fun w : Fin d → ℂ ↦ (w j)⁻¹ • T j)
      (((-ContinuousLinearMap.mulLeftRight ℂ ℂ (z j)⁻¹ (z j)⁻¹).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)).smulRight (T j)) z :=
    fun j ↦ ((hasFDerivAt_inv' (𝕜 := ℂ) (hz j)).comp z
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt).smul_const (T j)
  refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
  ext x v
  simp only [sum_apply, smulRight_apply, comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, proj_apply, aglerTupleOpCLM_apply, aglerTupleOp_apply,
    smul_apply, neg_smul, Finset.sum_neg_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_smul]; congr 1; ring

/-- Pointwise evaluation of the Fréchet derivative in Proposition 6.2 (2):
`x ↦ -aglerTupleOp T (fun j ↦ x j / z j ^ 2)`. -/
theorem fderiv_aglerTupleOp_inv_apply (T : Fin d → (H →L[ℂ] H)) {z : Fin d → ℂ}
    (hz : ∀ j, z j ≠ 0) (x : Fin d → ℂ) :
    fderiv ℂ (fun w ↦ aglerTupleOp T (fun j ↦ (w j)⁻¹)) z x =
      -aglerTupleOp T (fun j ↦ x j / z j ^ 2) := by
  rw [(hasFDerivAt_aglerTupleOp_inv T hz).fderiv]
  ext v
  simp [aglerTupleOp_apply, div_eq_mul_inv, smul_smul]

/-- Proposition 6.2 (2): `z ↦ (z⁻¹)_T` is complex differentiable
on `{z | ∀ j, z j ≠ 0}`. -/
theorem differentiableOn_aglerTupleOp_inv (T : Fin d → (H →L[ℂ] H)) :
    DifferentiableOn ℂ (fun z : Fin d → ℂ ↦ aglerTupleOp T (fun j ↦ (z j)⁻¹))
      {z : Fin d → ℂ | ∀ j, z j ≠ 0} :=
  fun _ hz ↦ (hasFDerivAt_aglerTupleOp_inv T hz).differentiableAt.differentiableWithinAt

variable [CompleteSpace H]

/-- Proposition 6.2 (3): explicit Fréchet derivative of
`z ↦ ((z⁻¹)_T)⁻¹` at any `z ∈ rightHalfPolydisc d`. -/
theorem hasFDerivAt_inv_aglerTupleOp_inv {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T)
    {z : Fin d → ℂ} (hz : z ∈ rightHalfPolydisc d) :
    HasFDerivAt (fun w ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (w j)⁻¹)))
      (sandwichTupleCLM T (Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹)))
        (fun j ↦ (z j ^ 2)⁻¹)) z := by
  have hne : ∀ j, z j ≠ 0 := fun j h ↦ by have := hz j; simp [h] at this
  obtain ⟨u, hu⟩ := hT.isUnit_aglerTupleOp_inv_of_mem_rightHalfPolydisc hz
  have hinv : HasFDerivAt (@Ring.inverse (H →L[ℂ] H) _)
      (-ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) (↑u⁻¹) (↑u⁻¹))
      (aglerTupleOp T (fun j ↦ (z j)⁻¹)) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℂ) u
  have hu_inv : (↑u⁻¹ : H →L[ℂ] H) = Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹)) := by
    rw [← hu, Ring.inverse_unit]
  refine (hinv.comp z (hasFDerivAt_aglerTupleOp_inv T hne)).congr_fderiv ?_
  ext x v
  have hmid : aglerTupleOp (fun j ↦ (z j ^ 2)⁻¹ • T j) x =
      aglerTupleOp T (fun j ↦ (z j ^ 2)⁻¹ * x j) := by
    ext y; simp [aglerTupleOp_apply, smul_smul, mul_comm]
  simp only [comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply, sandwichTupleCLM_apply,
    hu_inv, mul_neg, neg_mul, neg_neg, aglerTupleOpCLM_apply, hmid]
  rfl

/-- Pointwise Fréchet derivative formula in Proposition 6.2 (3). -/
theorem fderiv_inv_aglerTupleOp_inv_apply {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T)
    {z : Fin d → ℂ} (hz : z ∈ rightHalfPolydisc d) (x : Fin d → ℂ) :
    fderiv ℂ (fun w ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (w j)⁻¹))) z x =
      Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹)) ∘L
        aglerTupleOp T (fun j ↦ x j / z j ^ 2) ∘L
        Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹)) := by
  rw [(hasFDerivAt_inv_aglerTupleOp_inv hT hz).fderiv, sandwichTupleCLM_apply]
  congr 2; ext y; simp [aglerTupleOp_apply, div_eq_mul_inv, mul_comm]

/-- Proposition 6.2 (3): `z ↦ ((z⁻¹)_T)⁻¹` is complex
differentiable on `rightHalfPolydisc d`. -/
theorem differentiableOn_inv_aglerTupleOp_inv {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) :
    DifferentiableOn ℂ (fun z ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹)))
      (rightHalfPolydisc d) :=
  fun _ hz ↦ (hasFDerivAt_inv_aglerTupleOp_inv hT hz).differentiableAt.differentiableWithinAt

/-- Proposition 6.2 (4): explicit Fréchet derivative of
`z ↦ (((1 - z)⁻¹)_T)⁻¹` at any `z ∈ ltOneRePolydisc d`. -/
theorem hasFDerivAt_inv_aglerTupleOp_one_sub_inv {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    HasFDerivAt (fun w ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (1 - w j)⁻¹)))
      (-sandwichTupleCLM T (Ring.inverse (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹)))
        (fun j ↦ ((1 - z j) ^ 2)⁻¹)) z := by
  have h1 : HasFDerivAt (fun w : Fin d → ℂ ↦ (1 : Fin d → ℂ) - w)
      (-ContinuousLinearMap.id ℂ (Fin d → ℂ)) z := by
    simpa using (hasFDerivAt_const (1 : Fin d → ℂ) z).sub (hasFDerivAt_id (𝕜 := ℂ) z)
  have h2 := hasFDerivAt_inv_aglerTupleOp_inv hT (one_sub_mem_rightHalfPolydisc_iff.mpr hz)
  refine (h2.comp z h1).congr_fderiv ?_
  ext x v; simp

/-- Pointwise Fréchet derivative formula in Proposition 6.2 (4) (`(6.2)`). -/
theorem fderiv_inv_aglerTupleOp_one_sub_inv_apply {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) (x : Fin d → ℂ) :
    fderiv ℂ (fun w ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (1 - w j)⁻¹))) z x =
      -(Ring.inverse (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹)) ∘L
        aglerTupleOp T (fun j ↦ x j / (1 - z j) ^ 2) ∘L
        Ring.inverse (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹))) := by
  rw [(hasFDerivAt_inv_aglerTupleOp_one_sub_inv hT hz).fderiv, neg_apply, sandwichTupleCLM_apply]
  congr 3; ext y; simp [aglerTupleOp_apply, div_eq_mul_inv, mul_comm]

/-- Proposition 6.2 (4): `z ↦ (((1 - z)⁻¹)_T)⁻¹` is complex
differentiable on `ltOneRePolydisc d`. -/
theorem differentiableOn_inv_aglerTupleOp_one_sub_inv {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) :
    DifferentiableOn ℂ (fun z ↦ Ring.inverse (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹)))
      (ltOneRePolydisc d) :=
  fun _ hz ↦
    (hasFDerivAt_inv_aglerTupleOp_one_sub_inv hT hz).differentiableAt.differentiableWithinAt

end Proposition62

end Papers.arxiv_2508_13742
