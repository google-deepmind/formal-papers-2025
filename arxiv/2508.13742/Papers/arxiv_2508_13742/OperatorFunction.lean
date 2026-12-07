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
public import Papers.arxiv_2508_13742.OperatorFunctionInvert
public import Papers.arxiv_2508_13742.OperatorFunctionDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Desingularized Inner Functions (Proposition 7.1) and Re-exports

Re-exports `OperatorFunctionBase`, `OperatorFunctionInvert`, and `OperatorFunctionDeriv`, and
formalizes Proposition 7.1 of Agler--Evans--Lykova--Young, *Boundary behavior of functions in the
Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`):

* **Section 7 (Proposition 7.1, `Ilambdaproperties`)**: analyticity, strict contractivity on
  `polydisc d`, unitarity away from `{ζ | ∃ j, ζ j = τ j}`, radial limit `1` at `τ`, and
  `IsOperatorInner (desingInnerOp Y τ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2508_13742

private lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) :
    (1 : F →L[ℂ] F) ∘L A = A := by ext; rfl

private lemma clm_comp_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) :
    A ∘L (1 : E →L[ℂ] E) = A := by ext; rfl

private lemma one_sub_ne_zero_of_mem_ltOneRe {d : ℕ} {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d)
    (j : Fin d) : 1 - z j ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [hz j]

/-! ### Section 7: Proposition 7.1 — Properties of `desingInnerOp` -/

section Proposition71

variable {d : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

private lemma norm_one_sub_sq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - u‖ ^ 2 = 2 * (1 - u.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hns : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg]; linarith

private lemma re_star_mul_lt_one_of_polydisc {τ z : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hz : z ∈ polydisc d) (j : Fin d) : (star (τ j) * z j).re < 1 := by
  have h1 : (star (τ j) * z j).re ≤ ‖star (τ j) * z j‖ := Complex.re_le_norm _
  rw [norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, one_mul] at h1
  exact h1.trans_lt (mem_polydisc.mp hz j)

private lemma re_star_mul_lt_one_of_torus_ne {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hζ : ζ ∈ distinguishedTorus d) (hne : ∀ j, ζ j ≠ τ j) (j : Fin d) :
    (star (τ j) * ζ j).re < 1 := by
  have hu : ‖star (τ j) * ζ j‖ = 1 := by
    rw [norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, mem_distinguishedTorus.mp hζ j,
      mul_one]
  have hdiff : 1 - star (τ j) * ζ j ≠ 0 := fun h0 ↦ by
    have hτ2 : τ j * star (τ j) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, mem_distinguishedTorus.mp hτ j]; norm_num
    have heq : τ j - ζ j = 0 := by
      calc τ j - ζ j = τ j - (τ j * star (τ j)) * ζ j := by rw [hτ2, one_mul]
        _ = τ j * (1 - star (τ j) * ζ j) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact hne j (sub_eq_zero.mp heq).symm
  have hpos : 0 < ‖1 - star (τ j) * ζ j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
  rw [norm_one_sub_sq_of_norm_eq_one hu] at hpos; linarith

private lemma complex_inv_add_conj_sub_one {u : ℂ} (hu : 1 - u ≠ 0) :
    (1 - star u)⁻¹ + (1 - u)⁻¹ - 1 = ((1 - ‖u‖ ^ 2 : ℝ) / (‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
  have hcu : 1 - star u ≠ 0 := by
    rw [show (1 : ℂ) - star u = star (1 - u) by simp]; exact star_ne_zero.mpr hu
  have hnorm1 : (1 - star u) * (1 - u) = (‖1 - u‖ : ℂ) ^ 2 := by
    rw [show (1 : ℂ) - star u = star (1 - u) by simp, RCLike.star_def, RCLike.conj_mul]; rfl
  have hnormu : star u * u = (‖u‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, RCLike.conj_mul]; rfl
  have hden : ((‖1 - u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_pow, ← hnorm1]; exact mul_ne_zero hcu hu
  field_simp [hcu, hu, hden]
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow, ← hnorm1,
    ← hnormu]
  ring

private lemma desing_defect_factor {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hz : ∀ j, (star (τ j) * z j).re < 1) :
    1 - (desingInnerOp Y τ z)† ∘L desingInnerOp Y τ z =
        (Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)))† ∘L
          ((aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹))† +
            aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹) - 1) ∘L
          Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) ∧
      1 - desingInnerOp Y τ z ∘L (desingInnerOp Y τ z)† =
        Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) ∘L
          (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹) +
            (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹))† - 1) ∘L
          (Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)))† := by
  set W := aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)
  set X := Ring.inverse W
  have hW : IsUnit W := hY.isUnit_aglerTupleOp_one_sub_inv hz
  have hWX : W ∘L X = 1 := Ring.mul_inverse_cancel W hW
  have hXW : X ∘L W = 1 := Ring.inverse_mul_cancel W hW
  have h1adj : (1 : M →L[ℂ] M)† = 1 := ContinuousLinearMap.adjoint_id
  have hXadjWadj : X† ∘L W† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hWX, h1adj]
  have hWadjXadj : W† ∘L X† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hXW, h1adj]
  have hI : desingInnerOp Y τ z = 1 - X := desingInnerOp_def Y τ z
  have hIadj : (desingInnerOp Y τ z)† = 1 - X† := by rw [hI, map_sub, h1adj]
  rw [hIadj, hI]
  constructor
  · calc 1 - (1 - X†) ∘L (1 - X) = X + X† - X† ∘L X := by
          rw [sub_comp, comp_sub, comp_sub, clm_one_comp, clm_comp_one, clm_one_comp]; abel
      _ = (X† ∘L W†) ∘L X + X† ∘L (W ∘L X) - X† ∘L X := by
          rw [hXadjWadj, hWX, clm_one_comp, clm_comp_one]
      _ = X† ∘L (W† + W - 1) ∘L X := by
          simp only [sub_comp, add_comp, comp_sub, comp_add, clm_one_comp, comp_assoc]
  · calc 1 - (1 - X) ∘L (1 - X†) = X† + X - X ∘L X† := by
          rw [sub_comp, comp_sub, comp_sub, clm_one_comp, clm_comp_one, clm_one_comp]; abel
      _ = (X ∘L W) ∘L X† + X ∘L (W† ∘L X†) - X ∘L X† := by
          rw [hXW, hWadjXadj, clm_one_comp, clm_comp_one]
      _ = X ∘L (W + W† - 1) ∘L X† := by
          simp only [sub_comp, add_comp, comp_sub, comp_add, clm_one_comp, comp_assoc]

private lemma W_adj_add_W_sub_one {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hz : ∀ j, (star (τ j) * z j).re < 1) :
    (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹))† +
      aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹) - 1 =
      aglerTupleOp Y
        (fun j ↦ (((1 - ‖z j‖ ^ 2) / ‖1 - star (τ j) * z j‖ ^ 2 : ℝ) : ℂ)) := by
  have hWadj : (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹))† =
      aglerTupleOp Y (fun j ↦ (1 - star (star (τ j) * z j))⁻¹) := by
    rw [hY.adjoint_aglerTupleOp]; congr 1; ext j; simp
  rw [hWadj, aglerTupleOp_def, aglerTupleOp_def, aglerTupleOp_def, ← hY.2.2,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne := one_sub_ne_zero_of_mem_ltOneRe hz j
  have hnorm : ‖star (τ j) * z j‖ = ‖z j‖ := by
    rw [norm_mul, norm_star, mem_distinguishedTorus.mp hτ j, one_mul]
  have hsmul : (1 - star (star (τ j) * z j))⁻¹ • Y j + (1 - star (τ j) * z j)⁻¹ • Y j - Y j =
      ((1 - star (star (τ j) * z j))⁻¹ + (1 - star (τ j) * z j)⁻¹ - 1) • Y j := by
    rw [sub_smul, add_smul, one_smul]
  rw [hsmul, complex_inv_add_conj_sub_one hne, hnorm, Complex.ofReal_div]

/-- Proposition 7.1 (1): explicit Fréchet derivative of
`desingInnerOp Y τ` at every `z` with `∀ j, (star (τ j) * z j).re < 1`. -/
theorem hasFDerivAt_desingInnerOp {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hz : ∀ j, (star (τ j) * z j).re < 1) :
    HasFDerivAt (desingInnerOp Y τ)
      (sandwichTupleCLM Y (Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)))
        (fun j ↦ star (τ j) / (1 - star (τ j) * z j) ^ 2)) z := by
  let Lτ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ star (τ j) * w j
      map_add' := fun u v ↦ funext fun j ↦ mul_add _ _ _
      map_smul' := fun c u ↦ funext fun j ↦ by simp [mul_left_comm] }
  have hcomp := (hasFDerivAt_inv_aglerTupleOp_one_sub_inv hY hz).comp z Lτ.hasFDerivAt
  have hsub := (hasFDerivAt_const (1 : M →L[ℂ] M) z).sub hcomp
  have hfun : ((fun _ : Fin d → ℂ ↦ (1 : M →L[ℂ] M)) -
      (fun w ↦ Ring.inverse (aglerTupleOp Y fun j ↦ (1 - w j)⁻¹)) ∘ ⇑Lτ) =
      desingInnerOp Y τ := funext fun w ↦ (desingInnerOp_def Y τ w).symm
  rw [hfun] at hsub
  refine hsub.congr_fderiv ?_
  ext x v
  simp only [zero_sub, neg_apply, comp_apply, neg_neg, sandwichTupleCLM_apply]
  congr 2; ext y
  simp [Lτ, aglerTupleOp_apply, div_eq_mul_inv, mul_comm, mul_assoc]

/-- Pointwise Fréchet derivative formula for `desingInnerOp Y τ`. -/
theorem fderiv_desingInnerOp_apply {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hz : ∀ j, (star (τ j) * z j).re < 1) (x : Fin d → ℂ) :
    fderiv ℂ (desingInnerOp Y τ) z x =
      Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) ∘L
        aglerTupleOp Y (fun j ↦ star (τ j) * x j / (1 - star (τ j) * z j) ^ 2) ∘L
        Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) := by
  rw [(hasFDerivAt_desingInnerOp hY hz).fderiv, sandwichTupleCLM_apply]
  congr 2; ext y; simp [aglerTupleOp_apply, div_eq_mul_inv, mul_assoc, mul_comm]

/-- Proposition 7.1 (1): `desingInnerOp Y τ` is complex differentiable on
`{z | ∀ j, (star (τ j) * z j).re < 1}`. -/
theorem differentiableOn_desingInnerOp {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    (τ : Fin d → ℂ) :
    DifferentiableOn ℂ (desingInnerOp Y τ) {z | ∀ j, (star (τ j) * z j).re < 1} :=
  fun _ hz ↦ (hasFDerivAt_desingInnerOp hY hz).differentiableAt.differentiableWithinAt

/-- Proposition 7.1 (1): `desingInnerOp Y τ` is complex differentiable on `polydisc d`. -/
theorem differentiableOn_desingInnerOp_polydisc {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    DifferentiableOn ℂ (desingInnerOp Y τ) (polydisc d) :=
  (differentiableOn_desingInnerOp hY τ).mono fun _ hz ↦ re_star_mul_lt_one_of_polydisc hτ hz

/-- Proposition 7.1 (1): `desingInnerOp Y τ` is complex differentiable at every
`ζ ∈ distinguishedTorus d` with `∀ j, ζ j ≠ τ j`. -/
theorem differentiableAt_desingInnerOp_of_ne {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hζ : ζ ∈ distinguishedTorus d) (hne : ∀ j, ζ j ≠ τ j) :
    DifferentiableAt ℂ (desingInnerOp Y τ) ζ :=
  (hasFDerivAt_desingInnerOp hY (re_star_mul_lt_one_of_torus_ne hτ hζ hne)).differentiableAt

/-- Defect identity `1 - I(z)† I(z) = X† A X` from the proof of Proposition 7.1 (2). -/
theorem one_sub_adjoint_comp_desingInnerOp {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hz : ∀ j, (star (τ j) * z j).re < 1) :
    1 - (desingInnerOp Y τ z)† ∘L desingInnerOp Y τ z =
      (Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)))† ∘L
        aglerTupleOp Y
          (fun j ↦ (((1 - ‖z j‖ ^ 2) / ‖1 - star (τ j) * z j‖ ^ 2 : ℝ) : ℂ)) ∘L
        Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) := by
  have h1 := (desing_defect_factor hY hz).1
  rwa [W_adj_add_W_sub_one hY hτ hz] at h1

/-- Proposition 7.1 (2): `‖desingInnerOp Y τ z‖ < 1` for every
`z ∈ polydisc d` (valid on arbitrary Hilbert spaces `M`). -/
theorem norm_desingInnerOp_lt_one {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ z : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hz : z ∈ polydisc d) :
    ‖desingInnerOp Y τ z‖ < 1 := by
  by_cases hd : d = 0
  · subst hd
    have h10 : (1 : M →L[ℂ] M) = 0 := by simpa using hY.2.2.symm
    have hI0 : desingInnerOp Y τ z = 0 := by
      ext x; simpa using congrArg (· (desingInnerOp Y τ z x)) h10
    rw [hI0, norm_zero]; exact zero_lt_one
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hre := re_star_mul_lt_one_of_polydisc hτ hz
  let W := aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)
  let X := Ring.inverse W
  have hW : IsUnit W := hY.isUnit_aglerTupleOp_one_sub_inv hre
  let A := aglerTupleOp Y (fun j ↦ (((1 - ‖z j‖ ^ 2) / ‖1 - star (τ j) * z j‖ ^ 2 : ℝ) : ℂ))
  have hdef : 1 - (desingInnerOp Y τ z)† ∘L desingInnerOp Y τ z = X† ∘L A ∘L X :=
    one_sub_adjoint_comp_desingInnerOp hY hτ hre
  let c : ℝ := Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    (fun j ↦ (1 - ‖z j‖ ^ 2) / ‖1 - star (τ j) * z j‖ ^ 2)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun j _ ↦
    div_pos (by nlinarith [mem_polydisc.mp hz j, norm_nonneg (z j)])
      (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ltOneRe hre j)))
  have hA_coer : ∀ y : M, c * ‖y‖ ^ 2 ≤ (⟪y, A y⟫_ℂ).re :=
    hY.le_re_inner_aglerTupleOp fun j ↦ by
      rw [Complex.ofReal_re]
      exact Finset.inf'_le (fun i ↦ (1 - ‖z i‖ ^ 2) / ‖1 - star (τ i) * z i‖ ^ 2)
        (Finset.mem_univ j)
  let K : ℝ := ‖W‖ + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := c / K ^ 2
  have hδ_pos : 0 < δ := div_pos hc_pos (sq_pos_of_pos hK_pos)
  let r : ℝ := Real.sqrt (max 0 (1 - δ))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact max_lt zero_lt_one (by linarith)
  refine lt_of_le_of_lt (opNorm_le_bound _ hr_nonneg fun x ↦ ?_) hr_lt
  have hWx : ‖x‖ ≤ K * ‖X x‖ := by
    have hmul : W (X x) = x := by simpa using congrArg (· x) (Ring.mul_inverse_cancel W hW)
    calc ‖x‖ = ‖W (X x)‖ := by rw [hmul]
      _ ≤ ‖W‖ * ‖X x‖ := W.le_opNorm _
      _ ≤ K * ‖X x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hXsq : ‖x‖ ^ 2 / K ^ 2 ≤ ‖X x‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hK_pos), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg x) hWx 2
  have hgap : c * ‖X x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖desingInnerOp Y τ z x‖ ^ 2 := by
    have hnx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    have hnIx : (⟪desingInnerOp Y τ z x, desingInnerOp Y τ z x⟫_ℂ).re =
        ‖desingInnerOp Y τ z x‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (desingInnerOp Y τ z x)).symm
    have hre_eq : (⟪x, (1 - (desingInnerOp Y τ z)† ∘L desingInnerOp Y τ z) x⟫_ℂ).re =
        ‖x‖ ^ 2 - ‖desingInnerOp Y τ z x‖ ^ 2 := by
      rw [sub_apply, one_apply_eq_self, inner_sub_right, sub_re, comp_apply,
        ContinuousLinearMap.adjoint_inner_right, hnx, hnIx]
    have hrhs : (⟪x, (X† ∘L A ∘L X) x⟫_ℂ).re = (⟪X x, A (X x)⟫_ℂ).re := by
      simp only [comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← hre_eq, hdef, hrhs]; exact hA_coer (X x)
  have hIx_sq : ‖desingInnerOp Y τ z x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    have h1 : δ * ‖x‖ ^ 2 ≤ c * ‖X x‖ ^ 2 := by
      have : δ * ‖x‖ ^ 2 = c * (‖x‖ ^ 2 / K ^ 2) := by dsimp [δ]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hXsq hc_pos.le
    rw [mul_pow, Real.sq_sqrt (le_max_left _ _)]
    exact (by linarith : ‖desingInnerOp Y τ z x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr_nonneg (norm_nonneg _))).mp hIx_sq

/-- Proposition 7.1 (3a): `I(ζ)† I(ζ) = 1` on `𝕋^d` away from `τ`.
-/
theorem adjoint_comp_desingInnerOp_eq_one {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hζ : ζ ∈ distinguishedTorus d)
    (hne : ∀ j, ζ j ≠ τ j) :
    (desingInnerOp Y τ ζ)† ∘L desingInnerOp Y τ ζ = 1 := by
  have hdef := one_sub_adjoint_comp_desingInnerOp hY hτ (re_star_mul_lt_one_of_torus_ne hτ hζ hne)
  have hzero : aglerTupleOp Y
      (fun j ↦ (((1 - ‖ζ j‖ ^ 2) / ‖1 - star (τ j) * ζ j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    rw [aglerTupleOp_def]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [mem_distinguishedTorus.mp hζ j]
  rw [hzero, zero_comp, comp_zero] at hdef
  exact (sub_eq_zero.mp hdef).symm

/-- Proposition 7.1 (3b): `I(ζ) I(ζ)† = 1` on `𝕋^d` away from `τ`.
-/
theorem desingInnerOp_comp_adjoint_eq_one {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hζ : ζ ∈ distinguishedTorus d)
    (hne : ∀ j, ζ j ≠ τ j) :
    desingInnerOp Y τ ζ ∘L (desingInnerOp Y τ ζ)† = 1 := by
  have hre := re_star_mul_lt_one_of_torus_ne hτ hζ hne
  have hdef := (desing_defect_factor hY hre).2
  have hzero : aglerTupleOp Y (fun j ↦ (1 - star (τ j) * ζ j)⁻¹) +
      (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * ζ j)⁻¹))† - 1 = 0 := by
    rw [add_comm, W_adj_add_W_sub_one hY hτ hre, aglerTupleOp_def]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [mem_distinguishedTorus.mp hζ j]
  rw [hzero, zero_comp, comp_zero] at hdef
  exact (sub_eq_zero.mp hdef).symm

/-- Proposition 7.1 (3c): `desingInnerOp Y τ ζ` is an isometry for `ζ ∈ distinguishedTorus d`
with `∀ j, ζ j ≠ τ j`. -/
theorem isometry_desingInnerOp_of_ne {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) (hζ : ζ ∈ distinguishedTorus d)
    (hne : ∀ j, ζ j ≠ τ j) :
    Isometry (desingInnerOp Y τ ζ) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have h1 : ⟪desingInnerOp Y τ ζ x, desingInnerOp Y τ ζ x⟫_ℂ =
      ⟪x, ((desingInnerOp Y τ ζ)† ∘L desingInnerOp Y τ ζ) x⟫_ℂ := by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [h1, adjoint_comp_desingInnerOp_eq_one hY hτ hζ hne, one_apply_eq_self]

/-- Proposition 7.1 (3d): on a nontrivial Hilbert space `M`, `‖desingInnerOp Y τ ζ‖ = 1` at every
`ζ ∈ distinguishedTorus d` with `∀ j, ζ j ≠ τ j`. -/
theorem norm_desingInnerOp_eq_one_of_ne [Nontrivial M] {Y : Fin d → (M →L[ℂ] M)}
    (hY : IsPositivePartition Y) {τ ζ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d)
    (hζ : ζ ∈ distinguishedTorus d) (hne : ∀ j, ζ j ≠ τ j) :
    ‖desingInnerOp Y τ ζ‖ = 1 := by
  have hiso := isometry_desingInnerOp_of_ne hY hτ hζ hne
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, hiso.norm_map_of_map_zero (map_zero _)]) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hle := (desingInnerOp Y τ ζ).le_opNorm x
  rw [hiso.norm_map_of_map_zero (map_zero _)] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hx)

omit [CompleteSpace M] in
/-- Proposition 7.1 (4a): along the radius `r • τ` (`r ≠ 1`), `desingInnerOp Y τ (r • τ) = r • 1`.
-/
theorem desingInnerOp_smul_self {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) {r : ℝ} (hr : r ≠ 1) :
    desingInnerOp Y τ ((r : ℂ) • τ) = (r : ℂ) • (1 : M →L[ℂ] M) := by
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 :=
    fun h ↦ hr (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
  have hW : aglerTupleOp Y (fun j ↦ (1 - star (τ j) * ((r : ℂ) • τ) j)⁻¹) =
      ((1 - (r : ℂ))⁻¹) • (1 : M →L[ℂ] M) := by
    have hcoeff : ∀ j : Fin d, (1 - star (τ j) * ((r : ℂ) • τ) j)⁻¹ = (1 - (r : ℂ))⁻¹ := fun j ↦ by
      have hτj : star (τ j) * τ j = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, mem_distinguishedTorus.mp hτ j]; norm_num
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, hτj, mul_one]
    simp_rw [aglerTupleOp_def, hcoeff, ← Finset.smul_sum, hY.2.2]
  let u : (M →L[ℂ] M)ˣ :=
    { val := ((1 - (r : ℂ))⁻¹) • (1 : M →L[ℂ] M)
      inv := (1 - (r : ℂ)) • (1 : M →L[ℂ] M)
      val_inv := by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ h1r, one_smul]
      inv_val := by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ h1r, one_smul] }
  rw [desingInnerOp_def, hW, show ((1 - (r : ℂ))⁻¹) • (1 : M →L[ℂ] M) = ↑u from rfl,
    Ring.inverse_unit]
  ext x; simp [u, sub_smul]

omit [CompleteSpace M] in
/-- Proposition 7.1 (4b): radial limit `desingInnerOp Y τ (r • τ) → 1` in operator norm as
`r → 1⁻`. -/
theorem tendsto_desingInnerOp_radial_self {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    Tendsto (fun r : ℝ ↦ desingInnerOp Y τ ((r : ℂ) • τ)) (𝓝[<] 1) (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) • (1 : M →L[ℂ] M)) (𝓝[<] 1)
      (𝓝 (((1 : ℝ) : ℂ) • (1 : M →L[ℂ] M))) :=
    (Complex.continuous_ofReal.smul continuous_const).continuousWithinAt.tendsto
  rw [Complex.ofReal_one, one_smul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (desingInnerOp_smul_self hY hτ (ne_of_lt hr)).symm

private lemma countable_circleMap_preimage (w : ℂ) :
    Set.Countable {t : ℝ | circleMap 0 1 t = w} := by
  by_cases hne : ({t : ℝ | circleMap 0 1 t = w} : Set ℝ).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine (Set.countable_range fun k : ℤ ↦ t₀ + k * (2 * Real.pi)).mono fun t ht ↦ ?_
    have hexp : Complex.exp (t * Complex.I) = Complex.exp (t₀ * Complex.I) := by
      simpa [circleMap_zero] using ht.trans ht₀.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      zero_mul, sub_zero, add_im, intCast_re, intCast_im, re_ofNat, im_ofNat] at him
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty

/-- For any `τ : Fin d → ℂ`, almost every `ζ` with respect to `torusMeasure d` satisfies
`∀ j, ζ j ≠ τ j`. -/
theorem ae_ne_torusMeasure (τ : Fin d → ℂ) :
    ∀ᵐ ζ ∂torusMeasure d, ∀ j : Fin d, ζ j ≠ τ j := by
  rw [ae_all_iff]; intro j
  rw [ae_iff, torusMeasure_def]
  have hS : MeasurableSet {ζ : Fin d → ℂ | ζ j = τ j} :=
    (isClosed_eq (continuous_apply j) continuous_const).measurableSet
  change (Measure.map (torusMap 0 1)
      (volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi))))
      {ζ : Fin d → ℂ | ¬ζ j ≠ τ j} = 0
  simp only [not_not]
  rw [Measure.map_apply (TauCeti.continuous_torusMap 0 1).measurable hS,
    Measure.restrict_apply (hS.preimage (TauCeti.continuous_torusMap 0 1).measurable)]
  let E : Set ℝ := {t : ℝ | circleMap 0 1 t = τ j}
  let s : Fin d → Set ℝ := fun i ↦
    if i = j then E ∩ Set.Icc 0 (2 * Real.pi) else Set.Icc 0 (2 * Real.pi)
  have hset : torusMap 0 1 ⁻¹' {ζ : Fin d → ℂ | ζ j = τ j} ∩
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi) = Set.univ.pi s := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Icc, mem_univ_pi, Pi.le_def,
      Pi.zero_apply, s, E]
    constructor
    · rintro ⟨hθj, h0, h2π⟩ i
      split_ifs with hij
      · subst hij; exact ⟨hθj, h0 i, h2π i⟩
      · exact ⟨h0 i, h2π i⟩
    · intro h
      have hj := h j; simp only [↓reduceIte] at hj
      refine ⟨hj.1, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h i; split_ifs at hi with hij; exacts [hi.2.1, hi.1]
      · have hi := h i; split_ifs at hi with hij; exacts [hi.2.2, hi.2]
  rw [hset, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [s, ↓reduceIte]
  exact measure_mono_null Set.inter_subset_left
    ((countable_circleMap_preimage (τ j)).measure_zero _)

/-- Proposition 7.1 (5): `desingInnerOp Y τ` is an operator-valued
inner function (`OperatorDilation.IsOperatorInner`) on `polydisc d`. -/
theorem isOperatorInner_desingInnerOp {Y : Fin d → (M →L[ℂ] M)} (hY : IsPositivePartition Y)
    {τ : Fin d → ℂ} (hτ : τ ∈ distinguishedTorus d) :
    IsOperatorInner (desingInnerOp Y τ) := by
  refine ⟨differentiableOn_desingInnerOp_polydisc hY hτ,
    fun z hz ↦ (norm_desingInnerOp_lt_one hY hτ hz).le, ?_⟩
  filter_upwards [ae_mem_distinguishedTorus d, ae_ne_torusMeasure τ] with ζ hζ hne
  refine ⟨desingInnerOp Y τ ζ, isometry_desingInnerOp_of_ne hY hτ hζ hne, fun x ↦ ?_⟩
  have hcont : ContinuousAt (desingInnerOp Y τ) ζ :=
    (differentiableAt_desingInnerOp_of_ne hY hτ hζ hne).continuousAt
  have hpath : Continuous (fun r : ℝ ↦ (r : ℂ) • ζ) :=
    Complex.continuous_ofReal.smul continuous_const
  have h1 : ((1 : ℝ) : ℂ) • ζ = ζ := by simp
  have hrad : Tendsto (fun r : ℝ ↦ desingInnerOp Y τ ((r : ℂ) • ζ)) (𝓝[<] 1)
      (𝓝 (desingInnerOp Y τ ζ)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ desingInnerOp Y τ ((r : ℂ) • ζ)) 1 :=
      ContinuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) • ζ) (g := desingInnerOp Y τ)
        (h1.symm ▸ hcont) hpath.continuousAt
    have ht : Tendsto (fun r : ℝ ↦ desingInnerOp Y τ ((r : ℂ) • ζ)) (𝓝 1)
        (𝓝 (desingInnerOp Y τ (((1 : ℝ) : ℂ) • ζ))) := hc.tendsto
    rw [h1] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  exact ((ContinuousLinearMap.apply ℂ M x).continuous.tendsto _).comp hrad

end Proposition71

end Papers.arxiv_2508_13742
