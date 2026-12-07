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

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Invertibility and Schur-Complement Identities

Formalizes Theorem 5.5, Corollary 5.6, and Proposition 5.7 of Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`):

* **Section 4 (Theorem 5.5, `invertibleoperatorsforlambda`, & Corollary 5.6,
  `invertibleoperatorsforlambdacorollary`)**: invertibility and explicit norm bounds for
  `((1 - z)_T)⁻¹`, `(((1 - z)⁻¹)_T)⁻¹`, `(z_T)⁻¹`, and `((z⁻¹)_T)⁻¹`.
* **Section 5 (Proposition 5.7, `generalizedmodelprop`)**: Schur-complement operator identities.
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

/-! ### Section 4: Theorem 5.5 and Corollary 5.6 — Invertibility and Norm Bounds -/

section Theorem55

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quadratic-form coercivity `c * ‖x‖ ^ 2 ≤ (⟪x, aglerTupleOp T w x⟫_ℂ).re`. -/
theorem IsPositivePartition.le_re_inner_aglerTupleOp {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {w : Fin d → ℂ} {c : ℝ} (hw : ∀ j, c ≤ (w j).re) (x : H) :
    c * ‖x‖ ^ 2 ≤ (⟪x, aglerTupleOp T w x⟫_ℂ).re := by
  have hsum_inner : ∑ j : Fin d, (⟪x, T j x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [← re_sum, ← inner_sum, ← sum_apply, hT.2.2, one_apply_eq_self]
    simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hexp : (⟪x, aglerTupleOp T w x⟫_ℂ).re = ∑ j : Fin d, (w j).re * (⟪x, T j x⟫_ℂ).re := by
    rw [aglerTupleOp_apply, inner_sum, re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, ← hT.ofReal_re_inner_eq j x, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero]
  rw [hexp, ← hsum_inner, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hw j) ((hT.1 j).re_inner_nonneg_right x)

/-- Norm coercivity `c * ‖x‖ ≤ ‖aglerTupleOp T w x‖` when `∀ j, c ≤ (w j).re`. -/
theorem IsPositivePartition.le_norm_aglerTupleOp_apply {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {w : Fin d → ℂ} {c : ℝ} (hw : ∀ j, c ≤ (w j).re) (x : H) :
    c * ‖x‖ ≤ ‖aglerTupleOp T w x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : c * ‖x‖ ^ 2 ≤ ‖aglerTupleOp T w x‖ * ‖x‖ :=
    (hT.le_re_inner_aglerTupleOp hw x).trans <| (Complex.re_le_norm _).trans <|
      (norm_inner_le_norm x (aglerTupleOp T w x)).trans_eq (mul_comm _ _)
  exact le_of_mul_le_mul_right (by linarith [sq ‖x‖]) (norm_pos_iff.mpr hx)

variable [CompleteSpace H]

/-- Coercive pencil invertibility: `0 < c` and `∀ j, c ≤ (w j).re` imply `IsUnit (w_T)`. -/
theorem IsPositivePartition.isUnit_aglerTupleOp_of_re_ge {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {w : Fin d → ℂ} {c : ℝ} (hc : 0 < c) (hw : ∀ j, c ≤ (w j).re) :
    IsUnit (aglerTupleOp T w) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (aglerTupleOp T w)
    (c := ⟨c, hc.le⟩) (by exact_mod_cast hc) fun x ↦ ?_
  change ‖x‖ ^ 2 * c ≤ ‖⟪aglerTupleOp T w x, x⟫_ℂ‖
  rw [mul_comm, ← norm_inner_symm]
  exact (hT.le_re_inner_aglerTupleOp hw x).trans (Complex.re_le_norm _)

/-- Coercive inverse norm bound: `‖(w_T)⁻¹‖ ≤ c⁻¹` whenever `0 < c` and `∀ j, c ≤ (w j).re`. -/
theorem IsPositivePartition.norm_inverse_aglerTupleOp_le {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {w : Fin d → ℂ} {c : ℝ} (hc : 0 < c) (hw : ∀ j, c ≤ (w j).re) :
    ‖Ring.inverse (aglerTupleOp T w)‖ ≤ c⁻¹ := by
  have hu := hT.isUnit_aglerTupleOp_of_re_ge hc hw
  refine opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  have hmul : aglerTupleOp T w (Ring.inverse (aglerTupleOp T w) y) = y := by
    simpa using congrArg (· y) (Ring.mul_inverse_cancel _ hu)
  have hcoer := hT.le_norm_aglerTupleOp_apply hw (Ring.inverse (aglerTupleOp T w) y)
  rw [hmul] at hcoer
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hcoer

private lemma inv_re_ge_of_sup_div {z : Fin d → ℂ} (hd : 0 < d) (hz : z ∈ ltOneRePolydisc d) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun j ↦ ‖1 - z j‖ ^ 2 / (1 - (z j).re))
    0 < M ∧ ∀ j : Fin d, M⁻¹ ≤ ((1 - z j)⁻¹).re := by
  intro M
  have hj_pos : ∀ j : Fin d, 0 < ‖1 - z j‖ ^ 2 / (1 - (z j).re) := fun j ↦ by
    have hre : 0 < (1 - z j).re := by simp [sub_pos, hz j]
    have hne : 1 - z j ≠ 0 := fun h ↦ by simp [h] at hre
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by simpa using hre)
  refine ⟨(hj_pos ⟨0, hd⟩).trans_le
    (Finset.le_sup' (fun j ↦ ‖1 - z j‖ ^ 2 / (1 - (z j).re)) (Finset.mem_univ ⟨0, hd⟩)), fun j ↦ ?_⟩
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, sub_re, one_re]
  have hle := Finset.le_sup' (fun i ↦ ‖1 - z i‖ ^ 2 / (1 - (z i).re)) (Finset.mem_univ j)
  simpa [M, inv_div] using inv_anti₀ (hj_pos j) hle

/-- Theorem 5.5 (1a): `(1 - z)_T` is invertible on
`ltOneRePolydisc d`. -/
theorem IsPositivePartition.isUnit_aglerTupleOp_one_sub {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    IsUnit (aglerTupleOp T (1 - z)) := by
  by_cases hd : d = 0
  · subst hd; exact hT.isUnit_aglerTupleOp_of_re_ge zero_lt_one fun j ↦ Fin.elim0 j
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hsup : Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun j ↦ (z j).re) < 1 :=
    (Finset.sup'_lt_iff _).mpr fun j _ ↦ hz j
  exact hT.isUnit_aglerTupleOp_of_re_ge (sub_pos.mpr hsup) fun j ↦ by
    have hle := Finset.le_sup' (fun i : Fin d ↦ (z i).re) (Finset.mem_univ j)
    have hre : ((1 - z) j).re = 1 - (z j).re := by simp
    linarith

/-- Theorem 5.5 (1a), alternate form: `1 - z_T` is invertible on `ltOneRePolydisc d`. -/
theorem IsPositivePartition.isUnit_one_sub_aglerTupleOp {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    IsUnit (1 - aglerTupleOp T z) := by
  rw [hT.one_sub_aglerTupleOp]; exact hT.isUnit_aglerTupleOp_one_sub hz

/-- Theorem 5.5 (1b): `((1 - z)⁻¹)_T` is invertible on
`ltOneRePolydisc d`. -/
theorem IsPositivePartition.isUnit_aglerTupleOp_one_sub_inv {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    IsUnit (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹)) := by
  by_cases hd : d = 0
  · subst hd; exact hT.isUnit_aglerTupleOp_of_re_ge zero_lt_one fun j ↦ Fin.elim0 j
  obtain ⟨hM, hre⟩ := inv_re_ge_of_sup_div (Nat.pos_of_ne_zero hd) hz
  exact hT.isUnit_aglerTupleOp_of_re_ge (inv_pos.mpr hM) hre

/-- Theorem 5.5 (2a): explicit norm bound on `((1 - z)_T)⁻¹`. -/
theorem IsPositivePartition.norm_inverse_aglerTupleOp_one_sub_le {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (hd : 0 < d) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    ‖Ring.inverse (aglerTupleOp T (1 - z))‖ ≤
      (1 - Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ (z j).re))⁻¹ := by
  have hsup : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ (z j).re) < 1 :=
    (Finset.sup'_lt_iff _).mpr fun j _ ↦ hz j
  exact hT.norm_inverse_aglerTupleOp_le (sub_pos.mpr hsup) fun j ↦ by
    have hle := Finset.le_sup' (fun i : Fin d ↦ (z i).re) (Finset.mem_univ j)
    have hre : ((1 - z) j).re = 1 - (z j).re := by simp
    linarith

/-- Theorem 5.5 (2b): explicit norm bound on
`(((1 - z)⁻¹)_T)⁻¹`. -/
theorem IsPositivePartition.norm_inverse_aglerTupleOp_one_sub_inv_le {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (hd : 0 < d) {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    ‖Ring.inverse (aglerTupleOp T (fun j ↦ (1 - z j)⁻¹))‖ ≤
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ ‖1 - z j‖ ^ 2 / (1 - (z j).re)) := by
  obtain ⟨hM, hre⟩ := inv_re_ge_of_sup_div hd hz
  simpa using hT.norm_inverse_aglerTupleOp_le (inv_pos.mpr hM) hre

/-- Corollary 5.6 (1a): `z_T` is invertible on
`rightHalfPolydisc d`. -/
theorem IsPositivePartition.isUnit_aglerTupleOp_of_mem_rightHalfPolydisc
    {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T) {z : Fin d → ℂ}
    (hz : z ∈ rightHalfPolydisc d) : IsUnit (aglerTupleOp T z) := by
  simpa [sub_sub_cancel] using hT.isUnit_aglerTupleOp_one_sub (z := 1 - z) fun j ↦ by simp [hz j]

/-- Corollary 5.6 (1b): `(z⁻¹)_T` is invertible
on `rightHalfPolydisc d`. -/
theorem IsPositivePartition.isUnit_aglerTupleOp_inv_of_mem_rightHalfPolydisc
    {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T) {z : Fin d → ℂ}
    (hz : z ∈ rightHalfPolydisc d) : IsUnit (aglerTupleOp T (fun j ↦ (z j)⁻¹)) := by
  simpa [sub_sub_cancel] using
    hT.isUnit_aglerTupleOp_one_sub_inv (z := 1 - z) fun j ↦ by simp [hz j]

/-- Corollary 5.6 (2a): norm bound on `(z_T)⁻¹`
for `z ∈ rightHalfPolydisc d`. -/
theorem IsPositivePartition.norm_inverse_aglerTupleOp_le_of_mem_rightHalfPolydisc
    {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T) (hd : 0 < d) {z : Fin d → ℂ}
    (hz : z ∈ rightHalfPolydisc d) :
    ‖Ring.inverse (aglerTupleOp T z)‖ ≤
      (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ (z j).re))⁻¹ :=
  hT.norm_inverse_aglerTupleOp_le ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hz j)
    fun j ↦ Finset.inf'_le (fun i ↦ (z i).re) (Finset.mem_univ j)

/-- Corollary 5.6 (2b): norm bound on
`((z⁻¹)_T)⁻¹` for `z ∈ rightHalfPolydisc d`. -/
theorem IsPositivePartition.norm_inverse_aglerTupleOp_inv_le_of_mem_rightHalfPolydisc
    {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T) (hd : 0 < d) {z : Fin d → ℂ}
    (hz : z ∈ rightHalfPolydisc d) :
    ‖Ring.inverse (aglerTupleOp T (fun j ↦ (z j)⁻¹))‖ ≤
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ ‖z j‖ ^ 2 / (z j).re) := by
  simpa [sub_sub_cancel] using
    hT.norm_inverse_aglerTupleOp_one_sub_inv_le hd (z := 1 - z) fun j ↦ by simp [hz j]

end Theorem55

/-! ### Section 5: Proposition 5.7 — Schur-Complement Operator Identities -/

section Proposition57

variable {d : ℕ} {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma one_sub_ne_zero_of_mem_ltOneRe {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d)
    (j : Fin d) : 1 - z j ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [hz j]

private lemma rectTupleOp_adjoint_fundamental {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)}
    {Y : Fin d → (F →L[ℂ] F)} (hX : IsPositivePartition X) (hB : ∑ j, B j = 0)
    (hBX : ∀ i j, (B i)† ∘L X j = (if i = j then (B j)† else 0) - Y i ∘L (B j)†)
    {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) (μ : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (B j)†) μ =
      rectTupleOp (fun j ↦ (B j)†) (fun j ↦ μ j / (1 - z j)) ∘L (1 - aglerTupleOp X z) -
        aglerTupleOp Y (fun j ↦ μ j / (1 - z j)) ∘L rectTupleOp (fun j ↦ (B j)†) z := by
  have h1 := rectTupleOp_adjoint_comp_aglerTupleOp_eq hBX (fun j ↦ μ j / (1 - z j)) (1 - z)
  have hmul : (fun j ↦ μ j / (1 - z j)) * (1 - z) = μ := funext fun j ↦
    div_mul_cancel₀ _ (one_sub_ne_zero_of_mem_ltOneRe hz j)
  have hneg : rectTupleOp (fun j ↦ (B j)†) (1 - z) = -rectTupleOp (fun j ↦ (B j)†) z := by
    rw [rectTupleOp_sub, rectTupleOp_one, ← map_sum, hB, map_zero, zero_sub]
  rw [← hX.one_sub_aglerTupleOp, hmul, hneg, comp_neg, sub_neg_eq_add] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma rectTupleOp_adjoint_z_comp_inv {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)}
    {Y : Fin d → (F →L[ℂ] F)} (hX : IsPositivePartition X) (hY : IsPositivePartition Y)
    (hB : ∑ j, B j = 0)
    (hBX : ∀ i j, (B i)† ∘L X j = (if i = j then (B j)† else 0) - Y i ∘L (B j)†)
    {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    rectTupleOp (fun j ↦ (B j)†) z ∘L Ring.inverse (1 - aglerTupleOp X z) =
      Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
        rectTupleOp (fun j ↦ (B j)†) (fun j ↦ (1 - z j)⁻¹) := by
  have h1 := rectTupleOp_adjoint_fundamental hX hB hBX hz 1
  have hsum : rectTupleOp (fun j ↦ (B j)†) 1 = 0 := by
    rw [rectTupleOp_one, ← map_sum, hB, map_zero]
  rw [hsum] at h1
  have heq : aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹) ∘L rectTupleOp (fun j ↦ (B j)†) z =
      rectTupleOp (fun j ↦ (B j)†) (fun j ↦ (1 - z j)⁻¹) ∘L (1 - aglerTupleOp X z) := by
    simpa [one_div] using (sub_eq_zero.mp h1.symm).symm
  have hXinv : (1 - aglerTupleOp X z) ∘L Ring.inverse (1 - aglerTupleOp X z) = 1 :=
    Ring.mul_inverse_cancel _ (hX.isUnit_one_sub_aglerTupleOp hz)
  have hYinv : Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
      aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹) = 1 :=
    Ring.inverse_mul_cancel _ (hY.isUnit_aglerTupleOp_one_sub_inv hz)
  calc rectTupleOp (fun j ↦ (B j)†) z ∘L Ring.inverse (1 - aglerTupleOp X z)
      = (Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          (rectTupleOp (fun j ↦ (B j)†) z ∘L Ring.inverse (1 - aglerTupleOp X z)) := by
        rw [hYinv, clm_one_comp]
    _ = Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹) ∘L rectTupleOp (fun j ↦ (B j)†) z) ∘L
          Ring.inverse (1 - aglerTupleOp X z) := by simp only [comp_assoc]
    _ = Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          rectTupleOp (fun j ↦ (B j)†) (fun j ↦ (1 - z j)⁻¹) ∘L
          ((1 - aglerTupleOp X z) ∘L Ring.inverse (1 - aglerTupleOp X z)) := by
        rw [heq]; simp only [comp_assoc]
    _ = Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          rectTupleOp (fun j ↦ (B j)†) (fun j ↦ (1 - z j)⁻¹) := by
        rw [hXinv, clm_comp_one]

/-- Proposition 5.7 (1): explicit formula for
`μ_{B*} (1 - z_X)⁻¹` valid for all `z ∈ ltOneRePolydisc d` and `μ : Fin d → ℂ`. -/
theorem rectTupleOp_adjoint_comp_inv_one_sub_eq {X : Fin d → (E →L[ℂ] E)}
    {B : Fin d → (F →L[ℂ] E)} {Y : Fin d → (F →L[ℂ] F)}
    (hX : IsPositivePartition X) (hY : IsPositivePartition Y) (hB : ∑ j, B j = 0)
    (hBX : ∀ i j, (B i)† ∘L X j = (if i = j then (B j)† else 0) - Y i ∘L (B j)†)
    {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) (μ : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (B j)†) μ ∘L Ring.inverse (1 - aglerTupleOp X z) =
      rectTupleOp (fun j ↦ (B j)†) (fun j ↦ μ j / (1 - z j)) -
        aglerTupleOp Y (fun j ↦ μ j / (1 - z j)) ∘L
          Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          rectTupleOp (fun j ↦ (B j)†) (fun j ↦ (1 - z j)⁻¹) := by
  have hXinv : (1 - aglerTupleOp X z) ∘L Ring.inverse (1 - aglerTupleOp X z) = 1 :=
    Ring.mul_inverse_cancel _ (hX.isUnit_one_sub_aglerTupleOp hz)
  have hfund := rectTupleOp_adjoint_fundamental hX hB hBX hz μ
  have hkey := rectTupleOp_adjoint_z_comp_inv hX hY hB hBX hz
  rw [hfund, sub_comp, comp_assoc, comp_assoc, hXinv, clm_comp_one, hkey]

/-- Proposition 5.7 (2): Schur-complement identity
`z_Y + z_{B*} (1 - z_X)⁻¹ z_B = 1 - (((1 - z)⁻¹)_Y)⁻¹` for all `z ∈ ltOneRePolydisc d`. -/
theorem schur_complement_aglerTupleOp_eq {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)}
    {Y : Fin d → (F →L[ℂ] F)}
    (hX : IsPositivePartition X) (hY : IsPositivePartition Y) (hB : ∑ j, B j = 0)
    (hBX : ∀ i j, (B i)† ∘L X j = (if i = j then (B j)† else 0) - Y i ∘L (B j)†)
    (hBB : ∀ i j, (B i)† ∘L B j = (if i = j then Y j else 0) - Y i ∘L Y j)
    {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) :
    aglerTupleOp Y z +
        rectTupleOp (fun j ↦ (B j)†) z ∘L Ring.inverse (1 - aglerTupleOp X z) ∘L
          rectTupleOp B z =
      1 - Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) := by
  have hYinv : Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) ∘L
      aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹) = 1 :=
    Ring.inverse_mul_cancel _ (hY.isUnit_aglerTupleOp_one_sub_inv hz)
  have hkey := rectTupleOp_adjoint_z_comp_inv hX hY hB hBX hz
  have h54 := rectTupleOp_adjoint_comp_self_eq hBB (fun j ↦ (1 - z j)⁻¹) z
  have hsplit : (fun j ↦ (1 - z j)⁻¹) * z = (fun j ↦ (1 - z j)⁻¹) - 1 := funext fun j ↦ by
    have hne := one_sub_ne_zero_of_mem_ltOneRe hz j
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; field_simp [hne]; ring
  have hYdiff : aglerTupleOp Y ((fun j ↦ (1 - z j)⁻¹) * z) =
      aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹) - 1 := by
    rw [hsplit, ← rectTupleOp_eq_aglerTupleOp, rectTupleOp_sub, rectTupleOp_one, hY.2.2,
      rectTupleOp_eq_aglerTupleOp]
  have hprod : rectTupleOp (fun j ↦ (B j)†) z ∘L Ring.inverse (1 - aglerTupleOp X z) ∘L
      rectTupleOp B z =
      1 - Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - z j)⁻¹)) - aglerTupleOp Y z := by
    rw [← comp_assoc, hkey, comp_assoc, h54, hYdiff, comp_sub, comp_sub, clm_comp_one,
      ← comp_assoc, hYinv, clm_one_comp]
  rw [hprod]; abel

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
variable {od : OrthogonalDecomp d M} {N : Submodule ℂ M} [CompleteSpace N]

/-- Proposition 5.7 (1) for `DecompBlocks`. -/
theorem DecompBlocks.rectTupleOp_adjoint_B_comp_inv_one_sub_eq (db : DecompBlocks od N)
    {z : Fin d → ℂ} (hz : z ∈ ltOneRePolydisc d) (μ : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (db.B j)†) μ ∘L Ring.inverse (1 - aglerTupleOp db.X z) =
      rectTupleOp (fun j ↦ (db.B j)†) (fun j ↦ μ j / (1 - z j)) -
        aglerTupleOp db.Y (fun j ↦ μ j / (1 - z j)) ∘L
          Ring.inverse (aglerTupleOp db.Y (fun j ↦ (1 - z j)⁻¹)) ∘L
          rectTupleOp (fun j ↦ (db.B j)†) (fun j ↦ (1 - z j)⁻¹) :=
  rectTupleOp_adjoint_comp_inv_one_sub_eq db.isPositivePartition_X db.isPositivePartition_Y
    db.sum_B_eq_zero db.adjoint_B_comp_X hz μ

/-- Proposition 5.7 (2) for `DecompBlocks`. -/
theorem DecompBlocks.schur_complement_eq (db : DecompBlocks od N) {z : Fin d → ℂ}
    (hz : z ∈ ltOneRePolydisc d) :
    aglerTupleOp db.Y z +
        rectTupleOp (fun j ↦ (db.B j)†) z ∘L Ring.inverse (1 - aglerTupleOp db.X z) ∘L
          rectTupleOp db.B z =
      1 - Ring.inverse (aglerTupleOp db.Y (fun j ↦ (1 - z j)⁻¹)) :=
  schur_complement_aglerTupleOp_eq db.isPositivePartition_X db.isPositivePartition_Y
    db.sum_B_eq_zero db.adjoint_B_comp_X db.adjoint_B_comp_B hz

end Proposition57

end Papers.arxiv_2508_13742
