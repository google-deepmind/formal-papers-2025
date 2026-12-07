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

public import PaperLib.Analysis.OperatorDilation.PolydiscModel
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Positive Partitions, Block Projections, and Bilinear Pencil Identities

Formalizes the foundational Section 5 definitions, Lemma 5.3, and Proposition 5.4 of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`):

* **Section 1**: `IsPositivePartition`, `rightHalfPolydisc`, `ltOneRePolydisc`, `desingInnerOp`,
  `rectTupleOp`, and `aglerTupleOpCLM`.
* **Section 2 (Lemma 5.3, `projectiononcdlemma`)**: `DecompBlocks` for `M = N ⊕ Nᗮ` and all
  block-projection partition and quadratic identities.
* **Section 3 (Proposition 5.4, `mulambdaidentitiesforgeneralizedmodels`)**: bilinear pencil
  identities for `(X, B, Y)`.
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

/-! ### Section 1: Positive Partitions, Domains, and Operator Pencils -/

section BasicDefs

variable {d : ℕ} {H M E F : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup M] [NormedSpace ℂ M]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A `d`-tuple `T` of bounded operators on a complex inner product space `H` forms a **positive
partition of unity** if `0 ≤ T_j ≤ 1` for every `j` and `∑ j, T_j = 1`. -/
@[expose] def IsPositivePartition (T : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ j, (T j).IsPositive) ∧ (∀ j, (1 - T j).IsPositive) ∧ ∑ j, T j = 1

/-- Definitional characterization of `IsPositivePartition`. -/
theorem isPositivePartition_def (T : Fin d → (H →L[ℂ] H)) :
    IsPositivePartition T ↔
      (∀ j, (T j).IsPositive) ∧ (∀ j, (1 - T j).IsPositive) ∧ ∑ j, T j = 1 := Iff.rfl

theorem isPositivePartition_iff {T : Fin d → (H →L[ℂ] H)} :
    IsPositivePartition T ↔
      (∀ j, (T j).IsPositive) ∧ (∀ j, (1 - T j).IsPositive) ∧ ∑ j, T j = 1 := Iff.rfl

/-- Quadratic-form nonnegativity `0 ≤ (⟪T_j x, x⟫_ℂ).re` for a positive partition. -/
theorem IsPositivePartition.inner_nonneg {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T)
    (j : Fin d) (x : H) : 0 ≤ (⟪T j x, x⟫_ℂ).re := (hT.1 j).re_inner_nonneg_left x

/-- For a positive partition, `⟪x, T_j x⟫_ℂ` equals the real number `(⟪x, T_j x⟫_ℂ).re`. -/
theorem IsPositivePartition.ofReal_re_inner_eq {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (j : Fin d) (x : H) :
    ((⟪x, T j x⟫_ℂ).re : ℂ) = ⟪x, T j x⟫_ℂ := by
  have hc := ((ContinuousLinearMap.isPositive_iff_complex (T j)).mp (hT.1 j) x).1
  rwa [(hT.1 j).inner_left_eq_inner_right x x] at hc

/-- Each operator in a positive partition is a contraction (`‖T_j‖ ≤ 1`). -/
theorem IsPositivePartition.norm_le_one {T : Fin d → (H →L[ℂ] H)} (hT : IsPositivePartition T)
    (j : Fin d) : ‖T j‖ ≤ 1 := by
  have hpos := hT.1 j
  have hle : ∀ y : H, (⟪T j y, y⟫_ℂ).re ≤ ‖y‖ ^ 2 := fun y ↦ by
    have h1 := (hT.2.1 j).re_inner_nonneg_left y
    change 0 ≤ (⟪y - T j y, y⟫_ℂ).re at h1
    have hny : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [inner_sub_left, sub_re, hny] at h1; linarith
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hquad : ∀ t : ℝ, 0 ≤ (⟪T j (T j x), T j x⟫_ℂ).re * (t * t) +
      (2 * ‖T j x‖ ^ 2) * t + (⟪T j x, x⟫_ℂ).re := fun t ↦ by
    have h0 := hpos.re_inner_nonneg_left (x + (t : ℂ) • T j x)
    have hexp : ⟪T j (x + (t : ℂ) • T j x), x + (t : ℂ) • T j x⟫_ℂ =
        ⟪T j x, x⟫_ℂ + (t : ℂ) * ⟪T j x, T j x⟫_ℂ +
          (t : ℂ) * ⟪T j (T j x), x⟫_ℂ + (t : ℂ) * (t : ℂ) * ⟪T j (T j x), T j x⟫_ℂ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      ring
    have hnx : (⟪T j x, T j x⟫_ℂ).re = ‖T j x‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (T j x)).symm
    change 0 ≤ (⟪T j (x + (t : ℂ) • T j x), x + (t : ℂ) • T j x⟫_ℂ).re at h0
    rw [hexp, hpos.inner_left_eq_inner_right (T j x) x, ← Complex.ofReal_mul] at h0
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hnx] at h0
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hA : (⟪T j (T j x), T j x⟫_ℂ).re * (⟪T j x, x⟫_ℂ).re ≤ ‖T j x‖ ^ 2 * ‖x‖ ^ 2 :=
    mul_le_mul (hle (T j x)) (hle x) (hpos.re_inner_nonneg_left x) (sq_nonneg _)
  have h4 : ‖T j x‖ ^ 4 ≤ ‖T j x‖ ^ 2 * ‖x‖ ^ 2 := by nlinarith
  by_cases hx0 : ‖T j x‖ = 0
  · rw [hx0]; exact norm_nonneg x
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_pos_of_ne_zero hx0])

/-- For a positive partition, `1 - aglerTupleOp T z = aglerTupleOp T (1 - z)`. -/
theorem IsPositivePartition.one_sub_aglerTupleOp {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (z : Fin d → ℂ) :
    1 - aglerTupleOp T z = aglerTupleOp T (1 - z) := by
  rw [aglerTupleOp_def, aglerTupleOp_def, ← hT.2.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, Pi.one_apply, sub_smul, one_smul]

/-- Each operator in a positive partition on a complete space is self-adjoint. -/
theorem IsPositivePartition.isSelfAdjoint [CompleteSpace H] {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (j : Fin d) : IsSelfAdjoint (T j) := (hT.1 j).isSelfAdjoint

/-- Each operator in a positive partition on a complete space equals its adjoint. -/
theorem IsPositivePartition.adjoint_eq [CompleteSpace H] {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (j : Fin d) : (T j)† = T j := hT.isSelfAdjoint j

/-- Adjoint formula for `aglerTupleOp T z` when `T` is a positive partition. -/
theorem IsPositivePartition.adjoint_aglerTupleOp [CompleteSpace H] {T : Fin d → (H →L[ℂ] H)}
    (hT : IsPositivePartition T) (z : Fin d → ℂ) :
    (aglerTupleOp T z)† = aglerTupleOp T (star z) := by
  rw [aglerTupleOp_def, aglerTupleOp_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, hT.adjoint_eq]; rfl

/-- The open right half-polydisc `ℂ_+^d = {z ∈ ℂ^d | ∀ j, 0 < (z j).re}`. -/
@[expose] def rightHalfPolydisc (d : ℕ) : Set (Fin d → ℂ) := {z | ∀ j, 0 < (z j).re}

/-- Definitional formula for `rightHalfPolydisc`. -/
theorem rightHalfPolydisc_def (d : ℕ) :
    rightHalfPolydisc d = {z : Fin d → ℂ | ∀ j, 0 < (z j).re} := by rw [rightHalfPolydisc]

@[simp]
theorem mem_rightHalfPolydisc {z : Fin d → ℂ} :
    z ∈ rightHalfPolydisc d ↔ ∀ j, 0 < (z j).re := Iff.rfl

/-- `rightHalfPolydisc d` is open in `Fin d → ℂ`. -/
theorem isOpen_rightHalfPolydisc (d : ℕ) : IsOpen (rightHalfPolydisc d) := by
  rw [show rightHalfPolydisc d = ⋂ j : Fin d, (fun z : Fin d → ℂ ↦ (z j).re) ⁻¹' Set.Ioi 0 by
    ext z; simp]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioi.preimage (Complex.continuous_re.comp (continuous_apply j))

/-- The open half-polydisc `{z ∈ ℂ^d | ∀ j, (z j).re < 1}`. -/
@[expose] def ltOneRePolydisc (d : ℕ) : Set (Fin d → ℂ) := {z | ∀ j, (z j).re < 1}

/-- Definitional formula for `ltOneRePolydisc`. -/
theorem ltOneRePolydisc_def (d : ℕ) :
    ltOneRePolydisc d = {z : Fin d → ℂ | ∀ j, (z j).re < 1} := by rw [ltOneRePolydisc]

@[simp]
theorem mem_ltOneRePolydisc {z : Fin d → ℂ} :
    z ∈ ltOneRePolydisc d ↔ ∀ j, (z j).re < 1 := Iff.rfl

/-- `ltOneRePolydisc d` is open in `Fin d → ℂ`. -/
theorem isOpen_ltOneRePolydisc (d : ℕ) : IsOpen (ltOneRePolydisc d) := by
  rw [show ltOneRePolydisc d = ⋂ j : Fin d, (fun z : Fin d → ℂ ↦ (z j).re) ⁻¹' Set.Iio 1 by
    ext z; simp]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Iio.preimage (Complex.continuous_re.comp (continuous_apply j))

/-- The open unit polydisc `polydisc d` is contained in `ltOneRePolydisc d`. -/
theorem polydisc_subset_ltOneRePolydisc (d : ℕ) : polydisc d ⊆ ltOneRePolydisc d :=
  fun _ hz j ↦ (Complex.re_le_norm _).trans_lt (mem_polydisc.mp hz j)

/-- `1 - z ∈ rightHalfPolydisc d` if and only if `z ∈ ltOneRePolydisc d`. -/
theorem one_sub_mem_rightHalfPolydisc_iff {z : Fin d → ℂ} :
    1 - z ∈ rightHalfPolydisc d ↔ z ∈ ltOneRePolydisc d := by simp [sub_pos]

/-- The special operator-valued inner function `I(z) = 1 - ((1 / (1 - τ̄ z))_Y)⁻¹` from `(7.1)`. -/
def desingInnerOp (Y : Fin d → (M →L[ℂ] M)) (τ : Fin d → ℂ) (z : Fin d → ℂ) : M →L[ℂ] M :=
  1 - Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹))

/-- Definitional formula for `desingInnerOp`. -/
theorem desingInnerOp_def (Y : Fin d → (M →L[ℂ] M)) (τ z : Fin d → ℂ) :
    desingInnerOp Y τ z =
      1 - Ring.inverse (aglerTupleOp Y (fun j ↦ (1 - star (τ j) * z j)⁻¹)) := by
  rw [desingInnerOp]

/-- Rectangular linear operator pencil `z_B = ∑ j, z_j • B_j` for `B : Fin d → (E →L[ℂ] F)`. -/
def rectTupleOp (B : Fin d → (E →L[ℂ] F)) (z : Fin d → ℂ) : E →L[ℂ] F :=
  ∑ j : Fin d, z j • B j

/-- Definitional formula for `rectTupleOp`. -/
theorem rectTupleOp_def (B : Fin d → (E →L[ℂ] F)) (z : Fin d → ℂ) :
    rectTupleOp B z = ∑ j : Fin d, z j • B j := by rw [rectTupleOp]

@[simp]
theorem rectTupleOp_apply (B : Fin d → (E →L[ℂ] F)) (z : Fin d → ℂ) (x : E) :
    rectTupleOp B z x = ∑ j : Fin d, z j • B j x := by simp [rectTupleOp_def]

@[simp]
theorem rectTupleOp_zero (B : Fin d → (E →L[ℂ] F)) : rectTupleOp B 0 = 0 := by
  simp [rectTupleOp_def]

/-- Evaluating `rectTupleOp B` at `1` sums `B`. -/
theorem rectTupleOp_one (B : Fin d → (E →L[ℂ] F)) : rectTupleOp B 1 = ∑ j : Fin d, B j := by
  simp [rectTupleOp_def]

/-- `rectTupleOp B` is additive in `z`. -/
theorem rectTupleOp_add (B : Fin d → (E →L[ℂ] F)) (z w : Fin d → ℂ) :
    rectTupleOp B (z + w) = rectTupleOp B z + rectTupleOp B w := by
  simp [rectTupleOp_def, add_smul, Finset.sum_add_distrib]

/-- `rectTupleOp B` respects subtraction in `z`. -/
theorem rectTupleOp_sub (B : Fin d → (E →L[ℂ] F)) (z w : Fin d → ℂ) :
    rectTupleOp B (z - w) = rectTupleOp B z - rectTupleOp B w := by
  simp [rectTupleOp_def, sub_smul, Finset.sum_sub_distrib]

/-- `rectTupleOp B` is `ℂ`-homogeneous in `z`. -/
theorem rectTupleOp_smul (B : Fin d → (E →L[ℂ] F)) (c : ℂ) (z : Fin d → ℂ) :
    rectTupleOp B (c • z) = c • rectTupleOp B z := by
  simp [rectTupleOp_def, smul_smul, Finset.smul_sum]

/-- When domain and codomain coincide, `rectTupleOp` agrees with `OperatorDilation.aglerTupleOp`. -/
theorem rectTupleOp_eq_aglerTupleOp (T : Fin d → (E →L[ℂ] E)) (z : Fin d → ℂ) :
    rectTupleOp T z = aglerTupleOp T z := by rw [rectTupleOp_def, aglerTupleOp_def]

/-- Hilbert-space adjoint of `rectTupleOp B z`. -/
theorem adjoint_rectTupleOp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (B : Fin d → (H₁ →L[ℂ] H₂)) (z : Fin d → ℂ) :
    (rectTupleOp B z)† = rectTupleOp (fun j ↦ (B j)†) (star z) := by
  rw [rectTupleOp_def, rectTupleOp_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousLinearMap.adjoint.map_smulₛₗ]; rfl

/-- The linear pencil `z ↦ aglerTupleOp T z` bundled as a continuous linear map. -/
@[expose] def aglerTupleOpCLM (T : Fin d → (E →L[ℂ] E)) : (Fin d → ℂ) →L[ℂ] (E →L[ℂ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := aglerTupleOp T, map_add' := aglerTupleOp_add T, map_smul' := aglerTupleOp_smul T }

@[simp]
theorem aglerTupleOpCLM_apply (T : Fin d → (E →L[ℂ] E)) (z : Fin d → ℂ) :
    aglerTupleOpCLM T z = aglerTupleOp T z := by rw [aglerTupleOpCLM]; rfl

end BasicDefs

/-! ### Section 2: Lemma 5.3 — Block Projections of an Orthogonal Decomposition -/

section Lemma53

variable {d : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- `2 × 2` block decomposition `(X, B, Y)` of an `OrthogonalDecomp d M` along `M = N ⊕ Nᗮ`
(Lemma 5.3). -/
@[ext]
structure DecompBlocks [CompleteSpace M] (od : OrthogonalDecomp d M) (N : Submodule ℂ M)
    [CompleteSpace N] where
  /-- `(1, 1)` compression `X_j = P_N P_j ι_N` on `N`. -/
  X : Fin d → (N →L[ℂ] N)
  /-- `(1, 2)` off-diagonal block `B_j = P_N P_j ι_{Nᗮ}` from `Nᗮ` to `N`. -/
  B : Fin d → (Nᗮ →L[ℂ] N)
  /-- `(2, 2)` compression `Y_j = P_{Nᗮ} P_j ι_{Nᗮ}` on `Nᗮ`. -/
  Y : Fin d → (Nᗮ →L[ℂ] Nᗮ)
  /-- Defining formula for `X_j`. -/
  X_eq : ∀ j, X j = N.orthogonalProjectionOnto ∘L od.P j ∘L N.subtypeL
  /-- Defining formula for `B_j`. -/
  B_eq : ∀ j, B j = N.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL
  /-- Defining formula for `Y_j`. -/
  Y_eq : ∀ j, Y j = Nᗮ.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL

/-- Canonical block decomposition associated with `od : OrthogonalDecomp d M` and `N ≤ M`. -/
def DecompBlocks.canonical [CompleteSpace M] (od : OrthogonalDecomp d M) (N : Submodule ℂ M)
    [CompleteSpace N] : DecompBlocks od N where
  X j := N.orthogonalProjectionOnto ∘L od.P j ∘L N.subtypeL
  B j := N.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL
  Y j := Nᗮ.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL
  X_eq _ := rfl
  B_eq _ := rfl
  Y_eq _ := rfl

@[simp]
theorem DecompBlocks.canonical_X [CompleteSpace M] (od : OrthogonalDecomp d M) (N : Submodule ℂ M)
    [CompleteSpace N] (j : Fin d) :
    (DecompBlocks.canonical od N).X j = N.orthogonalProjectionOnto ∘L od.P j ∘L N.subtypeL :=
  (DecompBlocks.canonical od N).X_eq j

@[simp]
theorem DecompBlocks.canonical_B [CompleteSpace M] (od : OrthogonalDecomp d M) (N : Submodule ℂ M)
    [CompleteSpace N] (j : Fin d) :
    (DecompBlocks.canonical od N).B j = N.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL :=
  (DecompBlocks.canonical od N).B_eq j

@[simp]
theorem DecompBlocks.canonical_Y [CompleteSpace M] (od : OrthogonalDecomp d M) (N : Submodule ℂ M)
    [CompleteSpace N] (j : Fin d) :
    (DecompBlocks.canonical od N).Y j = Nᗮ.orthogonalProjectionOnto ∘L od.P j ∘L Nᗮ.subtypeL :=
  (DecompBlocks.canonical od N).Y_eq j

private lemma starProjection_add_orthogonal (N : Submodule ℂ M) [CompleteSpace N] :
    N.subtypeL ∘L N.orthogonalProjectionOnto + Nᗮ.subtypeL ∘L Nᗮ.orthogonalProjectionOnto = 1 := by
  change N.starProjection + Nᗮ.starProjection = 1
  rw [N.starProjection_orthogonal', add_sub_cancel]

private lemma orthogonalProjectionOnto_comp_subtypeL_self (U : Submodule ℂ M) [CompleteSpace U] :
    U.orthogonalProjectionOnto ∘L U.subtypeL = 1 := by ext x; simp

variable [CompleteSpace M]

private lemma od_P_comp (od : OrthogonalDecomp d M) (i j : Fin d) :
    od.P i ∘L od.P j = if i = j then od.P j else 0 := by
  split_ifs with h
  · subst h; exact od.idem i
  · exact od.orthog i j h

private lemma od_P_isPositive (od : OrthogonalDecomp d M) (j : Fin d) : (od.P j).IsPositive :=
  (ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint (od.idem j)).mpr
    (od.isSelfAdjoint j)

private lemma one_sub_od_P_isPositive (od : OrthogonalDecomp d M) (j : Fin d) :
    (1 - od.P j).IsPositive := by
  have hidem : IsIdempotentElem ((1 : M →L[ℂ] M) - od.P j) := by
    change (1 - od.P j) ∘L (1 - od.P j) = 1 - od.P j
    rw [sub_comp, comp_sub, comp_sub, clm_one_comp, clm_comp_one, od.idem j]; abel
  exact (ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint hidem).mpr
    ((IsSelfAdjoint.one _).sub (od.isSelfAdjoint j))

private lemma block_split_comp {U V : Submodule ℂ M} [CompleteSpace U]
    (od : OrthogonalDecomp d M) (N : Submodule ℂ M) [CompleteSpace N] (i j : Fin d) :
    (U.orthogonalProjectionOnto ∘L od.P i ∘L N.subtypeL) ∘L
        (N.orthogonalProjectionOnto ∘L od.P j ∘L V.subtypeL) +
      (U.orthogonalProjectionOnto ∘L od.P i ∘L Nᗮ.subtypeL) ∘L
        (Nᗮ.orthogonalProjectionOnto ∘L od.P j ∘L V.subtypeL) =
      if i = j then U.orthogonalProjectionOnto ∘L od.P j ∘L V.subtypeL else 0 := by
  have h : U.orthogonalProjectionOnto ∘L od.P i ∘L
      (N.subtypeL ∘L N.orthogonalProjectionOnto + Nᗮ.subtypeL ∘L Nᗮ.orthogonalProjectionOnto) ∘L
      od.P j ∘L V.subtypeL =
      if i = j then U.orthogonalProjectionOnto ∘L od.P j ∘L V.subtypeL else 0 := by
    rw [starProjection_add_orthogonal N, clm_one_comp, ← comp_assoc (od.P i), od_P_comp]
    split_ifs <;> simp
  simpa only [add_comp, comp_add, comp_assoc] using h

variable {od : OrthogonalDecomp d M} {N : Submodule ℂ M} [CompleteSpace N]

/-- The `(2, 1)` block `P_{Nᗮ} P_j ι_N` equals `(B_j)†` (Lemma 5.3, eq. `(5.1)`). -/
theorem DecompBlocks.adjoint_B_eq (db : DecompBlocks od N) (j : Fin d) :
    (db.B j)† = Nᗮ.orthogonalProjectionOnto ∘L od.P j ∘L N.subtypeL := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, db.B_eq j, comp_apply, comp_apply,
    Submodule.subtypeL_apply, N.inner_orthogonalProjectionOnto_eq_of_mem_left u,
    comp_apply, comp_apply, Submodule.subtypeL_apply,
    Nᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right v,
    ← ContinuousLinearMap.adjoint_inner_right, od.adjoint_eq]

/-- Block-matrix action of `P_j` on the `N`-component (Lemma 5.3, eq. `(5.1)`). -/
theorem DecompBlocks.block_proj_left (db : DecompBlocks od N) (j : Fin d) (x : M) :
    N.orthogonalProjectionOnto (od.P j x) =
      db.X j (N.orthogonalProjectionOnto x) + db.B j (Nᗮ.orthogonalProjectionOnto x) := by
  have h1 := congrArg (fun A : M →L[ℂ] M ↦ N.orthogonalProjectionOnto (od.P j (A x)))
    (starProjection_add_orthogonal N)
  rw [one_apply_eq_self, add_apply, map_add, map_add] at h1
  simpa only [db.X_eq j, db.B_eq j, comp_apply] using h1.symm

/-- Block-matrix action of `P_j` on the `Nᗮ`-component (Lemma 5.3, eq. `(5.1)`). -/
theorem DecompBlocks.block_proj_right (db : DecompBlocks od N) (j : Fin d) (x : M) :
    Nᗮ.orthogonalProjectionOnto (od.P j x) =
      ((db.B j)†) (N.orthogonalProjectionOnto x) + db.Y j (Nᗮ.orthogonalProjectionOnto x) := by
  have h1 := congrArg (fun A : M →L[ℂ] M ↦ Nᗮ.orthogonalProjectionOnto (od.P j (A x)))
    (starProjection_add_orthogonal N)
  rw [one_apply_eq_self, add_apply, map_add, map_add] at h1
  simpa only [db.adjoint_B_eq j, db.Y_eq j, comp_apply] using h1.symm

/-- Lemma 5.3 (1)–(2) for `X`: `0 ≤ X_j ≤ 1_N` and `∑ j, X_j = 1_N`. -/
theorem DecompBlocks.isPositivePartition_X (db : DecompBlocks od N) :
    IsPositivePartition db.X := by
  refine ⟨fun j ↦ db.X_eq j ▸ (od_P_isPositive od j).orthogonalProjectionOnto_comp N, fun j ↦ ?_,
    ?_⟩
  · have hsub : 1 - db.X j = N.orthogonalProjectionOnto ∘L (1 - od.P j) ∘L N.subtypeL := by
      rw [db.X_eq j, sub_comp, clm_one_comp, comp_sub, orthogonalProjectionOnto_comp_subtypeL_self]
    exact hsub ▸ (one_sub_od_P_isPositive od j).orthogonalProjectionOnto_comp N
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sum_apply, one_apply_eq_self]
    simp_rw [db.X_eq, comp_apply, Submodule.subtypeL_apply, ← map_sum, ← sum_apply,
      od.sum_eq_one, one_apply_eq_self, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Lemma 5.3 (1)–(2) for `Y`: `0 ≤ Y_j ≤ 1_{Nᗮ}` and `∑ j, Y_j = 1_{Nᗮ}`. -/
theorem DecompBlocks.isPositivePartition_Y (db : DecompBlocks od N) :
    IsPositivePartition db.Y := by
  refine ⟨fun j ↦ db.Y_eq j ▸ (od_P_isPositive od j).orthogonalProjectionOnto_comp Nᗮ, fun j ↦ ?_,
    ?_⟩
  · have hsub : 1 - db.Y j = Nᗮ.orthogonalProjectionOnto ∘L (1 - od.P j) ∘L Nᗮ.subtypeL := by
      rw [db.Y_eq j, sub_comp, clm_one_comp, comp_sub, orthogonalProjectionOnto_comp_subtypeL_self]
    exact hsub ▸ (one_sub_od_P_isPositive od j).orthogonalProjectionOnto_comp Nᗮ
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sum_apply, one_apply_eq_self]
    simp_rw [db.Y_eq, comp_apply, Submodule.subtypeL_apply, ← map_sum, ← sum_apply,
      od.sum_eq_one, one_apply_eq_self, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Lemma 5.3 (2) for `B`: `∑ j, B_j = 0`. -/
theorem DecompBlocks.sum_B_eq_zero (db : DecompBlocks od N) : ∑ j, db.B j = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [sum_apply, zero_apply]
  simp_rw [db.B_eq, comp_apply, Submodule.subtypeL_apply, ← map_sum, ← sum_apply, od.sum_eq_one,
    one_apply_eq_self, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal x.2]

/-- Lemma 5.3 (3a): `B_i Y_j = δ_{ij} B_j - X_i B_j`. -/
theorem DecompBlocks.B_comp_Y (db : DecompBlocks od N) (i j : Fin d) :
    db.B i ∘L db.Y j = (if i = j then db.B j else 0) - db.X i ∘L db.B j := by
  have h := block_split_comp (U := N) (V := Nᗮ) od N i j
  rw [← db.X_eq i, ← db.B_eq j, ← db.B_eq i, ← db.Y_eq j] at h
  exact eq_sub_of_add_eq' h

/-- Lemma 5.3 (3b): `B_i† X_j = δ_{ij} B_j† - Y_i B_j†`. -/
theorem DecompBlocks.adjoint_B_comp_X (db : DecompBlocks od N) (i j : Fin d) :
    (db.B i)† ∘L db.X j = (if i = j then (db.B j)† else 0) - db.Y i ∘L (db.B j)† := by
  have h := block_split_comp (U := Nᗮ) (V := N) od N i j
  rw [← db.adjoint_B_eq i, ← db.X_eq j, ← db.Y_eq i, ← db.adjoint_B_eq j] at h
  exact eq_sub_of_add_eq h

/-- Lemma 5.3 (4a): `B_i B_j† = δ_{ij} X_j - X_i X_j`. -/
theorem DecompBlocks.B_comp_adjoint_B (db : DecompBlocks od N) (i j : Fin d) :
    db.B i ∘L (db.B j)† = (if i = j then db.X j else 0) - db.X i ∘L db.X j := by
  have h := block_split_comp (U := N) (V := N) od N i j
  rw [← db.X_eq i, ← db.X_eq j, ← db.B_eq i, ← db.adjoint_B_eq j] at h
  exact eq_sub_of_add_eq' h

/-- Lemma 5.3 (4b): `B_i† B_j = δ_{ij} Y_j - Y_i Y_j`. -/
theorem DecompBlocks.adjoint_B_comp_B (db : DecompBlocks od N) (i j : Fin d) :
    (db.B i)† ∘L db.B j = (if i = j then db.Y j else 0) - db.Y i ∘L db.Y j := by
  have h := block_split_comp (U := Nᗮ) (V := Nᗮ) od N i j
  rw [← db.adjoint_B_eq i, ← db.B_eq j, ← db.Y_eq i, ← db.Y_eq j] at h
  exact eq_sub_of_add_eq h

end Lemma53

/-! ### Section 3: Proposition 5.4 — Bilinear Pencil Identities -/

section Proposition54

variable {d : ℕ}

private lemma rectTupleOp_comp_of_delta_sub {E F G H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {P : Fin d → (F →L[ℂ] G)} {Q : Fin d → (E →L[ℂ] F)} {R : Fin d → (E →L[ℂ] G)}
    {L : Fin d → (H' →L[ℂ] G)} {S : Fin d → (E →L[ℂ] H')}
    (h : ∀ i j, P i ∘L Q j = (if i = j then R j else 0) - L i ∘L S j) (μ z : Fin d → ℂ) :
    rectTupleOp P μ ∘L rectTupleOp Q z =
      rectTupleOp R (μ * z) - rectTupleOp L μ ∘L rectTupleOp S z := by
  ext x
  simp only [comp_apply, rectTupleOp_apply, sub_apply, Pi.mul_apply]
  have h1 : ∑ i : Fin d, μ i • P i (∑ j : Fin d, z j • Q j x) =
      ∑ i : Fin d, ∑ j : Fin d, (μ i * z j) • (P i ∘L Q j) x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul]; rfl
  have h2 : ∑ i : Fin d, μ i • L i (∑ j : Fin d, z j • S j x) =
      ∑ i : Fin d, ∑ j : Fin d, (μ i * z j) • (L i ∘L S j) x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul]; rfl
  rw [h1, h2]
  simp_rw [h, sub_apply, smul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Proposition 5.4 (1):
`μ_B z_{B*} = (μ z)_X - μ_X z_X`. -/
theorem rectTupleOp_comp_adjoint_eq [CompleteSpace E] [CompleteSpace F]
    {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)}
    (hBB : ∀ i j, B i ∘L (B j)† = (if i = j then X j else 0) - X i ∘L X j) (μ z : Fin d → ℂ) :
    rectTupleOp B μ ∘L rectTupleOp (fun j ↦ (B j)†) z =
      aglerTupleOp X (μ * z) - aglerTupleOp X μ ∘L aglerTupleOp X z :=
  rectTupleOp_comp_of_delta_sub hBB μ z

/-- Proposition 5.4 (2):
`μ_{B*} z_X = (μ z)_{B*} - μ_Y z_{B*}`. -/
theorem rectTupleOp_adjoint_comp_aglerTupleOp_eq [CompleteSpace E] [CompleteSpace F]
    {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)} {Y : Fin d → (F →L[ℂ] F)}
    (hBX : ∀ i j, (B i)† ∘L X j = (if i = j then (B j)† else 0) - Y i ∘L (B j)†)
    (μ z : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (B j)†) μ ∘L aglerTupleOp X z =
      rectTupleOp (fun j ↦ (B j)†) (μ * z) -
        aglerTupleOp Y μ ∘L rectTupleOp (fun j ↦ (B j)†) z :=
  rectTupleOp_comp_of_delta_sub hBX μ z

/-- Proposition 5.4 (3):
`μ_B z_Y = (μ z)_B - μ_X z_B`. -/
theorem rectTupleOp_comp_aglerTupleOp_eq {X : Fin d → (E →L[ℂ] E)} {B : Fin d → (F →L[ℂ] E)}
    {Y : Fin d → (F →L[ℂ] F)}
    (hBY : ∀ i j, B i ∘L Y j = (if i = j then B j else 0) - X i ∘L B j) (μ z : Fin d → ℂ) :
    rectTupleOp B μ ∘L aglerTupleOp Y z =
      rectTupleOp B (μ * z) - aglerTupleOp X μ ∘L rectTupleOp B z :=
  rectTupleOp_comp_of_delta_sub hBY μ z

/-- Proposition 5.4 (4):
`μ_{B*} z_B = (μ z)_Y - μ_Y z_Y`. -/
theorem rectTupleOp_adjoint_comp_self_eq [CompleteSpace E] [CompleteSpace F]
    {B : Fin d → (F →L[ℂ] E)} {Y : Fin d → (F →L[ℂ] F)}
    (hBB : ∀ i j, (B i)† ∘L B j = (if i = j then Y j else 0) - Y i ∘L Y j) (μ z : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (B j)†) μ ∘L rectTupleOp B z =
      aglerTupleOp Y (μ * z) - aglerTupleOp Y μ ∘L aglerTupleOp Y z :=
  rectTupleOp_comp_of_delta_sub hBB μ z

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
variable {od : OrthogonalDecomp d M} {N : Submodule ℂ M} [CompleteSpace N]

/-- Proposition 5.4 (1) for `DecompBlocks`. -/
theorem DecompBlocks.rectTupleOp_B_comp_adjoint_B (db : DecompBlocks od N) (μ z : Fin d → ℂ) :
    rectTupleOp db.B μ ∘L rectTupleOp (fun j ↦ (db.B j)†) z =
      aglerTupleOp db.X (μ * z) - aglerTupleOp db.X μ ∘L aglerTupleOp db.X z :=
  rectTupleOp_comp_adjoint_eq db.B_comp_adjoint_B μ z

/-- Proposition 5.4 (2) for `DecompBlocks`. -/
theorem DecompBlocks.rectTupleOp_adjoint_B_comp_X (db : DecompBlocks od N) (μ z : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (db.B j)†) μ ∘L aglerTupleOp db.X z =
      rectTupleOp (fun j ↦ (db.B j)†) (μ * z) -
        aglerTupleOp db.Y μ ∘L rectTupleOp (fun j ↦ (db.B j)†) z :=
  rectTupleOp_adjoint_comp_aglerTupleOp_eq db.adjoint_B_comp_X μ z

/-- Proposition 5.4 (3) for `DecompBlocks`. -/
theorem DecompBlocks.rectTupleOp_B_comp_Y (db : DecompBlocks od N) (μ z : Fin d → ℂ) :
    rectTupleOp db.B μ ∘L aglerTupleOp db.Y z =
      rectTupleOp db.B (μ * z) - aglerTupleOp db.X μ ∘L rectTupleOp db.B z :=
  rectTupleOp_comp_aglerTupleOp_eq db.B_comp_Y μ z

/-- Proposition 5.4 (4) for `DecompBlocks`. -/
theorem DecompBlocks.rectTupleOp_adjoint_B_comp_B (db : DecompBlocks od N) (μ z : Fin d → ℂ) :
    rectTupleOp (fun j ↦ (db.B j)†) μ ∘L rectTupleOp db.B z =
      aglerTupleOp db.Y (μ * z) - aglerTupleOp db.Y μ ∘L aglerTupleOp db.Y z :=
  rectTupleOp_adjoint_comp_self_eq db.adjoint_B_comp_B μ z

end Proposition54

end Papers.arxiv_2508_13742
