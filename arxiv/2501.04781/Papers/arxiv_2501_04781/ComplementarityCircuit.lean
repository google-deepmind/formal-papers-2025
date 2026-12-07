/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Complementarity Dynamical Systems and Diode Circuit Application

Formalization of Section 7 of Garrido–Lioi–Vilches (`arXiv:2501.04781`):

1. **CDS-to-sweeping-process reformulation (Eq. (19))**: polyhedral constraint set
   `cdsConstraintSet`, transformed moving set `cdsSweepingSet`, closedness, convexity, uniform
   prox-regularity, ball-compactness, and equivalence between linear complementarity dynamical
   systems (`D = 0`, `P * B = Cᵀ`, `R * R = P`) and perturbed Moreau sweeping processes.
2. **Primal-dual quadratic program (Eq. (20)–(21)), KKT (Eq. (22)),
   and Lemma 7.2**: weak duality, KKT primal-dual optimality,
   primal error estimate (`norm_sub_primal_le_opNorm_mul`), repaired `min`-bound approximate
   projection guarantee (`mem_approxProjEta_of_dual_bound`), and an explicit 2D counterexample
   (`not_mem_approxProjEta_under_max_bound`) showing that the original `max` bound fails.
3. **Electrical circuit with ideal diodes (Example 7.3, Eq. (25))**: state-space
   matrices (`circuitA`, `circuitB`, `circuitC`, `circuitE`, `circuitP`, `circuitR`), verification
   of `P.PosDef`, `R * R = P`, `P * B = Cᵀ`, `HypF1`, `HypF2`, `HypF3`, global Lipschitzness, and
   instantiation on the paper's numerical parameters.

## Main declarations

- `Papers.arxiv_2501_04781.cdsConstraintSet`, `Papers.arxiv_2501_04781.cdsSweepingSet`,
  `Papers.arxiv_2501_04781.isUniformlyProxRegular_cdsSweepingSet`,
  `Papers.arxiv_2501_04781.isBallCompact_cdsSweepingSet`.
- `Papers.arxiv_2501_04781.IsCDSSolAt`, `Papers.arxiv_2501_04781.IsCDSSweepingSolAt`,
  `Papers.arxiv_2501_04781.cds_implies_sweepingProcessAt`,
  `Papers.arxiv_2501_04781.cds_iff_sweepingProcessAt_of_complementarity`.
- `Papers.arxiv_2501_04781.cdsPrimalObj`, `Papers.arxiv_2501_04781.cdsDualObj`,
  `Papers.arxiv_2501_04781.cdsPrimalOfDual`, `Papers.arxiv_2501_04781.cdsWeakDuality`,
  `Papers.arxiv_2501_04781.cdsKKTOptimal`.
- `Papers.arxiv_2501_04781.isHermitian_cdsDualMatrix`,
  `Papers.arxiv_2501_04781.orthantProj`, `Papers.arxiv_2501_04781.cdsProjGradStep`,
  `Papers.arxiv_2501_04781.cdsProjGradSeq`, `Papers.arxiv_2501_04781.cdsDualBoundConst`,
  `Papers.arxiv_2501_04781.norm_sub_primal_le_opNorm_mul`,
  `Papers.arxiv_2501_04781.mem_approxProjEta_of_dual_bound`,
  `Papers.arxiv_2501_04781.not_mem_approxProjEta_under_max_bound`,
  `Papers.arxiv_2501_04781.not_forall_mem_approxProjEta_of_max_dual_bound`.
- `Papers.arxiv_2501_04781.circuitA`, `Papers.arxiv_2501_04781.circuitB`,
  `Papers.arxiv_2501_04781.circuitC`, `Papers.arxiv_2501_04781.circuitE`,
  `Papers.arxiv_2501_04781.circuitP`, `Papers.arxiv_2501_04781.circuitR`,
  `Papers.arxiv_2501_04781.circuit_isCDSSolAt_iff`,
  `Papers.arxiv_2501_04781.circuit_sweepingProcess_properties`,
  `Papers.arxiv_2501_04781.paperCircuit_instantiation`.

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 7, Eq. (19): `cdsConstraintSet`, `cdsSweepingSet`, `IsCDSSolAt`,
    `IsCDSSweepingSolAt`, `cds_implies_sweepingProcessAt`.
  - Section 7, Eq. (20)–(23): `cdsPrimalObj`, `cdsDualObj`,
    `cdsPrimalOfDual`, `cdsWeakDuality`, `cdsKKTOptimal`, `orthantProj`, `cdsProjGradStep`,
    `cdsProjGradSeq`, `cdsDualBoundConst`.
  - Section 7, Lemma 7.2: `norm_sub_primal_le_opNorm_mul` (item (i)),
    `mem_approxProjEta_of_dual_bound` (repaired item (ii)),
    `not_mem_approxProjEta_under_max_bound` and
    `not_forall_mem_approxProjEta_of_max_dual_bound` (counterexample to the `max` condition).
  - Section 7, Example 7.3 (Eq. (25)): `circuitA`, `circuitB`, `circuitC`,
    `circuitE`, `circuitP`, `circuitR`, `circuit_isCDSSolAt_iff`,
    `circuit_sweepingProcess_properties`, `paperCircuit_instantiation`.

## Formalization Notes

- Lemma 7.2(ii) (line 850) writes
  `‖λ_{\bar{k}} - λ*‖ ≤ max {ε / M, η / (‖B‖ ‖R‖)}`, whereas the proof uses both bounds
  simultaneously (`min`, with strict inequality `<` for the strict `<` in `approxProjEta`).
  `mem_approxProjEta_of_dual_bound` proves the repaired `min` statement and
  `not_mem_approxProjEta_under_max_bound` exhibits an explicit 2D counterexample for `max`.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Matrix Linear Operators on Finite-Dimensional Euclidean Spaces -/

section MatrixOperators

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin _)` induced by a real matrix `M`. -/
@[expose]
noncomputable def matOp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `matOp`. -/
theorem matOp_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matOp M = M.toEuclideanLin.toContinuousLinearMap := rfl

/-- Coordinatewise action of `matOp M`. -/
@[simp, grind =]
theorem matOp_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (matOp M x).ofLp = M.mulVec x.ofLp := rfl

/-- Vector action of `matOp M`. -/
@[simp, grind =]
theorem matOp_apply_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matOp M x = WithLp.toLp 2 (M.mulVec x.ofLp) := rfl

/-- `matOp 1` is the identity continuous linear operator. -/
@[simp]
theorem matOp_one (n : ℕ) :
    matOp (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp

/-- `matOp 0` is the zero continuous linear operator. -/
@[simp]
theorem matOp_zero (m n : ℕ) :
    matOp (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i
  simp

/-- Matrix multiplication corresponds to composition of `matOp`. -/
theorem matOp_mul {l m n : ℕ} (M₁ : Matrix (Fin l) (Fin m) ℝ) (M₂ : Matrix (Fin m) (Fin n) ℝ) :
    matOp (M₁ * M₂) = (matOp M₁).comp (matOp M₂) := by
  ext x i
  simp [Matrix.mulVec_mulVec]

/-- Real Euclidean adjoint identity `⟪M x, y⟫ = ⟪x, Mᵀ y⟫`. -/
theorem inner_matOp_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪matOp M x, y⟫ = ⟪x, matOp Mᵀ y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matOp_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Real Euclidean adjoint identity `⟪x, M y⟫ = ⟪Mᵀ x, y⟫`. -/
theorem inner_matOp_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, matOp M y⟫ = ⟪matOp Mᵀ x, y⟫ := by
  rw [real_inner_comm, inner_matOp_left, real_inner_comm]

/-- If `P` is positive definite and `R * R = P`, then `R` and `P` are invertible matrices. -/
theorem isUnit_of_sq_eq_posDef {n : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hRR : R * R = P) :
    IsUnit R ∧ IsUnit P := by
  have hP_unit : IsUnit P := hP.isUnit
  have hdet_sq : R.det * R.det = P.det := by
    rw [← Matrix.det_mul, hRR]
  have hP_det_pos : 0 < P.det := hP.det_pos
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_sq
    linarith
  exact ⟨(Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit hR_det_ne), hP_unit⟩

/-- The inverse of a symmetric invertible matrix is symmetric. -/
private lemma isSymm_inv_of_isSymm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_symm : R.IsSymm) :
    R⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm]

/-- Algebraic identities linking `P`, `R`, `B`, `C` under `P.PosDef`, `R.IsSymm`, `R * R = P`, and
`P * B = Cᵀ`. -/
theorem matrix_factor_identities {n m : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hP : P.PosDef) (hR_symm : R.IsSymm) (hRR : R * R = P) (hPB : P * B = Cᵀ) :
    (R * B)ᵀ * R = C ∧ P⁻¹ * Cᵀ = B ∧ P⁻¹ * R = R⁻¹ ∧ Rᵀ * P⁻¹ * R = 1 := by
  obtain ⟨hR_unit, hP_unit⟩ := isUnit_of_sq_eq_posDef hP hRR
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hP_symm : P.IsSymm := hP.isHermitian
  have hRBR : (R * B)ᵀ * R = C := by
    calc (R * B)ᵀ * R = Bᵀ * Rᵀ * R := by rw [Matrix.transpose_mul]
      _ = Bᵀ * (R * R) := by rw [hR_symm, Matrix.mul_assoc]
      _ = Bᵀ * P := by rw [hRR]
      _ = (Pᵀ * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (P * B)ᵀ := by rw [hP_symm]
      _ = C := by rw [hPB, Matrix.transpose_transpose]
  have hPinvC : P⁻¹ * Cᵀ = B := by
    rw [← hPB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mul]
  have hPinvR : P⁻¹ * R = R⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1 : P * (R⁻¹ * R⁻¹) = 1 := by
      calc P * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hRR]
        _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hR_det]
    have hPinv_eq : P⁻¹ = R⁻¹ * R⁻¹ := Matrix.inv_eq_right_inv h1
    calc R * (P⁻¹ * R) = R * ((R⁻¹ * R⁻¹) * R) := by rw [hPinv_eq]
      _ = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mul]
  have hRtPinvR : Rᵀ * P⁻¹ * R = 1 := by
    rw [hR_symm, Matrix.mul_assoc, hPinvR, Matrix.mul_nonsing_inv _ hR_det]
  exact ⟨hRBR, hPinvC, hPinvR, hRtPinvR⟩

end MatrixOperators

/-! ### CDS-to-Sweeping-Process Reformulation -/

section CDSReformulation

/-- Time-dependent polyhedral constraint set
`K(t) = {x ∈ ℝⁿ | C x + G u(t) + F ≥ 0}` from Eq. (19). -/
@[expose]
def cdsConstraintSet {n m p : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, 0 ≤ (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp) i}

/-- Definitional unfolding of `cdsConstraintSet`. -/
theorem cdsConstraintSet_def {n m p : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    cdsConstraintSet C G F u t =
      {x | ∀ i : Fin m, 0 ≤ (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp) i} := rfl

/-- Membership characterization for `cdsConstraintSet`. -/
@[grind =]
theorem mem_cdsConstraintSet_iff {n m p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cdsConstraintSet C G F u t ↔
      ∀ i : Fin m, 0 ≤ (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp) i := Iff.rfl

/-- Transformed moving constraint set `S(t) = R(K(t)) = {R x | x ∈ K(t)}`. -/
@[expose]
def cdsSweepingSet {n m p : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin p) ℝ)
    (F : EuclideanSpace ℝ (Fin m)) (u : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x ↦ WithLp.toLp 2 (R.mulVec x.ofLp)) '' cdsConstraintSet C G F u t

/-- Definitional unfolding of `cdsSweepingSet`. -/
theorem cdsSweepingSet_def {n m p : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin p) ℝ)
    (F : EuclideanSpace ℝ (Fin m)) (u : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) :
    cdsSweepingSet R C G F u t =
      (fun x ↦ WithLp.toLp 2 (R.mulVec x.ofLp)) '' cdsConstraintSet C G F u t := rfl

/-- Membership characterization for `cdsSweepingSet`. -/
@[grind =]
theorem mem_cdsSweepingSet_iff {n m p : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin m) (Fin p) ℝ}
    {F : EuclideanSpace ℝ (Fin m)} {u : ℝ → EuclideanSpace ℝ (Fin p)}
    {t : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cdsSweepingSet R C G F u t ↔
      ∃ x ∈ cdsConstraintSet C G F u t, WithLp.toLp 2 (R.mulVec x.ofLp) = z := Iff.rfl

/-- When `R` is invertible, `z ∈ cdsSweepingSet R C G F u t` if and only if
`matOp R⁻¹ z ∈ cdsConstraintSet C G F u t`. -/
theorem mem_cdsSweepingSet_iff_inv {n m p : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_unit : IsUnit R) {C : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin m) (Fin p) ℝ}
    {F : EuclideanSpace ℝ (Fin m)} {u : ℝ → EuclideanSpace ℝ (Fin p)}
    {t : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cdsSweepingSet R C G F u t ↔ matOp R⁻¹ z ∈ cdsConstraintSet C G F u t := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  refine ⟨?_, fun hz ↦ ⟨matOp R⁻¹ z, hz, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hinv : matOp R⁻¹ (WithLp.toLp 2 (R.mulVec x.ofLp)) = x := by
      ext i
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec]
    rwa [hinv]
  · ext i
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR_det, Matrix.one_mulVec]

/-- `cdsConstraintSet` is closed. -/
theorem isClosed_cdsConstraintSet {n m p : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    IsClosed (cdsConstraintSet C G F u t) := by
  have heq : cdsConstraintSet C G F u t =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ (matOp C x + matOp G (u t) + F).ofLp i} := by
    ext x
    simp [mem_cdsConstraintSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact (PiLp.continuous_apply 2 _ i).comp
    (((matOp C).continuous.add continuous_const).add continuous_const)

/-- `cdsConstraintSet` is convex. -/
theorem convex_cdsConstraintSet {n m p : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    Convex ℝ (cdsConstraintSet C G F u t) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_cdsConstraintSet_iff] at hx hy
  have hlin : (C.mulVec (a • x + b • y).ofLp + G.mulVec (u t).ofLp + F.ofLp) i =
      a * (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp) i +
        b * (C.mulVec y.ofLp + G.mulVec (u t).ofLp + F.ofLp) i := by
    have h1 : (a • x + b • y).ofLp = a • x.ofLp + b • y.ofLp := rfl
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((G.mulVec (u t).ofLp) i + F.ofLp i) * hab.symm
  rw [hlin]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `cdsSweepingSet` is closed whenever `R` is invertible. -/
theorem isClosed_cdsSweepingSet {n m p : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_unit : IsUnit R) (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    IsClosed (cdsSweepingSet R C G F u t) := by
  have heq : cdsSweepingSet R C G F u t = (matOp R⁻¹) ⁻¹' cdsConstraintSet C G F u t := by
    ext z
    exact mem_cdsSweepingSet_iff_inv hR_unit
  rw [heq]
  exact (isClosed_cdsConstraintSet C G F u t).preimage (matOp R⁻¹).continuous

/-- `cdsSweepingSet` is convex. -/
theorem convex_cdsSweepingSet {n m p : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin p) ℝ)
    (F : EuclideanSpace ℝ (Fin m)) (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    Convex ℝ (cdsSweepingSet R C G F u t) := by
  have heq : cdsSweepingSet R C G F u t =
      (matOp R).toLinearMap '' cdsConstraintSet C G F u t := rfl
  rw [heq]
  exact (convex_cdsConstraintSet C G F u t).linear_image (matOp R).toLinearMap

/-- Every `cdsSweepingSet` with invertible `R` is `⊤`-uniformly prox-regular. -/
theorem isUniformlyProxRegular_cdsSweepingSet {n m p : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_unit : IsUnit R) (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    IsUniformlyProxRegular ⊤ (cdsSweepingSet R C G F u t) :=
  isUniformlyProxRegular_of_isClosed_convex
    (isClosed_cdsSweepingSet hR_unit C G F u t) (convex_cdsSweepingSet R C G F u t) ⊤

/-- Every `cdsSweepingSet` with invertible `R` is ball-compact. -/
theorem isBallCompact_cdsSweepingSet {n m p : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_unit : IsUnit R) (C : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    isBallCompact (cdsSweepingSet R C G F u t) :=
  isBallCompact_of_isClosed_finiteDimensional (isClosed_cdsSweepingSet hR_unit C G F u t)

/-- Pointwise solution predicate at time `t` for the linear complementarity dynamical system
Eq. (19) with `D = 0`. -/
@[expose]
def IsCDSSolAt {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin p) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (ζ : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : Prop :=
  HasDerivAt x (matOp A (x t) + matOp B (ζ t) + matOp E (u t)) t ∧
  (∀ i : Fin m, 0 ≤ (ζ t).ofLp i) ∧
  (∀ i : Fin m, 0 ≤ (C.mulVec (x t).ofLp + G.mulVec (u t).ofLp + F.ofLp) i) ∧
  ⟪ζ t, WithLp.toLp 2 (C.mulVec (x t).ofLp + G.mulVec (u t).ofLp + F.ofLp)⟫ = 0

/-- Pointwise differential inclusion predicate at time `t` for the transformed sweeping process
`\dot{z}(t) ∈ -N(S(t); z(t)) + R A R⁻¹ z(t) + R E u(t)`. -/
@[expose]
def IsCDSSweepingSolAt {n m p : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin p) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  ∃ v ∈ VariationalAnalysis.clarkeNormalCone (cdsSweepingSet R C G F u t) (z t),
    HasDerivAt z (-v + matOp (R * A * R⁻¹) (z t) + matOp (R * E) (u t)) t

/-- Normal-cone inclusion for `v = -R B ζ(t)` at `z(t) = R x(t)` under complementarity. -/
theorem neg_matOp_mul_mem_clarkeNormalCone {n m p : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) {x : EuclideanSpace ℝ (Fin n)}
    {ζ : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hζ : ∀ i : Fin m, 0 ≤ ζ.ofLp i)
    (hx : x ∈ cdsConstraintSet C G F u t)
    (hcomp : ⟪ζ, WithLp.toLp 2 (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp)⟫ = 0) :
    -matOp (R * B) ζ ∈ VariationalAnalysis.clarkeNormalCone (cdsSweepingSet R C G F u t)
      (matOp R x) := by
  obtain ⟨hRBR, _, _, _⟩ := matrix_factor_identities hP hR_symm hRR hPB
  have hzS : matOp R x ∈ cdsSweepingSet R C G F u t := ⟨x, hx, rfl⟩
  rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone
    (convex_cdsSweepingSet R C G F u t) hzS, VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨hzS, fun w hw ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hw
  change ⟪-matOp (R * B) ζ, matOp R y - matOp R x⟫ ≤ 0
  have hsub : matOp R y - matOp R x = matOp R (y - x) := (map_sub (matOp R) y x).symm
  rw [hsub, inner_neg_left, inner_matOp_left, ← ContinuousLinearMap.comp_apply, ← matOp_mul, hRBR]
  have hCdiff : matOp C (y - x) =
      WithLp.toLp 2 (C.mulVec y.ofLp + G.mulVec (u t).ofLp + F.ofLp) -
        WithLp.toLp 2 (C.mulVec x.ofLp + G.mulVec (u t).ofLp + F.ofLp) := by
    ext i
    simp [Matrix.mulVec_sub]
  rw [hCdiff, inner_sub_right, hcomp, sub_zero, neg_nonpos]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hζ i)

/-- Under complementarity and `D = 0`, `P * B = Cᵀ`, `R * R = P`, the ODE (Eq. (19)) at `t`
is equivalent to the transformed sweeping-process derivative identity for `z(s) = R x(s)` with
normal `-R B ζ(t)`. -/
theorem cds_iff_sweepingProcessAt_of_complementarity {n m p : ℕ}
    {P R A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin p) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (_hR_symm : R.IsSymm)
    (hRR : R * R = P) (_hPB : P * B = Cᵀ) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hζ : ∀ i : Fin m, 0 ≤ (ζ t).ofLp i)
    (hx : x t ∈ cdsConstraintSet C G F u t)
    (hcomp : ⟪ζ t, WithLp.toLp 2 (C.mulVec (x t).ofLp + G.mulVec (u t).ofLp + F.ofLp)⟫ = 0) :
    IsCDSSolAt A B C E G F u x ζ t ↔
      HasDerivAt (fun s ↦ matOp R (x s))
        (-(-matOp (R * B) (ζ t)) + matOp (R * A * R⁻¹) (matOp R (x t)) + matOp (R * E) (u t))
        t := by
  obtain ⟨hR_unit, _⟩ := isUnit_of_sq_eq_posDef hP hRR
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hvec : matOp R (matOp A (x t) + matOp B (ζ t) + matOp E (u t)) =
      -(-matOp (R * B) (ζ t)) + matOp (R * A * R⁻¹) (matOp R (x t)) + matOp (R * E) (u t) := by
    have h1 : matOp (R * A * R⁻¹) (matOp R (x t)) = matOp R (matOp A (x t)) := by
      rw [matOp_mul, matOp_mul]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      congr 2
      ext i
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec]
    rw [map_add, map_add, h1, matOp_mul, matOp_mul]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_neg]
    abel
  refine ⟨fun ⟨hderiv, _, _, _⟩ ↦ ?_, fun hzderiv ↦ ⟨?_, hζ, hx, hcomp⟩⟩
  · rw [← hvec]
    have hR_fderiv : HasFDerivAt (matOp R) (matOp R) (x t) := (matOp R).hasFDerivAt
    exact hR_fderiv.comp_hasDerivAt t hderiv
  · rw [← hvec] at hzderiv
    have hRinv_fderiv : HasFDerivAt (matOp R⁻¹) (matOp R⁻¹) (matOp R (x t)) :=
      (matOp R⁻¹).hasFDerivAt
    have hback := hRinv_fderiv.comp_hasDerivAt t hzderiv
    have hfun : (⇑(matOp R⁻¹) ∘ fun s ↦ matOp R (x s)) = x := by
      ext s i
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec]
    have hval : matOp R⁻¹ (matOp R (matOp A (x t) + matOp B (ζ t) + matOp E (u t))) =
        matOp A (x t) + matOp B (ζ t) + matOp E (u t) := by
      ext i
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec]
    rwa [hfun, hval] at hback

/-- Every solution `(x, ζ)` of Eq. (19) at `t` produces a solution `z(s) = R x(s)` of the
transformed sweeping process at `t`. -/
theorem cds_implies_sweepingProcessAt {n m p : ℕ}
    {P R A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin p) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hcds : IsCDSSolAt A B C E G F u x ζ t) :
    IsCDSSweepingSolAt R A C E G F u (fun s ↦ matOp R (x s)) t := by
  have ⟨_, hζ, hx, hcomp⟩ := hcds
  refine ⟨-matOp (R * B) (ζ t),
    neg_matOp_mul_mem_clarkeNormalCone hP hR_symm hRR hPB hζ hx hcomp, ?_⟩
  exact (cds_iff_sweepingProcessAt_of_complementarity hP hR_symm hRR hPB hζ hx hcomp).mp hcds

end CDSReformulation

/-! ### Primal-Dual Quadratic Program, KKT Correspondence, and Lemma 7.2 -/

section PrimalDualAndLemma72

/-- Primal objective `‖x - R y‖²` of Eq. (20). -/
@[expose]
noncomputable def cdsPrimalObj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - matOp R y‖ ^ 2

/-- Definitional unfolding of `cdsPrimalObj`. -/
theorem cdsPrimalObj_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cdsPrimalObj R x y = ‖x - matOp R y‖ ^ 2 := rfl

/-- Quadratic expansion `‖x - R y‖² = ⟪y, P y⟫ - 2 ⟪R x, y⟫ + ‖x‖²` from Eq. (20). -/
theorem cdsPrimalObj_eq_quadratic {n : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    (hR_symm : R.IsSymm) (hRR : R * R = P) (x y : EuclideanSpace ℝ (Fin n)) :
    cdsPrimalObj R x y = ⟪y, matOp P y⟫ - 2 * ⟪matOp R x, y⟫ + ‖x‖ ^ 2 := by
  rw [cdsPrimalObj_def, norm_sub_sq_real]
  have h1 : ⟪x, matOp R y⟫ = ⟪matOp R x, y⟫ := by
    rw [inner_matOp_right, hR_symm]
  have h2 : ‖matOp R y‖ ^ 2 = ⟪y, matOp P y⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_matOp_left, ← ContinuousLinearMap.comp_apply,
      ← matOp_mul, hR_symm, hRR]
  rw [h1, h2]
  ring

/-- Dual objective in Eq. (21) with `Q = P`, `f = -R x`, `A = -C`, `b = G u(t) + F`. -/
@[expose]
noncomputable def cdsDualObj {n m p : ℕ} (P R : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin p) ℝ)
    (F : EuclideanSpace ℝ (Fin m)) (u : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪lam, matOp (C * P⁻¹ * Cᵀ) lam⟫ -
    2 * ⟪matOp (C * P⁻¹ * R) x + matOp G (u t) + F, lam⟫ -
    ⟪x, matOp (Rᵀ * P⁻¹ * R) x⟫

/-- KKT primal recovery map `y(λ) = B λ + R⁻¹ x` from Eq. (22). -/
@[expose]
noncomputable def cdsPrimalOfDual {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R_inv : Matrix (Fin n) (Fin n) ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matOp B lam + matOp R_inv x

/-- Definitional unfolding of `cdsPrimalOfDual`. -/
theorem cdsPrimalOfDual_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R_inv : Matrix (Fin n) (Fin n) ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    cdsPrimalOfDual B R_inv lam x = matOp B lam + matOp R_inv x := rfl

/-- Exact primal-dual gap identity for Eq. (20)–(21). -/
theorem cdsPrimalObj_sub_cdsDualObj {n m p : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cdsPrimalObj R x y - (cdsDualObj P R C G F u t x lam + ‖x‖ ^ 2) =
      ⟪y - cdsPrimalOfDual B R⁻¹ lam x, matOp P (y - cdsPrimalOfDual B R⁻¹ lam x)⟫ +
        2 * ⟪matOp C y + matOp G (u t) + F, lam⟫ := by
  obtain ⟨_, hP_unit⟩ := isUnit_of_sq_eq_posDef hP hRR
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  obtain ⟨_, hPinvC, hPinvR, hRtPinvR⟩ := matrix_factor_identities hP hR_symm hRR hPB
  set y_lam := cdsPrimalOfDual B R⁻¹ lam x
  change cdsPrimalObj R x y - (cdsDualObj P R C G F u t x lam + ‖x‖ ^ 2) =
    ⟪y - y_lam, matOp P (y - y_lam)⟫ + 2 * ⟪matOp C y + matOp G (u t) + F, lam⟫
  have hP_symm : P.IsSymm := hP.isHermitian
  have hPy_lam : matOp P y_lam = matOp Cᵀ lam + matOp R x := by
    have h1 : matOp P (matOp B lam) = matOp Cᵀ lam := by
      rw [← ContinuousLinearMap.comp_apply, ← matOp_mul, hPB]
    have h2 : matOp P (matOp R⁻¹ x) = matOp R x := by
      rw [← ContinuousLinearMap.comp_apply, ← matOp_mul, ← hPinvR, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mul]
    simp only [y_lam, cdsPrimalOfDual_def, map_add, h1, h2]
  have hy_Py_lam : ⟪y, matOp P y_lam⟫ = ⟪matOp C y, lam⟫ + ⟪matOp R x, y⟫ := by
    rw [hPy_lam, inner_add_right, inner_matOp_right, Matrix.transpose_transpose,
      real_inner_comm y (matOp R x)]
  have hylam_Pylam : ⟪y_lam, matOp P y_lam⟫ =
      ⟪lam, matOp (C * P⁻¹ * Cᵀ) lam⟫ + 2 * ⟪matOp (C * P⁻¹ * R) x, lam⟫ +
        ⟪x, matOp (Rᵀ * P⁻¹ * R) x⟫ := by
    have hylam_eq : y_lam = matOp P⁻¹ (matOp Cᵀ lam + matOp R x) := by
      simp only [y_lam, cdsPrimalOfDual_def, ← hPinvC, ← hPinvR, matOp_mul,
        ContinuousLinearMap.coe_comp, Function.comp_apply, map_add]
    rw [hPy_lam, hylam_eq, map_add]
    simp only [inner_add_left, inner_add_right]
    have ht1 : ⟪matOp P⁻¹ (matOp Cᵀ lam), matOp Cᵀ lam⟫ =
        ⟪lam, matOp (C * P⁻¹ * Cᵀ) lam⟫ := by
      rw [inner_matOp_left, inner_matOp_left, Matrix.transpose_transpose,
        isSymm_inv_of_isSymm hP_symm, ← ContinuousLinearMap.comp_apply,
        ← matOp_mul, ← ContinuousLinearMap.comp_apply, ← matOp_mul]
    have ht3 : ⟪matOp P⁻¹ (matOp R x), matOp Cᵀ lam⟫ =
        ⟪matOp (C * P⁻¹ * R) x, lam⟫ := by
      rw [inner_matOp_right, Matrix.transpose_transpose, ← ContinuousLinearMap.comp_apply,
        ← matOp_mul, ← ContinuousLinearMap.comp_apply, ← matOp_mul]
    have ht2 : ⟪matOp P⁻¹ (matOp Cᵀ lam), matOp R x⟫ =
        ⟪matOp (C * P⁻¹ * R) x, lam⟫ := by
      rw [real_inner_comm, inner_matOp_right, isSymm_inv_of_isSymm hP_symm, ht3]
    have ht4 : ⟪matOp P⁻¹ (matOp R x), matOp R x⟫ =
        ⟪x, matOp (Rᵀ * P⁻¹ * R) x⟫ := by
      rw [inner_matOp_left, isSymm_inv_of_isSymm hP_symm, inner_matOp_left,
        ← ContinuousLinearMap.comp_apply, ← matOp_mul, ← ContinuousLinearMap.comp_apply,
        ← matOp_mul]
    rw [ht1, ht2, ht3, ht4]
    ring
  have hquad : ⟪y - y_lam, matOp P (y - y_lam)⟫ =
      ⟪y, matOp P y⟫ - 2 * ⟪y, matOp P y_lam⟫ + ⟪y_lam, matOp P y_lam⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hsym : ⟪y_lam, matOp P y⟫ = ⟪y, matOp P y_lam⟫ := by
      rw [inner_matOp_right, hP_symm, real_inner_comm]
    rw [hsym]
    ring
  rw [cdsPrimalObj_eq_quadratic hR_symm hRR, cdsDualObj, hquad, hy_Py_lam, hylam_Pylam]
  simp only [inner_add_left]
  have hxnorm : ‖x‖ ^ 2 = ⟪x, matOp (Rᵀ * P⁻¹ * R) x⟫ := by
    rw [hRtPinvR, matOp_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hxnorm]
  ring

/-- Weak duality between Eq. (20) and Eq. (21):
`cdsDualObj P R C G F u t x lam + ‖x‖ ^ 2 ≤ cdsPrimalObj R x y`. -/
theorem cdsWeakDuality {n m p : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) (t : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ cdsConstraintSet C G F u t) (hlam : ∀ i : Fin m, 0 ≤ lam.ofLp i) :
    cdsDualObj P R C G F u t x lam + ‖x‖ ^ 2 ≤ cdsPrimalObj R x y := by
  have hgap := cdsPrimalObj_sub_cdsDualObj (G := G) (F := F) (u := u) hP hR_symm hRR hPB t x y lam
  have hpsd : 0 ≤ ⟪y - cdsPrimalOfDual B R⁻¹ lam x,
      matOp P (y - cdsPrimalOfDual B R⁻¹ lam x)⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matOp_apply]
    simpa [dotProduct, mul_comm] using hP.posSemidef.dotProduct_mulVec_nonneg
      (y - cdsPrimalOfDual B R⁻¹ lam x).ofLp
  have hcomp_nonneg : 0 ≤ ⟪matOp C y + matOp G (u t) + F, lam⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, Pi.add_apply,
      matOp_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hy i)
  linarith

/-- KKT primal-dual optimality (Eq. (22)): if `(y*, λ*)` satisfies primal feasibility, dual
nonnegativity, complementarity, and `y* = B λ* + R⁻¹ x`, then `y*` minimizes `‖x - R y‖²` over
`K(t)`, `λ*` maximizes the dual objective over `ℝ₊ᵐ`, and `d_{S(t)}(x) = ‖x - R y*‖`. -/
theorem cdsKKTOptimal {n m p : ℕ} {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) (t : ℝ)
    {x yStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hyStar : yStar ∈ cdsConstraintSet C G F u t)
    (hlamStar : ∀ i : Fin m, 0 ≤ lamStar.ofLp i)
    (hcomp : ⟪lamStar, matOp C yStar + matOp G (u t) + F⟫ = 0)
    (hkkt : yStar = cdsPrimalOfDual B R⁻¹ lamStar x) :
    cdsDualObj P R C G F u t x lamStar + ‖x‖ ^ 2 = cdsPrimalObj R x yStar ∧
    (∀ y ∈ cdsConstraintSet C G F u t, cdsPrimalObj R x yStar ≤ cdsPrimalObj R x y) ∧
    (∀ lam : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ lam.ofLp i) →
      cdsDualObj P R C G F u t x lam ≤ cdsDualObj P R C G F u t x lamStar) ∧
    Metric.infDist x (cdsSweepingSet R C G F u t) = ‖x - matOp R yStar‖ := by
  have hgap0 :=
    cdsPrimalObj_sub_cdsDualObj (G := G) (F := F) (u := u) hP hR_symm hRR hPB t x yStar lamStar
  rw [← hkkt, sub_self, map_zero, inner_zero_right, real_inner_comm, hcomp] at hgap0
  have heq : cdsDualObj P R C G F u t x lamStar + ‖x‖ ^ 2 = cdsPrimalObj R x yStar := by
    linarith
  have hprimal : ∀ y ∈ cdsConstraintSet C G F u t,
      cdsPrimalObj R x yStar ≤ cdsPrimalObj R x y := by
    intro y hy
    rw [← heq]
    exact cdsWeakDuality (B := B) hP hR_symm hRR hPB t hy hlamStar
  have hdual : ∀ lam : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ lam.ofLp i) →
      cdsDualObj P R C G F u t x lam ≤ cdsDualObj P R C G F u t x lamStar := by
    intro lam hlam
    have hweak := cdsWeakDuality (B := B) (x := x) hP hR_symm hRR hPB t hyStar hlam
    linarith
  have hinfDist : Metric.infDist x (cdsSweepingSet R C G F u t) = ‖x - matOp R yStar‖ := by
    have hzStar : matOp R yStar ∈ cdsSweepingSet R C G F u t := ⟨yStar, hyStar, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hzStar
    · rw [Metric.le_infDist ⟨matOp R yStar, hzStar⟩]
      rintro z ⟨y, hy, rfl⟩
      rw [dist_eq_norm]
      change ‖x - matOp R yStar‖ ≤ ‖x - matOp R y‖
      have hsq : ‖x - matOp R yStar‖ ^ 2 ≤ ‖x - matOp R y‖ ^ 2 := hprimal y hy
      nlinarith [norm_nonneg (x - matOp R yStar), norm_nonneg (x - matOp R y)]
  exact ⟨heq, hprimal, hdual, hinfDist⟩

/-- Under `P.PosDef` and `P * B = Cᵀ`, the dual quadratic-program matrix `C * B = C * P⁻¹ * Cᵀ`
is symmetric (`IsHermitian`). -/
theorem isHermitian_cdsDualMatrix {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hP : P.PosDef) (hPB : P * B = Cᵀ) :
    (C * B).IsHermitian := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hP_symm : P.IsSymm := hP.isHermitian
  have hPinv_symm : P⁻¹.IsSymm := isSymm_inv_of_isSymm hP_symm
  have hB : B = P⁻¹ * Cᵀ := by
    rw [← hPB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mul]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hB,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  change C * P⁻¹ᵀ * Cᵀ = C * (P⁻¹ * Cᵀ)
  rw [hPinv_symm, Matrix.mul_assoc]

/-- Coordinatewise projection `[v]₊` onto the nonnegative orthant `ℝ₊ᵐ` in
`EuclideanSpace ℝ (Fin m)` (Eq. (23)). -/
@[expose]
def orthantProj {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ max 0 (v.ofLp i)

/-- Coordinatewise evaluation of `orthantProj`. -/
@[simp]
theorem orthantProj_ofLp_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (orthantProj v).ofLp i = max 0 (v.ofLp i) := rfl

/-- `orthantProj v` is the exact Euclidean metric projection of `v` onto the nonnegative orthant
`{w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ w.ofLp i}`. -/
theorem orthantProj_mem_metricProjSet {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    orthantProj v ∈ metricProjSet {w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ w.ofLp i} v := by
  rw [mem_metricProjSet_iff]
  have hmem : orthantProj v ∈ {w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ w.ofLp i} :=
    fun i ↦ le_max_left 0 (v.ofLp i)
  refine ⟨hmem, fun w hw ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖v - orthantProj v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply, orthantProj_ofLp_apply]
    have hwi : 0 ≤ w.ofLp i := hw i
    rcases le_total 0 (v.ofLp i) with hvi | hvi
    · rw [max_eq_right hvi, sub_self]
      simpa using sq_nonneg (v.ofLp i - w.ofLp i)
    · rw [max_eq_left hvi, sub_zero]
      nlinarith
  nlinarith [norm_nonneg (v - orthantProj v), norm_nonneg (v - w)]

/-- Single projected-gradient iteration (Eq. (23), line 838) for the dual
quadratic program (Eq. (21)):
`λ ↦ [λ - (1 / λ_max(C B)) (C B λ + Bᵀ R x + G u(t) + F)]₊`. -/
@[expose]
noncomputable def cdsProjGradStep {n m p : ℕ} [NeZero m]
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hCB : (C * B).IsHermitian) (R : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  orthantProj (lam - (1 / hCB.maxEigenvalue) •
    (matOp (C * B) lam + matOp Bᵀ (matOp R x) + matOp G (u t) + F))

/-- Projected-gradient sequence `(λ_k)_{k ∈ ℕ}` generated by Eq. (23) from
initial dual iterate `lam₀`. -/
@[expose]
noncomputable def cdsProjGradSeq {n m p : ℕ} [NeZero m]
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hCB : (C * B).IsHermitian) (R : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => lam₀
  | k + 1 => cdsProjGradStep hCB R G F u t x (cdsProjGradSeq hCB R G F u t x lam₀ k)

@[simp]
theorem cdsProjGradSeq_zero {n m p : ℕ} [NeZero m]
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hCB : (C * B).IsHermitian) (R : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) :
    cdsProjGradSeq hCB R G F u t x lam₀ 0 = lam₀ := rfl

@[simp]
theorem cdsProjGradSeq_succ {n m p : ℕ} [NeZero m]
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hCB : (C * B).IsHermitian) (R : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
    (u : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    cdsProjGradSeq hCB R G F u t x lam₀ (k + 1) =
      cdsProjGradStep hCB R G F u t x (cdsProjGradSeq hCB R G F u t x lam₀ k) := rfl

/-- Sequence supremum `M := ⨆ k : ℕ, (‖P‖ ‖B (λ_k + λ*) + 2 R⁻¹ x‖ + 2 ‖R x‖) ‖B‖` from
Lemma 7.2(ii) (line 850). -/
@[expose]
noncomputable def cdsDualBoundConst {n m : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (lamStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⨆ k : ℕ,
    (‖matOp P‖ * ‖matOp B (lamSeq k + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ +
      2 * ‖matOp R x‖) * ‖matOp B‖

/-- Lemma 7.2(i) (`arXiv:2501.04781`, Section 7):
`‖y_k - y*‖ ≤ ‖B‖ ‖λ_k - λ*‖` for `y_k = B λ_k + R⁻¹ x` and `y* = B λ* + R⁻¹ x`. -/
theorem norm_sub_primal_le_opNorm_mul {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R_inv : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam_k lamStar : EuclideanSpace ℝ (Fin m)) :
    ‖cdsPrimalOfDual B R_inv lam_k x - cdsPrimalOfDual B R_inv lamStar x‖ ≤
      ‖matOp B‖ * ‖lam_k - lamStar‖ := by
  have hdiff : cdsPrimalOfDual B R_inv lam_k x - cdsPrimalOfDual B R_inv lamStar x =
      matOp B (lam_k - lamStar) := by
    simp [cdsPrimalOfDual_def, map_sub]
  rw [hdiff]
  exact (matOp B).le_opNorm (lam_k - lamStar)

/-- Repaired Lemma 7.2(ii) (`arXiv:2501.04781`, Section 7):
for the projected-gradient sequence `(λ_k)` generated by Eq. (23) with
bounded iterates and `M := cdsDualBoundConst P R B x (λ_k) λ*`, under the corrected strict `min`
dual residual bound `‖λ_k - λ*‖ < min (ε / M) (η / (‖B‖ ‖R‖))`, the primal iterate
`y_k = B λ_k + R⁻¹ x` satisfies `R y_k ∈ approxProjEta (cdsSweepingSet R C G F u t) ε η x`. -/
theorem mem_approxProjEta_of_dual_bound {n m p : ℕ} [NeZero m]
    {P R : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin m) (Fin p) ℝ} {F : EuclideanSpace ℝ (Fin m)}
    {u : ℝ → EuclideanSpace ℝ (Fin p)} (hP : P.PosDef) (hR_symm : R.IsSymm)
    (hRR : R * R = P) (hPB : P * B = Cᵀ) {t : ℝ}
    {x yStar : EuclideanSpace ℝ (Fin n)} {lam₀ lamStar : EuclideanSpace ℝ (Fin m)}
    {ε η : ℝ} {k : ℕ}
    (hyStar : yStar ∈ cdsConstraintSet C G F u t)
    (hlamStar : ∀ i : Fin m, 0 ≤ lamStar.ofLp i)
    (hcomp : ⟪lamStar, matOp C yStar + matOp G (u t) + F⟫ = 0)
    (hkkt : yStar = cdsPrimalOfDual B R⁻¹ lamStar x)
    (hbdd : Bornology.IsBounded
      (Set.range (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀)))
    (hε : 0 < ε) (hη : 0 < η)
    (hB_pos : 0 < ‖matOp B‖) (hR_pos : 0 < ‖matOp R‖)
    (hM : 0 < cdsDualBoundConst P R B x
      (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀) lamStar)
    (hbound :
      ‖cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀ k - lamStar‖ <
        min (ε / cdsDualBoundConst P R B x
            (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀) lamStar)
          (η / (‖matOp B‖ * ‖matOp R‖))) :
    matOp R (cdsPrimalOfDual B R⁻¹
        (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀ k) x) ∈
      approxProjEta (cdsSweepingSet R C G F u t) ε η x := by
  set lamSeq := cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀
  set lam_k := lamSeq k
  set M := cdsDualBoundConst P R B x lamSeq lamStar
  obtain ⟨R_lam, hR_lam⟩ := hbdd.subset_closedBall 0
  have hbdd_sup : BddAbove (Set.range fun j : ℕ ↦
      (‖matOp P‖ * ‖matOp B (lamSeq j + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ +
        2 * ‖matOp R x‖) * ‖matOp B‖) := by
    refine ⟨(‖matOp P‖ * (‖matOp B‖ * (max 0 R_lam + ‖lamStar‖) + ‖(2 : ℝ) • matOp R⁻¹ x‖) +
      2 * ‖matOp R x‖) * ‖matOp B‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hj_mem : lamSeq j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R_lam :=
      hR_lam ⟨j, rfl⟩
    have hj_norm : ‖lamSeq j‖ ≤ max 0 R_lam := by
      rw [Metric.mem_closedBall, dist_zero_right] at hj_mem
      exact hj_mem.trans (le_max_right 0 R_lam)
    have hsum_j : ‖lamSeq j + lamStar‖ ≤ max 0 R_lam + ‖lamStar‖ :=
      (norm_add_le _ _).trans (add_le_add_left hj_norm _)
    have hB_j : ‖matOp B (lamSeq j + lamStar)‖ ≤ ‖matOp B‖ * (max 0 R_lam + ‖lamStar‖) :=
      ((matOp B).le_opNorm _).trans (mul_le_mul_of_nonneg_left hsum_j (norm_nonneg _))
    have hvec_j : ‖matOp B (lamSeq j + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ ≤
        ‖matOp B‖ * (max 0 R_lam + ‖lamStar‖) + ‖(2 : ℝ) • matOp R⁻¹ x‖ :=
      (norm_add_le _ _).trans (add_le_add_left hB_j _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact add_le_add_left (mul_le_mul_of_nonneg_left hvec_j (norm_nonneg _)) _
  have hM_bound : (‖matOp P‖ * ‖matOp B (lam_k + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ +
      2 * ‖matOp R x‖) * ‖matOp B‖ ≤ M :=
    le_ciSup hbdd_sup k
  obtain ⟨hR_unit, _⟩ := isUnit_of_sq_eq_posDef hP hRR
  obtain ⟨_, _, _, hinfDist⟩ :=
    cdsKKTOptimal hP hR_symm hRR hPB t hyStar hlamStar hcomp hkkt
  set y_k := cdsPrimalOfDual B R⁻¹ lam_k x
  have hy_diff : ‖y_k - yStar‖ ≤ ‖matOp B‖ * ‖lam_k - lamStar‖ := by
    rw [hkkt]
    exact norm_sub_primal_le_opNorm_mul B R⁻¹ x lam_k lamStar
  rw [mem_approxProjEta_iff_of_isClosed (isClosed_cdsSweepingSet hR_unit C G F u t) hη.le]
  refine ⟨?_, ?_⟩
  · refine ⟨matOp R yStar, ⟨yStar, hyStar, rfl⟩, matOp R (y_k - yStar),
      Metric.mem_closedBall.mpr ?_, by ext i; simp [Matrix.mulVec_sub]⟩
    rw [dist_zero_right]
    have hlt_eta : ‖lam_k - lamStar‖ ≤ η / (‖matOp B‖ * ‖matOp R‖) :=
      (lt_of_lt_of_le hbound (min_le_right _ _)).le
    have hBR_pos : 0 < ‖matOp B‖ * ‖matOp R‖ := mul_pos hB_pos hR_pos
    calc ‖matOp R (y_k - yStar)‖ ≤ ‖matOp R‖ * ‖y_k - yStar‖ := (matOp R).le_opNorm _
      _ ≤ ‖matOp R‖ * (‖matOp B‖ * ‖lam_k - lamStar‖) :=
          mul_le_mul_of_nonneg_left hy_diff (norm_nonneg _)
      _ = (‖matOp B‖ * ‖matOp R‖) * ‖lam_k - lamStar‖ := by ring
      _ ≤ (‖matOp B‖ * ‖matOp R‖) * (η / (‖matOp B‖ * ‖matOp R‖)) :=
          mul_le_mul_of_nonneg_left hlt_eta hBR_pos.le
      _ = η := mul_div_cancel₀ η hBR_pos.ne'
  · have hP_symm : P.IsSymm := hP.isHermitian
    have hquad_diff : ‖x - matOp R y_k‖ ^ 2 - ‖x - matOp R yStar‖ ^ 2 =
        ⟪y_k + yStar, matOp P (y_k - yStar)⟫ - 2 * ⟪matOp R x, y_k - yStar⟫ := by
      rw [← cdsPrimalObj_def, ← cdsPrimalObj_def,
        cdsPrimalObj_eq_quadratic hR_symm hRR, cdsPrimalObj_eq_quadratic hR_symm hRR]
      have hbilin : ⟪y_k + yStar, matOp P (y_k - yStar)⟫ =
          ⟪y_k, matOp P y_k⟫ - ⟪yStar, matOp P yStar⟫ := by
        rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right]
        have hsym : ⟪yStar, matOp P y_k⟫ = ⟪y_k, matOp P yStar⟫ := by
          rw [inner_matOp_right, hP_symm, real_inner_comm]
        rw [hsym]
        ring
      rw [hbilin, inner_sub_right]
      ring
    have hsum_eq : y_k + yStar = matOp B (lam_k + lamStar) + (2 : ℝ) • matOp R⁻¹ x := by
      rw [hkkt]
      simp only [y_k, cdsPrimalOfDual_def, map_add, two_smul]
      abel
    have hcs1 : ⟪y_k + yStar, matOp P (y_k - yStar)⟫ ≤
        ‖matOp P‖ * ‖y_k + yStar‖ * ‖y_k - yStar‖ := by
      calc ⟪y_k + yStar, matOp P (y_k - yStar)⟫
          ≤ ‖y_k + yStar‖ * ‖matOp P (y_k - yStar)‖ := real_inner_le_norm _ _
        _ ≤ ‖y_k + yStar‖ * (‖matOp P‖ * ‖y_k - yStar‖) :=
            mul_le_mul_of_nonneg_left ((matOp P).le_opNorm _) (norm_nonneg _)
        _ = ‖matOp P‖ * ‖y_k + yStar‖ * ‖y_k - yStar‖ := by ring
    have hcs2 : -2 * ⟪matOp R x, y_k - yStar⟫ ≤ 2 * ‖matOp R x‖ * ‖y_k - yStar‖ := by
      have h := neg_le_abs (⟪matOp R x, y_k - yStar⟫)
      have habs : |⟪matOp R x, y_k - yStar⟫| ≤ ‖matOp R x‖ * ‖y_k - yStar‖ :=
        abs_real_inner_le_norm _ _
      linarith
    have hlt_eps : ‖lam_k - lamStar‖ < ε / M := lt_of_lt_of_le hbound (min_le_left _ _)
    have hε_pos : 0 < ε := hε
    have hdiff_lt : ‖x - matOp R y_k‖ ^ 2 - ‖x - matOp R yStar‖ ^ 2 < ε := by
      calc ‖x - matOp R y_k‖ ^ 2 - ‖x - matOp R yStar‖ ^ 2
          ≤ (‖matOp P‖ * ‖y_k + yStar‖ + 2 * ‖matOp R x‖) * ‖y_k - yStar‖ := by linarith
        _ ≤ (‖matOp P‖ * ‖matOp B (lam_k + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ +
              2 * ‖matOp R x‖) * (‖matOp B‖ * ‖lam_k - lamStar‖) := by
            rw [hsum_eq]
            exact mul_le_mul_of_nonneg_left hy_diff (by positivity)
        _ = ((‖matOp P‖ * ‖matOp B (lam_k + lamStar) + (2 : ℝ) • matOp R⁻¹ x‖ +
              2 * ‖matOp R x‖) * ‖matOp B‖) * ‖lam_k - lamStar‖ := by ring
        _ ≤ M * ‖lam_k - lamStar‖ :=
            mul_le_mul_of_nonneg_right hM_bound (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt_eps hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    rw [hinfDist]
    linarith [hε_pos]

/-- Explicit 2D projected-gradient trajectory (Eq. (23)) disproving the `max`
formulation of Lemma 7.2(ii) (line 850): on `P = R = B = C = I₂`,
`G = 0`, `F = 0`, `u ≡ 0`, `t = 0`, `x = (-1, 0)`, `y* = (0, 0)`, `λ* = (1, 0)`, `ε = 1`,
`η = 1/10`, starting Eq. (23) at `λ₀ = (5/6, 0)` yields `λ_k = λ*` for all
`k ≥ 1`, exact sequence supremum `M = 13/6`, and `‖λ₀ - λ*‖ = 1/6 ≤ 6/13 = max (ε / M)`
`(η / (‖B‖ ‖R‖))`, yet `R y₀ = (-1/6, 0) ∉ approxProjEta S 1 (1/10) x`. -/
theorem not_mem_approxProjEta_under_max_bound :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 1) ℝ := 0
    let F : EuclideanSpace ℝ (Fin 2) := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let lamStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := !₂[5 / 6, 0]
    let hCB : (C * B).IsHermitian := by
      simp [C, B]
    let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      cdsProjGradSeq hCB R G F u 0 x lam₀
    let M : ℝ := cdsDualBoundConst P R B x lamSeq lamStar
    let ε : ℝ := 1
    let η : ℝ := 1 / 10
    (∀ k ≥ 1, lamSeq k = lamStar) ∧
    Tendsto lamSeq atTop (𝓝 lamStar) ∧
    M = 13 / 6 ∧
    ‖lamSeq 0 - lamStar‖ = 1 / 6 ∧
    max (ε / M) (η / (‖matOp B‖ * ‖matOp R‖)) = 6 / 13 ∧
    ‖lamSeq 0 - lamStar‖ ≤ max (ε / M) (η / (‖matOp B‖ * ‖matOp R‖)) ∧
    matOp R (cdsPrimalOfDual B R⁻¹ (lamSeq 0) x) ∉
      approxProjEta (cdsSweepingSet R C G F u 0) ε η x := by
  dsimp only
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  set hCB : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1).IsHermitian := by simp
  set lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    cdsProjGradSeq hCB 1 (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (fun _ ↦ 0) 0 !₂[-1, 0] !₂[5 / 6, 0]
  have hmaxEig : hCB.maxEigenvalue = 1 := by
    have hcongr : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A = 1) (hA : A.IsHermitian),
        hA.maxEigenvalue =
          (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian).maxEigenvalue := by
      rintro _ rfl _; rfl
    rw [hcongr (one_mul 1) hCB, Matrix.IsHermitian.maxEigenvalue_one]
  have hstep : ∀ lam : EuclideanSpace ℝ (Fin 2),
      cdsProjGradStep hCB 1 (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (fun _ ↦ 0) 0 !₂[-1, 0] lam =
        !₂[1, 0] := by
    intro lam
    ext i
    fin_cases i <;> simp [cdsProjGradStep, Matrix.transpose_one]
  have hseq_ge1 : ∀ k ≥ 1, lamSeq k = !₂[1, 0] := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [lamSeq] using hstep (lamSeq j)
  have htend : Tendsto lamSeq atTop (𝓝 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) :=
    tendsto_atTop_of_eventually_const hseq_ge1
  have hnorm1 : ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [matOp_one, ContinuousLinearMap.norm_id]
  have hsqrt36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  have hdiff_norm : ‖lamSeq 0 - !₂[1, 0]‖ = 1 / 6 := by
    change ‖(!₂[5 / 6, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖ = 1 / 6
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [hsqrt36]
  have hsum_norm0 : ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (lamSeq 0 + !₂[1, 0]) +
      (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ = 1 / 6 := by
    change ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (!₂[5 / 6, 0] + !₂[1, 0]) +
      (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ = 1 / 6
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [inv_one]
    norm_num [hsqrt36]
  have hsum_norm_succ : ∀ j : ℕ,
      ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (lamSeq (j + 1) + !₂[1, 0]) +
        (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ = 0 := by
    intro j
    rw [hseq_ge1 (j + 1) (Nat.succ_pos j)]
    have hzero : matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (!₂[1, 0] + !₂[1, 0]) +
        (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0] = 0 := by
      ext i; fin_cases i <;> simp [inv_one]; norm_num
    rw [hzero, norm_zero]
  have hx_norm : ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hg0_raw :
      (‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ *
        ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (lamSeq 0 + !₂[1, 0]) +
          (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ +
        2 * ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, 0]‖) *
        ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 13 / 6 := by
    rw [hnorm1, hsum_norm0, hx_norm]; norm_num
  have hg_succ_raw : ∀ j : ℕ,
      (‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ *
        ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (lamSeq (j + 1) + !₂[1, 0]) +
          (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ +
        2 * ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, 0]‖) *
        ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 13 / 6 := by
    intro j
    rw [hnorm1, hsum_norm_succ j, hx_norm]; norm_num
  let g : ℕ → ℝ := fun k ↦
    (‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ *
      ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (lamSeq k + !₂[1, 0]) +
        (2 : ℝ) • matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ !₂[-1, 0]‖ +
      2 * ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, 0]‖) *
      ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖
  have hg0 : g 0 = 13 / 6 := hg0_raw
  have hg_le : ∀ k : ℕ, g k ≤ 13 / 6 := fun k ↦ by
    cases k with
    | zero => exact hg0_raw.le
    | succ j => exact hg_succ_raw j
  have hM_eq : cdsDualBoundConst 1 1 1 !₂[-1, 0] lamSeq !₂[1, 0] = 13 / 6 := by
    change (⨆ k : ℕ, g k) = 13 / 6
    refine le_antisymm (ciSup_le hg_le) ?_
    rw [← hg0]
    exact le_ciSup ⟨13 / 6, by rintro _ ⟨k, rfl⟩; exact hg_le k⟩ 0
  have hmax_val :
      max ((1 : ℝ) / cdsDualBoundConst 1 1 1 !₂[-1, 0] lamSeq !₂[1, 0])
        ((1 / 10 : ℝ) /
          (‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖)) =
        6 / 13 := by
    rw [hM_eq, hnorm1]; norm_num
  refine ⟨hseq_ge1, htend, hM_eq, hdiff_norm, hmax_val, by rw [hdiff_norm, hmax_val]; norm_num, ?_⟩
  intro hmem
  obtain ⟨hR_unit, _⟩ := isUnit_of_sq_eq_posDef hP (one_mul 1)
  rw [mem_approxProjEta_iff_of_isClosed
    (isClosed_cdsSweepingSet hR_unit _ _ _ _ _) (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hmem
  obtain ⟨⟨s, hs, b, hb, hsb⟩, _⟩ := hmem
  obtain ⟨y, hy, rfl⟩ := hs
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hb0 : |b.ofLp 0| ≤ 1 / 10 := (PiLp.norm_apply_le b 0).trans hb
  have hcoord0 : (matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (cdsPrimalOfDual (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        (lamSeq 0) !₂[-1, 0])).ofLp 0 =
      (matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) y + b).ofLp 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsb.symm
  have hy0 : 0 ≤ y.ofLp 0 := by simpa using hy 0
  change (matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (cdsPrimalOfDual (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        !₂[5 / 6, 0] !₂[-1, 0])).ofLp 0 =
      (matOp (1 : Matrix (Fin 2) (Fin 2) ℝ) y + b).ofLp 0 at hcoord0
  simp only [matOp_apply, cdsPrimalOfDual_def, inv_one, Matrix.one_mulVec,
    WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero] at hcoord0
  linarith [(abs_le.mp hb0).1]

/-- Universal refutation (`¬ ∀ ...`) of the `max` dual-residual implication in Lemma 7.2(ii)
(line 850) under all standing and local hypotheses of Section 7. -/
theorem not_forall_mem_approxProjEta_of_max_dual_bound :
    ¬ (∀ (n m p : ℕ) [NeZero m] (P R : Matrix (Fin n) (Fin n) ℝ)
        (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
        (G : Matrix (Fin m) (Fin p) ℝ) (F : EuclideanSpace ℝ (Fin m))
        (u : ℝ → EuclideanSpace ℝ (Fin p)) (hP : P.PosDef) (_hR_symm : R.IsSymm)
        (_hRR : R * R = P) (hPB : P * B = Cᵀ) (t : ℝ)
        (x yStar : EuclideanSpace ℝ (Fin n)) (lam₀ lamStar : EuclideanSpace ℝ (Fin m))
        (ε η : ℝ) (k : ℕ),
        yStar ∈ cdsConstraintSet C G F u t →
        (∀ i : Fin m, 0 ≤ lamStar.ofLp i) →
        ⟪lamStar, matOp C yStar + matOp G (u t) + F⟫ = 0 →
        yStar = cdsPrimalOfDual B R⁻¹ lamStar x →
        (∀ i : Fin m, 0 ≤ lam₀.ofLp i) →
        0 < (isHermitian_cdsDualMatrix hP hPB).maxEigenvalue →
        Tendsto (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀)
          atTop (𝓝 lamStar) →
        0 < ε → 0 < η → 0 < ‖matOp B‖ → 0 < ‖matOp R‖ →
        0 < cdsDualBoundConst P R B x
          (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀) lamStar →
        ‖cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀ k - lamStar‖ ≤
          max (ε / cdsDualBoundConst P R B x
              (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀) lamStar)
            (η / (‖matOp B‖ * ‖matOp R‖)) →
        matOp R (cdsPrimalOfDual B R⁻¹
            (cdsProjGradSeq (isHermitian_cdsDualMatrix hP hPB) R G F u t x lam₀ k) x) ∈
          approxProjEta (cdsSweepingSet R C G F u t) ε η x) := by
  intro hall
  obtain ⟨_, htend, hM_eq, _, _, hle_max, hnot_mem⟩ := not_mem_approxProjEta_under_max_bound
  have hP1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hPB : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp
  have hnorm1 : ‖matOp (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [matOp_one, ContinuousLinearMap.norm_id]
  have hmaxEig : (isHermitian_cdsDualMatrix hP1 hPB).maxEigenvalue = 1 := by
    have hcongr : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A = 1) (hA : A.IsHermitian),
        hA.maxEigenvalue =
          (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian).maxEigenvalue := by
      rintro _ rfl _; rfl
    rw [hcongr (one_mul 1) (isHermitian_cdsDualMatrix hP1 hPB),
      Matrix.IsHermitian.maxEigenvalue_one]
  exact hnot_mem (hall 2 2 1 1 1 1 1 0 0 (fun _ ↦ 0)
    hP1 Matrix.isSymm_one (one_mul 1) hPB 0
    !₂[-1, 0] !₂[0, 0] !₂[5 / 6, 0] !₂[1, 0] 1 (1 / 10) 0
    (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [PiLp.inner_apply])
    (by ext i; fin_cases i <;> simp [cdsPrimalOfDual_def, inv_one])
    (fun i ↦ by fin_cases i <;> norm_num)
    (by rw [hmaxEig]; exact zero_lt_one)
    htend zero_lt_one (by norm_num)
    (by rw [hnorm1]; exact zero_lt_one)
    (by rw [hnorm1]; exact zero_lt_one)
    (by rw [hM_eq]; norm_num)
    hle_max)

end PrimalDualAndLemma72

/-! ### Drift Regularity and Example 7.3 Electrical Circuit with Ideal Diodes -/

section ElectricalCircuitExample

/-- Affine-in-state sweeping process drift `f(t, z) = R A R⁻¹ z + R E u(t)` from Section 7. -/
@[expose]
noncomputable def cdsDrift {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (u : ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matOp (R * A * R⁻¹) z + matOp (R * E) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)

/-- Singleton set-valued drift `F(t, z) = {f(t, z)}` for `HypF1`, `HypF2`, `HypF3`. -/
@[expose]
noncomputable def cdsDriftSet {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (u : ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {cdsDrift R A E u t z}

/-- Global Lipschitz continuity of `cdsDrift R A E u t` in `z`. -/
theorem cdsDrift_lipschitzWith {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (u : ℝ → ℝ) (t : ℝ) :
    LipschitzWith (Real.toNNReal ‖matOp (R * A * R⁻¹)‖) (cdsDrift R A E u t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)]
  have hdiff : cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂ =
      matOp (R * A * R⁻¹) (z₁ - z₂) := by
    simp [cdsDrift, map_sub]
  rw [hdiff]
  exact (matOp (R * A * R⁻¹)).le_opNorm (z₁ - z₂)

/-- One-sided Lipschitz / monotonicity bound (Eq. (15)) for `cdsDrift`. -/
theorem cdsDrift_oneSidedLipschitz {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (u : ℝ → ℝ) (t : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂, z₁ - z₂⟫ ≤
      ‖matOp (R * A * R⁻¹)‖ * ‖z₁ - z₂‖ ^ 2 := by
  have hlip : ‖cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂‖ ≤
      ‖matOp (R * A * R⁻¹)‖ * ‖z₁ - z₂‖ := by
    have hdiff : cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂ =
        matOp (R * A * R⁻¹) (z₁ - z₂) := by
      simp [cdsDrift, map_sub]
    rw [hdiff]
    exact (matOp (R * A * R⁻¹)).le_opNorm (z₁ - z₂)
  calc ⟪cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂, z₁ - z₂⟫
      ≤ ‖cdsDrift R A E u t z₁ - cdsDrift R A E u t z₂‖ * ‖z₁ - z₂‖ :=
        real_inner_le_norm _ _
    _ ≤ (‖matOp (R * A * R⁻¹)‖ * ‖z₁ - z₂‖) * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    _ = ‖matOp (R * A * R⁻¹)‖ * ‖z₁ - z₂‖ ^ 2 := by ring

/-- `cdsDriftSet` satisfies `HypF1` for any `u` and `T`. -/
theorem cdsDrift_hypF1 {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (u : ℝ → ℝ) (T : ℝ) :
    HypF1 (cdsDriftSet R A E u) T := by
  refine fun t _ ↦ ⟨fun z ↦ ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩,
    fun K hK ↦ ?_⟩
  have heq : {z : EuclideanSpace ℝ (Fin n) |
      (cdsDriftSet R A E u t z ∩ (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) ⁻¹' K)).Nonempty} =
      (fun z ↦ toWeakSpaceCLM ℝ (EuclideanSpace ℝ (Fin n)) (cdsDrift R A E u t z)) ⁻¹' K := by
    ext z
    simp [cdsDriftSet, toWeakSpaceCLM_eq_toWeakSpace]
  rw [heq]
  exact hK.preimage ((toWeakSpaceCLM ℝ (EuclideanSpace ℝ (Fin n))).cont.comp
    ((matOp (R * A * R⁻¹)).continuous.add continuous_const))

/-- `cdsDriftSet` satisfies `HypF2` on `[0, T]` whenever `u` is continuous. -/
theorem cdsDrift_hypF2 {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) {u : ℝ → ℝ} (hu : Continuous u) (T : ℝ) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, ∃ L_h : ℝ,
      HypF2 (cdsDriftSet R A E u) T h L_h := by
  let g : ℝ → ℝ := fun t ↦ ‖matOp (R * E) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)‖
  have hg_cont : Continuous g := by
    refine (matOp (R * E)).continuous.norm.comp ?_
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hu)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  let M_u : ℝ := max 0 M₀
  let L_h : ℝ := ‖matOp (R * A * R⁻¹)‖ + 1
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ L_h * ‖z‖ + M_u
  have hL_pos : 0 < L_h := by dsimp [L_h]; positivity
  have hMu_nonneg : 0 ≤ M_u := le_max_left 0 M₀
  refine ⟨h, L_h, hL_pos, fun z ↦ by dsimp [h]; positivity, ?_, fun z ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL_pos.le]
    have hsub : h z₁ - h z₂ = L_h * (‖z₁‖ - ‖z₂‖) := by dsimp [h]; ring
    rw [hsub, abs_mul, abs_of_pos hL_pos]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z₁ z₂) hL_pos.le
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [cdsDriftSet, Metric.infDist_singleton, dist_zero_left]
    have hgt : g t ≤ M_u := by
      have habs : |g t| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ t ht
      exact (le_abs_self _).trans (habs.trans (le_max_right 0 M₀))
    have hle1 : ‖cdsDrift R A E u t z‖ ≤ ‖matOp (R * A * R⁻¹)‖ * ‖z‖ + g t := by
      dsimp [cdsDrift, g]
      exact (norm_add_le _ _).trans
        (add_le_add_left ((matOp (R * A * R⁻¹)).le_opNorm z) _)
    dsimp [h, L_h]
    nlinarith [norm_nonneg z]

/-- `cdsDrift` satisfies `HypF3` on `[0, T]` with `γ = 1` whenever `u` is continuous. -/
theorem cdsDrift_hypF3 {n : ℕ} (R A : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) {u : ℝ → ℝ} (hu : Continuous u) (T : ℝ) :
    HypF3 (cdsDriftSet R A E u) T 1 (cdsDrift R A E u) := by
  refine ⟨zero_lt_one, fun z ↦ ⟨?_, fun t _ ↦ ?_⟩⟩
  · refine Continuous.aestronglyMeasurable ?_
    refine continuous_const.add ((matOp (R * E)).continuous.comp ?_)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hu)
  · rw [mem_approxProj_iff]
    refine ⟨rfl, ?_⟩
    rw [cdsDriftSet, Metric.infDist_singleton]
    exact lt_add_one _

/-- State matrix `A` of the 3-state diode circuit (Eq. (25), Example 7.3). -/
@[expose]
noncomputable def circuitA (R₁ R₂ R₃ L₂ L₃ C₄ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     -(1 / (L₃ * C₄)), -((R₁ + R₃) / L₃), R₁ / L₃;
     0, R₁ / L₂, -((R₁ + R₂) / L₂)]

/-- Diode multiplier matrix `B` of Example 7.3. -/
@[expose]
noncomputable def circuitB (L₂ L₃ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, 0;
     1 / L₃, 1 / L₃;
     -(1 / L₂), 0]

/-- Complementarity output matrix `C` of Example 7.3. -/
@[expose]
def circuitC : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, 1, -1;
     0, 1, 0]

/-- Source input matrix `E` of Example 7.3. -/
@[expose]
noncomputable def circuitE (L₂ L₃ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0;
     1 / L₃;
     1 / L₂]

/-- Energy metric matrix `P = diag(1, L₃, L₂)` of Example 7.3. -/
@[expose]
def circuitP (L₂ L₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, L₃, L₂]

/-- Symmetric square-root matrix `R = diag(1, √L₃, √L₂)` of Example 7.3. -/
@[expose]
noncomputable def circuitR (L₂ L₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, Real.sqrt L₃, Real.sqrt L₂]

/-- `circuitP L₂ L₃` is positive definite for `0 < L₂` and `0 < L₃`. -/
theorem circuitP_posDef {L₂ L₃ : ℝ} (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) :
    (circuitP L₂ L₃).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> simp [hL₂, hL₃]

/-- `circuitR L₂ L₃` is symmetric. -/
theorem circuitR_isSymm (L₂ L₃ : ℝ) :
    (circuitR L₂ L₃).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `circuitR L₂ L₃ * circuitR L₂ L₃ = circuitP L₂ L₃` for `0 < L₂` and `0 < L₃`. -/
theorem circuitR_mul_self {L₂ L₃ : ℝ} (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) :
    circuitR L₂ L₃ * circuitR L₂ L₃ = circuitP L₂ L₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circuitR, circuitP, Matrix.mul_apply, Fin.sum_univ_three,
      Real.mul_self_sqrt hL₃.le, Real.mul_self_sqrt hL₂.le]

/-- `circuitP L₂ L₃ * circuitB L₂ L₃ = circuitCᵀ` for `0 < L₂` and `0 < L₃`. -/
theorem circuitP_mul_circuitB {L₂ L₃ : ℝ} (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) :
    circuitP L₂ L₃ * circuitB L₂ L₃ = circuitCᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circuitP, circuitB, circuitC, Matrix.mul_apply, Fin.sum_univ_three,
      hL₃.ne', hL₂.ne']

/-- Exact equivalence between the componentwise electrical circuit equations
Eq. (25) (lines 881–892) and `IsCDSSolAt`. -/
theorem circuit_isCDSSolAt_iff (R₁ R₂ R₃ L₂ L₃ C₄ : ℝ) (u : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ζ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    IsCDSSolAt (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (circuitB L₂ L₃) circuitC (circuitE L₂ L₃)
      0 0 (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u s) x ζ t ↔
      HasDerivAt (fun s ↦ (x s).ofLp 0) ((x t).ofLp 1) t ∧
      HasDerivAt (fun s ↦ (x s).ofLp 1)
        (-((R₁ + R₃) / L₃) * (x t).ofLp 1 + (R₁ / L₃) * (x t).ofLp 2 -
          (1 / (L₃ * C₄)) * (x t).ofLp 0 + (1 / L₃) * (ζ t).ofLp 0 +
          (1 / L₃) * (ζ t).ofLp 1 + u t / L₃) t ∧
      HasDerivAt (fun s ↦ (x s).ofLp 2)
        (-((R₁ + R₂) / L₂) * (x t).ofLp 2 + (R₁ / L₂) * (x t).ofLp 1 -
          (1 / L₂) * (ζ t).ofLp 0 + u t / L₂) t ∧
      0 ≤ (ζ t).ofLp 0 ∧ 0 ≤ (ζ t).ofLp 1 ∧
      0 ≤ -(x t).ofLp 2 + (x t).ofLp 1 ∧ 0 ≤ (x t).ofLp 1 ∧
      (ζ t).ofLp 0 * (-(x t).ofLp 2 + (x t).ofLp 1) + (ζ t).ofLp 1 * (x t).ofLp 1 = 0 := by
  have hcoord_deriv :
      HasDerivAt x (matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) +
        matOp (circuitB L₂ L₃) (ζ t) +
        matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)) t ↔
      HasDerivAt (fun s ↦ (x s).ofLp 0) ((x t).ofLp 1) t ∧
      HasDerivAt (fun s ↦ (x s).ofLp 1)
        (-((R₁ + R₃) / L₃) * (x t).ofLp 1 + (R₁ / L₃) * (x t).ofLp 2 -
          (1 / (L₃ * C₄)) * (x t).ofLp 0 + (1 / L₃) * (ζ t).ofLp 0 +
          (1 / L₃) * (ζ t).ofLp 1 + u t / L₃) t ∧
      HasDerivAt (fun s ↦ (x s).ofLp 2)
        (-((R₁ + R₂) / L₂) * (x t).ofLp 2 + (R₁ / L₂) * (x t).ofLp 1 -
          (1 / L₂) * (ζ t).ofLp 0 + u t / L₂) t := by
    have h0 : (matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) +
        matOp (circuitB L₂ L₃) (ζ t) +
        matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 0 =
        (x t).ofLp 1 := by
      simp [circuitA, circuitB, circuitE, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    have h1 : (matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) +
        matOp (circuitB L₂ L₃) (ζ t) +
        matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 1 =
        -((R₁ + R₃) / L₃) * (x t).ofLp 1 + (R₁ / L₃) * (x t).ofLp 2 -
          (1 / (L₃ * C₄)) * (x t).ofLp 0 + (1 / L₃) * (ζ t).ofLp 0 +
          (1 / L₃) * (ζ t).ofLp 1 + u t / L₃ := by
      simp [circuitA, circuitB, circuitE, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    have h2 : (matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) +
        matOp (circuitB L₂ L₃) (ζ t) +
        matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 2 =
        -((R₁ + R₂) / L₂) * (x t).ofLp 2 + (R₁ / L₂) * (x t).ofLp 1 -
          (1 / L₂) * (ζ t).ofLp 0 + u t / L₂ := by
      simp [circuitA, circuitB, circuitE, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    refine ⟨fun hd ↦ ?_, fun ⟨hd0, hd1, hd2⟩ ↦ ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hp0 : HasFDerivAt (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0)
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0) (x t) :=
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
        have hc0 := HasFDerivAt.comp_hasDerivAt t hp0 hd
        change HasDerivAt (fun s ↦ (x s).ofLp 0)
          ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
            matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 0) t at hc0
        rwa [h0] at hc0
      · have hp1 : HasFDerivAt (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1)
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1) (x t) :=
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
        have hc1 := HasFDerivAt.comp_hasDerivAt t hp1 hd
        change HasDerivAt (fun s ↦ (x s).ofLp 1)
          ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
            matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 1) t at hc1
        rwa [h1] at hc1
      · have hp2 : HasFDerivAt (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2)
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2) (x t) :=
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
        have hc2 := HasFDerivAt.comp_hasDerivAt t hp2 hd
        change HasDerivAt (fun s ↦ (x s).ofLp 2)
          ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
            matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 2) t at hc2
        rwa [h2] at hc2
    · have hpi : HasDerivAt (fun s ↦ (x s).ofLp)
          (matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) +
            matOp (circuitB L₂ L₃) (ζ t) +
            matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · change HasDerivAt (fun s ↦ (x s).ofLp 0)
            ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
              matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 0) t
          rw [h0]; exact hd0
        · change HasDerivAt (fun s ↦ (x s).ofLp 1)
            ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
              matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 1) t
          rw [h1]; exact hd1
        · change HasDerivAt (fun s ↦ (x s).ofLp 2)
            ((matOp (circuitA R₁ R₂ R₃ L₂ L₃ C₄) (x t) + matOp (circuitB L₂ L₃) (ζ t) +
              matOp (circuitE L₂ L₃) (WithLp.toLp 2 fun _ : Fin 1 ↦ u t)).ofLp 2) t
          rw [h2]; exact hd2
      have heq_fderiv : HasFDerivAt
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
          (x t).ofLp :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt t heq_fderiv hpi
  have hzeta : (∀ i : Fin 2, 0 ≤ (ζ t).ofLp i) ↔ 0 ≤ (ζ t).ofLp 0 ∧ 0 ≤ (ζ t).ofLp 1 :=
    Fin.forall_fin_two
  have hy0 : (circuitC.mulVec (x t).ofLp +
      (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVec (WithLp.toLp 2 fun _ : Fin 1 ↦ u t).ofLp +
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp) 0 = -(x t).ofLp 2 + (x t).ofLp 1 := by
    simp [circuitC, dotProduct, Fin.sum_univ_three]
    ring
  have hy1 : (circuitC.mulVec (x t).ofLp +
      (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVec (WithLp.toLp 2 fun _ : Fin 1 ↦ u t).ofLp +
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp) 1 = (x t).ofLp 1 := by
    simp [circuitC, dotProduct, Fin.sum_univ_three]
  have hy : (∀ i : Fin 2, 0 ≤ (circuitC.mulVec (x t).ofLp +
      (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVec (WithLp.toLp 2 fun _ : Fin 1 ↦ u t).ofLp +
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp) i) ↔
      0 ≤ -(x t).ofLp 2 + (x t).ofLp 1 ∧ 0 ≤ (x t).ofLp 1 := by
    rw [Fin.forall_fin_two, hy0, hy1]
  have hinner : ⟪ζ t, WithLp.toLp 2 (circuitC.mulVec (x t).ofLp +
      (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVec (WithLp.toLp 2 fun _ : Fin 1 ↦ u t).ofLp +
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp)⟫ =
      (ζ t).ofLp 0 * (-(x t).ofLp 2 + (x t).ofLp 1) + (ζ t).ofLp 1 * (x t).ofLp 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, hy0, hy1]
    ring
  rw [IsCDSSolAt, hcoord_deriv, hzeta, hy, hinner]
  tauto

/-- Sweeping-process regularity and hypothesis verification (`HypF1`, `HypF2`, `HypF3`, global
Lipschitzness, uniform prox-regularity, and ball-compactness) for the Example 7.3 circuit. -/
theorem circuit_sweepingProcess_properties (R₁ R₂ R₃ L₂ L₃ C₄ : ℝ)
    (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) {u : ℝ → ℝ} (hu : Continuous u) (T : ℝ) :
    let R := circuitR L₂ L₃
    let A := circuitA R₁ R₂ R₃ L₂ L₃ C₄
    let E := circuitE L₂ L₃
    let S := cdsSweepingSet R circuitC (0 : Matrix (Fin 2) (Fin 1) ℝ) 0
      (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u s) 0
    IsUniformlyProxRegular ⊤ S ∧
    isBallCompact S ∧
    HypF1 (cdsDriftSet R A E u) T ∧
    (∃ h L_h, HypF2 (cdsDriftSet R A E u) T h L_h) ∧
    HypF3 (cdsDriftSet R A E u) T 1 (cdsDrift R A E u) ∧
    LipschitzWith (Real.toNNReal ‖matOp (R * A * R⁻¹)‖) (cdsDrift R A E u 0) := by
  dsimp only
  obtain ⟨hR_unit, _⟩ :=
    isUnit_of_sq_eq_posDef (circuitP_posDef hL₂ hL₃) (circuitR_mul_self hL₂ hL₃)
  exact ⟨isUniformlyProxRegular_cdsSweepingSet hR_unit _ _ _ _ 0,
    isBallCompact_cdsSweepingSet hR_unit _ _ _ _ 0,
    cdsDrift_hypF1 _ _ _ u T,
    cdsDrift_hypF2 _ _ _ hu T,
    cdsDrift_hypF3 _ _ _ hu T,
    cdsDrift_lipschitzWith _ _ _ u 0⟩

/-- Concrete numerical circuit parameters from Example 7.3 (`R₁ = 1, R₂ = 2, R₃ = 1, L₂ = 1,
L₃ = 2, C₄ = 1`) and sinusoidal source `u(t) = 16 sin(6 π t) - 1/2`. -/
@[expose]
noncomputable def paperCircuitInput (t : ℝ) : ℝ :=
  16 * Real.sin (6 * Real.pi * t) - 1 / 2

/-- Verification of all structural and sweeping-process hypotheses on the concrete Example 7.3
numerical parameters (`R₁ = 1, R₂ = 2, R₃ = 1, L₂ = 1, L₃ = 2, C₄ = 1`, `[0, 1]`). -/
theorem paperCircuit_instantiation :
    let P := circuitP 1 2
    let R := circuitR 1 2
    let A := circuitA 1 2 1 1 2 1
    let B := circuitB 1 2
    let E := circuitE 1 2
    let S := cdsSweepingSet R circuitC (0 : Matrix (Fin 2) (Fin 1) ℝ) 0
      (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ paperCircuitInput s) 0
    P.PosDef ∧ R.IsSymm ∧ R * R = P ∧ P * B = circuitCᵀ ∧
    Continuous paperCircuitInput ∧
    IsUniformlyProxRegular ⊤ S ∧
    isBallCompact S ∧
    HypF1 (cdsDriftSet R A E paperCircuitInput) 1 ∧
    (∃ h L_h, HypF2 (cdsDriftSet R A E paperCircuitInput) 1 h L_h) ∧
    HypF3 (cdsDriftSet R A E paperCircuitInput) 1 1 (cdsDrift R A E paperCircuitInput) := by
  dsimp only
  have hu : Continuous paperCircuitInput := by
    unfold paperCircuitInput
    fun_prop
  obtain ⟨hS1, hS2, hF1, hF2, hF3, _⟩ :=
    circuit_sweepingProcess_properties 1 2 1 1 2 1 zero_lt_one zero_lt_two hu 1
  exact ⟨circuitP_posDef zero_lt_one zero_lt_two,
    circuitR_isSymm 1 2,
    circuitR_mul_self zero_lt_one zero_lt_two,
    circuitP_mul_circuitB zero_lt_one zero_lt_two,
    hu, hS1, hS2, hF1, hF2, hF3⟩

end ElectricalCircuitExample

end Papers.arxiv_2501_04781
