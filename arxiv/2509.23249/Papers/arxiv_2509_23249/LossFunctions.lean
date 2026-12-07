module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23249.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Probability.Notation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Subspace Regression Loss Functions (Theorem 1 & `eq:loss_properties`)

This module formalizes the subspace regression loss functions `L_1` and `L_2`, their Grassmannian
and orthogonal-projector characterizations, and Theorem 1 of Fanaskov–Trifonov–Rudikov–Muravleva–
Oseledets (*Deep Learning for Subspace Regression*, `arXiv:2509.23249v4`).

## Main declarations

* Orthogonal projectors and Grassmannian bridge: `isUnit_of_isReducedQR`,
  `rank_eq_of_isReducedQR`, `rank_eq_of_isRightGLEquiv`, `orthProjector_eq_of_isReducedQR`,
  `orthProjector_mul_unit`, `orthProjector_eq_of_isRightGLEquiv`, `orthProjector_isSymm`,
  `orthProjector_idempotent`, `trace_orthProjector`,
  `toEuclideanCLM_orthProjector_eq_starProjectionMap`.
* Loss `L_1` and Theorem 1(1): `loss1OfQR_eq_loss1`, `loss1OfQR_eq_sub_frobenius_norm_sq`,
  `loss1_eq_frobenius_norm_sq`, `loss1_frobenius_norm_eq_of_isReducedQR`,
  `loss1_eq_sq_chordalDist`, `loss1_eq_of_isRightGLEquiv`,
  `loss1OfQR_eq_frobeniusSq_orth_proj`, `loss1_nonneg`, `loss1_eq_zero_iff`,
  `rank_le_of_subspaceOfMatrix_le`, `theorem1_part1`.
* Discrepancy witness: `not_always_loss1_pos` (refuting the literal `>` in
  `eq:loss_properties` at equality; sharp repair is `loss1_nonneg`).
* Stochastic least-squares loss `L_2` and Theorem 1(2–3): `loss2_attained_at_leastSquares`,
  `isLeast_loss2`, `loss2_eq_norm_sq_orth_proj`, `loss2_eq_of_isRightGLEquiv`,
  `integral_loss2_eq_loss1`.
* Intended-domain witness: `rademacherMeasure`, `isProbabilityMeasure_rademacherMeasure`,
  `theorem1_nonvacuity_witness`.

## Source correspondence

- Section 2.1 (`subreg.tex:70-78`, `eq:loss_properties`): `loss1_eq_of_isRightGLEquiv`,
  `loss1_nonneg`, `loss1_eq_zero_iff`, `not_always_loss1_pos`.
- Section 2.2.1 (`subreg.tex:123-134`, Theorem 1) & Appendix A (`subreg.tex:364-402`):
  `orthProjector_eq_of_isReducedQR`, `orthProjector_mul_unit`, `loss1OfQR_eq_loss1`,
  `theorem1_part1`, `loss2_eq_norm_sq_orth_proj`, `loss2_eq_of_isRightGLEquiv`,
  `integral_loss2_eq_loss1`.

## Formalization notes

- `eq:loss_properties` (`subreg.tex:75`, `arXiv:2509.23249v4`) writes `L(A, B) > 0` alongside
  `L(A, B) = 0 iff S(B) ⊂ S(A)`. Since `L(A, B) = 0` when `S(B) ⊆ S(A)`, strict positivity
  fails in general (`not_always_loss1_pos`); the sharp repair is `0 ≤ loss1 A B`
  (`loss1_nonneg`, matching `L_1(A, B) ≥ 0` in `subreg.tex:134`).
-/

public section

open scoped Matrix ProbabilityTheory InnerProductSpace ENNReal
open Module Submodule MeasureTheory

namespace Papers.arxiv_2509_23249

/-! ### 1. Reduced QR Factorizations and Orthogonal Projectors -/

section OrthogonalProjectors

private lemma isRightGLEquiv_of_mul_isUnit {n k : ℕ} {A Q : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hAR : A = Q * R) (hR : IsUnit R) :
    IsRightGLEquiv Q A := by
  rw [isRightGLEquiv_def]
  refine ⟨(hR.unit)⁻¹, ?_⟩
  calc
    Q = Q * (1 : Matrix (Fin k) (Fin k) ℝ) := (Matrix.mul_one Q).symm
    _ = Q * ((hR.unit * (hR.unit)⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by simp
    _ = (Q * R) * (((hR.unit)⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by
          rw [Units.val_mul, IsUnit.unit_spec, Matrix.mul_assoc]
    _ = A * (((hR.unit)⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) := by rw [← hAR]

/-- In a reduced QR factorization `A = Q * R`, the upper-triangular factor `R` is a unit. -/
theorem isUnit_of_isReducedQR {n k : ℕ} {A Q : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hQR : IsReducedQR A Q R) : IsUnit R := by
  rw [isReducedQR_def] at hQR
  rcases hQR with ⟨_, hRut, hRdiag, _⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hRut]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hRdiag i

/-- A reduced QR factorization implies full column rank `A.rank = k`. -/
theorem rank_eq_of_isReducedQR {n k : ℕ} {A Q : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hQR : IsReducedQR A Q R) : A.rank = k := by
  have hunitR : IsUnit R := isUnit_of_isReducedQR hQR
  rw [isReducedQR_def] at hQR
  rcases hQR with ⟨hQQ, _, _, hAR⟩
  have hQrank : Q.rank = k := rank_eq_of_transpose_mul_self_eq_one hQQ
  have hle : k ≤ A.rank := by
    obtain ⟨R', hRR'⟩ := hunitR.exists_right_inv
    calc
      k = Q.rank := hQrank.symm
      _ = (Q * (1 : Matrix (Fin k) (Fin k) ℝ)).rank := by rw [Matrix.mul_one]
      _ = (Q * (R * R')).rank := by rw [hRR']
      _ = (A * R').rank := by rw [← Matrix.mul_assoc, ← hAR]
      _ ≤ A.rank := Matrix.rank_mul_le_left A R'
  exact le_antisymm (by rw [hAR]; exact (Matrix.rank_mul_le_left Q R).trans_eq hQrank) hle

/-- Right `GL(k)`-equivalence preserves column rank. -/
theorem rank_eq_of_isRightGLEquiv {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h : IsRightGLEquiv A₁ A₂) : A₁.rank = A₂.rank := by
  rw [isRightGLEquiv_def] at h
  rcases h with ⟨G, rfl⟩
  have hle1 : (A₂ * (G : Matrix (Fin k) (Fin k) ℝ)).rank ≤ A₂.rank :=
    Matrix.rank_mul_le_left A₂ _
  have hle2 : A₂.rank ≤ (A₂ * (G : Matrix (Fin k) (Fin k) ℝ)).rank := by
    calc
      A₂.rank = (A₂ * (G : Matrix (Fin k) (Fin k) ℝ) *
            ((G⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)).rank := by
          simp [Matrix.mul_assoc]
      _ ≤ (A₂ * (G : Matrix (Fin k) (Fin k) ℝ)).rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle1 hle2

/-- For a reduced QR factorization `A = Q * R`, the orthogonal projector satisfies
`orthProjector A = Q * Qᵀ`. -/
theorem orthProjector_eq_of_isReducedQR {n k : ℕ} {A Q : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hQR : IsReducedQR A Q R) :
    orthProjector A = Q * Qᵀ := by
  have hunitR : IsUnit R := isUnit_of_isReducedQR hQR
  have hdetR : IsUnit R.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hdetRt : IsUnit Rᵀ.det := by simpa [Matrix.det_transpose] using hdetR
  rw [isReducedQR_def] at hQR
  rcases hQR with ⟨hQQ, _, _, rfl⟩
  have hgram : (Q * R)ᵀ * (Q * R) = Rᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQQ, Matrix.one_mul]
  rw [orthProjector_def, hgram, Matrix.mul_inv_rev, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R, Matrix.mul_nonsing_inv R hdetR, Matrix.one_mul,
    ← Matrix.mul_assoc (Rᵀ)⁻¹, Matrix.nonsing_inv_mul Rᵀ hdetRt, Matrix.one_mul]

/-- Right multiplication by `G : GL(k)` preserves the orthogonal projector `orthProjector A`. -/
theorem orthProjector_mul_unit {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (G : GL (Fin k) ℝ) :
    orthProjector (A * (G : Matrix (Fin k) (Fin k) ℝ)) = orthProjector A := by
  let Gm : Matrix (Fin k) (Fin k) ℝ := (G : Matrix (Fin k) (Fin k) ℝ)
  have hdetG : IsUnit Gm.det := (Matrix.isUnit_iff_isUnit_det (A := Gm)).mp G.isUnit
  have hdetGt : IsUnit Gmᵀ.det := by simpa [Matrix.det_transpose] using hdetG
  have hprod : (A * Gm)ᵀ * (A * Gm) = Gmᵀ * (Aᵀ * A) * Gm := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [orthProjector_def, orthProjector_def, hprod, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Gm, Matrix.mul_nonsing_inv Gm hdetG, Matrix.one_mul,
    ← Matrix.mul_assoc (Gmᵀ)⁻¹, Matrix.nonsing_inv_mul Gmᵀ hdetGt, Matrix.one_mul,
    ← Matrix.mul_assoc]

/-- `orthProjector A` depends only on the right `GL(k)` equivalence class `⌈A⌉`. -/
theorem orthProjector_eq_of_isRightGLEquiv {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h : IsRightGLEquiv A₁ A₂) :
    orthProjector A₁ = orthProjector A₂ := by
  rw [isRightGLEquiv_def] at h
  rcases h with ⟨G, rfl⟩
  exact orthProjector_mul_unit A₂ G

/-- The orthogonal projector `orthProjector A` is symmetric. -/
theorem orthProjector_isSymm {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (orthProjector A).IsSymm := by
  rw [Matrix.IsSymm, orthProjector_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- For full-column-rank `A`, `orthProjector A` is idempotent. -/
theorem orthProjector_idempotent {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k) :
    orthProjector A * orthProjector A = orthProjector A := by
  obtain ⟨Q, R, hQR⟩ := exists_isReducedQR hA
  rw [orthProjector_eq_of_isReducedQR hQR]
  rw [isReducedQR_def] at hQR
  rcases hQR with ⟨hQQ, _, _, _⟩
  rw [Matrix.mul_assoc Q Qᵀ, ← Matrix.mul_assoc Qᵀ Q, hQQ, Matrix.one_mul]

/-- The trace of `orthProjector A` equals the column rank `k`. -/
theorem trace_orthProjector {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k) :
    (orthProjector A).trace = k := by
  obtain ⟨Q, R, hQR⟩ := exists_isReducedQR hA
  rw [orthProjector_eq_of_isReducedQR hQR, Matrix.trace_mul_comm]
  rw [isReducedQR_def] at hQR
  rw [hQR.1, Matrix.trace_one, Fintype.card_fin]

/-- Bridge between the matrix projector `orthProjector A` and the Grassmannian star-projection
operator `TauCeti.finiteGrassmannian.starProjectionMap (grassmannianOfMatrix A hA)`. -/
theorem toEuclideanCLM_orthProjector_eq_starProjectionMap {n k : ℕ}
    {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjector A) =
      TauCeti.finiteGrassmannian.starProjectionMap (grassmannianOfMatrix A hA) := by
  obtain ⟨Q, R, hQR⟩ := exists_isReducedQR hA
  have hunitR : IsUnit R := isUnit_of_isReducedQR hQR
  rw [orthProjector_eq_of_isReducedQR hQR]
  rw [isReducedQR_def] at hQR
  rcases hQR with ⟨hQQ, _, _, hAR⟩
  have hQQ' : Qᴴ * Q = 1 := by simpa using hQQ
  have hproj : Matrix.toEuclideanCLM (𝕜 := ℝ) (Q * Qᵀ) =
      TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Q hQQ') := by
    simpa using (TauCeti.finiteGrassmannian.starProjectionMap_ofOrthonormalCols Q hQQ').symm
  rw [hproj]
  congr 1
  have hgr : TauCeti.finiteGrassmannian.ofOrthonormalCols Q hQQ' =
      orthonormalColsSubspace Q hQQ := (orthonormalColsSubspace_def Q hQQ).symm
  rw [hgr, orthonormalColsSubspace_eq_grassmannianOfMatrix]
  exact grassmannianOfMatrix_eq_of_isRightGLEquiv _ hA (isRightGLEquiv_of_mul_isUnit hAR hunitR)

private lemma orthProjector_mulVec_eq_self_iff {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.rank = k) (v : Fin n → ℝ) :
    orthProjector A *ᵥ v = v ↔ v ∈ subspaceOfMatrix A := by
  rw [mem_subspaceOfMatrix_iff]
  constructor
  · intro hv
    refine ⟨(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ v), ?_⟩
    rw [orthProjector_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
    exact hv
  · rintro ⟨α, rfl⟩
    have hdet : IsUnit (Aᵀ * A).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact isUnit_transpose_mul_self_of_rank_eq hA
    rw [orthProjector_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc A (Aᵀ * A)⁻¹ (Aᵀ * A), Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

end OrthogonalProjectors

/-! ### 2. Loss Function `L_1`, Chordal Distance, Theorem 1(1), and Nonnegativity Repair -/

section LossOne

/-- Equivalent algebraic identity `loss1OfQR Q_A Q_B = loss1 A B` from reduced QR
factorizations (`subreg.tex:370-377`). -/
theorem loss1OfQR_eq_loss1 {n k p : ℕ}
    {A Q_A : Matrix (Fin n) (Fin k) ℝ} {R_A : Matrix (Fin k) (Fin k) ℝ}
    {B Q_B : Matrix (Fin n) (Fin p) ℝ} {R_B : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsReducedQR A Q_A R_A) (hB : IsReducedQR B Q_B R_B) :
    loss1OfQR Q_A Q_B = loss1 A B := by
  have hPA : orthProjector A = Q_A * Q_Aᵀ := orthProjector_eq_of_isReducedQR hA
  have hPB : orthProjector B = Q_B * Q_Bᵀ := orthProjector_eq_of_isReducedQR hB
  have hrankA : A.rank = k := rank_eq_of_isReducedQR hA
  have hrankB : B.rank = p := rank_eq_of_isReducedQR hB
  have hsymm : (orthProjector B - orthProjector A)ᵀ = orthProjector B - orthProjector A := by
    rw [Matrix.transpose_sub, (orthProjector_isSymm B).eq, (orthProjector_isSymm A).eq]
  have hfrob : frobeniusSq (orthProjector B - orthProjector A) =
      (p : ℝ) + (k : ℝ) - 2 * frobeniusSq (Q_Bᵀ * Q_A) := by
    rw [frobeniusSq_eq_trace_transpose_mul_self, hsymm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, orthProjector_idempotent hrankB, orthProjector_idempotent hrankA]
    simp only [Matrix.trace_sub]
    rw [trace_orthProjector hrankB, trace_orthProjector hrankA]
    have hcross : (orthProjector B * orthProjector A).trace = frobeniusSq (Q_Bᵀ * Q_A) := by
      rw [hPB, hPA]
      calc
        ((Q_B * Q_Bᵀ) * (Q_A * Q_Aᵀ)).trace
          = ((Q_B * (Q_Bᵀ * Q_A)) * Q_Aᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Q_Aᵀ * (Q_B * (Q_Bᵀ * Q_A))).trace := Matrix.trace_mul_comm _ _
        _ = ((Q_Bᵀ * Q_A)ᵀ * (Q_Bᵀ * Q_A)).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = frobeniusSq (Q_Bᵀ * Q_A) := (frobeniusSq_eq_trace_transpose_mul_self _).symm
    have hcross' : (orthProjector A * orthProjector B).trace =
        (orthProjector B * orthProjector A).trace :=
      Matrix.trace_mul_comm _ _
    rw [hcross', hcross]
    ring
  rw [loss1_def, hfrob, loss1OfQR_def]
  ring

/-- Frobenius-norm squared form of `loss1OfQR`. -/
theorem loss1OfQR_eq_sub_frobenius_norm_sq {n k p : ℕ}
    (Q_A : Matrix (Fin n) (Fin k) ℝ) (Q_B : Matrix (Fin n) (Fin p) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    loss1OfQR Q_A Q_B = (p : ℝ) - ‖Q_Bᵀ * Q_A‖ ^ 2 := by
  rw [loss1OfQR_def, frobeniusSq_eq_frobenius_norm_sq]

/-- Frobenius-norm squared form of `loss1`. -/
theorem loss1_eq_frobenius_norm_sq {n k p : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    loss1 A B =
      (1 / 2 : ℝ) * ‖orthProjector B - orthProjector A‖ ^ 2 - ((k : ℝ) - (p : ℝ)) / 2 := by
  rw [loss1_def, frobeniusSq_eq_frobenius_norm_sq]

/-- Combined Frobenius-norm squared identity `eq:L1_equivalent_form` (`subreg.tex:371`) under
`Matrix.Norms.Frobenius`. -/
theorem loss1_frobenius_norm_eq_of_isReducedQR {n k p : ℕ}
    {A Q_A : Matrix (Fin n) (Fin k) ℝ} {R_A : Matrix (Fin k) (Fin k) ℝ}
    {B Q_B : Matrix (Fin n) (Fin p) ℝ} {R_B : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsReducedQR A Q_A R_A) (hB : IsReducedQR B Q_B R_B) :
    open scoped Matrix.Norms.Frobenius in
    (p : ℝ) - ‖Q_Bᵀ * Q_A‖ ^ 2 =
      (1 / 2 : ℝ) * ‖orthProjector B - orthProjector A‖ ^ 2 - ((k : ℝ) - (p : ℝ)) / 2 := by
  rw [← loss1OfQR_eq_sub_frobenius_norm_sq, ← loss1_eq_frobenius_norm_sq,
    loss1OfQR_eq_loss1 hA hB]

/-- For equal column dimensions `p = k`, `loss1 A B` equals the squared Grassmannian chordal
distance `chordalDist (grassmannianOfMatrix A hA) (grassmannianOfMatrix B hB) ^ 2`. -/
theorem loss1_eq_sq_chordalDist {n k : ℕ} {A B : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.rank = k) (hB : B.rank = k) :
    loss1 A B =
      TauCeti.finiteGrassmannian.chordalDist
        (grassmannianOfMatrix A hA) (grassmannianOfMatrix B hB) ^ 2 := by
  obtain ⟨Q_A, R_A, hQRA⟩ := exists_isReducedQR hA
  obtain ⟨Q_B, R_B, hQRB⟩ := exists_isReducedQR hB
  rw [← loss1OfQR_eq_loss1 hQRA hQRB, loss1OfQR_def, frobeniusSq_def]
  have hunitA : IsUnit R_A := isUnit_of_isReducedQR hQRA
  have hunitB : IsUnit R_B := isUnit_of_isReducedQR hQRB
  rw [isReducedQR_def] at hQRA hQRB
  rcases hQRA with ⟨hQQA, _, _, hARA⟩
  rcases hQRB with ⟨hQQB, _, _, hARB⟩
  have hQA' : Q_Aᴴ * Q_A = 1 := by simpa using hQQA
  have hQB' : Q_Bᴴ * Q_B = 1 := by simpa using hQQB
  have hgrA : TauCeti.finiteGrassmannian.ofOrthonormalCols Q_A hQA' =
      grassmannianOfMatrix A hA := by
    have h1 : TauCeti.finiteGrassmannian.ofOrthonormalCols Q_A hQA' =
        orthonormalColsSubspace Q_A hQQA := (orthonormalColsSubspace_def Q_A hQQA).symm
    rw [h1, orthonormalColsSubspace_eq_grassmannianOfMatrix]
    exact grassmannianOfMatrix_eq_of_isRightGLEquiv _ hA
      (isRightGLEquiv_of_mul_isUnit hARA hunitA)
  have hgrB : TauCeti.finiteGrassmannian.ofOrthonormalCols Q_B hQB' =
      grassmannianOfMatrix B hB := by
    have h1 : TauCeti.finiteGrassmannian.ofOrthonormalCols Q_B hQB' =
        orthonormalColsSubspace Q_B hQQB := (orthonormalColsSubspace_def Q_B hQQB).symm
    rw [h1, orthonormalColsSubspace_eq_grassmannianOfMatrix]
    exact grassmannianOfMatrix_eq_of_isRightGLEquiv _ hB
      (isRightGLEquiv_of_mul_isUnit hARB hunitB)
  rw [← hgrA, ← hgrB, TauCeti.finiteGrassmannian.chordalDist_comm,
    TauCeti.finiteGrassmannian.sq_chordalDist_ofOrthonormalCols hQB' hQA']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `loss1 A B` is invariant under right `GL` transformations of `A` and `B`. -/
theorem loss1_eq_of_isRightGLEquiv {n k p : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ} {B₁ B₂ : Matrix (Fin n) (Fin p) ℝ}
    (heqA : IsRightGLEquiv A₁ A₂) (heqB : IsRightGLEquiv B₁ B₂) :
    loss1 A₁ B₁ = loss1 A₂ B₂ := by
  rw [loss1_def, loss1_def, orthProjector_eq_of_isRightGLEquiv heqA,
    orthProjector_eq_of_isRightGLEquiv heqB]

/-- Residual-projector identity `loss1OfQR Q_A Q_B = ‖(I - P_A) Q_B‖_F^2`. -/
theorem loss1OfQR_eq_frobeniusSq_orth_proj {n k p : ℕ}
    {A Q_A : Matrix (Fin n) (Fin k) ℝ} {R_A : Matrix (Fin k) (Fin k) ℝ}
    {Q_B : Matrix (Fin n) (Fin p) ℝ} (hQRA : IsReducedQR A Q_A R_A)
    (hQB : Q_Bᵀ * Q_B = 1) :
    loss1OfQR Q_A Q_B = frobeniusSq ((1 - orthProjector A) * Q_B) := by
  have hrankA : A.rank = k := rank_eq_of_isReducedQR hQRA
  have hPA : orthProjector A = Q_A * Q_Aᵀ := orthProjector_eq_of_isReducedQR hQRA
  have hsymm : (1 - orthProjector A)ᵀ = 1 - orthProjector A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, (orthProjector_isSymm A).eq]
  have hidem : (1 - orthProjector A) * (1 - orthProjector A) = 1 - orthProjector A := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      orthProjector_idempotent hrankA]
    abel
  rw [frobeniusSq_eq_trace_transpose_mul_self, Matrix.transpose_mul, hsymm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 - orthProjector A), hidem, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.trace_sub, hQB, Matrix.trace_one, Fintype.card_fin, hPA]
  have htr : (Q_Bᵀ * ((Q_A * Q_Aᵀ) * Q_B)).trace = frobeniusSq (Q_Bᵀ * Q_A) := by
    calc
      (Q_Bᵀ * ((Q_A * Q_Aᵀ) * Q_B)).trace
        = ((Q_Bᵀ * Q_A) * (Q_Aᵀ * Q_B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q_Aᵀ * Q_B) * (Q_Bᵀ * Q_A)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q_Bᵀ * Q_A)ᵀ * (Q_Bᵀ * Q_A)).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = frobeniusSq (Q_Bᵀ * Q_A) := (frobeniusSq_eq_trace_transpose_mul_self _).symm
  rw [htr, loss1OfQR_def]

/-- Sharp nonnegativity repair of `eq:loss_properties`: `0 ≤ loss1 A B`. -/
theorem loss1_nonneg {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} (hA : A.rank = k) (hB : B.rank = p) :
    0 ≤ loss1 A B := by
  obtain ⟨Q_A, R_A, hQRA⟩ := exists_isReducedQR hA
  obtain ⟨Q_B, R_B, hQRB⟩ := exists_isReducedQR hB
  have hQQB : Q_Bᵀ * Q_B = 1 := (isReducedQR_def B Q_B R_B).mp hQRB |>.1
  rw [← loss1OfQR_eq_loss1 hQRA hQRB, loss1OfQR_eq_frobeniusSq_orth_proj hQRA hQQB]
  exact frobeniusSq_nonneg _

private lemma frobeniusSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq M = 0 ↔ M = 0 := by
  rw [frobeniusSq_def]
  constructor
  · intro h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∑ j : Fin n, (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp

/-- Zero-loss characterization: `loss1 A B = 0 ↔ subspaceOfMatrix B ≤ subspaceOfMatrix A`. -/
theorem loss1_eq_zero_iff {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} (hA : A.rank = k) (hB : B.rank = p) :
    loss1 A B = 0 ↔ subspaceOfMatrix B ≤ subspaceOfMatrix A := by
  obtain ⟨Q_A, R_A, hQRA⟩ := exists_isReducedQR hA
  obtain ⟨Q_B, R_B, hQRB⟩ := exists_isReducedQR hB
  have hunitB : IsUnit R_B := isUnit_of_isReducedQR hQRB
  have hQRB' := (isReducedQR_def B Q_B R_B).mp hQRB
  have hQQB : Q_Bᵀ * Q_B = 1 := hQRB'.1
  have hARB : B = Q_B * R_B := hQRB'.2.2.2
  have hsubB : subspaceOfMatrix B = subspaceOfMatrix Q_B := by
    rw [hARB]
    exact subspaceOfMatrix_mul_unit Q_B hunitB.unit
  rw [← loss1OfQR_eq_loss1 hQRA hQRB, loss1OfQR_eq_frobeniusSq_orth_proj hQRA hQQB, hsubB,
    frobeniusSq_eq_zero_iff, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
  constructor
  · intro hP v hv
    rw [subspaceOfMatrix_eq_span_cols] at hv
    refine (Submodule.span_le.mpr ?_) hv
    rintro w ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← orthProjector_mulVec_eq_self_iff hA]
    ext i
    have hij := congrFun (congrFun hP i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hij.symm
  · intro hle
    ext i j
    have hcol : Q_B.col j ∈ subspaceOfMatrix A := by
      apply hle
      rw [subspaceOfMatrix_eq_span_cols]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hv := (orthProjector_mulVec_eq_self_iff hA (Q_B.col j)).mpr hcol
    have hij := congrFun hv i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hij.symm

/-- Subspace inclusion `S(B) ≤ S(A)` between full-column-rank matrices implies `p ≤ k`. -/
theorem rank_le_of_subspaceOfMatrix_le {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} (hA : A.rank = k) (hB : B.rank = p)
    (hsub : subspaceOfMatrix B ≤ subspaceOfMatrix A) : p ≤ k := by
  have hfin : Module.finrank ℝ (subspaceOfMatrix B) ≤ Module.finrank ℝ (subspaceOfMatrix A) :=
    Submodule.finrank_mono hsub
  have hfa : Module.finrank ℝ (subspaceOfMatrix A) = k := by
    rw [subspaceOfMatrix_eq_span_cols, ← Matrix.rank_eq_finrank_span_cols]
    exact hA
  have hfb : Module.finrank ℝ (subspaceOfMatrix B) = p := by
    rw [subspaceOfMatrix_eq_span_cols, ← Matrix.rank_eq_finrank_span_cols]
    exact hB
  omega

/-- Bundled Theorem 1(1) (`subreg.tex:127`): right-`GL` invariance, nonnegativity `0 ≤ loss1 A B`,
and `loss1 A B = 0 ↔ S(B) ≤ S(A)`. -/
theorem theorem1_part1 {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} (hA : A.rank = k) (hB : B.rank = p) :
    (∀ {A' : Matrix (Fin n) (Fin k) ℝ} {B' : Matrix (Fin n) (Fin p) ℝ},
      IsRightGLEquiv A' A → IsRightGLEquiv B' B → loss1 A' B' = loss1 A B) ∧
    0 ≤ loss1 A B ∧
    (loss1 A B = 0 ↔ subspaceOfMatrix B ≤ subspaceOfMatrix A) :=
  ⟨fun hAA' hBB' ↦ loss1_eq_of_isRightGLEquiv hAA' hBB',
    loss1_nonneg hA hB,
    loss1_eq_zero_iff hA hB⟩

/-- `loss1OfQR` is independent of both the choice of reduced QR factorizations and right `GL`
representatives (`subreg.tex:127`). -/
theorem loss1OfQR_eq_of_isReducedQR_isRightGLEquiv {n k p : ℕ}
    {A₁ A₂ Q₁ Q₂ : Matrix (Fin n) (Fin k) ℝ} {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ}
    {B₁ B₂ P₁ P₂ : Matrix (Fin n) (Fin p) ℝ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hA₁ : IsReducedQR A₁ Q₁ R₁) (hA₂ : IsReducedQR A₂ Q₂ R₂)
    (hB₁ : IsReducedQR B₁ P₁ S₁) (hB₂ : IsReducedQR B₂ P₂ S₂)
    (heqA : IsRightGLEquiv A₁ A₂) (heqB : IsRightGLEquiv B₁ B₂) :
    loss1OfQR Q₁ P₁ = loss1OfQR Q₂ P₂ := by
  rw [loss1OfQR_eq_loss1 hA₁ hB₁, loss1OfQR_eq_loss1 hA₂ hB₂,
    loss1_eq_of_isRightGLEquiv heqA heqB]

/-- Counterexample refuting the literal strict inequality `L(A, B) > 0` in
`eq:loss_properties` (`subreg.tex:75`, `arXiv:2509.23249v4`): when `S(B) ≤ S(A)`, `loss1 A B = 0`,
so `¬ (0 < loss1 A B)`. The sharp repair is `0 ≤ loss1 A B` (`loss1_nonneg`). -/
theorem not_always_loss1_pos :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ∃ B : Matrix (Fin 2) (Fin 1) ℝ,
      A.rank = 2 ∧ B.rank = 1 ∧ subspaceOfMatrix B ≤ subspaceOfMatrix A ∧ ¬ (0 < loss1 A B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  have hA : A.rank = 2 := by
    exact rank_eq_of_transpose_mul_self_eq_one (Q := A) (by simp [A])
  have hB : B.rank = 1 := by
    refine rank_eq_of_transpose_mul_self_eq_one ?_
    ext i j
    fin_cases i; fin_cases j
    norm_num [B, Matrix.mul_apply]
  have hsub : subspaceOfMatrix B ≤ subspaceOfMatrix A := by
    intro v _
    rw [mem_subspaceOfMatrix_iff]
    exact ⟨v, by simp [A]⟩
  have hzero : loss1 A B = 0 := (loss1_eq_zero_iff hA hB).mpr hsub
  exact ⟨A, B, hA, hB, hsub, by simp [hzero]⟩

end LossOne

/-! ### 3. Stochastic Least-Squares Loss `L_2` and Theorem 1(2–3) -/

section LossTwo

/-- The least-squares candidate `uStar = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (Q_B *ᵥ z))` achieves residual
norm equal to `‖(1 - P_A) *ᵥ (Q_B *ᵥ z)‖^2`. -/
theorem loss2_attained_at_leastSquares {n k p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) (z : Fin p → ℝ) :
    let uStar : Fin k → ℝ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (Q_B *ᵥ z))
    ‖(WithLp.toLp 2 (A *ᵥ uStar - Q_B *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ‖(WithLp.toLp 2 ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  intro uStar
  have hres : A *ᵥ uStar - Q_B *ᵥ z = -((1 - orthProjector A) *ᵥ (Q_B *ᵥ z)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub, orthProjector_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  rw [hres]
  simp only [WithLp.toLp_neg, norm_neg]

/-- Normal-equation optimality: `‖(1 - P_A) Q_B z‖_2^2` is the minimum (`IsLeast`) of
`‖A u - Q_B z‖_2^2` over `u ∈ ℝ^k`. -/
theorem isLeast_loss2 {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) (z : Fin p → ℝ) :
    IsLeast
      {d : ℝ | ∃ u : Fin k → ℝ,
        d = ‖(WithLp.toLp 2 (A *ᵥ u - Q_B *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2}
      (‖(WithLp.toLp 2 ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z)) : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  have hdet : IsUnit (Aᵀ * A).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_transpose_mul_self_of_rank_eq hA
  let uStar : Fin k → ℝ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (Q_B *ᵥ z))
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z))
  refine ⟨⟨uStar, (loss2_attained_at_leastSquares A Q_B z).symm⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ (u - uStar))
  have hdiff : (WithLp.toLp 2 (A *ᵥ u - Q_B *ᵥ z) : EuclideanSpace ℝ (Fin n)) = v - w := by
    ext i
    have hmul : A *ᵥ u - Q_B *ᵥ z = A *ᵥ (u - uStar) - (1 - orthProjector A) *ᵥ (Q_B *ᵥ z) := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, orthProjector_def,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      abel
    exact congrFun hmul i
  have hAt : Aᵀ * (1 - orthProjector A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, orthProjector_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᵀ A, ← Matrix.mul_assoc (Aᵀ * A), Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, sub_self]
  have horth : ⟪v, w⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hdot : (∑ i : Fin n, w.ofLp i * v.ofLp i) =
        ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z)) ⬝ᵥ (A *ᵥ (u - uStar)) := rfl
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hdot, Matrix.dotProduct_mulVec]
    nth_rw 2 [← Matrix.transpose_transpose A]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hAt, Matrix.zero_mulVec, zero_dotProduct]
  rw [hdiff, norm_sub_sq_real, horth, mul_zero, sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Projector identity for `L_2`: `L_2(A, Q_B; z) = ‖(I - P_A) Q_B z‖_2^2`
(`subreg.tex:391`). -/
theorem loss2_eq_norm_sq_orth_proj {n k p : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) (z : Fin p → ℝ) :
    loss2 A Q_B z =
      ‖(WithLp.toLp 2 ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [loss2_def]
  exact (isLeast_loss2 hA Q_B z).csInf_eq

/-- Theorem 1(2) (`subreg.tex:128`): `L_2(A, Q_B; z)` depends on `A` only through its right
`GL(k)` equivalence class `⌈A⌉`. -/
theorem loss2_eq_of_isRightGLEquiv {n k p : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (heq : IsRightGLEquiv A₁ A₂) (Q_B : Matrix (Fin n) (Fin p) ℝ) (z : Fin p → ℝ) :
    loss2 A₁ Q_B z = loss2 A₂ Q_B z := by
  rw [isRightGLEquiv_def] at heq
  rcases heq with ⟨G, rfl⟩
  rw [loss2_def, loss2_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(G : Matrix (Fin k) (Fin k) ℝ) *ᵥ u, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨((G⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ u, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp

/-- Theorem 1(3) (`subreg.tex:129`, `398-401`): for zero-mean, identity-covariance random vector
`z`, `𝔼_z[L_2(A, Q_B; z)] = L_1(A, B)`. -/
theorem integral_loss2_eq_loss1 {n k p : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {A : Matrix (Fin n) (Fin k) ℝ}
    {B Q_B : Matrix (Fin n) (Fin p) ℝ} {R_B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.rank = k) (hQRB : IsReducedQR B Q_B R_B) (z : Ω → Fin p → ℝ)
    (hint1 : ∀ i : Fin p, Integrable (fun ω ↦ z ω i))
    (hint2 : ∀ i j : Fin p, Integrable (fun ω ↦ z ω i * z ω j))
    (hmean : ∀ i : Fin p, ∫ ω, z ω i = 0)
    (hcov : ∀ i j : Fin p,
      ∫ ω, (z ω i - ∫ ω', z ω' i) * (z ω j - ∫ ω', z ω' j) = if i = j then 1 else 0) :
    ∫ ω, loss2 A Q_B (z ω) = loss1 A B := by
  obtain ⟨Q_A, R_A, hQRA⟩ := exists_isReducedQR hA
  have hQQB : Q_Bᵀ * Q_B = 1 := (isReducedQR_def B Q_B R_B).mp hQRB |>.1
  let M : Matrix (Fin n) (Fin p) ℝ := (1 - orthProjector A) * Q_B
  have hcov0 : ∀ i j : Fin p, ∫ ω, z ω i * z ω j = if i = j then 1 else 0 := by
    intro i j
    have hlin : (fun ω ↦ (z ω i - ∫ ω', z ω' i) * (z ω j - ∫ ω', z ω' j)) =
        fun ω ↦ z ω i * z ω j -
          ((∫ ω', z ω' j) * z ω i + (∫ ω', z ω' i) * z ω j -
            (∫ ω', z ω' i) * (∫ ω', z ω' j)) := by
      ext ω
      ring
    have hint_tail : Integrable (fun ω ↦ (∫ ω', z ω' j) * z ω i +
        (∫ ω', z ω' i) * z ω j - (∫ ω', z ω' i) * (∫ ω', z ω' j)) :=
      (((hint1 i).const_mul _).add ((hint1 j).const_mul _)).sub (integrable_const _)
    have hval := hcov i j
    rw [hlin, integral_sub (hint2 i j) hint_tail] at hval
    simpa [hmean i, hmean j] using hval
  have hpt : ∀ ω : Ω, loss2 A Q_B (z ω) =
      ∑ r : Fin n, ∑ i : Fin p, ∑ j : Fin p, (M r i * M r j) * (z ω i * z ω j) := by
    intro ω
    rw [loss2_eq_norm_sq_orth_proj hA, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : ((1 - orthProjector A) *ᵥ (Q_B *ᵥ z ω)) r = ∑ i : Fin p, M r i * z ω i := by
      rw [Matrix.mulVec_mulVec]
      rfl
    simp only [Real.norm_eq_abs, sq_abs]
    change (((1 - orthProjector A) *ᵥ (Q_B *ᵥ z ω)) r) ^ 2 = _
    rw [hmul, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  have hint_r : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, (M r i * M r j) * (z ω i * z ω j)) := by
    intro r _
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact (hint2 i j).const_mul (M r i * M r j)
  rw [integral_finsetSum _ hint_r]
  calc
    ∑ r : Fin n, ∫ ω, (∑ i : Fin p, ∑ j : Fin p, (M r i * M r j) * (z ω i * z ω j))
      = ∑ r : Fin n, ∑ i : Fin p, ∑ j : Fin p, (M r i * M r j) * ∫ ω, z ω i * z ω j := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hint2 i j).const_mul _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ (fun j _ ↦ (hint2 i j).const_mul _)]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ = ∑ r : Fin n, ∑ i : Fin p, (M r i) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [hcov0 i]
        simp [sq]
    _ = frobeniusSq M := (frobeniusSq_def M).symm
    _ = loss1OfQR Q_A Q_B := (loss1OfQR_eq_frobeniusSq_orth_proj hQRA hQQB).symm
    _ = loss1 A B := loss1OfQR_eq_loss1 hQRA hQRB

end LossTwo

/-! ### 4. Concrete Intended-Domain Probability Witness -/

section NonvacuityWitness

/-- Symmetric Rademacher probability measure on `Fin 1 → Bool` (assigning mass `1 / 2` to each of
`fun _ ↦ true` and `fun _ ↦ false`). -/
noncomputable def rademacherMeasure : Measure (Fin 1 → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ true) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ false)

/-- `rademacherMeasure` is a probability measure. -/
theorem isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  rw [rademacherMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp only [smul_eq_mul, mul_one]
  simpa using ENNReal.add_halves 1

/-- Joint non-vacuity witness for Theorem 1(1–3) on `n = 3, k = 2, p = 1` over the Rademacher
probability space `Fin 1 → Bool`, with `0 < loss1 A B` and `loss1 A B = 16 / 25`. -/
theorem theorem1_nonvacuity_witness :
    ∃ μ : Measure (Fin 1 → Bool),
      IsProbabilityMeasure μ ∧
      ∃ A Q_A : Matrix (Fin 3) (Fin 2) ℝ, ∃ R_A : Matrix (Fin 2) (Fin 2) ℝ,
      ∃ B Q_B : Matrix (Fin 3) (Fin 1) ℝ, ∃ R_B : Matrix (Fin 1) (Fin 1) ℝ,
      ∃ z : (Fin 1 → Bool) → Fin 1 → ℝ,
        A.rank = 2 ∧ B.rank = 1 ∧
        IsReducedQR A Q_A R_A ∧ IsReducedQR B Q_B R_B ∧
        (∀ i : Fin 1, Integrable (fun ω ↦ z ω i) μ) ∧
        (∀ i j : Fin 1, Integrable (fun ω ↦ z ω i * z ω j) μ) ∧
        (∀ i : Fin 1, ∫ ω, z ω i ∂μ = 0) ∧
        (∀ i j : Fin 1,
          ∫ ω, (z ω i - ∫ ω', z ω' i ∂μ) * (z ω j - ∫ ω', z ω' j ∂μ) ∂μ =
            if i = j then 1 else 0) ∧
        ∫ ω, loss2 A Q_B (z ω) ∂μ = loss1 A B ∧
        loss1 A B = 16 / 25 ∧
        0 < loss1 A B := by
  let _ : MeasureSpace (Fin 1 → Bool) := ⟨rademacherMeasure⟩
  let _ : IsProbabilityMeasure (ℙ : Measure (Fin 1 → Bool)) :=
    isProbabilityMeasure_rademacherMeasure
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![2, 1; 0, 3; 0, 0]
  let Q_A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let R_A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]
  let B : Matrix (Fin 3) (Fin 1) ℝ := !![0; 6 / 5; 8 / 5]
  let Q_B : Matrix (Fin 3) (Fin 1) ℝ := !![0; 3 / 5; 4 / 5]
  let R_B : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let z : (Fin 1 → Bool) → Fin 1 → ℝ := fun ω _ ↦ if ω 0 then 1 else -1
  have hQRA : IsReducedQR A Q_A R_A := by
    rw [isReducedQR_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Q_A, Matrix.mul_apply, Fin.sum_univ_three]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [R_A]
    · intro i
      fin_cases i <;> norm_num [R_A]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, Q_A, R_A, Matrix.mul_apply, Fin.sum_univ_two]
  have hQRB : IsReducedQR B Q_B R_B := by
    rw [isReducedQR_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      norm_num [Q_B, Matrix.mul_apply, Fin.sum_univ_three]
    · intro i j hij
      fin_cases i; fin_cases j; simp_all
    · intro i
      fin_cases i; norm_num [R_B]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, Q_B, R_B, Matrix.mul_apply]
  have hA : A.rank = 2 := rank_eq_of_isReducedQR hQRA
  have hB : B.rank = 1 := rank_eq_of_isReducedQR hQRB
  have hint : ∀ f : (Fin 1 → Bool) → ℝ, Integrable f rademacherMeasure :=
    fun _ ↦ Integrable.of_finite
  have hint_eq : ∀ f : (Fin 1 → Bool) → ℝ,
      ∫ ω, f ω ∂rademacherMeasure =
        (1 / 2 : ℝ) * f (fun _ ↦ true) + (1 / 2 : ℝ) * f (fun _ ↦ false) := by
    intro f
    rw [rademacherMeasure, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · norm_num
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hint1 : ∀ i : Fin 1, Integrable (fun ω ↦ z ω i) rademacherMeasure := fun _ ↦ hint _
  have hint2 : ∀ i j : Fin 1, Integrable (fun ω ↦ z ω i * z ω j) rademacherMeasure :=
    fun _ _ ↦ hint _
  have hmean : ∀ i : Fin 1, ∫ ω, z ω i ∂rademacherMeasure = 0 := by
    intro i
    rw [hint_eq]
    norm_num [z]
  have hcov : ∀ i j : Fin 1,
      ∫ ω, (z ω i - ∫ ω', z ω' i ∂rademacherMeasure) *
        (z ω j - ∫ ω', z ω' j ∂rademacherMeasure) ∂rademacherMeasure =
          if i = j then 1 else 0 := by
    intro i j
    fin_cases i; fin_cases j
    rw [hmean 0, hint_eq]
    norm_num [z]
  have heq : ∫ ω, loss2 A Q_B (z ω) ∂rademacherMeasure = loss1 A B :=
    integral_loss2_eq_loss1 hA hQRB z hint1 hint2 hmean hcov
  have hval : loss1 A B = 16 / 25 := by
    rw [← loss1OfQR_eq_loss1 hQRA hQRB, loss1OfQR_def, frobeniusSq_def]
    norm_num [Q_A, Q_B, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  exact ⟨rademacherMeasure, isProbabilityMeasure_rademacherMeasure, A, Q_A, R_A, B, Q_B, R_B, z,
    hA, hB, hQRA, hQRB, hint1, hint2, hmean, hcov, heq, hval, by rw [hval]; norm_num⟩

end NonvacuityWitness

end Papers.arxiv_2509_23249
