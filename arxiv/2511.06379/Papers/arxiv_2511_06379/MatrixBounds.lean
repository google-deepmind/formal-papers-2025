module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurBlockBounds

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Definiteness Bounds via Schur Complements

This module formalizes symmetric `2 × 2` block matrix definiteness bounds (`lemma:matrix-bounds`)
and the Euclidean operator-norm Schur complement upper bounds used in Step 4 of the proof of
mean-square practical exponential stability (`thm:pes-ms`) in Weber, Strachan, and Ebenbauer
(arXiv:2511.06379v1).

## Main declarations

- `Papers.arxiv_2511_06379.blockMatrix`, `blockMatrix_def`, `blockMatrix_apply`: the symmetric
  `2 × 2` block matrix `Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (Matrix.diagonal lam + R)`.
- `Papers.arxiv_2511_06379.schurComplementMatrix`, `stabilizingRateThreshold`, and
  `posDef_blockMatrix_of_gt_stabilizingRateThreshold`: Part (1) of `lemma:matrix-bounds`, showing
  positive definiteness of `blockMatrix M₁₁ M₁₂ R lam` whenever every rate `lam k` exceeds
  `λ_s := -λ_min(R - M₁₂ᵀ M₁₁⁻¹ M₁₂)`.
- `Papers.arxiv_2511_06379.shiftedSchurComplementMatrix`, `desiredRateThreshold`,
  `posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold`, and
  `posDef_blockMatrix_of_ge_desiredRateThreshold`: Part (2) of `lemma:matrix-bounds`, showing
  `blockMatrix M₁₁ M₁₂ R lam ⪰ μ • 1` (and strict positive definiteness for `0 < μ`) whenever
  `μ ∈ (0, λ_min(M₁₁))` and every rate `lam k` is at least
  `λ_d := μ - λ_min(R - M₁₂ᵀ (M₁₁ - μ • 1)⁻¹ M₁₂)`.
- `Papers.arxiv_2511_06379.dotProduct_mulVec_posDef_inv_le_of_l2OpNorm_le`,
  `minEigenvalue_sub_posDef_inv_ge_of_l2OpNorm_le`,
  `posDef_blockMatrix_of_l2OpNorm_bound`, and
  `posSemidef_blockMatrix_sub_smul_one_of_l2OpNorm_bound`: operator-norm Schur complement upper
  bounds and uniform rate sufficiency criteria from Step 4 of `thm:pes-ms`.

## Source correspondence

`src/statements/lemma.matrix-bounds.tex`,
`src/statements/lemma.matrix-bounds.proof.tex`, and
`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`):
- `lemma:matrix-bounds` (1): `posDef_blockMatrix_of_gt_stabilizingRateThreshold`.
- `lemma:matrix-bounds` (2): `posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold` and
  `posDef_blockMatrix_of_ge_desiredRateThreshold`.
- Step 4 of `thm:pes-ms` (operator-norm Schur upper bound and uniform thresholds `λ_s`, `λ_d`):
  `dotProduct_mulVec_posDef_inv_le_of_l2OpNorm_le`,
  `minEigenvalue_sub_posDef_inv_ge_of_l2OpNorm_le`, `posDef_blockMatrix_of_l2OpNorm_bound`, and
  `posSemidef_blockMatrix_sub_smul_one_of_l2OpNorm_bound`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_06379

/-! ### Symmetric `2 × 2` Block Matrix and Schur Complement Definitions -/

section Definitions

/-- Symmetric `2 × 2` block matrix
`[[M₁₁, M₁₂], [M₁₂ᵀ, diag(lam) + R]]` arising in the Lyapunov drift generator analysis. -/
def blockMatrix {m p : Type*} [DecidableEq p] (M₁₁ : Matrix m m ℝ) (M₁₂ : Matrix m p ℝ)
    (R : Matrix p p ℝ) (lam : p → ℝ) : Matrix (m ⊕ p) (m ⊕ p) ℝ :=
  Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (Matrix.diagonal lam + R)

/-- Unapplied definitional equation for `blockMatrix`. -/
theorem blockMatrix_def {m p : Type*} [DecidableEq p] (M₁₁ : Matrix m m ℝ) (M₁₂ : Matrix m p ℝ)
    (R : Matrix p p ℝ) (lam : p → ℝ) :
    blockMatrix M₁₁ M₁₂ R lam = Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (Matrix.diagonal lam + R) := by
  unfold blockMatrix; rfl

/-- Entrywise evaluation of `blockMatrix`. -/
@[simp] theorem blockMatrix_apply {m p : Type*} [DecidableEq p] (M₁₁ : Matrix m m ℝ)
    (M₁₂ : Matrix m p ℝ) (R : Matrix p p ℝ) (lam : p → ℝ) (i j : m ⊕ p) :
    blockMatrix M₁₁ M₁₂ R lam i j =
      Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (Matrix.diagonal lam + R) i j := by
  unfold blockMatrix; rfl

/-- Symmetry of `blockMatrix M₁₁ M₁₂ R lam` when `M₁₁` and `R` are real symmetric. -/
theorem isHermitian_blockMatrix {m p : Type*} [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.IsHermitian) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ) :
    (blockMatrix M₁₁ M₁₂ R lam).IsHermitian := by
  ext (i | i) (j | j)
  · simpa [blockMatrix_def] using hM₁₁.apply i j
  · simp [blockMatrix_def]
  · simp [blockMatrix_def]
  · have hD : (Matrix.diagonal lam + R).IsHermitian := (Matrix.isHermitian_diagonal lam).add hR
    simpa [blockMatrix_def] using hD.apply i j

/-- The Schur complement coupling term `K := M₁₂ᵀ * M₁₁⁻¹ * M₁₂` for positive-definite `M₁₁`. -/
noncomputable def schurComplementMatrix {m p : Type*} [Fintype m] [DecidableEq m]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ) : Matrix p p ℝ :=
  let _ := hM₁₁.isUnit.invertible
  M₁₂ᵀ * M₁₁⁻¹ * M₁₂

/-- Definitional equation for `schurComplementMatrix`. -/
theorem schurComplementMatrix_def {m p : Type*} [Fintype m] [DecidableEq m]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ) :
    schurComplementMatrix hM₁₁ M₁₂ = M₁₂ᵀ * M₁₁⁻¹ * M₁₂ := by
  unfold schurComplementMatrix; rfl

/-- Entrywise evaluation of `schurComplementMatrix`. -/
@[simp] theorem schurComplementMatrix_apply {m p : Type*} [Fintype m] [DecidableEq m]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ) (i j : p) :
    schurComplementMatrix hM₁₁ M₁₂ i j = (M₁₂ᵀ * M₁₁⁻¹ * M₁₂) i j := by
  unfold schurComplementMatrix; rfl

/-- Symmetry of `schurComplementMatrix hM₁₁ M₁₂`. -/
theorem isHermitian_schurComplementMatrix {m p : Type*} [Fintype m] [DecidableEq m]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ) :
    (schurComplementMatrix hM₁₁ M₁₂).IsHermitian := by
  rw [schurComplementMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial M₁₂]
  exact Matrix.isHermitian_conjTranspose_mul_mul (A := M₁₁⁻¹) M₁₂ hM₁₁.inv.isHermitian

/-- Stabilizing rate threshold `λ_s := -λ_min(R - M₁₂ᵀ * M₁₁⁻¹ * M₁₂)` from Part (1) of
`lemma:matrix-bounds`. -/
noncomputable def stabilizingRateThreshold {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) : ℝ :=
  -((hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := M₁₁⁻¹) M₁₂
    (by let _ := hM₁₁.isUnit.invertible; exact hM₁₁.inv.isHermitian))).minEigenvalue)

/-- Definitional equation for `stabilizingRateThreshold`. -/
theorem stabilizingRateThreshold_def {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) :
    stabilizingRateThreshold hM₁₁ M₁₂ hR =
      -((hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := M₁₁⁻¹) M₁₂
        (by let _ := hM₁₁.isUnit.invertible; exact hM₁₁.inv.isHermitian))).minEigenvalue) := by
  unfold stabilizingRateThreshold; rfl

/-- Shifted Schur complement coupling matrix `K̃_μ := M₁₂ᵀ * (M₁₁ - μ • 1)⁻¹ * M₁₂` for
`μ < λ_min(M₁₁)`. -/
noncomputable def shiftedSchurComplementMatrix {m p : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {μ : ℝ} (hμ : μ < hM₁₁.isHermitian.minEigenvalue) : Matrix p p ℝ :=
  let hA := hM₁₁.isHermitian.posDef_sub_smul_one hμ
  let _ := hA.isUnit.invertible
  M₁₂ᵀ * (M₁₁ - μ • 1)⁻¹ * M₁₂

/-- Definitional equation for `shiftedSchurComplementMatrix`. -/
theorem shiftedSchurComplementMatrix_def {m p : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {μ : ℝ} (hμ : μ < hM₁₁.isHermitian.minEigenvalue) :
    shiftedSchurComplementMatrix hM₁₁ M₁₂ hμ = M₁₂ᵀ * (M₁₁ - μ • 1)⁻¹ * M₁₂ := by
  unfold shiftedSchurComplementMatrix; rfl

/-- Desired decay rate threshold `λ_d := μ - λ_min(R - M₁₂ᵀ * (M₁₁ - μ • 1)⁻¹ * M₁₂)` from
Part (2) of `lemma:matrix-bounds`. -/
noncomputable def desiredRateThreshold {m p : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian)
    {μ : ℝ} (hμ : μ < hM₁₁.isHermitian.minEigenvalue) : ℝ :=
  μ - ((hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := (M₁₁ - μ • 1)⁻¹) M₁₂
    (by
      let hA := hM₁₁.isHermitian.posDef_sub_smul_one hμ
      let _ := hA.isUnit.invertible
      exact hA.inv.isHermitian))).minEigenvalue)

/-- Definitional equation for `desiredRateThreshold`. -/
theorem desiredRateThreshold_def {m p : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian)
    {μ : ℝ} (hμ : μ < hM₁₁.isHermitian.minEigenvalue) :
    desiredRateThreshold hM₁₁ M₁₂ hR hμ =
      μ - ((hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := (M₁₁ - μ • 1)⁻¹) M₁₂
        (by
          let hA := hM₁₁.isHermitian.posDef_sub_smul_one hμ
          let _ := hA.isUnit.invertible
          exact hA.inv.isHermitian))).minEigenvalue) := by
  unfold desiredRateThreshold; rfl

end Definitions

/-! ### Main Block Matrix Definiteness Bounds (`lemma:matrix-bounds`) -/

section BlockMatrixBounds

/-- **Part (1) of `lemma:matrix-bounds`**: if `M₁₁` is positive definite, `R` is real symmetric,
and every rate `lam k` satisfies `stabilizingRateThreshold hM₁₁ M₁₂ hR < lam k`, then
`blockMatrix M₁₁ M₁₂ R lam` is positive definite. -/
theorem posDef_blockMatrix_of_gt_stabilizingRateThreshold {m p : Type*} [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    (hlam : ∀ (_hp : Nonempty p) (k : p), stabilizingRateThreshold hM₁₁ M₁₂ hR < lam k) :
    (blockMatrix M₁₁ M₁₂ R lam).PosDef := by
  let _ := hM₁₁.isUnit.invertible
  rw [blockMatrix_def]
  exact hR.posDef_fromBlocks_diagonal_add hM₁₁ M₁₂ lam hlam

/-- **Part (2) of `lemma:matrix-bounds`**: if `M₁₁` is positive definite on a nonempty index type
`m`, `R` is real symmetric, `μ ∈ (0, λ_min(M₁₁))`, and every rate `lam k` satisfies
`desiredRateThreshold hM₁₁ M₁₂ hR hμ ≤ lam k`, then `blockMatrix M₁₁ M₁₂ R lam - μ • 1` is
positive semidefinite. -/
theorem posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold {m p : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    {μ : ℝ} (_hμ0 : 0 < μ) (hμ : μ < hM₁₁.isHermitian.minEigenvalue)
    (hlam : ∀ (_hp : Nonempty p) (k : p), desiredRateThreshold hM₁₁ M₁₂ hR hμ ≤ lam k) :
    (blockMatrix M₁₁ M₁₂ R lam - μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)).PosSemidef := by
  rw [blockMatrix_def]
  exact hR.posSemidef_fromBlocks_diagonal_add_sub_smul_one hM₁₁ M₁₂ lam hμ hlam

/-- **Positive definiteness corollary of Part (2) of `lemma:matrix-bounds`**: when `0 < μ` and
`blockMatrix M₁₁ M₁₂ R lam - μ • 1` is positive semidefinite, `blockMatrix M₁₁ M₁₂ R lam` is
positive definite. -/
theorem posDef_blockMatrix_of_ge_desiredRateThreshold {m p : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < hM₁₁.isHermitian.minEigenvalue)
    (hlam : ∀ (_hp : Nonempty p) (k : p), desiredRateThreshold hM₁₁ M₁₂ hR hμ ≤ lam k) :
    (blockMatrix M₁₁ M₁₂ R lam).PosDef := by
  have hpsd :=
    posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold hM₁₁ M₁₂ hR lam hμ0 hμ hlam
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockMatrix hM₁₁.isHermitian M₁₂ hR lam, fun z hz ↦ ?_⟩
  have hnonneg : 0 ≤ z ⬝ᵥ (blockMatrix M₁₁ M₁₂ R lam -
      μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)) *ᵥ z := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  have hdecomp : z ⬝ᵥ blockMatrix M₁₁ M₁₂ R lam *ᵥ z =
      z ⬝ᵥ (blockMatrix M₁₁ M₁₂ R lam - μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)) *ᵥ z +
        μ * (z ⬝ᵥ z) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_add_cancel]
  have hz_pos : 0 < z ⬝ᵥ z := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (z i)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  simp only [star_trivial]
  rw [hdecomp]
  linarith [mul_pos hμ0 hz_pos]

end BlockMatrixBounds

/-! ### Operator-Norm Schur Upper Bound for Step 4 of `thm:pes-ms` -/

section OperatorNormSchurBound

private lemma isHermitian_mul_posDef_inv_mul_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix p m ℝ) :
    (B * A⁻¹ * Bᵀ).IsHermitian := by
  have hB : (Bᵀ)ᴴ = B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hH := Matrix.isHermitian_conjTranspose_mul_mul (A := A⁻¹) Bᵀ hA.inv.isHermitian
  rwa [hB] at hH

private lemma l2_opNorm_mul_posDef_inv_mul_transpose_le {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Nonempty m] {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix p m ℝ)
    {C : ℝ} (hB : ‖B‖ ≤ C) :
    ‖B * A⁻¹ * Bᵀ‖ ≤ C ^ 2 * hA.isHermitian.minEigenvalue⁻¹ := by
  have hC0 : 0 ≤ C := (norm_nonneg B).trans hB
  have hinv_nonneg : 0 ≤ hA.isHermitian.minEigenvalue⁻¹ := inv_nonneg.mpr hA.minEigenvalue_pos.le
  have hBt : ‖Bᵀ‖ = ‖B‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖B * A⁻¹ * Bᵀ‖ ≤ ‖B * A⁻¹‖ * ‖Bᵀ‖ := Matrix.l2_opNorm_mul (B * A⁻¹) Bᵀ
    _ ≤ (‖B‖ * ‖A⁻¹‖) * ‖Bᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul B A⁻¹) (norm_nonneg Bᵀ)
    _ = ‖B‖ ^ 2 * hA.isHermitian.minEigenvalue⁻¹ := by
        rw [hBt, hA.l2_opNorm_inv_eq_inv_minEigenvalue]; ring
    _ ≤ C ^ 2 * hA.isHermitian.minEigenvalue⁻¹ := by
        gcongr

/-- **Quadratic-form upper bound for `B * A⁻¹ * Bᵀ` via Euclidean operator norm**: if `A` is
positive definite on a nonempty index type `m` and `‖B‖ ≤ C`, then
`x ⬝ᵥ (B * A⁻¹ * Bᵀ) *ᵥ x ≤ (C ^ 2 * λ_min(A)⁻¹) * (x ⬝ᵥ x)` for all `x : p → ℝ`. -/
theorem dotProduct_mulVec_posDef_inv_le_of_l2OpNorm_le {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Nonempty m] {A : Matrix m m ℝ} (hA : A.PosDef)
    (B : Matrix p m ℝ) {C : ℝ} (hB : ‖B‖ ≤ C) (x : p → ℝ) :
    x ⬝ᵥ (B * A⁻¹ * Bᵀ) *ᵥ x ≤ (C ^ 2 * hA.isHermitian.minEigenvalue⁻¹) * (x ⬝ᵥ x) := by
  classical
  by_cases hp : Nonempty p
  · have := hp
    have hK := isHermitian_mul_posDef_inv_mul_transpose hA B
    have hnorm := l2_opNorm_mul_posDef_inv_mul_transpose_le hA B hB
    have hmax_le : hK.maxEigenvalue ≤ ‖B * A⁻¹ * Bᵀ‖ := by
      rw [hK.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
      exact (le_abs_self _).trans (le_max_right _ _)
    have hx_nonneg : 0 ≤ x ⬝ᵥ x := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hdot := hK.dotProduct_le_maxEigenvalue_mul x
    exact hdot.trans (mul_le_mul_of_nonneg_right (hmax_le.trans hnorm) hx_nonneg)
  · have hEmpty : IsEmpty p := not_nonempty_iff.mp hp
    simp [Subsingleton.elim x 0]

/-- **Minimum eigenvalue lower bound for `R - B * A⁻¹ * Bᵀ` via Euclidean operator norm** (Step 4
of `thm:pes-ms`): if `A` is positive definite on `m`, `R` is real symmetric on `p`, and
`‖B‖ ≤ C`, then `λ_min(R) - C ^ 2 * λ_min(A)⁻¹ ≤ λ_min(R - B * A⁻¹ * Bᵀ)`. -/
theorem minEigenvalue_sub_posDef_inv_ge_of_l2OpNorm_le {m p : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype p] [DecidableEq p] [Nonempty p]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix p m ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) {C : ℝ} (hB : ‖B‖ ≤ C) :
    hR.minEigenvalue - C ^ 2 * hA.isHermitian.minEigenvalue⁻¹ ≤
      (hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := A⁻¹) Bᵀ
        hA.inv.isHermitian)).minEigenvalue := by
  have hB' : (Bᵀ)ᴴ = B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hK : ((Bᵀ)ᴴ * A⁻¹ * Bᵀ).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul (A := A⁻¹) Bᵀ hA.inv.isHermitian
  obtain ⟨i, hi⟩ := hK.neg.isLeast_range_eigenvalues_minEigenvalue.1
  let v : p → ℝ := (hK.neg.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hK.neg.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hK.neg.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using h1
  have hv_eig : (-((Bᵀ)ᴴ * A⁻¹ * Bᵀ)) *ᵥ v = hK.neg.minEigenvalue • v := by
    have h1 := hK.neg.mulVec_eigenvectorBasis i
    rw [hi] at h1
    simpa [v] using h1
  have hquad : v ⬝ᵥ ((Bᵀ)ᴴ * A⁻¹ * Bᵀ) *ᵥ v ≤ C ^ 2 * hA.isHermitian.minEigenvalue⁻¹ := by
    rw [hB']
    simpa only [hv_norm, mul_one] using
      dotProduct_mulVec_posDef_inv_le_of_l2OpNorm_le hA B hB v
  have hneg_ge : -(C ^ 2 * hA.isHermitian.minEigenvalue⁻¹) ≤ hK.neg.minEigenvalue := by
    have hval : hK.neg.minEigenvalue = -(v ⬝ᵥ ((Bᵀ)ᴴ * A⁻¹ * Bᵀ) *ᵥ v) := by
      have h2 : v ⬝ᵥ (-((Bᵀ)ᴴ * A⁻¹ * Bᵀ)) *ᵥ v = hK.neg.minEigenvalue := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      rw [Matrix.neg_mulVec, dotProduct_neg] at h2
      linarith
    linarith
  have hweyl := hR.le_minEigenvalue_add hK.neg
  have hcongr : (hR.add hK.neg).minEigenvalue = (hR.sub hK).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (sub_eq_add_neg _ _).symm (hR.add hK.neg) (hR.sub hK)
  linarith

private lemma minEigenvalue_sub_smul_one_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (μ : ℝ)
    (hAμ : (A - μ • (1 : Matrix m m ℝ)).IsHermitian) :
    hAμ.minEigenvalue = hA.minEigenvalue - μ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v : m → ℝ := (hA.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, dotProduct, Real.norm_eq_abs, sq] using h1
    have hv_eig : A *ᵥ v = hA.minEigenvalue • v := by
      have h1 := hA.mulVec_eigenvectorBasis i
      rw [hi] at h1
      simpa [v] using h1
    have hlow := hAμ.minEigenvalue_mul_dotProduct_le v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hv_eig, dotProduct_smul, smul_eq_mul,
      hv_norm, mul_one, mul_one, mul_one] at hlow
    exact hlow
  · obtain ⟨i, hi⟩ := hAμ.isLeast_range_eigenvalues_minEigenvalue.1
    let v : m → ℝ := (hAμ.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hAμ.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hAμ.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, dotProduct, Real.norm_eq_abs, sq] using h1
    have hv_eig : (A - μ • (1 : Matrix m m ℝ)) *ᵥ v = hAμ.minEigenvalue • v := by
      have h1 := hAμ.mulVec_eigenvectorBasis i
      rw [hi] at h1
      simpa [v] using h1
    have hlow := hA.minEigenvalue_mul_dotProduct_le v
    have hquad : v ⬝ᵥ (A - μ • (1 : Matrix m m ℝ)) *ᵥ v = hAμ.minEigenvalue := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad
    rw [hv_norm, mul_one] at hlow
    linarith

/-- **Uniform positive-definiteness criterion via `‖M₁₂‖ ≤ C`** (Step 4 of `thm:pes-ms`, case
(a)): if `‖M₁₂‖ ≤ C` and every rate satisfies
`-λ_min(R) + C ^ 2 * λ_min(M₁₁)⁻¹ < lam k`, then `blockMatrix M₁₁ M₁₂ R lam` is positive
definite. -/
theorem posDef_blockMatrix_of_l2OpNorm_bound {m p : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ) {C : ℝ} (hM₁₂ : ‖M₁₂‖ ≤ C)
    (hlam : ∀ (_hp : Nonempty p) (k : p),
      -hR.minEigenvalue + C ^ 2 * hM₁₁.isHermitian.minEigenvalue⁻¹ < lam k) :
    (blockMatrix M₁₁ M₁₂ R lam).PosDef := by
  refine posDef_blockMatrix_of_gt_stabilizingRateThreshold hM₁₁ M₁₂ hR lam fun hp k ↦ ?_
  have := hp
  have hBt : ‖M₁₂ᵀ‖ ≤ C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hM₁₂
  have hmin := minEigenvalue_sub_posDef_inv_ge_of_l2OpNorm_le hM₁₁ M₁₂ᵀ hR hBt
  have hcongr :
      (hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := M₁₁⁻¹) M₁₂ᵀᵀ
        hM₁₁.inv.isHermitian)).minEigenvalue =
        (hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := M₁₁⁻¹) M₁₂
          hM₁₁.inv.isHermitian)).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (by rw [Matrix.transpose_transpose]) _ _
  have hthresh : stabilizingRateThreshold hM₁₁ M₁₂ hR ≤
      -hR.minEigenvalue + C ^ 2 * hM₁₁.isHermitian.minEigenvalue⁻¹ := by
    rw [stabilizingRateThreshold_def]
    linarith [hmin, hcongr]
  exact hthresh.trans_lt (hlam hp k)

/-- **Uniform shifted positive-semidefiniteness criterion via `‖M₁₂‖ ≤ C`** (Step 4 of
`thm:pes-ms`, case (b)): if `μ ∈ (0, λ_min(M₁₁))`, `‖M₁₂‖ ≤ C`, and every rate satisfies
`μ - λ_min(R) + C ^ 2 * (λ_min(M₁₁) - μ)⁻¹ ≤ lam k`, then
`blockMatrix M₁₁ M₁₂ R lam - μ • 1` is positive semidefinite. -/
theorem posSemidef_blockMatrix_sub_smul_one_of_l2OpNorm_bound {m p : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    {μ C : ℝ} (hμ0 : 0 < μ) (hμ : μ < hM₁₁.isHermitian.minEigenvalue) (hM₁₂ : ‖M₁₂‖ ≤ C)
    (hlam : ∀ (_hp : Nonempty p) (k : p),
      μ - hR.minEigenvalue + C ^ 2 * (hM₁₁.isHermitian.minEigenvalue - μ)⁻¹ ≤ lam k) :
    (blockMatrix M₁₁ M₁₂ R lam - μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)).PosSemidef := by
  refine posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold hM₁₁ M₁₂ hR lam hμ0 hμ
    fun hp k ↦ ?_
  have := hp
  have hAμ : (M₁₁ - μ • (1 : Matrix m m ℝ)).PosDef := hM₁₁.isHermitian.posDef_sub_smul_one hμ
  have hBt : ‖M₁₂ᵀ‖ ≤ C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hM₁₂
  have hmin := minEigenvalue_sub_posDef_inv_ge_of_l2OpNorm_le hAμ M₁₂ᵀ hR hBt
  have hshift := minEigenvalue_sub_smul_one_eq hM₁₁.isHermitian μ hAμ.isHermitian
  have hcongr :
      (hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := (M₁₁ - μ • 1)⁻¹) M₁₂ᵀᵀ
        hAμ.inv.isHermitian)).minEigenvalue =
        (hR.sub (Matrix.isHermitian_conjTranspose_mul_mul (A := (M₁₁ - μ • 1)⁻¹) M₁₂
          hAμ.inv.isHermitian)).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (by rw [Matrix.transpose_transpose]) _ _
  have hthresh : desiredRateThreshold hM₁₁ M₁₂ hR hμ ≤
      μ - hR.minEigenvalue + C ^ 2 * (hM₁₁.isHermitian.minEigenvalue - μ)⁻¹ := by
    rw [desiredRateThreshold_def]
    rw [hshift] at hmin
    linarith [hmin, hcongr]
  exact hthresh.trans (hlam hp k)

/-- **Uniform shifted positive-semidefiniteness with additive coupling decomposition**
`M₁₂ = M₁₂c + M₁₂v` (Step 4 of `thm:pes-ms`): when `‖M₁₂v‖ ≤ aMax`, setting
`C := ‖M₁₂c‖ + aMax` gives a time-independent rate threshold
`μ - λ_min(R) + (‖M₁₂c‖ + aMax) ^ 2 * (λ_min(M₁₁) - μ)⁻¹ ≤ lam k` guaranteeing
`blockMatrix M₁₁ (M₁₂c + M₁₂v) R lam - μ • 1` is positive semidefinite. -/
theorem posSemidef_blockMatrix_sub_smul_one_of_add_l2OpNorm_bound {m p : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype p] [DecidableEq p]
    {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) (M₁₂c M₁₂v : Matrix m p ℝ)
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    {μ aMax : ℝ} (hμ0 : 0 < μ) (hμ : μ < hM₁₁.isHermitian.minEigenvalue) (hv : ‖M₁₂v‖ ≤ aMax)
    (hlam : ∀ (_hp : Nonempty p) (k : p),
      μ - hR.minEigenvalue + (‖M₁₂c‖ + aMax) ^ 2 * (hM₁₁.isHermitian.minEigenvalue - μ)⁻¹ ≤
        lam k) :
    (blockMatrix M₁₁ (M₁₂c + M₁₂v) R lam - μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)).PosSemidef :=
  posSemidef_blockMatrix_sub_smul_one_of_l2OpNorm_bound hM₁₁ (M₁₂c + M₁₂v) hR lam hμ0 hμ
    ((norm_add_le M₁₂c M₁₂v).trans (add_le_add_right hv _)) hlam

end OperatorNormSchurBound

end Papers.arxiv_2511_06379
