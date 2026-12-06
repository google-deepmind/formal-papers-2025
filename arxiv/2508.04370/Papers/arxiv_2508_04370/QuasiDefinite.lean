module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real

/-!
# Quasi-Definite Block Matrices, Pivot Elimination, and Dynamic Pivot Regularisation

This module formalizes Subsection 4.6 ("Quasi-definiteness and signs of the pivots") of Zanetti and
Gondzio (`arXiv:2508.04370v1`) under standard Lean axioms over arbitrary finite index types
`{n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]` on canonical `Matrix` carriers:

1. **Symmetric quasi-definite block matrices**:
   `quasiDefBlock M₁₁ M₂₁ M₂₂` and `IsQuasiDefiniteBlock K`, proving positive definiteness of the
   `(2,2)` Schur complement (`IsQuasiDefiniteBlock.posDef_schur₂₂`), negative definiteness of the
   `(1,1)` Schur complement (`IsQuasiDefiniteBlock.neg_posDef_schur₁₁`), nonsingularity
   (`IsQuasiDefiniteBlock.isUnit`), strict diagonal signs (`IsQuasiDefiniteBlock.diag₁₁_neg`,
   `IsQuasiDefiniteBlock.diag₂₂_pos`), and Haynsworth inertia counts
   (`IsQuasiDefiniteBlock.signature_eq`, `IsQuasiDefiniteBlock.sigPos_eq`,
   `IsQuasiDefiniteBlock.sigNeg_eq`, `IsQuasiDefiniteBlock.finrank_radical_eq_zero`).
2. **Pivot-elimination stage matrices and Schur complement preservation**:
   `pivotStageMatrix`, `IsNegPivotStructure`, `negPivotLeadBlock`, `IsNegDefLeadBlock`, and the
   rank-one Schur complement blocks `schurBlock11`, `schurBlock21`, `schurBlock22`, and
   `pivotSchurComplement`, establishing that eliminating a negative pivot from the `(1,1)` block
   (`quasidefinite_pivotSchurComplement_of_neg_pivot`) or a positive pivot from the `(2,2)` block
   (`quasidefinite_schur_of_pos_pivot`) preserves quasi-definiteness.
3. **Perturbed-pivot quadratic identity, blow-up, and sign-flip spread**:
   completion-of-square and telescoping identities (`perturbed_pivot_telescoping_identity`), the
   sharp perturbed-pivot quadratic inequality (`perturbed_pivot_quadForm_lt_zero_iff`,
   `perturbed_pivot_quadForm_nonpos`, `perturbed_pivot_bound_and_coeff_neg`,
   `perturbed_pivot_zero_vec_counterexample`), unbounded positive growth as a perturbed negative
   pivot approaches zero (`exists_perturbed_schurBlock11_quadForm_gt`), and spread of
   indefiniteness to the `(2,2)` block under a positive sign flip
   (`pos_pivot_perturbation_spreads_indefiniteness`).
4. **Diagonal-sign regularisation bound, boundary sharpness, and strictness**:
   `pivotRegRatio` and `pivotRegMax`, proving the exact strict inequality characterization
   `schur_diag_strict_signs_iff` and `schurBlock11_diag_neg_iff_lt_abs`
   (`∀ j, pivotRegRatio q₁ M₁₁ j < |p|`), the non-strict characterization
   `schur_diag_nonpos_iff_le_pivotRegMax` (`pivotRegMax q₁ M₁₁ ≤ |p|`), an explicit non-diagonal
   `5 × 5` boundary counterexample (`prop_regularise_boundary_counterexample`) at equality, and an
   explicit non-diagonal witness (`exists_strict_diag_signs_not_quasidefinite`) showing that strict
   diagonal signs do not imply quasi-definiteness of the Schur complement.

## Main declarations

* `Papers.arxiv_2508_04370.quasiDefBlock`, `Papers.arxiv_2508_04370.IsQuasiDefiniteBlock`:
  symmetric `2 × 2` block matrices and the quasi-definiteness predicate `M₁₁ ≺ 0`, `M₂₂ ≻ 0`.
* `Papers.arxiv_2508_04370.IsQuasiDefiniteBlock.posDef_schur₂₂`,
  `Papers.arxiv_2508_04370.IsQuasiDefiniteBlock.neg_posDef_schur₁₁`,
  `Papers.arxiv_2508_04370.IsQuasiDefiniteBlock.isUnit`,
  `Papers.arxiv_2508_04370.IsQuasiDefiniteBlock.signature_eq`:
  definiteness of both Schur complements, invertibility, and Haynsworth inertia.
* `Papers.arxiv_2508_04370.pivotStageMatrix`, `Papers.arxiv_2508_04370.IsNegPivotStructure`,
  `Papers.arxiv_2508_04370.negPivotLeadBlock`, `Papers.arxiv_2508_04370.IsNegDefLeadBlock`:
  single-pivot elimination stage structure and negative definiteness of the leading block.
* `Papers.arxiv_2508_04370.schurBlock11`, `Papers.arxiv_2508_04370.schurBlock21`,
  `Papers.arxiv_2508_04370.schurBlock22`, `Papers.arxiv_2508_04370.pivotSchurComplement`,
  `Papers.arxiv_2508_04370.pivotSchurComplement_eq_schur`:
  rank-one Schur complement blocks and agreement with matrix block elimination.
* `Papers.arxiv_2508_04370.quasidefinite_pivotSchurComplement`,
  `Papers.arxiv_2508_04370.quasidefinite_pivotSchurComplement_of_neg_pivot`,
  `Papers.arxiv_2508_04370.quasidefinite_schur_of_pos_pivot`,
  `Papers.arxiv_2508_04370.exists_posPivot_quasidefinite_witness`:
  preservation of quasi-definiteness under negative and positive pivot elimination and
  positive-pivot non-vacuity witness.
* `Papers.arxiv_2508_04370.perturbed_pivot_telescoping_identity`,
  `Papers.arxiv_2508_04370.perturbed_pivot_quadForm_lt_zero_iff`,
  `Papers.arxiv_2508_04370.perturbed_pivot_quadForm_nonpos`,
  `Papers.arxiv_2508_04370.perturbed_pivot_bound_and_coeff_neg`,
  `Papers.arxiv_2508_04370.perturbed_pivot_zero_vec_counterexample`,
  `Papers.arxiv_2508_04370.exists_perturbed_schurBlock11_quadForm_gt`,
  `Papers.arxiv_2508_04370.pos_pivot_perturbation_spreads_indefiniteness`:
  perturbed-pivot identity, strict and non-strict inequalities, zero-vector witness, blow-up, and
  sign-flip spread.
* `Papers.arxiv_2508_04370.pivotRegRatio`, `Papers.arxiv_2508_04370.pivotRegMax`,
  `Papers.arxiv_2508_04370.schurBlock11_diag_neg_iff_lt_abs`,
  `Papers.arxiv_2508_04370.schur_diag_strict_signs_iff`,
  `Papers.arxiv_2508_04370.schur_diag_nonpos_iff_le_pivotRegMax`,
  `Papers.arxiv_2508_04370.pivotSchurComplement_diag_strict_signs_iff`,
  `Papers.arxiv_2508_04370.pivotSchurComplement_diag_nonpos_pos_iff`,
  `Papers.arxiv_2508_04370.prop_regularise_boundary_counterexample`,
  `Papers.arxiv_2508_04370.exists_strict_diag_signs_not_quasidefinite`:
  diagonal-sign regularisation threshold, boundary counterexample, and strictness witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`), Subsection 3.2
(`main.tex:273`, Eq. (8)) and Subsection 4.6 ("Quasi-definiteness and signs of the
pivots", `main.tex:433–575`):
* Lines 273, 433–435, 515 (quasi-definite block matrices, nonsingularity, diagonal signs, and
  inertia): `quasiDefBlock`, `IsQuasiDefiniteBlock`, `IsQuasiDefiniteBlock.posDef_schur₂₂`,
  `IsQuasiDefiniteBlock.neg_posDef_schur₁₁`, `IsQuasiDefiniteBlock.isUnit`,
  `IsQuasiDefiniteBlock.diag₁₁_neg`, `IsQuasiDefiniteBlock.diag₂₂_pos`,
  `IsQuasiDefiniteBlock.signature_eq`, `IsQuasiDefiniteBlock.sigPos_eq`,
  `IsQuasiDefiniteBlock.sigNeg_eq`, `IsQuasiDefiniteBlock.finrank_radical_eq_zero`.
* Assumption 1 (`main.tex:463–474`): `pivotStageMatrix`, `IsNegPivotStructure`.
* Assumption 2 (`main.tex:477–483, 493–511`): `negPivotLeadBlock`, `IsNegDefLeadBlock`,
  `isNegDefLeadBlock_iff_quadForm`, `IsNegDefLeadBlock.pivot_neg`, `IsNegDefLeadBlock.neg_posDef`.
* Proposition 1 and positive-pivot counterpart (`main.tex:485–515`): `schurBlock11`,
  `schurBlock21`, `schurBlock22`, `pivotSchurComplement`, `pivotSchurComplement_eq_schur`,
  `quasidefinite_pivotSchurComplement`, `quasidefinite_pivotSchurComplement_of_neg_pivot`,
  `posPivotStageMatrix`, `posPivotTrailBlock`, `IsPosDefTrailBlock`,
  `posPivotStageMatrix_schur_eq`, `quasidefinite_schur_of_pos_pivot`,
  `exists_posPivot_quasidefinite_witness`.
* Proposition 2 and discussion (`main.tex:522–546`):
  `leadBlock_quadForm_completion_of_squares`, `perturbed_pivot_telescoping_identity`,
  `perturbed_pivot_completion_of_squares`, `perturbed_pivot_quadForm_lt_zero_iff`,
  `perturbed_pivot_quadForm_nonpos`, `perturbed_pivot_bound_and_coeff_neg`,
  `perturbed_pivot_zero_vec_counterexample`, `exists_perturbed_schurBlock11_quadForm_gt`,
  `pos_pivot_perturbation_spreads_indefiniteness`.
  In the source text, Proposition 2 states the strict inequality
  `xᵀ (M₁₁ - p̃⁻¹ q₁ q₁ᵀ) x + ((p̄ - p̃)/(p̄ p̃)) (q₁ᵀ x)² < 0` under the standard definiteness
  domain convention `x ≠ 0` (`perturbed_pivot_quadForm_lt_zero_iff`,
  `perturbed_pivot_bound_and_coeff_neg`), while at `x = 0` the homogeneous expression vanishes
  (`perturbed_pivot_zero_vec_counterexample`) and the non-strict bound `≤ 0` holds for all `x`
  (`perturbed_pivot_quadForm_nonpos`).
* Proposition 3 and discussion (`main.tex:548–568`): `pivotRegRatio`,
  `pivotRegMax`, `schurBlock11_diag_neg_iff_lt_abs`, `schur_diag_strict_signs_iff`,
  `schur_diag_nonpos_iff_le_pivotRegMax`, `pivotSchurComplement_diag_strict_signs_iff`,
  `pivotSchurComplement_diag_nonpos_pos_iff`, `prop_regularise_boundary_counterexample`,
  `exists_strict_diag_signs_not_quasidefinite`.

## Formalization notes

* In `arXiv:2508.04370v1`, Subsection 4.6, Proposition 3 (`main.tex:551–566`),
  the statement writes the non-strict threshold `|p| ≥ max_j (q₁)_j² / -(M₁₁)_{jj}` while the proof
  (`main.tex:563–565`) equates strict negativity of the updated `(1,1)` diagonal entries
  `(M₁₁)_{jj} - p⁻¹ (q₁)_j² < 0` with `(M₁₁)_{jj} + |p|⁻¹ (q₁)_j² < 0`, which rearranges to the
  strict inequality `|p| > max_j (q₁)_j² / -(M₁₁)_{jj}`. At boundary equality
  `|p| = max_j (q₁)_j² / -(M₁₁)_{jj}`, an attaining `(1,1)` diagonal entry of the Schur complement
  equals `0` rather than being strictly negative (`prop_regularise_boundary_counterexample`), while
  the non-strict bound characterizes nonpositivity `≤ 0` (`schur_diag_nonpos_iff_le_pivotRegMax`,
  `pivotSchurComplement_diag_nonpos_pos_iff`) and the strict bound characterizes `< 0`
  (`schur_diag_strict_signs_iff`, `pivotSchurComplement_diag_strict_signs_iff`).
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### 1. Symmetric quasi-definite block matrices -/

section QuasiDefiniteBlock

/-- Symmetric `2 × 2` partitioned matrix `[[M₁₁, M₂₁ᵀ], [M₂₁, M₂₂]]` over `ℝ`. -/
@[nolint defsWithUnderscore]
def quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks M₁₁ M₂₁ᵀ M₂₁ M₂₂

/-- Definitional equation for `quasiDefBlock`. -/
theorem quasiDefBlock_def {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    quasiDefBlock M₁₁ M₂₁ M₂₂ = Matrix.fromBlocks M₁₁ M₂₁ᵀ M₂₁ M₂₂ :=
  by rfl

@[simp, grind =]
theorem toBlocks₁₁_quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    (quasiDefBlock M₁₁ M₂₁ M₂₂).toBlocks₁₁ = M₁₁ :=
  by rfl

@[simp, grind =]
theorem toBlocks₁₂_quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    (quasiDefBlock M₁₁ M₂₁ M₂₂).toBlocks₁₂ = M₂₁ᵀ :=
  by rfl

@[simp, grind =]
theorem toBlocks₂₁_quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    (quasiDefBlock M₁₁ M₂₁ M₂₂).toBlocks₂₁ = M₂₁ :=
  by rfl

@[simp, grind =]
theorem toBlocks₂₂_quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    (quasiDefBlock M₁₁ M₂₁ M₂₂).toBlocks₂₂ = M₂₂ :=
  by rfl

@[simp, grind =]
theorem transpose_quasiDefBlock {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    (quasiDefBlock M₁₁ M₂₁ M₂₂)ᵀ = quasiDefBlock M₁₁ᵀ M₂₁ M₂₂ᵀ := by
  simp [quasiDefBlock, Matrix.fromBlocks_transpose]

@[grind =]
theorem isSymm_quasiDefBlock_iff {n₁ n₂ : Type*} {M₁₁ : Matrix n₁ n₁ ℝ} {M₂₁ : Matrix n₂ n₁ ℝ}
    {M₂₂ : Matrix n₂ n₂ ℝ} :
    (quasiDefBlock M₁₁ M₂₁ M₂₂).IsSymm ↔ M₁₁.IsSymm ∧ M₂₂.IsSymm := by
  simp [Matrix.IsSymm, quasiDefBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]

/-- A partitioned real matrix `K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ` is symmetric quasi-definite if `K`
is symmetric, its `(1,1)` block `K.toBlocks₁₁` is negative definite (`(-K.toBlocks₁₁).PosDef`), and
its `(2,2)` block `K.toBlocks₂₂` is positive definite (`K.toBlocks₂₂.PosDef`). -/
@[nolint defsWithUnderscore]
def IsQuasiDefiniteBlock {n₁ n₂ : Type*} (K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Prop :=
  K.IsSymm ∧ (-K.toBlocks₁₁).PosDef ∧ K.toBlocks₂₂.PosDef

/-- Definitional equation for `IsQuasiDefiniteBlock`. -/
theorem isQuasiDefiniteBlock_def {n₁ n₂ : Type*} (K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    IsQuasiDefiniteBlock K ↔ K.IsSymm ∧ (-K.toBlocks₁₁).PosDef ∧ K.toBlocks₂₂.PosDef :=
  Iff.rfl

private theorem isSymm_of_neg_posDef {n : Type*} {A : Matrix n n ℝ} (h : (-A).PosDef) :
    A.IsSymm := by
  have hsymm : (-A).IsSymm := Matrix.isHermitian_iff_isSymm.mp h.isHermitian
  simpa [Matrix.IsSymm] using congrArg Neg.neg hsymm.eq

@[grind =]
theorem isQuasiDefiniteBlock_fromBlocks_iff {n₁ n₂ : Type*} {A : Matrix n₁ n₁ ℝ}
    {B : Matrix n₁ n₂ ℝ} {C : Matrix n₂ n₁ ℝ} {D : Matrix n₂ n₂ ℝ} :
    IsQuasiDefiniteBlock (Matrix.fromBlocks A B C D) ↔
      B = Cᵀ ∧ (-A).PosDef ∧ D.PosDef := by
  refine ⟨fun ⟨hs, hA, hD⟩ ↦ ?_, fun ⟨hBC, hA, hD⟩ ↦ ?_⟩
  · have hblk : Matrix.fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ = Matrix.fromBlocks A B C D := by
      simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using hs
    exact ⟨(Matrix.fromBlocks_inj.mp hblk).2.1.symm, hA, hD⟩
  · subst hBC
    have hAsymm : A.IsSymm := isSymm_of_neg_posDef hA
    have hDsymm : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
    refine ⟨?_, hA, hD⟩
    simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hAsymm.eq, hDsymm.eq]

@[grind =]
theorem isQuasiDefiniteBlock_quasiDefBlock_iff {n₁ n₂ : Type*} {M₁₁ : Matrix n₁ n₁ ℝ}
    {M₂₁ : Matrix n₂ n₁ ℝ} {M₂₂ : Matrix n₂ n₂ ℝ} :
    IsQuasiDefiniteBlock (quasiDefBlock M₁₁ M₂₁ M₂₂) ↔ (-M₁₁).PosDef ∧ M₂₂.PosDef := by
  simp [quasiDefBlock, isQuasiDefiniteBlock_fromBlocks_iff]

namespace IsQuasiDefiniteBlock

theorem isSymm {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) : K.IsSymm :=
  hK.1

theorem neg_toBlocks₁₁_posDef {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) : (-K.toBlocks₁₁).PosDef :=
  hK.2.1

theorem toBlocks₂₂_posDef {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) : K.toBlocks₂₂.PosDef :=
  hK.2.2

theorem toBlocks₁₂_eq_transpose {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) : K.toBlocks₁₂ = K.toBlocks₂₁ᵀ := by
  have hfb := K.fromBlocks_toBlocks
  rw [← hfb] at hK
  exact (isQuasiDefiniteBlock_fromBlocks_iff.mp hK).1

/-- Every `(1,1)` diagonal entry of a symmetric quasi-definite block matrix is strictly negative. -/
theorem diag₁₁_neg {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) (j : n₁) : K (Sum.inl j) (Sum.inl j) < 0 := by
  have hpos : 0 < (-K.toBlocks₁₁) j j := hK.neg_toBlocks₁₁_posDef.diag_pos
  simpa [Matrix.toBlocks₁₁] using hpos

/-- Every `(2,2)` diagonal entry of a symmetric quasi-definite block matrix is strictly positive. -/
theorem diag₂₂_pos {n₁ n₂ : Type*} {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) (i : n₂) : 0 < K (Sum.inr i) (Sum.inr i) := by
  have hpos : 0 < K.toBlocks₂₂ i i := hK.toBlocks₂₂_posDef.diag_pos
  simpa [Matrix.toBlocks₂₂] using hpos

private theorem inv_eq_neg_inv_neg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : IsUnit (-A)) : A⁻¹ = -((-A)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_neg, ← Matrix.neg_mul]
  exact Matrix.mul_nonsing_inv (-A) ((Matrix.isUnit_iff_isUnit_det (-A)).mp h)

/-- For a symmetric quasi-definite block matrix `K`, the `(2,2)` Schur complement
`K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂` is strictly positive definite. -/
theorem posDef_schur₂₂ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) :
    (K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).PosDef := by
  have hinv_neg : (-K.toBlocks₁₁)⁻¹.PosDef := hK.neg_toBlocks₁₁_posDef.inv
  have hinv_eq : K.toBlocks₁₁⁻¹ = -((-K.toBlocks₁₁)⁻¹) :=
    inv_eq_neg_inv_neg hK.neg_toBlocks₁₁_posDef.isUnit
  have h12 : K.toBlocks₁₂ = K.toBlocks₂₁ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK.toBlocks₁₂_eq_transpose]
  have hpsd : (K.toBlocks₂₁ * (-K.toBlocks₁₁)⁻¹ * K.toBlocks₂₁ᴴ).PosSemidef :=
    hinv_neg.posSemidef.mul_mul_conjTranspose_same K.toBlocks₂₁
  have hrew : K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ =
      K.toBlocks₂₂ + K.toBlocks₂₁ * (-K.toBlocks₁₁)⁻¹ * K.toBlocks₂₁ᴴ := by
    rw [hinv_eq, h12, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  rw [hrew]
  exact hK.toBlocks₂₂_posDef.add_posSemidef hpsd

/-- For a symmetric quasi-definite block matrix `K`, the `(1,1)` Schur complement
`K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁` is strictly negative definite. -/
theorem neg_posDef_schur₁₁ {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) :
    (-(K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁)).PosDef := by
  have hinv : K.toBlocks₂₂⁻¹.PosDef := hK.toBlocks₂₂_posDef.inv
  have h12 : K.toBlocks₁₂ = K.toBlocks₂₁ᵀ := hK.toBlocks₁₂_eq_transpose
  have h21 : K.toBlocks₂₁ = K.toBlocks₁₂ᴴ := by
    rw [h12, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hpsd : (K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᴴ).PosSemidef :=
    hinv.posSemidef.mul_mul_conjTranspose_same K.toBlocks₁₂
  have hrew : -(K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁) =
      (-K.toBlocks₁₁) + K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₁₂ᴴ := by
    rw [h21, neg_sub, sub_eq_add_neg, add_comm]
  rw [hrew]
  exact hK.neg_toBlocks₁₁_posDef.add_posSemidef hpsd

/-- Every symmetric quasi-definite block matrix over finite index types is invertible. -/
theorem isUnit {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) : IsUnit K := by
  have hA_neg : IsUnit (-K.toBlocks₁₁) := hK.neg_toBlocks₁₁_posDef.isUnit
  have hA : IsUnit K.toBlocks₁₁ := by simpa using hA_neg.neg
  let _ : Invertible K.toBlocks₁₁ := hA.invertible
  have hS : IsUnit (K.toBlocks₂₂ - K.toBlocks₂₁ * ⅟K.toBlocks₁₁ * K.toBlocks₁₂) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact hK.posDef_schur₂₂.isUnit
  rw [← K.fromBlocks_toBlocks, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  exact hS

private theorem signature_of_posDef {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    A.signature = (Fintype.card n : ℤ) := by
  classical
  have hQ : A.toQuadraticForm'.PosDef := hA.toQuadraticForm'
  have hrad_rank : Module.finrank ℝ A.toQuadraticForm'.radical = 0 := by
    rw [QuadraticMap.Anisotropic.radical_eq_bot hQ.anisotropic]
    exact finrank_bot ℝ (n → ℝ)
  have hneg : _root_.sigNeg A.toQuadraticForm' = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot A.toQuadraticForm').mp hQ |>.1
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')
  rw [hneg, hrad_rank, add_zero, add_zero, Module.finrank_fintype_fun_eq_card] at hsum
  rw [Matrix.signature_def, hsum, hneg]
  simp

/-- Haynsworth inertia formula for a symmetric quasi-definite block matrix `K`: its matrix signature
`K.signature` equals `(Fintype.card n₂ : ℤ) - (Fintype.card n₁ : ℤ)`. -/
theorem signature_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) :
    K.signature = (Fintype.card n₂ : ℤ) - (Fintype.card n₁ : ℤ) := by
  classical
  have hA_symm : K.toBlocks₁₁.IsSymm := isSymm_of_neg_posDef hK.neg_toBlocks₁₁_posDef
  have hA_unit : IsUnit K.toBlocks₁₁ := by simpa using hK.neg_toBlocks₁₁_posDef.isUnit.neg
  have h21 : K.toBlocks₂₁ = K.toBlocks₁₂ᵀ := by
    rw [hK.toBlocks₁₂_eq_transpose, Matrix.transpose_transpose]
  have hfb : K = Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₁₂ᵀ K.toBlocks₂₂ := by
    conv_lhs => rw [← K.fromBlocks_toBlocks]
    rw [h21]
  have hS : (K.toBlocks₂₂ - K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).PosDef := by
    have hp := hK.posDef_schur₂₂
    rwa [h21] at hp
  have hsig1 : K.toBlocks₁₁.signature = -(Fintype.card n₁ : ℤ) := by
    have hn := signature_of_posDef hK.neg_toBlocks₁₁_posDef
    rw [Matrix.signature_neg] at hn
    omega
  have hsig2 : (K.toBlocks₂₂ - K.toBlocks₁₂ᵀ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).signature =
      (Fintype.card n₂ : ℤ) :=
    signature_of_posDef hS
  rw [hfb, Matrix.signature_fromBlocks_of_isUnit₁₁ K.toBlocks₁₂ K.toBlocks₂₂ hA_symm hA_unit,
    hsig1, hsig2]
  ring

/-- A symmetric quasi-definite block matrix has trivial quadratic-form radical (`0` zero
eigenvalues). -/
theorem finrank_radical_eq_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hK : IsQuasiDefiniteBlock K) :
    Module.finrank ℝ K.toQuadraticForm'.radical = 0 := by
  have hrad : K.toQuadraticForm'.radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hv0, hadd⟩ := QuadraticMap.mem_radical_iff'.mp hv
    rw [Matrix.toQuadraticForm'_apply] at hv0
    have hKv : K *ᵥ v = 0 := by
      ext idx
      change (K *ᵥ v) idx = 0
      let e : n₁ ⊕ n₂ → ℝ := Pi.single idx 1
      have hw := hadd e
      rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply] at hw
      have hsym : v ⬝ᵥ (K *ᵥ e) = e ⬝ᵥ (K *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hK.isSymm.eq, dotProduct_comm]
      have hexp : (v + e) ⬝ᵥ (K *ᵥ (v + e)) =
          v ⬝ᵥ (K *ᵥ v) + 2 * (e ⬝ᵥ (K *ᵥ v)) + e ⬝ᵥ (K *ᵥ e) := by
        simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
        ring
      have hev : e ⬝ᵥ (K *ᵥ v) = (K *ᵥ v) idx := by
        simp [e]
      rw [hexp, hv0, hev] at hw
      linarith
    exact Matrix.mulVec_injective_of_isUnit hK.isUnit (by simpa using hKv)
  rw [hrad]
  exact finrank_bot ℝ (n₁ ⊕ n₂ → ℝ)

/-- Positive index of inertia of a symmetric quasi-definite block matrix: `Fintype.card n₂`. -/
theorem sigPos_eq {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) :
    _root_.sigPos K.toQuadraticForm' = Fintype.card n₂ := by
  have hsig := hK.signature_eq
  rw [Matrix.signature_def] at hsig
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := K.toQuadraticForm')
  rw [hK.finrank_radical_eq_zero, add_zero, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum] at hsum
  omega

/-- Negative index of inertia of a symmetric quasi-definite block matrix: `Fintype.card n₁`. -/
theorem sigNeg_eq {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {K : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hK : IsQuasiDefiniteBlock K) :
    _root_.sigNeg K.toQuadraticForm' = Fintype.card n₁ := by
  have hpos := hK.sigPos_eq
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := K.toQuadraticForm')
  rw [hK.finrank_radical_eq_zero, add_zero, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, hpos] at hsum
  omega

end IsQuasiDefiniteBlock

end QuasiDefiniteBlock

/-! ### 2. Pivot-elimination stage structure and Schur complement preservation -/

section PivotElimination

/-- Full `(1 + n₁ + n₂) × (1 + n₁ + n₂)` symmetric matrix at a single negative-pivot elimination
stage: `[[p, q₁ᵀ, q₂ᵀ], [q₁, M₁₁, M₂₁ᵀ], [q₂, M₂₁, M₂₂]]`. -/
@[nolint defsWithUnderscore]
def pivotStageMatrix {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    Matrix (Unit ⊕ (n₁ ⊕ n₂)) (Unit ⊕ (n₁ ⊕ n₂)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) (Matrix.replicateRow Unit (Sum.elim q₁ q₂))
    (Matrix.replicateCol Unit (Sum.elim q₁ q₂)) (quasiDefBlock M₁₁ M₂₁ M₂₂)

/-- Definitional equation for `pivotStageMatrix`. -/
theorem pivotStageMatrix_def {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) (Matrix.replicateRow Unit (Sum.elim q₁ q₂))
        (Matrix.replicateCol Unit (Sum.elim q₁ q₂)) (quasiDefBlock M₁₁ M₂₁ M₂₂) :=
  by rfl

/-- Structural sign and definiteness condition for eliminating a negative pivot `p < 0` alongside a
negative definite `(1,1)` block `M₁₁` and a positive definite `(2,2)` block `M₂₂`. -/
@[nolint defsWithUnderscore]
def IsNegPivotStructure {n₁ n₂ : Type*} (p : ℝ) (M₁₁ : Matrix n₁ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) : Prop :=
  p < 0 ∧ (-M₁₁).PosDef ∧ M₂₂.PosDef

/-- Definitional equation for `IsNegPivotStructure`. -/
theorem isNegPivotStructure_def {n₁ n₂ : Type*} (p : ℝ) (M₁₁ : Matrix n₁ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) :
    IsNegPivotStructure p M₁₁ M₂₂ ↔ p < 0 ∧ (-M₁₁).PosDef ∧ M₂₂.PosDef :=
  Iff.rfl

@[grind =]
theorem isNegPivotStructure_iff {n₁ n₂ : Type*} {p : ℝ} {M₁₁ : Matrix n₁ n₁ ℝ}
    {M₂₂ : Matrix n₂ n₂ ℝ} :
    IsNegPivotStructure p M₁₁ M₂₂ ↔ p < 0 ∧ (-M₁₁).PosDef ∧ M₂₂.PosDef :=
  Iff.rfl

/-- Leading `(1 + n₁) × (1 + n₁)` block `[[p, q₁ᵀ], [q₁, M₁₁]]` coupling the negative pivot `p`
with the remaining `(1,1)` block `M₁₁`. -/
@[nolint defsWithUnderscore]
def negPivotLeadBlock {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) :
    Matrix (Unit ⊕ n₁) (Unit ⊕ n₁) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) (Matrix.replicateRow Unit q₁)
    (Matrix.replicateCol Unit q₁) M₁₁

/-- Definitional equation for `negPivotLeadBlock`. -/
theorem negPivotLeadBlock_def {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) :
    negPivotLeadBlock p q₁ M₁₁ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ p) (Matrix.replicateRow Unit q₁)
        (Matrix.replicateCol Unit q₁) M₁₁ :=
  by rfl

/-- Negative definiteness of the leading `(1 + n₁) × (1 + n₁)` block `[[p, q₁ᵀ], [q₁, M₁₁]]`. -/
@[nolint defsWithUnderscore]
def IsNegDefLeadBlock {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) : Prop :=
  (-(negPivotLeadBlock p q₁ M₁₁)).PosDef

/-- Definitional equation for `IsNegDefLeadBlock`. -/
theorem isNegDefLeadBlock_def {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) :
    IsNegDefLeadBlock p q₁ M₁₁ ↔ (-(negPivotLeadBlock p q₁ M₁₁)).PosDef :=
  Iff.rfl

private theorem negPivotLeadBlock_quadForm {n₁ : Type*} [Fintype n₁] (p : ℝ) (q₁ : n₁ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (α : ℝ) (x : n₁ → ℝ) :
    let v : Unit ⊕ n₁ → ℝ := Sum.elim (fun _ ↦ α) x
    v ⬝ᵥ (negPivotLeadBlock p q₁ M₁₁ *ᵥ v) =
      α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) := by
  intro v
  simp only [v, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, negPivotLeadBlock,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, mul_add, Finset.sum_add_distrib]
  have hcomm : (∑ i : n₁, x i * (q₁ i * α)) = α * ∑ i : n₁, q₁ i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcomm]
  ring

/-- Quadratic-form characterization of `IsNegDefLeadBlock`: symmetry of `M₁₁` together with
`α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) < 0` for every nonzero pair `(α, x)`. -/
theorem isNegDefLeadBlock_iff_quadForm {n₁ : Type*} [Fintype n₁] {p : ℝ} {q₁ : n₁ → ℝ}
    {M₁₁ : Matrix n₁ n₁ ℝ} :
    IsNegDefLeadBlock p q₁ M₁₁ ↔
      M₁₁.IsSymm ∧ ∀ (α : ℝ) (x : n₁ → ℝ), (α ≠ 0 ∨ x ≠ 0) →
        α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) < 0 := by
  rw [IsNegDefLeadBlock, Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm_iff : (-(negPivotLeadBlock p q₁ M₁₁)).IsHermitian ↔ M₁₁.IsSymm := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hblk : (negPivotLeadBlock p q₁ M₁₁)ᵀ = negPivotLeadBlock p q₁ M₁₁ := by
        simpa [Matrix.IsSymm] using congrArg Neg.neg h.eq
      rw [negPivotLeadBlock, Matrix.fromBlocks_transpose] at hblk
      exact (Matrix.fromBlocks_inj.mp hblk).2.2.2
    · ext (u | i) (w | j) <;> simp [negPivotLeadBlock, h.apply]
  rw [hsymm_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpos α x hne ↦ ?_, fun hqf v hv ↦ ?_⟩
  · let v : Unit ⊕ n₁ → ℝ := Sum.elim (fun _ ↦ α) x
    have hv : v ≠ 0 := by
      intro hv0
      rcases hne with hα | hx
      · exact hα (congrFun hv0 (Sum.inl ()))
      · exact hx (funext fun j ↦ congrFun hv0 (Sum.inr j))
    have hlt := hpos hv
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      negPivotLeadBlock_quadForm p q₁ M₁₁ α x] at hlt
    linarith
  · let α : ℝ := v (Sum.inl ())
    let x : n₁ → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim (fun _ ↦ α) x := by
      ext (u | j)
      · cases u
        rfl
      · rfl
    have hne : α ≠ 0 ∨ x ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      rw [hv_eq, h.1, h.2]
      ext (u | j) <;> rfl
    have hlt := hqf α x hne
    rw [hv_eq, star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      negPivotLeadBlock_quadForm p q₁ M₁₁ α x]
    linarith

namespace IsNegDefLeadBlock

/-- Negative definiteness of the leading block automatically forces `p < 0`. -/
theorem pivot_neg {n₁ : Type*} {p : ℝ} {q₁ : n₁ → ℝ} {M₁₁ : Matrix n₁ n₁ ℝ}
    (h : IsNegDefLeadBlock p q₁ M₁₁) : p < 0 := by
  have hdiag : 0 < (-(negPivotLeadBlock p q₁ M₁₁)) (Sum.inl ()) (Sum.inl ()) := h.diag_pos
  simpa [negPivotLeadBlock] using hdiag

/-- Negative definiteness of the leading block automatically forces `(-M₁₁).PosDef`. -/
theorem neg_posDef {n₁ : Type*} {p : ℝ} {q₁ : n₁ → ℝ} {M₁₁ : Matrix n₁ n₁ ℝ}
    (h : IsNegDefLeadBlock p q₁ M₁₁) : (-M₁₁).PosDef := by
  have hsub : (-(negPivotLeadBlock p q₁ M₁₁)).submatrix Sum.inr Sum.inr = -M₁₁ := by
    ext i j
    rfl
  rw [← hsub]
  exact h.submatrix Sum.inr_injective

end IsNegDefLeadBlock

/-- Updated `(1,1)` block `M₁₁ - p⁻¹ • q₁ q₁ᵀ` after eliminating scalar pivot `p`. -/
@[nolint defsWithUnderscore]
noncomputable def schurBlock11 {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) :
    Matrix n₁ n₁ ℝ :=
  M₁₁ - p⁻¹ • Matrix.vecMulVec q₁ q₁

/-- Definitional equation for `schurBlock11`. -/
theorem schurBlock11_def {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) :
    schurBlock11 p q₁ M₁₁ = M₁₁ - p⁻¹ • Matrix.vecMulVec q₁ q₁ :=
  by rfl

@[simp, grind =]
theorem schurBlock11_apply {n₁ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ)
    (i j : n₁) :
    schurBlock11 p q₁ M₁₁ i j = M₁₁ i j - p⁻¹ * (q₁ i * q₁ j) := by
  simp [schurBlock11, Matrix.vecMulVec_apply]

/-- Updated `(2,1)` off-diagonal block `M₂₁ - p⁻¹ • q₂ q₁ᵀ` after eliminating scalar pivot `p`. -/
@[nolint defsWithUnderscore]
noncomputable def schurBlock21 {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₂₁ : Matrix n₂ n₁ ℝ) : Matrix n₂ n₁ ℝ :=
  M₂₁ - p⁻¹ • Matrix.vecMulVec q₂ q₁

/-- Definitional equation for `schurBlock21`. -/
theorem schurBlock21_def {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₂₁ : Matrix n₂ n₁ ℝ) :
    schurBlock21 p q₁ q₂ M₂₁ = M₂₁ - p⁻¹ • Matrix.vecMulVec q₂ q₁ :=
  by rfl

@[simp, grind =]
theorem schurBlock21_apply {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₂₁ : Matrix n₂ n₁ ℝ) (i : n₂) (j : n₁) :
    schurBlock21 p q₁ q₂ M₂₁ i j = M₂₁ i j - p⁻¹ * (q₂ i * q₁ j) := by
  simp [schurBlock21, Matrix.vecMulVec_apply]

/-- Updated `(2,2)` block `M₂₂ - p⁻¹ • q₂ q₂ᵀ` after eliminating scalar pivot `p`. -/
@[nolint defsWithUnderscore]
noncomputable def schurBlock22 {n₂ : Type*} (p : ℝ) (q₂ : n₂ → ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    Matrix n₂ n₂ ℝ :=
  M₂₂ - p⁻¹ • Matrix.vecMulVec q₂ q₂

/-- Definitional equation for `schurBlock22`. -/
theorem schurBlock22_def {n₂ : Type*} (p : ℝ) (q₂ : n₂ → ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    schurBlock22 p q₂ M₂₂ = M₂₂ - p⁻¹ • Matrix.vecMulVec q₂ q₂ :=
  by rfl

@[simp, grind =]
theorem schurBlock22_apply {n₂ : Type*} (p : ℝ) (q₂ : n₂ → ℝ) (M₂₂ : Matrix n₂ n₂ ℝ)
    (i j : n₂) :
    schurBlock22 p q₂ M₂₂ i j = M₂₂ i j - p⁻¹ * (q₂ i * q₂ j) := by
  simp [schurBlock22, Matrix.vecMulVec_apply]

/-- Remaining `(n₁ + n₂) × (n₁ + n₂)` Schur complement matrix after eliminating pivot `p` from
`pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂`. -/
@[nolint defsWithUnderscore]
noncomputable def pivotSchurComplement {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  quasiDefBlock (schurBlock11 p q₁ M₁₁) (schurBlock21 p q₁ q₂ M₂₁) (schurBlock22 p q₂ M₂₂)

/-- Definitional equation for `pivotSchurComplement`. -/
theorem pivotSchurComplement_def {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ =
      quasiDefBlock (schurBlock11 p q₁ M₁₁) (schurBlock21 p q₁ q₂ M₂₁) (schurBlock22 p q₂ M₂₂) :=
  by rfl

private theorem inv_unit_matrix_of_ne_zero {p : ℝ} (hp : p ≠ 0) :
    (Matrix.of fun _ _ : Unit ↦ p)⁻¹ = Matrix.of fun _ _ : Unit ↦ p⁻¹ := by
  let P : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ p
  let Q : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ p⁻¹
  have hPQ : P * Q = 1 := by
    ext i j
    cases i
    cases j
    simp [P, Q, Matrix.mul_apply, mul_inv_cancel₀ hp]
  exact Matrix.inv_eq_right_inv hPQ

/-- When `p ≠ 0`, `pivotSchurComplement` coincides with the standard `(2,2)` matrix Schur
complement `S₂₂ - S₂₁ * S₁₁⁻¹ * S₁₂` of `pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂`. -/
theorem pivotSchurComplement_eq_schur {n₁ n₂ : Type*} (p : ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) (hp : p ≠ 0) :
    let S := pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂
    pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ =
      S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ := by
  intro S
  have hinv : S.toBlocks₁₁⁻¹ = Matrix.of fun _ _ : Unit ↦ p⁻¹ :=
    inv_unit_matrix_of_ne_zero hp
  rw [hinv]
  ext (i₁ | i₂) (j₁ | j₂) <;>
    simp [S, pivotStageMatrix, pivotSchurComplement, quasiDefBlock, Matrix.mul_apply] <;>
    ring

/-- Quadratic form of `schurBlock11 p q₁ M₁₁` evaluated on a vector `x : n₁ → ℝ`. -/
theorem schurBlock11_quadForm {n₁ : Type*} [Fintype n₁] (p : ℝ) (q₁ : n₁ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) (x : n₁ → ℝ) :
    x ⬝ᵥ (schurBlock11 p q₁ M₁₁ *ᵥ x) = x ⬝ᵥ (M₁₁ *ᵥ x) - p⁻¹ * (q₁ ⬝ᵥ x) ^ 2 := by
  have hvmv : (Matrix.vecMulVec q₁ q₁) *ᵥ x = (q₁ ⬝ᵥ x) • q₁ := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  simp only [schurBlock11, Matrix.sub_mulVec, Matrix.smul_mulVec, hvmv, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_comm x q₁]
  ring

/-- Completion-of-squares identity for the leading block quadratic form when `p ≠ 0`:
`α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x)` equals
`x ⬝ᵥ (schurBlock11 p q₁ M₁₁ *ᵥ x) + p⁻¹ * (q₁ ⬝ᵥ x + α * p) ^ 2`. -/
theorem leadBlock_quadForm_completion_of_squares {n₁ : Type*} [Fintype n₁] {p : ℝ} (hp : p ≠ 0)
    (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) (α : ℝ) (x : n₁ → ℝ) :
    α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) =
      x ⬝ᵥ (schurBlock11 p q₁ M₁₁ *ᵥ x) + p⁻¹ * (q₁ ⬝ᵥ x + α * p) ^ 2 := by
  rw [schurBlock11_quadForm]
  field_simp [hp]
  ring

/-- If the leading `(1 + n₁) × (1 + n₁)` block is negative definite, then the `(1,1)` block
`schurBlock11 p q₁ M₁₁` of the Schur complement is negative definite. -/
theorem neg_posDef_schurBlock11 {n₁ : Type*} [Finite n₁] {p : ℝ} {q₁ : n₁ → ℝ}
    {M₁₁ : Matrix n₁ n₁ ℝ} (hq : IsNegDefLeadBlock p q₁ M₁₁) :
    (-(schurBlock11 p q₁ M₁₁)).PosDef := by
  classical
  have _i : Fintype n₁ := Fintype.ofFinite n₁
  have hp : p < 0 := hq.pivot_neg
  obtain ⟨hMsymm, hqf⟩ := isNegDefLeadBlock_iff_quadForm.mp hq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, schurBlock11_apply, hMsymm.apply i j]
    ring
  · have hlt := hqf (-(q₁ ⬝ᵥ x) / p) x (Or.inr hx)
    rw [leadBlock_quadForm_completion_of_squares hp.ne q₁ M₁₁ (-(q₁ ⬝ᵥ x) / p) x] at hlt
    have hzero : q₁ ⬝ᵥ x + (-(q₁ ⬝ᵥ x) / p) * p = 0 := by
      rw [div_mul_cancel₀ _ hp.ne]
      ring
    rw [hzero] at hlt
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    linarith

/-- If `p < 0` and `M₂₂` is positive definite, then `schurBlock22 p q₂ M₂₂` is positive definite. -/
theorem posDef_schurBlock22 {n₂ : Type*} {p : ℝ} (hp : p < 0) (q₂ : n₂ → ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hM₂₂ : M₂₂.PosDef) :
    (schurBlock22 p q₂ M₂₂).PosDef := by
  have hc : 0 ≤ -p⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hp.le)
  have hpsd : ((-p⁻¹) • Matrix.vecMulVec q₂ q₂).PosSemidef := by
    have hv : (Matrix.vecMulVec q₂ (star q₂)).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star q₂
    rw [star_trivial] at hv
    exact hv.smul hc
  have hrew : schurBlock22 p q₂ M₂₂ = M₂₂ + (-p⁻¹) • Matrix.vecMulVec q₂ q₂ := by
    rw [schurBlock22, neg_smul, sub_eq_add_neg]
  rw [hrew]
  exact hM₂₂.add_posSemidef hpsd

/-- **Negative-pivot Schur complement quasi-definiteness**: if the leading `(1 + n₁) × (1 + n₁)`
block is negative definite and `M₂₂` is positive definite, then eliminating pivot `p` yields a
symmetric quasi-definite Schur complement. -/
theorem quasidefinite_pivotSchurComplement {n₁ n₂ : Type*} [Finite n₁]
    {p : ℝ} {q₁ : n₁ → ℝ} (q₂ : n₂ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (M₂₁ : Matrix n₂ n₁ ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hq : IsNegDefLeadBlock p q₁ M₁₁) (hM₂₂ : M₂₂.PosDef) :
    IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  rw [pivotSchurComplement, isQuasiDefiniteBlock_quasiDefBlock_iff]
  exact ⟨neg_posDef_schurBlock11 hq, posDef_schurBlock22 hq.pivot_neg q₂ hM₂₂⟩

/-- Negative-pivot Schur complement quasi-definiteness stated directly with `IsNegPivotStructure`
and the `M₁₁`-quadruple quadratic inequality on nonzero pairs `(α, x)`. -/
theorem quasidefinite_pivotSchurComplement_of_neg_pivot {n₁ n₂ : Type*} [Fintype n₁]
    {p : ℝ} {q₁ : n₁ → ℝ} (q₂ : n₂ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (M₂₁ : Matrix n₂ n₁ ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hStruct : IsNegPivotStructure p M₁₁ M₂₂)
    (hQuasi : ∀ (α : ℝ) (x : n₁ → ℝ), (α ≠ 0 ∨ x ≠ 0) →
      α ^ 2 * p + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) < 0) :
    IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  have hMsymm : M₁₁.IsSymm := isSymm_of_neg_posDef hStruct.2.1
  have hq : IsNegDefLeadBlock p q₁ M₁₁ := isNegDefLeadBlock_iff_quadForm.mpr ⟨hMsymm, hQuasi⟩
  exact quasidefinite_pivotSchurComplement q₂ M₂₁ hq hStruct.2.2

/-- Symmetric stage matrix when a positive pivot `p > 0` originates from the `(2,2)` block:
`[[M₁₁, M₂₁ᵀ, q₁], [M₂₁, M₂₂, q₂], [q₁ᵀ, q₂ᵀ, p]]`. -/
@[nolint defsWithUnderscore]
def posPivotStageMatrix {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ) (p : ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ Unit) ((n₁ ⊕ n₂) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (quasiDefBlock M₁₁ M₂₁ M₂₂) (Matrix.replicateCol Unit (Sum.elim q₁ q₂))
    (Matrix.replicateRow Unit (Sum.elim q₁ q₂)) (Matrix.of fun _ _ ↦ p)

/-- Trailing `(n₂ + 1) × (n₂ + 1)` block `[[M₂₂, q₂], [q₂ᵀ, p]]` coupling a positive pivot `p`
from the `(2,2)` block with the remaining `(2,2)` block `M₂₂`. -/
@[nolint defsWithUnderscore]
def posPivotTrailBlock {n₂ : Type*} (M₂₂ : Matrix n₂ n₂ ℝ) (q₂ : n₂ → ℝ) (p : ℝ) :
    Matrix (n₂ ⊕ Unit) (n₂ ⊕ Unit) ℝ :=
  Matrix.fromBlocks M₂₂ (Matrix.replicateCol Unit q₂) (Matrix.replicateRow Unit q₂)
    (Matrix.of fun _ _ ↦ p)

/-- Positive definiteness of the trailing `(n₂ + 1) × (n₂ + 1)` block `[[M₂₂, q₂], [q₂ᵀ, p]]`. -/
@[nolint defsWithUnderscore]
def IsPosDefTrailBlock {n₂ : Type*} (M₂₂ : Matrix n₂ n₂ ℝ) (q₂ : n₂ → ℝ) (p : ℝ) : Prop :=
  (posPivotTrailBlock M₂₂ q₂ p).PosDef

/-- Definitional equation for `IsPosDefTrailBlock`. -/
theorem isPosDefTrailBlock_def {n₂ : Type*} (M₂₂ : Matrix n₂ n₂ ℝ) (q₂ : n₂ → ℝ) (p : ℝ) :
    IsPosDefTrailBlock M₂₂ q₂ p ↔ (posPivotTrailBlock M₂₂ q₂ p).PosDef :=
  Iff.rfl

/-- Positive definiteness of the trailing block automatically forces `0 < p`. -/
theorem IsPosDefTrailBlock.pivot_pos {n₂ : Type*} {M₂₂ : Matrix n₂ n₂ ℝ} {q₂ : n₂ → ℝ} {p : ℝ}
    (h : IsPosDefTrailBlock M₂₂ q₂ p) : 0 < p := by
  have hdiag : 0 < (posPivotTrailBlock M₂₂ q₂ p) (Sum.inr ()) (Sum.inr ()) := h.diag_pos
  simpa [posPivotTrailBlock] using hdiag

/-- When `p ≠ 0`, eliminating the trailing positive pivot from `posPivotStageMatrix` produces the
exact same `(n₁ + n₂) × (n₁ + n₂)` Schur complement `pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂`. -/
theorem posPivotStageMatrix_schur_eq {n₁ n₂ : Type*} (M₁₁ : Matrix n₁ n₁ ℝ) (M₂₁ : Matrix n₂ n₁ ℝ)
    (M₂₂ : Matrix n₂ n₂ ℝ) (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    let S := posPivotStageMatrix M₁₁ M₂₁ M₂₂ q₁ q₂ p
    S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ =
      pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ := by
  intro S
  have hinv : S.toBlocks₂₂⁻¹ = Matrix.of fun _ _ : Unit ↦ p⁻¹ :=
    inv_unit_matrix_of_ne_zero hp
  rw [hinv]
  ext (i₁ | i₂) (j₁ | j₂) <;>
    simp [S, posPivotStageMatrix, pivotSchurComplement, quasiDefBlock, Matrix.mul_apply] <;>
    ring

/-- **Positive-pivot Schur complement quasi-definiteness**: when a positive pivot `p > 0`
originates from the `(2,2)` block with `(-M₁₁).PosDef` and `IsPosDefTrailBlock M₂₂ q₂ p`, the
remaining Schur complement after eliminating `p` is symmetric quasi-definite. -/
theorem quasidefinite_schur_of_pos_pivot {n₁ n₂ : Type*} [Finite n₂]
    {M₁₁ : Matrix n₁ n₁ ℝ} (M₂₁ : Matrix n₂ n₁ ℝ) {M₂₂ : Matrix n₂ n₂ ℝ}
    (q₁ : n₁ → ℝ) {q₂ : n₂ → ℝ} {p : ℝ}
    (hM₁₁ : (-M₁₁).PosDef) (htrail : IsPosDefTrailBlock M₂₂ q₂ p) :
    IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  rw [pivotSchurComplement, isQuasiDefiniteBlock_quasiDefBlock_iff]
  have hp : 0 < p := htrail.pivot_pos
  have h1 : (-(schurBlock11 p q₁ M₁₁)).PosDef := by
    have hpsd : (p⁻¹ • Matrix.vecMulVec q₁ q₁).PosSemidef := by
      have hv : (Matrix.vecMulVec q₁ (star q₁)).PosSemidef :=
        Matrix.posSemidef_vecMulVec_self_star q₁
      rw [star_trivial] at hv
      exact hv.smul (inv_nonneg.mpr hp.le)
    have hrew : -(schurBlock11 p q₁ M₁₁) = (-M₁₁) + p⁻¹ • Matrix.vecMulVec q₁ q₁ := by
      rw [schurBlock11, neg_sub, sub_eq_add_neg, add_comm]
    rw [hrew]
    exact hM₁₁.add_posSemidef hpsd
  have hlead : IsNegDefLeadBlock (-p) (-q₂) (-M₂₂) := by
    let e : Unit ⊕ n₂ ≃ n₂ ⊕ Unit := Equiv.sumComm Unit n₂
    have hsub : (posPivotTrailBlock M₂₂ q₂ p).submatrix e e =
        -(negPivotLeadBlock (-p) (-q₂) (-M₂₂)) := by
      ext (u | i) (v | j) <;> simp [e, posPivotTrailBlock, negPivotLeadBlock]
    rw [IsNegDefLeadBlock, ← hsub]
    exact htrail.submatrix e.injective
  have h2 : (schurBlock22 p q₂ M₂₂).PosDef := by
    have hneg := neg_posDef_schurBlock11 hlead
    have hrew : -(schurBlock11 (-p) (-q₂) (-M₂₂)) = schurBlock22 p q₂ M₂₂ := by
      ext i j
      simp [schurBlock11, schurBlock22, inv_neg]
      ring
    rwa [hrew] at hneg
  exact ⟨h1, h2⟩

end PivotElimination

/-! ### 3. Perturbed-pivot quadratic identity, blow-up, and sign-flip spread -/

private def benchM22 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def benchM11 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -2 else -1

private def benchM21 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then 2 else 0

private def benchQ1 : Fin 2 → ℝ := ![1, -1]

private def benchQ2 : Fin 2 → ℝ := ![1, 2]

private theorem posDef_benchM22 : benchM22.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [benchM22]
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have hval : star x ⬝ᵥ (benchM22 *ᵥ x) =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [benchM22, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval]
    rcases hne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

private theorem neg_posDef_benchM11 : (-benchM11).PosDef := by
  have heq : -benchM11 = benchM22 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [benchM11, benchM22]
  rw [heq]
  exact posDef_benchM22

private theorem isUnit_benchM21 : IsUnit benchM21 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -2 else 0
  refine ⟨⟨benchM21, B, ?_, ?_⟩, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [benchM21, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [benchM21, B, Matrix.mul_apply, Fin.sum_univ_two]

private theorem benchQ1_ne_zero : benchQ1 ≠ 0 := by
  intro h
  have h0 : (1 : ℝ) = 0 := congrFun h 0
  norm_num at h0

private theorem benchQ2_ne_zero : benchQ2 ≠ 0 := by
  intro h
  have h0 : (1 : ℝ) = 0 := congrFun h 0
  norm_num at h0

private theorem isNegDefLeadBlock_bench :
    IsNegDefLeadBlock (-4 : ℝ) benchQ1 benchM11 := by
  rw [isNegDefLeadBlock_iff_quadForm]
  refine ⟨isSymm_of_neg_posDef neg_posDef_benchM11, fun α x hne ↦ ?_⟩
  have hval : α ^ 2 * (-4 : ℝ) + 2 * α * (benchQ1 ⬝ᵥ x) + x ⬝ᵥ (benchM11 *ᵥ x) =
      -(2 * α ^ 2 + (α - x 0) ^ 2 + (α + x 1) ^ 2 + (x 0 + x 1) ^ 2) := by
    simp [benchQ1, benchM11, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hval]
  by_cases hα : α = 0
  · subst hα
    have hx : x ≠ 0 := hne.resolve_left (by simp)
    have hne_x : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rcases hne_x with h0 | h1
    · have hp0 : 0 < (0 - x 0) ^ 2 := by simpa using sq_pos_of_ne_zero h0
      linarith [hp0, sq_nonneg (0 + x 1), sq_nonneg (x 0 + x 1)]
    · have hp1 : 0 < (0 + x 1) ^ 2 := by simpa using sq_pos_of_ne_zero h1
      linarith [hp1, sq_nonneg (0 - x 0), sq_nonneg (x 0 + x 1)]
  · linarith [sq_pos_of_ne_zero hα, sq_nonneg (α - x 0), sq_nonneg (α + x 1),
      sq_nonneg (x 0 + x 1)]

private theorem isSymm_pivotStage_bench (p : ℝ) :
    (pivotStageMatrix p benchQ1 benchQ2 benchM11 benchM21 benchM22).IsSymm := by
  have h1 : benchM11.IsSymm := isSymm_of_neg_posDef neg_posDef_benchM11
  have h2 : benchM22.IsSymm := Matrix.isHermitian_iff_isSymm.mp posDef_benchM22.isHermitian
  ext (u | (i₁ | i₂)) (w | (j₁ | j₂)) <;>
    simp [pivotStageMatrix, quasiDefBlock, h1.apply, h2.apply]

section PerturbedPivot

/-- Telescoping quadratic-form identity relating a perturbed pivot `pTilde ≠ 0` to an unperturbed
pivot `pBar ≠ 0`. -/
theorem perturbed_pivot_telescoping_identity {n₁ : Type*} [Fintype n₁] {pBar pTilde : ℝ}
    (hpBar : pBar ≠ 0) (hpTilde : pTilde ≠ 0) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ)
    (x : n₁ → ℝ) :
    x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
      (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 =
      x ⬝ᵥ (schurBlock11 pBar q₁ M₁₁ *ᵥ x) := by
  rw [schurBlock11_quadForm, schurBlock11_quadForm]
  field_simp [hpBar, hpTilde]
  ring

/-- Full completion-of-squares expansion with perturbed pivot `pTilde ≠ 0` and unperturbed pivot
`pBar ≠ 0`. -/
theorem perturbed_pivot_completion_of_squares {n₁ : Type*} [Fintype n₁] {pBar pTilde : ℝ}
    (hpBar : pBar ≠ 0) (hpTilde : pTilde ≠ 0) (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ)
    (α : ℝ) (x : n₁ → ℝ) :
    α ^ 2 * pBar + 2 * α * (q₁ ⬝ᵥ x) + x ⬝ᵥ (M₁₁ *ᵥ x) =
      x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
        (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 +
        pBar⁻¹ * (q₁ ⬝ᵥ x + α * pBar) ^ 2 := by
  rw [leadBlock_quadForm_completion_of_squares hpBar,
    ← perturbed_pivot_telescoping_identity hpBar hpTilde]

/-- When `pBar < pTilde` and `pTilde < 0`, the discrepancy coefficient
`(pBar - pTilde) / (pBar * pTilde)` is strictly negative. -/
private theorem perturbed_pivot_coeff_neg {pBar pTilde : ℝ}
    (hp₁ : pBar < pTilde) (hp₂ : pTilde < 0) :
    (pBar - pTilde) / (pBar * pTilde) < 0 := by
  have hpBar : pBar < 0 := hp₁.trans hp₂
  have hnum : pBar - pTilde < 0 := sub_neg.mpr hp₁
  have hden : 0 < pBar * pTilde := mul_pos_of_neg_of_neg hpBar hp₂
  exact div_neg_of_neg_of_pos hnum hden

/-- **Perturbed-pivot quadratic inequality characterization**: when the unperturbed leading block
is negative definite (`IsNegDefLeadBlock pBar q₁ M₁₁`) and `pTilde ≠ 0`, the perturbed quadratic
sum `x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) + (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2`
is strictly negative if and only if `x ≠ 0` (and equals `0` at `x = 0`). -/
theorem perturbed_pivot_quadForm_lt_zero_iff {n₁ : Type*} [Fintype n₁] {pBar pTilde : ℝ}
    {q₁ : n₁ → ℝ} {M₁₁ : Matrix n₁ n₁ ℝ} (hq : IsNegDefLeadBlock pBar q₁ M₁₁)
    (hp : pTilde ≠ 0) (x : n₁ → ℝ) :
    x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
        (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 < 0 ↔
      x ≠ 0 := by
  rw [perturbed_pivot_telescoping_identity hq.pivot_neg.ne hp]
  have hschur : (-(schurBlock11 pBar q₁ M₁₁)).PosDef := neg_posDef_schurBlock11 hq
  refine ⟨fun hlt hx0 ↦ ?_, fun hx ↦ ?_⟩
  · subst hx0
    simp at hlt
  · have hpos := hschur.dotProduct_mulVec_pos hx
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
    linarith

/-- **Unconditional non-strict perturbed-pivot quadratic bound**: when the unperturbed leading
block is negative definite (`IsNegDefLeadBlock pBar q₁ M₁₁`) and `pTilde ≠ 0`, every vector
`x : n₁ → ℝ` (including `x = 0`) satisfies the non-strict inequality `≤ 0`. -/
theorem perturbed_pivot_quadForm_nonpos {n₁ : Type*} [Fintype n₁] {pBar pTilde : ℝ}
    {q₁ : n₁ → ℝ} {M₁₁ : Matrix n₁ n₁ ℝ} (hq : IsNegDefLeadBlock pBar q₁ M₁₁)
    (hp : pTilde ≠ 0) (x : n₁ → ℝ) :
    x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
      (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 ≤ 0 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact ((perturbed_pivot_quadForm_lt_zero_iff hq hp x).mpr hx).le

/-- **Perturbed-pivot quadratic bound under round-off (`pBar < pTilde < 0`)**: the discrepancy
coefficient `(pBar - pTilde) / (pBar * pTilde)` is strictly negative, and every nonzero vector
`x ≠ 0` satisfies the strict quadratic inequality. -/
theorem perturbed_pivot_bound_and_coeff_neg {n₁ : Type*} [Fintype n₁] {pBar pTilde : ℝ}
    {q₁ : n₁ → ℝ} {M₁₁ : Matrix n₁ n₁ ℝ} (hq : IsNegDefLeadBlock pBar q₁ M₁₁)
    (hp₁ : pBar < pTilde) (hp₂ : pTilde < 0) :
    (pBar - pTilde) / (pBar * pTilde) < 0 ∧
      ∀ x : n₁ → ℝ, x ≠ 0 →
        x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
          (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 < 0 :=
  ⟨perturbed_pivot_coeff_neg hp₁ hp₂,
    fun x hx ↦ (perturbed_pivot_quadForm_lt_zero_iff hq hp₂.ne x).mpr hx⟩

/-- **Zero-vector boundary witness on `Fin 2 ⊕ Fin 2`**: explicit non-diagonal definite blocks
`M₁₁, M₂₂`, invertible off-diagonal block `M₂₁`, nonzero coupling vectors `q₁, q₂`, and pivots
`pBar < pTilde < 0` satisfying `IsNegPivotStructure pBar M₁₁ M₂₂` and
`IsNegDefLeadBlock pBar q₁ M₁₁` for which the perturbed quadratic expression vanishes at `x = 0`
(hence is not strictly negative across all `x : Fin 2 → ℝ`). -/
theorem perturbed_pivot_zero_vec_counterexample :
    ∃ (pBar pTilde : ℝ) (q₁ q₂ : Fin 2 → ℝ)
      (M₁₁ M₂₁ M₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁ 0 1 ≠ 0 ∧ M₂₂ 0 1 ≠ 0 ∧ IsUnit M₂₁ ∧ q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      IsNegPivotStructure pBar M₁₁ M₂₂ ∧
      IsNegDefLeadBlock pBar q₁ M₁₁ ∧
      IsQuasiDefiniteBlock (pivotSchurComplement pBar q₁ q₂ M₁₁ M₂₁ M₂₂) ∧
      (pivotStageMatrix pTilde q₁ q₂ M₁₁ M₂₁ M₂₂).IsSymm ∧
      pBar < pTilde ∧ pTilde < 0 ∧
      (0 : Fin 2 → ℝ) ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ 0) +
        (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ 0) ^ 2 = 0 ∧
      ¬ (∀ x : Fin 2 → ℝ,
        x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) +
          (pBar - pTilde) / (pBar * pTilde) * (q₁ ⬝ᵥ x) ^ 2 < 0) := by
  refine ⟨-4, -1, benchQ1, benchQ2, benchM11, benchM21, benchM22,
    by norm_num [benchM11], by norm_num [benchM22], isUnit_benchM21, benchQ1_ne_zero,
    benchQ2_ne_zero, ⟨by norm_num, neg_posDef_benchM11, posDef_benchM22⟩,
    isNegDefLeadBlock_bench,
    quasidefinite_pivotSchurComplement benchQ2 benchM21 isNegDefLeadBlock_bench posDef_benchM22,
    isSymm_pivotStage_bench (-1), by norm_num, by norm_num, by simp, ?_⟩
  intro hall
  have h0 := hall 0
  simp at h0

/-- **Arbitrary positive blow-up as a perturbed negative pivot approaches zero**: if `pBar < 0` and
`q₁ ⬝ᵥ x ≠ 0`, then for every bound `B : ℝ` there exists `pTilde` with `pBar < pTilde < 0` such
that `B < x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x)`. -/
theorem exists_perturbed_schurBlock11_quadForm_gt {n₁ : Type*} [Fintype n₁] {pBar : ℝ}
    (hpBar : pBar < 0) {q₁ x : n₁ → ℝ} (hqx : q₁ ⬝ᵥ x ≠ 0) (M₁₁ : Matrix n₁ n₁ ℝ) (B : ℝ) :
    ∃ pTilde : ℝ, pBar < pTilde ∧ pTilde < 0 ∧
      B < x ⬝ᵥ (schurBlock11 pTilde q₁ M₁₁ *ᵥ x) := by
  let S : ℝ := (q₁ ⬝ᵥ x) ^ 2
  have hS : 0 < S := sq_pos_of_ne_zero hqx
  let C : ℝ := max 1 ((B - x ⬝ᵥ (M₁₁ *ᵥ x) + 1) / S)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (-pBar / 2) (1 / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one (by linarith))
  refine ⟨-δ, ?_, by linarith, ?_⟩
  · have hle : δ ≤ -pBar / 2 := min_le_left _ _
    linarith
  · rw [schurBlock11_quadForm]
    have hδ_le : δ ≤ 1 / (2 * C) := min_le_right _ _
    have hinv_gt : C < δ⁻¹ := by
      have h2C : δ ≤ (2 * C)⁻¹ := by simpa [one_div] using hδ_le
      have hle_inv : 2 * C ≤ δ⁻¹ := (le_inv_comm₀ hδ_pos (by linarith)).mp h2C
      linarith
    have hB_le : (B - x ⬝ᵥ (M₁₁ *ᵥ x) + 1) / S ≤ C := le_max_right _ _
    have hmul_le : B - x ⬝ᵥ (M₁₁ *ᵥ x) + 1 ≤ C * S := (div_le_iff₀ hS).mp hB_le
    have hmul_lt : C * S < δ⁻¹ * S := mul_lt_mul_of_pos_right hinv_gt hS
    have hrew : x ⬝ᵥ (M₁₁ *ᵥ x) - (-δ)⁻¹ * (q₁ ⬝ᵥ x) ^ 2 =
        x ⬝ᵥ (M₁₁ *ᵥ x) + δ⁻¹ * S := by
      simp [S, inv_neg]
    rw [hrew]
    linarith

/-- **Spread of indefiniteness under a pivot sign flip (`0 < pTilde`)**: if the perturbed pivot
flips sign to `0 < pTilde` and `(-M₁₁).PosDef`, then the `(1,1)` Schur block remains negative
definite; however, whenever `q₂ ≠ 0` and `M₂₂.PosDef`, a sufficiently small positive `pTilde > 0`
destroys positive definiteness of the `(2,2)` Schur block `schurBlock22 pTilde q₂ M₂₂`. -/
theorem pos_pivot_perturbation_spreads_indefiniteness {n₁ n₂ : Type*}
    (q₁ : n₁ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (hM₁₁ : (-M₁₁).PosDef)
    {q₂ : n₂ → ℝ} (hq₂ : q₂ ≠ 0) {M₂₂ : Matrix n₂ n₂ ℝ} (hM₂₂ : M₂₂.PosDef) :
    (∀ pTilde : ℝ, 0 < pTilde → (-(schurBlock11 pTilde q₁ M₁₁)).PosDef) ∧
      ∃ pTilde > 0, ¬ (schurBlock22 pTilde q₂ M₂₂).PosDef := by
  refine ⟨fun pTilde hp ↦ ?_, ?_⟩
  · have hpsd : (pTilde⁻¹ • Matrix.vecMulVec q₁ q₁).PosSemidef := by
      have hv : (Matrix.vecMulVec q₁ (star q₁)).PosSemidef :=
        Matrix.posSemidef_vecMulVec_self_star q₁
      rw [star_trivial] at hv
      exact hv.smul (inv_nonneg.mpr hp.le)
    have hrew : -(schurBlock11 pTilde q₁ M₁₁) = (-M₁₁) + pTilde⁻¹ • Matrix.vecMulVec q₁ q₁ := by
      rw [schurBlock11, neg_sub, sub_eq_add_neg, add_comm]
    rw [hrew]
    exact hM₁₁.add_posSemidef hpsd
  · obtain ⟨i, hi⟩ : ∃ i : n₂, q₂ i ≠ 0 := Function.ne_iff.mp hq₂
    have hdiag_pos : 0 < M₂₂ i i := hM₂₂.diag_pos
    have hqi_pos : 0 < (q₂ i) ^ 2 := sq_pos_of_ne_zero hi
    let pTilde : ℝ := (q₂ i) ^ 2 / (2 * M₂₂ i i)
    have hp_pos : 0 < pTilde := div_pos hqi_pos (by linarith)
    refine ⟨pTilde, hp_pos, fun hpd ↦ ?_⟩
    have hschur_diag : 0 < schurBlock22 pTilde q₂ M₂₂ i i := hpd.diag_pos
    have hcalc : schurBlock22 pTilde q₂ M₂₂ i i = -M₂₂ i i := by
      rw [schurBlock22_apply]
      dsimp [pTilde]
      field_simp [hdiag_pos.ne', hqi_pos.ne']
      ring
    linarith

end PerturbedPivot

/-! ### 4. Dynamic pivot regularisation threshold, boundary counterexample, and strictness -/

section PivotRegularisation

/-- Diagonal pivot-regularisation ratio `(q₁ j) ^ 2 / (-M₁₁ j j)` for row/column `j` of the `(1,1)`
block. -/
@[nolint defsWithUnderscore]
noncomputable def pivotRegRatio {n₁ : Type*} (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) (j : n₁) : ℝ :=
  (q₁ j) ^ 2 / (-M₁₁ j j)

/-- Definitional equation for `pivotRegRatio`. -/
theorem pivotRegRatio_def {n₁ : Type*} (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) (j : n₁) :
    pivotRegRatio q₁ M₁₁ j = (q₁ j) ^ 2 / (-M₁₁ j j) :=
  by rfl

@[simp, grind =]
theorem pivotRegRatio_apply {n₁ : Type*} (q₁ : n₁ → ℝ) (M₁₁ : Matrix n₁ n₁ ℝ) (j : n₁) :
    pivotRegRatio q₁ M₁₁ j = (q₁ j) ^ 2 / (-M₁₁ j j) :=
  by rfl

/-- Maximum diagonal pivot-regularisation threshold `max_j (q₁ j) ^ 2 / (-M₁₁ j j)` over a finite
`(1,1)` index type `n₁` (defined as `0` when `n₁` is empty). -/
@[nolint defsWithUnderscore]
noncomputable def pivotRegMax {n₁ : Type*} [Fintype n₁] (q₁ : n₁ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) : ℝ :=
  if h : (Finset.univ : Finset n₁).Nonempty then
    Finset.univ.sup' h (pivotRegRatio q₁ M₁₁)
  else 0

/-- Definitional equation for `pivotRegMax`. -/
theorem pivotRegMax_def {n₁ : Type*} [Fintype n₁] (q₁ : n₁ → ℝ)
    (M₁₁ : Matrix n₁ n₁ ℝ) :
    pivotRegMax q₁ M₁₁ =
      if h : (Finset.univ : Finset n₁).Nonempty then
        Finset.univ.sup' h (pivotRegRatio q₁ M₁₁)
      else 0 :=
  by rfl

private theorem pivotRegMax_lt_iff_of_pos {n₁ : Type*} [Fintype n₁] {q₁ : n₁ → ℝ}
    {M₁₁ : Matrix n₁ n₁ ℝ} {B : ℝ} (hB : 0 < B) :
    pivotRegMax q₁ M₁₁ < B ↔ ∀ j : n₁, pivotRegRatio q₁ M₁₁ j < B := by
  by_cases h : (Finset.univ : Finset n₁).Nonempty
  · simp [pivotRegMax, h, Finset.sup'_lt_iff]
  · have hemp : Finset.univ = (∅ : Finset n₁) := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [pivotRegMax, h, ↓reduceDIte, hB, true_iff]
    intro j
    exact absurd (Finset.mem_univ j) (by simp [hemp])

private theorem pivotRegMax_le_iff_of_nonneg {n₁ : Type*} [Fintype n₁] {q₁ : n₁ → ℝ}
    {M₁₁ : Matrix n₁ n₁ ℝ} {B : ℝ} (hB : 0 ≤ B) :
    pivotRegMax q₁ M₁₁ ≤ B ↔ ∀ j : n₁, pivotRegRatio q₁ M₁₁ j ≤ B := by
  by_cases h : (Finset.univ : Finset n₁).Nonempty
  · simp [pivotRegMax, h, Finset.sup'_le_iff]
  · have hemp : Finset.univ = (∅ : Finset n₁) := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [pivotRegMax, h, ↓reduceDIte, hB, true_iff]
    intro j
    exact absurd (Finset.mem_univ j) (by simp [hemp])

/-- When `p < 0` and `M₂₂` is positive definite, every diagonal entry of `schurBlock22 p q₂ M₂₂` is
strictly positive. -/
theorem schurBlock22_diag_pos {n₂ : Type*} {p : ℝ} (hp : p < 0) (q₂ : n₂ → ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hM₂₂ : M₂₂.PosDef) (i : n₂) :
    0 < schurBlock22 p q₂ M₂₂ i i := by
  rw [schurBlock22_apply]
  have hd : 0 < M₂₂ i i := hM₂₂.diag_pos
  have hterm : p⁻¹ * (q₂ i * q₂ i) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hp.le) (mul_self_nonneg (q₂ i))
  linarith

/-- Entrywise equivalence for a negative pivot `p < 0` and negative definite `M₁₁`: the `j`-th
diagonal entry of `schurBlock11 p q₁ M₁₁` is strictly negative if and only if
`pivotRegRatio q₁ M₁₁ j < |p|`. -/
theorem schurBlock11_diag_neg_iff_lt_abs {n₁ : Type*} {p : ℝ} (hp : p < 0) (q₁ : n₁ → ℝ)
    {M₁₁ : Matrix n₁ n₁ ℝ} (hM₁₁ : (-M₁₁).PosDef) :
    (∀ j : n₁, schurBlock11 p q₁ M₁₁ j j < 0) ↔ ∀ j : n₁, pivotRegRatio q₁ M₁₁ j < |p| := by
  have habs : |p| = -p := abs_of_neg hp
  have habs_pos : 0 < |p| := abs_pos.mpr hp.ne
  refine forall_congr' fun j ↦ ?_
  have hd_pos : 0 < -M₁₁ j j := by
    have hpos : 0 < (-M₁₁) j j := hM₁₁.diag_pos
    simpa using hpos
  rw [schurBlock11_apply, pivotRegRatio_apply, div_lt_iff₀ hd_pos]
  have hrew : M₁₁ j j - p⁻¹ * (q₁ j * q₁ j) = M₁₁ j j + |p|⁻¹ * (q₁ j) ^ 2 := by
    rw [habs, inv_neg, sq]
    ring
  rw [hrew]
  constructor
  · intro hlt
    have hmul := mul_lt_mul_of_pos_left hlt habs_pos
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul, mul_zero] at hmul
    linarith
  · intro hlt
    have h1 : |p| * M₁₁ j j + (q₁ j) ^ 2 < 0 := by linarith
    have hdiv := div_neg_of_neg_of_pos h1 habs_pos
    have hsplit : (|p| * M₁₁ j j + (q₁ j) ^ 2) / |p| = M₁₁ j j + |p|⁻¹ * (q₁ j) ^ 2 := by
      field_simp [habs_pos.ne']
    rwa [hsplit] at hdiv

/-- **Sharp diagonal-sign characterization for negative-pivot regularisation**: over any finite
`(1,1)` index type `n₁` with `IsNegPivotStructure p M₁₁ M₂₂`, all `(1,1)` Schur diagonal
entries are strictly negative and all `(2,2)` Schur diagonal entries are strictly positive if and
only if `pivotRegMax q₁ M₁₁ < |p|`. -/
theorem schur_diag_strict_signs_iff {n₁ n₂ : Type*} [Fintype n₁]
    {p : ℝ} (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} {M₂₂ : Matrix n₂ n₂ ℝ}
    (hStruct : IsNegPivotStructure p M₁₁ M₂₂) :
    ((∀ j : n₁, schurBlock11 p q₁ M₁₁ j j < 0) ∧
      (∀ i : n₂, 0 < schurBlock22 p q₂ M₂₂ i i)) ↔
      pivotRegMax q₁ M₁₁ < |p| := by
  obtain ⟨hp, hM₁₁, hM₂₂⟩ := hStruct
  have h22 : ∀ i : n₂, 0 < schurBlock22 p q₂ M₂₂ i i := schurBlock22_diag_pos hp q₂ hM₂₂
  rw [pivotRegMax_lt_iff_of_pos (abs_pos.mpr hp.ne),
    ← schurBlock11_diag_neg_iff_lt_abs hp q₁ hM₁₁]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h22⟩⟩

/-- **Non-strict regularisation bound characterization**: for `p < 0` and negative definite `M₁₁`
on any finite index type `n₁`, the non-strict bound `pivotRegMax q₁ M₁₁ ≤ |p|` holds if and
only if every `(1,1)` Schur diagonal entry is nonpositive (`≤ 0`). -/
theorem schur_diag_nonpos_iff_le_pivotRegMax {n₁ : Type*} [Fintype n₁]
    {p : ℝ} (hp : p < 0) (q₁ : n₁ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (hM₁₁ : (-M₁₁).PosDef) :
    (∀ j : n₁, schurBlock11 p q₁ M₁₁ j j ≤ 0) ↔ pivotRegMax q₁ M₁₁ ≤ |p| := by
  have habs : |p| = -p := abs_of_neg hp
  have habs_pos : 0 < |p| := abs_pos.mpr hp.ne
  rw [pivotRegMax_le_iff_of_nonneg habs_pos.le]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j
    have hd_pos : 0 < -M₁₁ j j := by
      have hpos : 0 < (-M₁₁) j j := hM₁₁.diag_pos
      simpa using hpos
    rw [pivotRegRatio_apply, div_le_iff₀ hd_pos]
    rw [schurBlock11_apply] at hj
    have hrew : M₁₁ j j - p⁻¹ * (q₁ j * q₁ j) = M₁₁ j j + |p|⁻¹ * (q₁ j) ^ 2 := by
      rw [habs, inv_neg, sq]
      ring
    rw [hrew] at hj
    have hmul := mul_le_mul_of_nonneg_left hj habs_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul, mul_zero] at hmul
    linarith
  · have hj := h j
    have hd_pos : 0 < -M₁₁ j j := by
      have hpos : 0 < (-M₁₁) j j := hM₁₁.diag_pos
      simpa using hpos
    rw [pivotRegRatio_apply, div_le_iff₀ hd_pos] at hj
    rw [schurBlock11_apply]
    have hrew : M₁₁ j j - p⁻¹ * (q₁ j * q₁ j) = (|p| * M₁₁ j j + (q₁ j) ^ 2) / |p| := by
      rw [habs]
      field_simp [hp.ne]
      ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) habs_pos.le

/-- Sharp strict diagonal-sign characterization stated directly on `pivotSchurComplement`. -/
theorem pivotSchurComplement_diag_strict_signs_iff {n₁ n₂ : Type*} [Fintype n₁]
    {p : ℝ} (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (M₂₁ : Matrix n₂ n₁ ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hStruct : IsNegPivotStructure p M₁₁ M₂₂) :
    ((∀ j : n₁, pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ (Sum.inl j) (Sum.inl j) < 0) ∧
      (∀ i : n₂, 0 < pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ (Sum.inr i) (Sum.inr i))) ↔
      pivotRegMax q₁ M₁₁ < |p| := by
  simpa [pivotSchurComplement, quasiDefBlock] using
    schur_diag_strict_signs_iff q₁ q₂ hStruct

/-- Non-strict diagonal-sign characterization stated directly on `pivotSchurComplement`: under
`IsNegPivotStructure p M₁₁ M₂₂`, all `(1,1)` diagonal entries are `≤ 0` and all `(2,2)` diagonal
entries are `> 0` if and only if `pivotRegMax q₁ M₁₁ ≤ |p|`. -/
theorem pivotSchurComplement_diag_nonpos_pos_iff {n₁ n₂ : Type*} [Fintype n₁]
    {p : ℝ} (q₁ : n₁ → ℝ) (q₂ : n₂ → ℝ) {M₁₁ : Matrix n₁ n₁ ℝ} (M₂₁ : Matrix n₂ n₁ ℝ)
    {M₂₂ : Matrix n₂ n₂ ℝ} (hStruct : IsNegPivotStructure p M₁₁ M₂₂) :
    ((∀ j : n₁, pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ (Sum.inl j) (Sum.inl j) ≤ 0) ∧
      (∀ i : n₂, 0 < pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ (Sum.inr i) (Sum.inr i))) ↔
      pivotRegMax q₁ M₁₁ ≤ |p| := by
  obtain ⟨hp, hM₁₁, hM₂₂⟩ := hStruct
  have h22 : ∀ i : n₂, 0 < schurBlock22 p q₂ M₂₂ i i := schurBlock22_diag_pos hp q₂ hM₂₂
  have h11 := schur_diag_nonpos_iff_le_pivotRegMax hp q₁ hM₁₁
  simp only [pivotSchurComplement, quasiDefBlock, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]
  exact ⟨fun h ↦ h11.mp h.1, fun h ↦ ⟨h11.mpr h, h22⟩⟩

/-- **Boundary counterexample (`5 × 5` stage matrix on `Unit ⊕ (Fin 2 ⊕ Fin 2)`)**: explicit
non-diagonal symmetric definite blocks `M₁₁, M₂₂`, invertible off-diagonal block `M₂₁`, nonzero
vectors `q₁, q₂`, an unperturbed negative pivot `pBar < p < 0` satisfying
`IsNegDefLeadBlock pBar q₁ M₁₁`, and a perturbed pivot `p = -1 / 2` attaining the non-strict
threshold `pivotRegMax q₁ M₁₁ = |p| = 1 / 2`, for which the `(0,0)` diagonal entry of
`schurBlock11 p q₁ M₁₁` (and of `pivotSchurComplement`) vanishes rather than remaining `< 0`. -/
theorem prop_regularise_boundary_counterexample :
    ∃ (p pBar : ℝ) (q₁ q₂ : Fin 2 → ℝ)
      (M₁₁ M₂₁ M₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁ 0 1 ≠ 0 ∧ M₂₂ 0 1 ≠ 0 ∧ IsUnit M₂₁ ∧ q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      pBar < p ∧ p < 0 ∧
      IsNegPivotStructure p M₁₁ M₂₂ ∧
      IsNegDefLeadBlock pBar q₁ M₁₁ ∧
      IsQuasiDefiniteBlock (pivotSchurComplement pBar q₁ q₂ M₁₁ M₂₁ M₂₂) ∧
      (pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂).IsSymm ∧
      pivotRegMax q₁ M₁₁ ≤ |p| ∧
      pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂ (Sum.inl 0) (Sum.inl 0) = 0 ∧
      schurBlock11 p q₁ M₁₁ 0 0 = 0 ∧
      ¬ (schurBlock11 p q₁ M₁₁ 0 0 < 0) ∧
      ¬ IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  let p : ℝ := -1 / 2
  have hStruct : IsNegPivotStructure p benchM11 benchM22 :=
    ⟨by norm_num [p], neg_posDef_benchM11, posDef_benchM22⟩
  have hle : pivotRegMax benchQ1 benchM11 ≤ |p| := by
    rw [pivotRegMax_le_iff_of_nonneg (abs_nonneg p)]
    intro j
    fin_cases j <;> norm_num [p, benchQ1, benchM11, pivotRegRatio]
  have hd0 : schurBlock11 p benchQ1 benchM11 0 0 = 0 := by
    norm_num [p, benchQ1, benchM11, schurBlock11]
  have hpsc0 :
      pivotSchurComplement p benchQ1 benchQ2 benchM11 benchM21 benchM22
        (Sum.inl 0) (Sum.inl 0) = 0 := by
    simpa [pivotSchurComplement, quasiDefBlock] using hd0
  refine ⟨p, -4, benchQ1, benchQ2, benchM11, benchM21, benchM22,
    by norm_num [benchM11], by norm_num [benchM22], isUnit_benchM21, benchQ1_ne_zero,
    benchQ2_ne_zero, by norm_num [p], by norm_num [p], hStruct, isNegDefLeadBlock_bench,
    quasidefinite_pivotSchurComplement benchQ2 benchM21 isNegDefLeadBlock_bench posDef_benchM22,
    isSymm_pivotStage_bench p, hle, hpsc0, hd0, by linarith, fun hqd ↦ ?_⟩
  have hneg : pivotSchurComplement p benchQ1 benchQ2 benchM11 benchM21 benchM22
      (Sum.inl 0) (Sum.inl 0) < 0 := hqd.diag₁₁_neg 0
  linarith

/-- **Strictness of diagonal signs vs quasi-definiteness on `Fin 2 ⊕ Fin 2`**: explicit
non-diagonal symmetric definite blocks `M₁₁, M₂₂`, invertible off-diagonal block `M₂₁`, nonzero
vectors `q₁, q₂`, an unperturbed negative pivot `pBar < p < 0` satisfying
`IsNegDefLeadBlock pBar q₁ M₁₁`, and a regularised pivot `p = -1` satisfying the strict threshold
`pivotRegMax q₁ M₁₁ < |p|` (`1 / 2 < 1`, so all diagonal entries of `pivotSchurComplement` have
strict negative/positive signs), yet whose Schur complement `pivotSchurComplement` is not
quasi-definite because off-diagonal coupling destroys negative definiteness of `schurBlock11`. -/
theorem exists_strict_diag_signs_not_quasidefinite :
    ∃ (p pBar : ℝ) (q₁ q₂ : Fin 2 → ℝ)
      (M₁₁ M₂₁ M₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁ 0 1 ≠ 0 ∧ M₂₂ 0 1 ≠ 0 ∧ IsUnit M₂₁ ∧ q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      pBar < p ∧ p < 0 ∧
      IsNegPivotStructure p M₁₁ M₂₂ ∧
      IsNegDefLeadBlock pBar q₁ M₁₁ ∧
      IsQuasiDefiniteBlock (pivotSchurComplement pBar q₁ q₂ M₁₁ M₂₁ M₂₂) ∧
      (pivotStageMatrix p q₁ q₂ M₁₁ M₂₁ M₂₂).IsSymm ∧
      pivotRegMax q₁ M₁₁ < |p| ∧
      (∀ j : Fin 2, schurBlock11 p q₁ M₁₁ j j < 0) ∧
      (∀ i : Fin 2, 0 < schurBlock22 p q₂ M₂₂ i i) ∧
      ¬ IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  let p : ℝ := -1
  have hStruct : IsNegPivotStructure p benchM11 benchM22 :=
    ⟨by norm_num [p], neg_posDef_benchM11, posDef_benchM22⟩
  have hlt : pivotRegMax benchQ1 benchM11 < |p| := by
    rw [pivotRegMax_lt_iff_of_pos (by norm_num [p])]
    intro j
    fin_cases j <;> norm_num [p, benchQ1, benchM11, pivotRegRatio]
  have hsigns := (schur_diag_strict_signs_iff benchQ1 benchQ2 hStruct).mpr hlt
  refine ⟨p, -4, benchQ1, benchQ2, benchM11, benchM21, benchM22,
    by norm_num [benchM11], by norm_num [benchM22], isUnit_benchM21, benchQ1_ne_zero,
    benchQ2_ne_zero, by norm_num [p], by norm_num [p], hStruct, isNegDefLeadBlock_bench,
    quasidefinite_pivotSchurComplement benchQ2 benchM21 isNegDefLeadBlock_bench posDef_benchM22,
    isSymm_pivotStage_bench p, hlt, hsigns.1, hsigns.2, fun hqd ↦ ?_⟩
  have hneg11 : (-(schurBlock11 p benchQ1 benchM11)).PosDef :=
    (isQuasiDefiniteBlock_quasiDefBlock_iff.mp hqd).1
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := benchQ1_ne_zero
  have hpos := hneg11.dotProduct_mulVec_pos hv
  have hval : star v ⬝ᵥ ((-(schurBlock11 p benchQ1 benchM11)) *ᵥ v) = (-2 : ℝ) := by
    simp [v, p, benchQ1, benchM11, schurBlock11, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  rw [hval] at hpos
  norm_num at hpos

private theorem isPosDefTrailBlock_bench :
    IsPosDefTrailBlock benchM22 benchQ2 (6 : ℝ) := by
  rw [isPosDefTrailBlock_def, Matrix.posDef_iff_dotProduct_mulVec]
  have h2 : benchM22.IsSymm := Matrix.isHermitian_iff_isSymm.mp posDef_benchM22.isHermitian
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext (i | u) (j | v) <;> simp [posPivotTrailBlock, h2.apply]
  · let x₀ : ℝ := z (Sum.inl 0)
    let x₁ : ℝ := z (Sum.inl 1)
    let β : ℝ := z (Sum.inr ())
    have hval : star z ⬝ᵥ (posPivotTrailBlock benchM22 benchQ2 (6 : ℝ) *ᵥ z) =
        (x₀ + x₁) ^ 2 + (x₀ + β) ^ 2 + (x₁ + 2 * β) ^ 2 + β ^ 2 := by
      simp [x₀, x₁, β, posPivotTrailBlock, benchM22, benchQ2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]
      ring
    rw [hval]
    have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      ext (i | u)
      · fin_cases i <;> simp [x₀, x₁, h.1, h.2.1]
      · cases u
        simp [β, h.2.2]
    rcases hne with h0 | h1 | hβ
    · by_cases hβ0 : β = 0
      · have hp0 : 0 < (x₀ + β) ^ 2 := by simpa [hβ0] using sq_pos_of_ne_zero h0
        linarith [hp0, sq_nonneg (x₀ + x₁), sq_nonneg (x₁ + 2 * β), sq_nonneg β]
      · linarith [sq_pos_of_ne_zero hβ0, sq_nonneg (x₀ + x₁), sq_nonneg (x₀ + β),
          sq_nonneg (x₁ + 2 * β)]
    · by_cases hβ0 : β = 0
      · have hp1 : 0 < (x₁ + 2 * β) ^ 2 := by simpa [hβ0] using sq_pos_of_ne_zero h1
        linarith [hp1, sq_nonneg (x₀ + x₁), sq_nonneg (x₀ + β), sq_nonneg β]
      · linarith [sq_pos_of_ne_zero hβ0, sq_nonneg (x₀ + x₁), sq_nonneg (x₀ + β),
          sq_nonneg (x₁ + 2 * β)]
    · linarith [sq_pos_of_ne_zero hβ, sq_nonneg (x₀ + x₁), sq_nonneg (x₀ + β),
        sq_nonneg (x₁ + 2 * β)]

/-- **Non-vacuity witness for positive-pivot elimination (`5 × 5` stage matrix on
`(Fin 2 ⊕ Fin 2) ⊕ Unit`)**: explicit non-diagonal symmetric definite blocks `M₁₁ ≺ 0` and
`M₂₂ ≻ 0`, invertible off-diagonal block `M₂₁ ≠ 0`, nonzero coupling vectors `q₁, q₂`, and
positive pivot `p = 6 > 0` satisfying `IsPosDefTrailBlock M₂₂ q₂ p`, symmetry of the `5 × 5`
stage matrix `posPivotStageMatrix M₁₁ M₂₁ M₂₂ q₁ q₂ p`, and quasi-definiteness of the Schur
complement `pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂`. -/
theorem exists_posPivot_quasidefinite_witness :
    ∃ (p : ℝ) (q₁ q₂ : Fin 2 → ℝ)
      (M₁₁ M₂₁ M₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁ 0 1 ≠ 0 ∧ M₂₂ 0 1 ≠ 0 ∧ M₂₁ ≠ 0 ∧ IsUnit M₂₁ ∧ q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      0 < p ∧ (-M₁₁).PosDef ∧ M₂₂.PosDef ∧
      IsPosDefTrailBlock M₂₂ q₂ p ∧
      (posPivotStageMatrix M₁₁ M₂₁ M₂₂ q₁ q₂ p).IsSymm ∧
      IsQuasiDefiniteBlock (pivotSchurComplement p q₁ q₂ M₁₁ M₂₁ M₂₂) := by
  have hM21_ne : benchM21 ≠ 0 := by
    intro h
    have h00 : benchM21 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num [benchM21] at h00
  have h1 : benchM11.IsSymm := isSymm_of_neg_posDef neg_posDef_benchM11
  have h2 : benchM22.IsSymm := Matrix.isHermitian_iff_isSymm.mp posDef_benchM22.isHermitian
  have hsymm :
      (posPivotStageMatrix benchM11 benchM21 benchM22 benchQ1 benchQ2 (6 : ℝ)).IsSymm := by
    ext ((i₁ | i₂) | u) ((j₁ | j₂) | w) <;>
      simp [posPivotStageMatrix, quasiDefBlock, h1.apply, h2.apply]
  exact ⟨6, benchQ1, benchQ2, benchM11, benchM21, benchM22,
    by norm_num [benchM11], by norm_num [benchM22], hM21_ne, isUnit_benchM21, benchQ1_ne_zero,
    benchQ2_ne_zero, by norm_num, neg_posDef_benchM11, posDef_benchM22,
    isPosDefTrailBlock_bench, hsymm,
    quasidefinite_schur_of_pos_pivot benchM21 benchQ1 neg_posDef_benchM11
      isPosDefTrailBlock_bench⟩

end PivotRegularisation

end Papers.arxiv_2508_04370

