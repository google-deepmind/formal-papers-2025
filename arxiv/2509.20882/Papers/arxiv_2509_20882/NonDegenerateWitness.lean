module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20882.ExcessiveRisk
public import Papers.arxiv_2509_20882.SimilarityScore
public import Papers.arxiv_2509_20882.Witnesses

/-!
# Non-Degenerate Input-Dependent Gram Witnesses for CB-ICL

This module provides non-degenerate intended-domain CB-ICL witnesses on `X = Fin 2`, `M = 3`,
`K = 3` where the single-input Gram matrix `\mathbf{F}(x)` genuinely varies with `x`
(`gramF nondegF 0 ≠ gramF nondegF 1`), jointly inhabiting:

1. **Strict similarity score separation (Theorem B.1 and Proposition B.2)**:
   with `nondegXSeq2 = ![0, 1]` (`nondegXSeq2 0 ≠ nondegXSeq2 1`), `empGramF nondegF nondegXSeq2`
   is the `3 × 3` identity, while `gramF nondegF 0` has largest eigenvalue `2 > 1`, inhabiting
   `1 < maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹)` and
   `¬ (empGramF nondegF nondegXSeq2 - gramF nondegF 0).PosSemidef`.
2. **Theorem 4.2 (`excessiveRisk_complete_sufficient_le`)**:
   `(nondegPX, nondegPY, nondegF, nondegAlpha, nondegXSeq2, 0)` with `nondegPY 0 ≠ nondegPY 1`.
3. **Theorem 4.3 (`excessiveRisk_complete_le`)**:
   `(nondegPX, nondegPY, nondegF, nondegAlpha, nondegXSeq1, 1)` where `empGramF nondegF nondegXSeq1`
   is singular (`¬ IsSufficientDemos`), `gramF nondegF 1 ≠ empGramF nondegF nondegXSeq1`, and the
   null-space bias squared norm equals `1 / 32 > 0`.
4. **Theorem 4.4 (`expectedExcessiveRisk_le`)**:
   `(nondegPX, nondegIncPY, nondegF, nondegAlpha, nondegR, nondegXSeq1)` with incomplete residual
   `nondegR 0 0 = 1 / 12 ≠ 0`, `IsOrthogonalResidual nondegPX nondegF nondegR`, singular
   `empGramF nondegF nondegXSeq1`, positive null-space expected bias `1 / 64 > 0`, and positive
   expected residual energy `1 / 24 > 0`.

## Main declarations

* `Papers.arxiv_2509_20882.nondegPX`, `Papers.arxiv_2509_20882.nondegF`,
  `Papers.arxiv_2509_20882.nondegAlpha`, `Papers.arxiv_2509_20882.nondegPY`,
  `Papers.arxiv_2509_20882.nondegXSeq2`, `Papers.arxiv_2509_20882.nondegXSeq1`,
  `Papers.arxiv_2509_20882.nondegPinv0`, `Papers.arxiv_2509_20882.nondegR`,
  `Papers.arxiv_2509_20882.nondegIncPY`.
* `Papers.arxiv_2509_20882.witness_nondeg_joint_nonvacuity`.

## Source correspondence

* Section 4.1,
  Section 4.2,
  Section 4.3, and Appendix B.1: `witness_nondeg_joint_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory
open scoped MatrixOrder

section NonDegenerateWitness

private theorem fin2_cases (y : Fin 2) : y = 0 ∨ y = 1 := by
  rcases y with ⟨_ | _ | n, hn⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | n, hn⟩ <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]

private theorem inv_sqrt2_sq :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem inv_sqrt3_sq :
    (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Uniform query input distribution `P_X(x) = 1 / 2` on `X = Fin 2`. -/
noncomputable def nondegPX : Fin 2 → ℝ := witnessPX

/-- `nondegPX` is a valid probability distribution on `Fin 2`. -/
theorem isProbDist_nondegPX : IsProbDist nondegPX := isProbDist_witnessPX

/-- Semantic embedding `nondegF : Fin 2 → Fin 3 → Fin 3 → ℝ` whose Gram matrix genuinely depends
on `x`: coordinates `k = 0, 1` align at `x = 0` and oppose at `x = 1`, while `k = 2` is the
bias-padding coordinate `1 / \sqrt{3}`. -/
noncomputable def nondegF : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  fun x y k ↦
    if k = 0 then
      if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0
    else if k = 1 then
      (if x = 0 then 1 else -1) *
        (if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0)
    else
      1 / Real.sqrt 3

/-- Definitional unfolding of `nondegF`. -/
theorem nondegF_def (x : Fin 2) (y k : Fin 3) :
    nondegF x y k =
      if k = 0 then
        if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0
      else if k = 1 then
        (if x = 0 then 1 else -1) *
          (if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0)
      else
        1 / Real.sqrt 3 := rfl

/-- Every non-bias coordinate `k < 2` of `nondegF` satisfies `IsNormalizedCoord nondegF k`. -/
theorem isNormalizedCoord_nondegF (k : Fin 3) (hk : (k : ℕ) < 2) :
    IsNormalizedCoord nondegF k := by
  rcases fin3_cases k with rfl | rfl | rfl
  · refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [Fin.sum_univ_three, nondegF]
    · simp only [Fin.sum_univ_three, Fin.isValue, nondegF, ↓reduceIte,
        one_ne_zero, Fin.reduceEq, one_div, neg_sq]
      rw [sq, inv_sqrt2_sq]
      norm_num
  · refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rcases fin2_cases x with rfl | rfl <;> simp [Fin.sum_univ_three, nondegF]
    · rcases fin2_cases x with rfl | rfl <;>
        · simp only [Fin.sum_univ_three, Fin.isValue, nondegF, ↓reduceIte,
            one_ne_zero, Fin.reduceEq, one_div, one_mul, neg_mul, neg_sq]
          rw [sq, inv_sqrt2_sq]
          norm_num
  · exact False.elim (by omega)

/-- Coordinate `k = 2` of `nondegF` satisfies `HasBiasPadding nondegF 2`. -/
theorem hasBiasPadding_nondegF : HasBiasPadding nondegF 2 := by
  intro x y; simp [nondegF]

/-- Explicit matrix entries of `gramF nondegF 0`: `[[1, 1, 0], [1, 1, 0], [0, 0, 1]]`. -/
theorem gramF_nondegF_zero :
    gramF nondegF 0 =
      Matrix.of fun i j : Fin 3 ↦
        if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then 1 else if i = 2 ∧ j = 2 then 1 else 0 := by
  have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [gramF_def, embMat_def, Matrix.mul_apply, Fin.sum_univ_three, nondegF,
      inv_sqrt2_sq, inv_sqrt3_sq, hhalf]

/-- Explicit matrix entries of `gramF nondegF 1`: `[[1, -1, 0], [-1, 1, 0], [0, 0, 1]]`. -/
theorem gramF_nondegF_one :
    gramF nondegF 1 =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then 1 else if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then -1 else 0 := by
  have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  have hnhalf : -(2⁻¹ : ℝ) + -(2⁻¹ : ℝ) = -1 := by norm_num
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [gramF_def, embMat_def, Matrix.mul_apply, Fin.sum_univ_three, nondegF,
      inv_sqrt2_sq, inv_sqrt3_sq, hhalf, hnhalf]

/-- The single-input Gram matrix of `nondegF` genuinely varies with `x`. -/
theorem gramF_nondegF_zero_ne_one : gramF nondegF 0 ≠ gramF nondegF 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [gramF_nondegF_zero, gramF_nondegF_one] at h01
  norm_num at h01

/-- Balanced length-2 demonstration input sequence `![0, 1]` on `Fin 2`. -/
def nondegXSeq2 : Fin 2 → Fin 2 := ![0, 1]

/-- `nondegXSeq2` is non-constant (`nondegXSeq2 0 ≠ nondegXSeq2 1`). -/
theorem nondegXSeq2_nonconst : nondegXSeq2 0 ≠ nondegXSeq2 1 := by decide

/-- On `nondegXSeq2 = ![0, 1]`, the empirical Gram matrix `empGramF nondegF nondegXSeq2` is `1`. -/
theorem empGramF_nondegF_seq2 : empGramF nondegF nondegXSeq2 = 1 := by
  rw [empGramF_eq_sum_gramF, Fin.sum_univ_two]
  ext i j
  have h0 : nondegXSeq2 0 = 0 := rfl
  have h1 : nondegXSeq2 1 = 1 := rfl
  rw [h0, h1, gramF_nondegF_zero, gramF_nondegF_one]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_false, and_true]; norm_num)

/-- `nondegXSeq2` is sufficient (`IsSufficientDemos`) and `empGramF` is positive definite. -/
theorem isSufficientDemos_nondegF_seq2 : IsSufficientDemos nondegF nondegXSeq2 := by
  rw [isSufficientDemos_def, empGramF_nondegF_seq2]; exact isUnit_one

theorem posDef_empGramF_nondegF_seq2 : (empGramF nondegF nondegXSeq2).PosDef := by
  rw [empGramF_nondegF_seq2]; exact Matrix.PosDef.one

/-- Exact similarity score `maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹) = 2`
exceeding `1`, giving a strict witness for Theorem B.1 and separating Proposition B.2. -/
theorem maxEigenvalue_gramF_zero_mul_inv_seq2 :
    maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹) = 2 := by
  rw [empGramF_nondegF_seq2, inv_one, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_dotProduct_mulVec_le (isHermitian_gramF nondegF 0) fun v ↦ ?_
    have hq : v ⬝ᵥ (gramF nondegF 0 *ᵥ v) = (v 0 + v 1) ^ 2 + (v 2) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Fin.isValue, gramF_nondegF_zero,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    have hv : v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Fin.isValue]
      ring
    rw [hq, hv]
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 2)]
  · let u : Fin 3 → ℝ := ![1, 1, 0]
    have hu_norm : u ⬝ᵥ u = 2 := by
      simp only [u, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      norm_num
    have hu_quad : u ⬝ᵥ (gramF nondegF 0 *ᵥ u) = 4 := by
      simp only [u, dotProduct, mulVec, Fin.sum_univ_three, Fin.isValue, gramF_nondegF_zero,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
    have hRay := dotProduct_mulVec_le_maxEigenvalue (isHermitian_gramF nondegF 0) u
    rw [hu_quad, hu_norm] at hRay
    linarith

/-- Strict separation of Theorem B.1 and Proposition B.2 on `(nondegF, nondegXSeq2, 0)`. -/
theorem strict_simScore_nondegF_seq2 :
    1 < maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹) ∧
      ¬ (empGramF nondegF nondegXSeq2 - gramF nondegF 0).PosSemidef := by
  refine ⟨?_, ?_⟩
  · rw [maxEigenvalue_gramF_zero_mul_inv_seq2]; norm_num
  · rw [← maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff nondegF nondegXSeq2 0
      posDef_empGramF_nondegF_seq2 hasBiasPadding_nondegF, maxEigenvalue_gramF_zero_mul_inv_seq2]
    norm_num

/-- Concept parameter vector `nondegAlpha : Fin 3 → ℝ`. -/
noncomputable def nondegAlpha : Fin 3 → ℝ :=
  fun k ↦
    if k = 0 then 1 / (6 * Real.sqrt 2)
    else if k = 1 then -(1 / (12 * Real.sqrt 2))
    else 1 / Real.sqrt 3

/-- Definitional unfolding of `nondegAlpha`. -/
theorem nondegAlpha_def (k : Fin 3) :
    nondegAlpha k =
      if k = 0 then 1 / (6 * Real.sqrt 2)
      else if k = 1 then -(1 / (12 * Real.sqrt 2))
      else 1 / Real.sqrt 3 := rfl

/-- Complete conditional label distribution `nondegPY x y = nondegAlpha ⬝ᵥ nondegF x y`. -/
noncomputable def nondegPY : Fin 2 → Fin 3 → ℝ :=
  fun x y ↦ nondegAlpha ⬝ᵥ nondegF x y

/-- Definitional unfolding of `nondegPY`. -/
theorem nondegPY_def (x : Fin 2) (y : Fin 3) :
    nondegPY x y = nondegAlpha ⬝ᵥ nondegF x y := rfl

@[simp]
theorem nondegPY_zero_zero : nondegPY 0 0 = 3 / 8 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt2_sq, sq, inv_sqrt3_sq]; norm_num

@[simp]
theorem nondegPY_zero_one : nondegPY 0 1 = 7 / 24 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt2_sq, sq, inv_sqrt3_sq]; norm_num

@[simp]
theorem nondegPY_zero_two : nondegPY 0 2 = 1 / 3 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt3_sq]; norm_num

@[simp]
theorem nondegPY_one_zero : nondegPY 1 0 = 11 / 24 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt2_sq, sq, inv_sqrt3_sq]; norm_num

@[simp]
theorem nondegPY_one_one : nondegPY 1 1 = 5 / 24 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt2_sq, sq, inv_sqrt3_sq]; norm_num

@[simp]
theorem nondegPY_one_two : nondegPY 1 2 = 1 / 3 := by
  simp only [nondegPY_def, dotProduct, Fin.sum_univ_three, nondegAlpha, nondegF,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf; rw [sq, inv_sqrt3_sq]; norm_num

/-- `nondegPY` varies nontrivially with `x`: `nondegPY 0 ≠ nondegPY 1`. -/
theorem nondegPY_zero_ne_one : nondegPY 0 ≠ nondegPY 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- `nondegPY` is a valid conditional probability distribution on `Fin 3`. -/
theorem isCondProbDist_nondegPY : IsCondProbDist nondegPY := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases fin2_cases x with rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl <;> norm_num
  · rcases fin2_cases x with rfl | rfl <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, nondegPY_zero_zero, nondegPY_zero_one,
        nondegPY_zero_two, nondegPY_one_zero, nondegPY_one_one, nondegPY_one_two]; norm_num)

/-- `(nondegPY, nondegF, nondegAlpha)` is a complete CB-ICL model. -/
theorem isCompleteModel_nondegPY : IsCompleteModel nondegPY nondegF nondegAlpha :=
  fun _ _ ↦ rfl

/-- Single-demonstration insufficient prompt sequence `fun _ ↦ 0 : Fin 1 → Fin 2`. -/
def nondegXSeq1 : Fin 1 → Fin 2 := fun _ ↦ 0

/-- On `nondegXSeq1`, `empGramF nondegF nondegXSeq1 = gramF nondegF 0`. -/
theorem empGramF_nondegF_seq1 : empGramF nondegF nondegXSeq1 = gramF nondegF 0 := by
  rw [empGramF_eq_sum_gramF, Fin.sum_univ_one]
  simp [nondegXSeq1]

/-- `nondegXSeq1` is insufficient because rows `0` and `1` of `empGramF` coincide. -/
theorem not_isSufficientDemos_nondegF_seq1 : ¬ IsSufficientDemos nondegF nondegXSeq1 := by
  rw [isSufficientDemos_def, Matrix.isUnit_iff_isUnit_det, empGramF_nondegF_seq1]
  have hdet : (gramF nondegF 0).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
    ext j; simp [gramF_nondegF_zero]
  rw [hdet]; exact not_isUnit_zero

/-- Explicit Moore–Penrose pseudoinverse of `gramF nondegF 0`:
`[[1/4, 1/4, 0], [1/4, 1/4, 0], [0, 0, 1]]`. -/
noncomputable def nondegPinv0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then 1 / 4 else if i = 2 ∧ j = 2 then 1 else 0

/-- Verification of `IsMoorePenroseInverse (gramF nondegF 0) nondegPinv0`. -/
theorem isMoorePenroseInverse_nondegPinv0 :
    IsMoorePenroseInverse (gramF nondegF 0) nondegPinv0 := by
  have h4a : (4⁻¹ : ℝ) + 4⁻¹ + (4⁻¹ + 4⁻¹) = 1 := by norm_num
  have h4b : ((4⁻¹ : ℝ) + 4⁻¹) * 4⁻¹ + ((4⁻¹ : ℝ) + 4⁻¹) * 4⁻¹ = 4⁻¹ := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, gramF_nondegF_zero, nondegPinv0, h4a]
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, gramF_nondegF_zero, nondegPinv0, h4b]
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, gramF_nondegF_zero,
        nondegPinv0]
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, gramF_nondegF_zero,
        nondegPinv0]

/-- Identification `(empGramF nondegF nondegXSeq1).pinv = nondegPinv0`. -/
theorem pinv_empGramF_nondegF_seq1 :
    (empGramF nondegF nondegXSeq1).pinv = nondegPinv0 := by
  rw [empGramF_nondegF_seq1]
  exact isMoorePenroseInverse_nondegPinv0.eq_pinv.symm

private theorem nullProjF_nondegF_seq1_eq :
    nullProjF nondegF nondegXSeq1 =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then 1 / 2
        else if i = 0 ∧ j = 1 then -(1 / 2)
        else if i = 1 ∧ j = 0 then -(1 / 2)
        else if i = 1 ∧ j = 1 then 1 / 2
        else 0 := by
  rw [nullProjF_def, pinv_empGramF_nondegF_seq1, empGramF_nondegF_seq1]
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three,
      gramF_nondegF_zero, nondegPinv0, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two]; norm_num)

/-- Explicit coordinates of `nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha`:
`(1 / (8\sqrt{2}), -(1 / (8\sqrt{2})), 0)`. -/
theorem nullProjF_nondegF_seq1_mulVec_alpha (k : Fin 3) :
    (nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha) k =
      if k = 0 then 1 / (8 * Real.sqrt 2)
      else if k = 1 then -(1 / (8 * Real.sqrt 2))
      else 0 := by
  rw [nullProjF_nondegF_seq1_eq]
  rcases fin3_cases k with rfl | rfl | rfl
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, nondegAlpha, Fin.isValue]
    norm_num; ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, nondegAlpha, Fin.isValue]
    norm_num; ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, nondegAlpha, Fin.isValue]
    norm_num

/-- At query `x_Q = 1`, the null-space bias vector equals `(1 / 8, -(1 / 8), 0)`. -/
theorem nullBiasVec_nondegF_seq1 (y : Fin 3) :
    ((embMat nondegF 1)ᵀ *ᵥ (nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha)) y =
      if y = 0 then 1 / 8 else if y = 1 then -(1 / 8) else 0 := by
  rw [mulVec]
  simp only [dotProduct, transpose_apply, embMat_apply, Fin.sum_univ_three,
    nullProjF_nondegF_seq1_mulVec_alpha, Fin.isValue, ↓reduceIte,
    one_ne_zero, Fin.reduceEq]
  rcases fin3_cases y with rfl | rfl | rfl
  · simp only [nondegF, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
    ring_nf; rw [sq, inv_sqrt2_sq]; norm_num
  · simp only [nondegF, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
    ring_nf; rw [sq, inv_sqrt2_sq]; norm_num
  · simp [nondegF]

/-- The squared norm of the null-space bias vector in Theorem 4.3 at `x_Q = 1` equals `1 / 32`. -/
theorem nullBiasVec_nondegF_seq1_sqNorm :
    let v : Fin 3 → ℝ := (embMat nondegF 1)ᵀ *ᵥ (nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha)
    v ⬝ᵥ v = 1 / 32 := by
  intro v
  simp only [v, dotProduct, Fin.sum_univ_three, nullBiasVec_nondegF_seq1]
  norm_num

/-- Residual function `nondegR : Fin 2 → Fin 3 → ℝ` satisfying `IsOrthogonalResidual` and
`nondegR 0 0 = 1 / 12 ≠ 0`. -/
noncomputable def nondegR : Fin 2 → Fin 3 → ℝ :=
  fun x y ↦ (if x = 0 then 1 else -1) * (if y = 2 then -(1 / 6) else 1 / 12)

/-- Definitional unfolding of `nondegR`. -/
theorem nondegR_def (x : Fin 2) (y : Fin 3) :
    nondegR x y = (if x = 0 then 1 else -1) * (if y = 2 then -(1 / 6) else 1 / 12) := rfl

/-- `nondegR` is non-zero (`nondegR 0 0 = 1 / 12 ≠ 0`). -/
theorem nondegR_ne_zero : nondegR 0 0 ≠ 0 := by
  simp [nondegR]

/-- `nondegR` is orthogonal to `nondegF` under `nondegPX`. -/
theorem isOrthogonalResidual_nondegR :
    IsOrthogonalResidual nondegPX nondegF nondegR := by
  intro k
  rcases fin3_cases k with rfl | rfl | rfl
  · simp [Fin.sum_univ_two, Fin.sum_univ_three, nondegPX, witnessPX_def, nondegF, nondegR]
  · simp [Fin.sum_univ_two, Fin.sum_univ_three, nondegPX, witnessPX_def, nondegF, nondegR]
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, nondegPX, witnessPX_def,
      nondegF, nondegR, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_mul, neg_mul]
    ring

/-- Incomplete conditional label distribution
`nondegIncPY x y = nondegAlpha ⬝ᵥ nondegF x y + nondegR x y`. -/
noncomputable def nondegIncPY : Fin 2 → Fin 3 → ℝ :=
  fun x y ↦ nondegAlpha ⬝ᵥ nondegF x y + nondegR x y

/-- Definitional unfolding of `nondegIncPY`. -/
theorem nondegIncPY_def (x : Fin 2) (y : Fin 3) :
    nondegIncPY x y = nondegAlpha ⬝ᵥ nondegF x y + nondegR x y := rfl

@[simp]
theorem nondegIncPY_zero_zero : nondegIncPY 0 0 = 11 / 24 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_zero_zero, nondegR_def]; norm_num

@[simp]
theorem nondegIncPY_zero_one : nondegIncPY 0 1 = 3 / 8 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_zero_one, nondegR_def]; norm_num

@[simp]
theorem nondegIncPY_zero_two : nondegIncPY 0 2 = 1 / 6 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_zero_two, nondegR_def]; norm_num

@[simp]
theorem nondegIncPY_one_zero : nondegIncPY 1 0 = 3 / 8 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_one_zero, nondegR_def]; norm_num

@[simp]
theorem nondegIncPY_one_one : nondegIncPY 1 1 = 1 / 8 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_one_one, nondegR_def]; norm_num

@[simp]
theorem nondegIncPY_one_two : nondegIncPY 1 2 = 1 / 2 := by
  rw [nondegIncPY_def, ← nondegPY_def, nondegPY_one_two, nondegR_def]; norm_num

/-- `nondegIncPY` varies nontrivially with `x`: `nondegIncPY 0 ≠ nondegIncPY 1`. -/
theorem nondegIncPY_zero_ne_one : nondegIncPY 0 ≠ nondegIncPY 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- `nondegIncPY` is a valid conditional probability distribution on `Fin 3`. -/
theorem isCondProbDist_nondegIncPY : IsCondProbDist nondegIncPY := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases fin2_cases x with rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl <;> norm_num
  · rcases fin2_cases x with rfl | rfl <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, nondegIncPY_zero_zero, nondegIncPY_zero_one,
        nondegIncPY_zero_two, nondegIncPY_one_zero, nondegIncPY_one_one, nondegIncPY_one_two];
       norm_num)

/-- `(nondegIncPY, nondegF, nondegAlpha, nondegR)` satisfies Equation (1) concept decomposition. -/
theorem hasConceptDecomposition_nondegIncPY :
    HasConceptDecomposition nondegIncPY nondegF nondegAlpha nondegR :=
  fun _ _ ↦ rfl

/-- The expected query Gram matrix `expectedGramF nondegPX nondegF` is the `3 × 3` identity. -/
theorem expectedGramF_nondegF : expectedGramF nondegPX nondegF = 1 := by
  rw [expectedGramF_def, Fin.sum_univ_two]
  ext i j
  simp only [nondegPX, witnessPX_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gramF_nondegF_zero, gramF_nondegF_one]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_self, and_false, and_true]; norm_num)

/-- The expected null-space bias energy in Theorem 4.4 equals `1 / 64`. -/
theorem expectedNullBias_nondegF_seq1 :
    let v_null := nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha
    v_null ⬝ᵥ (expectedGramF nondegPX nondegF *ᵥ v_null) = 1 / 64 := by
  intro v_null
  rw [expectedGramF_nondegF, one_mulVec]
  simp only [v_null, dotProduct, Fin.sum_univ_three, nullProjF_nondegF_seq1_mulVec_alpha,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt2_sq]
  norm_num

/-- The expected squared residual energy in Theorem 4.4 equals `1 / 24`. -/
theorem expectedResidualSq_nondegR :
    (∑ x_Q : Fin 2, ∑ y : Fin 3, nondegPX x_Q * (nondegR x_Q y) ^ 2) = 1 / 24 := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, nondegPX, witnessPX_def,
    nondegR_def, ↓reduceIte, Fin.reduceEq, one_ne_zero]
  norm_num

/-- Joint non-vacuity theorem for all four main theorems on non-degenerate `x`-dependent Gram
witnesses:
1. Theorem B.1 strict inequality (`1 < maxEigenvalue = 2`) and Proposition B.2 separation;
2. Theorem 4.2 (`excessiveRisk_complete_sufficient_le`) on `(nondegPY, nondegF, nondegXSeq2, 0)`;
3. Theorem 4.3 (`excessiveRisk_complete_le`) on `(nondegPY, nondegF, nondegXSeq1, 1)` with singular
   `empGramF` and positive null-space bias squared norm `1 / 32`;
4. Theorem 4.4 (`expectedExcessiveRisk_le`) on `(nondegIncPY, nondegF, nondegAlpha, nondegR,
   nondegXSeq1)` with non-zero residual, orthogonal residual, singular `empGramF`, positive
   expected null-space bias `1 / 64`, and positive expected residual energy `1 / 24`. -/
theorem witness_nondeg_joint_nonvacuity :
    let nullBias1 : Fin 3 → ℝ :=
      (embMat nondegF 1)ᵀ *ᵥ (nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha)
    let v_null := nullProjF nondegF nondegXSeq1 *ᵥ nondegAlpha
    let F_Q := expectedGramF nondegPX nondegF
    let P1 := (empGramF nondegF nondegXSeq1).pinv
    let r_n := demoResVec nondegR nondegXSeq1
    IsProbDist nondegPX ∧
      IsCondProbDist nondegPY ∧
      IsCondProbDist nondegIncPY ∧
      (∀ k : Fin 3, (k : ℕ) < 2 → IsNormalizedCoord nondegF k) ∧
      HasBiasPadding nondegF 2 ∧
      gramF nondegF 0 ≠ gramF nondegF 1 ∧
      nondegXSeq2 0 ≠ nondegXSeq2 1 ∧
      nondegPY 0 ≠ nondegPY 1 ∧
      nondegIncPY 0 ≠ nondegIncPY 1 ∧
      IsCompleteModel nondegPY nondegF nondegAlpha ∧
      IsSufficientDemos nondegF nondegXSeq2 ∧
      1 < maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹) ∧
      ¬ (empGramF nondegF nondegXSeq2 - gramF nondegF 0).PosSemidef ∧
      excessiveRisk nondegPY nondegF nondegXSeq2 0 ≤
        ((3 : ℝ) / (2 : ℝ)) *
          maxEigenvalue (gramF nondegF 0 * (empGramF nondegF nondegXSeq2)⁻¹) *
          maxEigenvalue (blockCovA nondegPY nondegXSeq2) ∧
      ¬ IsSufficientDemos nondegF nondegXSeq1 ∧
      0 < nullBias1 ⬝ᵥ nullBias1 ∧
      excessiveRisk nondegPY nondegF nondegXSeq1 1 ≤
        ((3 : ℝ) / (1 : ℝ)) *
          maxEigenvalue (gramF nondegF 1 * (empGramF nondegF nondegXSeq1).pinv) *
          maxEigenvalue (blockCovA nondegPY nondegXSeq1) + (nullBias1 ⬝ᵥ nullBias1) ∧
      HasConceptDecomposition nondegIncPY nondegF nondegAlpha nondegR ∧
      IsOrthogonalResidual nondegPX nondegF nondegR ∧
      nondegR 0 0 ≠ 0 ∧
      0 < v_null ⬝ᵥ (F_Q *ᵥ v_null) ∧
      0 < (∑ x_Q : Fin 2, ∑ y : Fin 3, nondegPX x_Q * (nondegR x_Q y) ^ 2) ∧
      expectedExcessiveRisk nondegPX nondegIncPY nondegF nondegXSeq1 ≤
        ((3 : ℝ) / (1 : ℝ)) * maxEigenvalue (F_Q * P1) *
          maxEigenvalue (blockCovA nondegIncPY nondegXSeq1) +
        ((1 : ℝ)⁻¹) * maxEigenvalue (F_Q * P1) * (r_n ⬝ᵥ r_n) +
        (∑ x_Q : Fin 2, ∑ y : Fin 3, nondegPX x_Q * (nondegR x_Q y) ^ 2) +
        (v_null ⬝ᵥ (F_Q *ᵥ v_null)) -
        2 * ((1 : ℝ)⁻¹) * (r_n ⬝ᵥ ((demoEmbMat nondegF nondegXSeq1)ᵀ *ᵥ
          (P1 *ᵥ (F_Q *ᵥ v_null)))) := by
  intro nullBias1 v_null F_Q P1 r_n
  have h42 := excessiveRisk_complete_sufficient_le isCondProbDist_nondegPY
    isCompleteModel_nondegPY isSufficientDemos_nondegF_seq2 (0 : Fin 2)
  have h43 := excessiveRisk_complete_le isCondProbDist_nondegPY
    isCompleteModel_nondegPY nondegXSeq1 (1 : Fin 2)
  have h44 := expectedExcessiveRisk_le isProbDist_nondegPX isCondProbDist_nondegIncPY
    hasConceptDecomposition_nondegIncPY isOrthogonalResidual_nondegR nondegXSeq1
  have hNullPos : 0 < nullBias1 ⬝ᵥ nullBias1 := by
    rw [nullBiasVec_nondegF_seq1_sqNorm]; norm_num
  have hVNullPos : 0 < v_null ⬝ᵥ (F_Q *ᵥ v_null) := by
    rw [expectedNullBias_nondegF_seq1]; norm_num
  have hResPos : 0 < ∑ x_Q : Fin 2, ∑ y : Fin 3, nondegPX x_Q * (nondegR x_Q y) ^ 2 := by
    rw [expectedResidualSq_nondegR]; norm_num
  refine ⟨isProbDist_nondegPX, isCondProbDist_nondegPY, isCondProbDist_nondegIncPY,
    isNormalizedCoord_nondegF, hasBiasPadding_nondegF, gramF_nondegF_zero_ne_one,
    nondegXSeq2_nonconst, nondegPY_zero_ne_one, nondegIncPY_zero_ne_one,
    isCompleteModel_nondegPY, isSufficientDemos_nondegF_seq2,
    strict_simScore_nondegF_seq2.1, strict_simScore_nondegF_seq2.2, ?_,
    not_isSufficientDemos_nondegF_seq1, hNullPos, ?_,
    hasConceptDecomposition_nondegIncPY, isOrthogonalResidual_nondegR, nondegR_ne_zero,
    hVNullPos, hResPos, ?_⟩
  · simpa only [Nat.cast_ofNat] using h42
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using h43
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using h44

end NonDegenerateWitness

end Papers.arxiv_2509_20882
