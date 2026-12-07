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

public import Papers.arxiv_2509_20882.ErrorProbability
public import Papers.arxiv_2509_20882.ExcessiveRiskDecomp
public import Papers.arxiv_2509_20882.SimilarityScore

/-!
# Non-Vacuity Witnesses for CB-ICL

This module provides concrete, non-degenerate intended-domain witnesses for *On Theoretical
Interpretations of Concept-Based In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang,
Tianren Peng, and Shao-lun Huang:

1. **Two-class witness (`X = Fin 2`, `M = 2`, `K = 2`)**:
   a complete, sufficient CB-ICL model `(witnessPX, witnessPY, witnessF, witnessAlpha)` satisfying
   `IsProbDist`, `IsCondProbDist`, `IsNormalizedCoord`, `HasBiasPadding`, `IsCompleteModel`,
   `IsSufficientDemos`, positive definiteness of `empGramF`, and strict top posterior
   `P_1 = 3 / 4 > 1 / 4 = P_2`, jointly inhabiting the covariance spectrum and similarity-score
   theorems.
2. **Three-class witness (`X = Fin 2`, `M = 3`, `K = 3`)**:
   a strictly decreasing, `x`-dependent three-label model
   `(witness3PX, witness3PY, witness3F, witness3Alpha)` with `witness3F 0 ≠ witness3F 1`,
   `witness3PY 0 = (3 / 5, 3 / 10, 1 / 10) ≠ (3 / 10, 3 / 5, 1 / 10) = witness3PY 1`, and
   non-constant length-5 demonstration input sequence `witness3XSeq5`, jointly inhabiting:
   - `StrictAnti (sortedProb witness3PY 0)` with thresholds `(0, 9 / 200, 1 / 8)`;
   - Lemma 4.5 (`predLabel_prob_eq_max_of_mseRisk_lt`) at `n = 5` with `witness3XSeq5`,
     `witness3YSeq`;
   - Theorem 4.6 (`expected_predLabel_prob_ge_of_strictMax`) at `n = 5` (`excessiveRisk = 27 / 250`
     inside `[9 / 200, 1 / 8)`, lower bound `57 / 400`);
   - Discrete and continuous assignment
     minimizers at `n = 1`, `B = 1 / 20`, exhibiting strict relaxation gap `23 / 80 < 3 / 10`
     together with `lemma_extreme_two_support` and
     `exists_adjacent_two_support_minimizer_continuousAssignSet`.

## Main declarations

* `Papers.arxiv_2509_20882.witnessPX`, `Papers.arxiv_2509_20882.witnessF`,
  `Papers.arxiv_2509_20882.witnessAlpha`, `Papers.arxiv_2509_20882.witnessPY`,
  `Papers.arxiv_2509_20882.witness_complete_sufficient_joint_nonvacuity`.
* `Papers.arxiv_2509_20882.witness3PX`, `Papers.arxiv_2509_20882.witness3F`,
  `Papers.arxiv_2509_20882.witness3Alpha`, `Papers.arxiv_2509_20882.witness3PY`,
  `Papers.arxiv_2509_20882.witness3XSeq5`, `Papers.arxiv_2509_20882.witness3YSeq`,
  `Papers.arxiv_2509_20882.witness3W1`, `Papers.arxiv_2509_20882.witness3W2`,
  `Papers.arxiv_2509_20882.witness_three_class_joint_nonvacuity`.

## Source correspondence

* Section 3, Section 4.1, and Appendix B.1: `witness_complete_sufficient_joint_nonvacuity`.
* Section 4.4 and Appendix A.6: `witness_three_class_joint_nonvacuity`.

## Formalization Notes

None. (See `Papers/arxiv_2509_20882/ErrataWitness.lean` and `README.md#formalization-notes`
for source-errata counterexamples, and `Papers/arxiv_2509_20882/NonDegenerateWitness.lean` for
`x`-dependent Gram witnesses of Theorems 4.2, 4.3, 4.4, and strict Theorem B.1.)
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Two-class complete and sufficient CB-ICL model witness (`M = 2`) -/

section NonVacuityWitness

private theorem fin2_eq_zero_or_one (y : Fin 2) : y = 0 ∨ y = 1 := by
  rcases y with ⟨_ | _ | n, hn⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private theorem fin3_eq_zero_or_one_or_two (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | n, hn⟩ <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]

private theorem inv_sqrt_two_mul_self :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem inv_sqrt_three_mul_self :
    (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem inv_sqrt_six_mul_self :
    (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (6⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- Uniform query input distribution `P_X(x) = 1 / 2` on `X = Fin 2`. -/
noncomputable def witnessPX : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `witnessPX`. -/
theorem witnessPX_def (x : Fin 2) : witnessPX x = 1 / 2 := rfl

/-- `witnessPX` is a valid probability distribution on `Fin 2`. -/
theorem isProbDist_witnessPX : IsProbDist witnessPX := by
  refine ⟨fun _ ↦ by norm_num [witnessPX], ?_⟩
  simp [witnessPX]

/-- Orthonormal two-class, two-concept semantic embedding `f : Fin 2 → Fin 2 → Fin 2 → ℝ` with
normalized contrast coordinate `k = 0` and bias-padding coordinate `k = 1`. -/
noncomputable def witnessF : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ y k ↦
    if k = 0 then
      if y = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
    else
      1 / Real.sqrt 2

/-- Definitional unfolding of `witnessF`. -/
theorem witnessF_def (x y k : Fin 2) :
    witnessF x y k =
      if k = 0 then
        if y = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
      else
        1 / Real.sqrt 2 := rfl

/-- Coordinate `k = 0` of `witnessF` satisfies `IsNormalizedCoord witnessF 0`. -/
theorem isNormalizedCoord_witnessF_zero : IsNormalizedCoord witnessF 0 := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp [witnessF]

/-- Every non-bias coordinate `k < 1` of `witnessF` satisfies `IsNormalizedCoord witnessF k`. -/
theorem isNormalizedCoord_witnessF (k : Fin 2) (hk : (k : ℕ) < 1) :
    IsNormalizedCoord witnessF k := by
  have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk)
  subst hk0
  exact isNormalizedCoord_witnessF_zero

/-- Coordinate `k = 1` of `witnessF` satisfies `HasBiasPadding witnessF 1`. -/
theorem hasBiasPadding_witnessF_one : HasBiasPadding witnessF 1 := by
  intro x y; simp [witnessF]

/-- For every input `x : Fin 2`, the single-input Gram matrix `gramF witnessF x` is the `2 × 2`
identity matrix. -/
theorem gramF_witnessF (x : Fin 2) : gramF witnessF x = 1 := by
  have h2 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [gramF_def, embMat_def, Matrix.mul_apply, Fin.sum_univ_two, witnessF, h2,
      inv_sqrt_two_mul_self]

/-- For any demonstration sequence `xSeq : Fin n → Fin 2` of positive length `n`, the empirical
Gram matrix `empGramF witnessF xSeq` is the `2 × 2` identity matrix. -/
theorem empGramF_witnessF {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    empGramF witnessF xSeq = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empGramF_eq_sum_gramF]
  simp_rw [gramF_witnessF, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hn 1

/-- The empirical Gram matrix `empGramF witnessF xSeq` is positive definite for any demonstration
sequence of positive length. -/
theorem posDef_empGramF_witnessF {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    (empGramF witnessF xSeq).PosDef := by
  rw [empGramF_witnessF]; exact Matrix.PosDef.one

/-- Any demonstration sequence of positive length is sufficient for `witnessF`. -/
theorem isSufficientDemos_witnessF {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    IsSufficientDemos witnessF xSeq := by
  rw [isSufficientDemos_def, empGramF_witnessF]; exact isUnit_one

/-- Concrete ground-truth concept vector `\underline{\alpha} = [1 / (2\sqrt{2}),
1 / \sqrt{2}]^\top` producing the non-degenerate posterior probabilities `(3 / 4, 1 / 4)`. -/
noncomputable def witnessAlpha : Fin 2 → ℝ :=
  fun k ↦ if k = 0 then 1 / (2 * Real.sqrt 2) else 1 / Real.sqrt 2

/-- Definitional unfolding of `witnessAlpha`. -/
theorem witnessAlpha_def (k : Fin 2) :
    witnessAlpha k = if k = 0 then 1 / (2 * Real.sqrt 2) else 1 / Real.sqrt 2 := rfl

/-- Ground-truth conditional label distribution
`P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y)` induced by `witnessAlpha` and `witnessF`. -/
noncomputable def witnessPY : Fin 2 → Fin 2 → ℝ :=
  fun x y ↦ witnessAlpha ⬝ᵥ witnessF x y

/-- Definitional unfolding of `witnessPY`. -/
theorem witnessPY_def (x y : Fin 2) :
    witnessPY x y = witnessAlpha ⬝ᵥ witnessF x y := rfl

/-- The conditional probability of label `0` under `witnessPY` is `3 / 4`. -/
@[simp]
theorem witnessPY_apply_zero (x : Fin 2) : witnessPY x 0 = 3 / 4 := by
  simp only [witnessPY_def, dotProduct, Fin.sum_univ_two, witnessAlpha, witnessF,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  have h1 : (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2) = (1 / 4 : ℝ) := by
    calc (1 / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2)
        = (1 / 2 : ℝ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
      _ = 1 / 4 := by rw [inv_sqrt_two_mul_self]; norm_num
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    simp [one_div, inv_sqrt_two_mul_self]
  rw [h1, h2]
  norm_num

/-- The conditional probability of label `1` under `witnessPY` is `1 / 4`. -/
@[simp]
theorem witnessPY_apply_one (x : Fin 2) : witnessPY x 1 = 1 / 4 := by
  simp only [witnessPY_def, dotProduct, Fin.sum_univ_two, witnessAlpha, witnessF,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  have h1 : (1 / (2 * Real.sqrt 2)) * -(1 / Real.sqrt 2) = -(1 / 4 : ℝ) := by
    calc (1 / (2 * Real.sqrt 2)) * -(1 / Real.sqrt 2)
        = -(1 / 2 : ℝ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
      _ = -(1 / 4) := by rw [inv_sqrt_two_mul_self]; norm_num
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    simp [one_div, inv_sqrt_two_mul_self]
  rw [h1, h2]
  norm_num

/-- `witnessPY` is a valid conditional probability distribution on `Fin 2`. -/
theorem isCondProbDist_witnessPY : IsCondProbDist witnessPY := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      norm_num [witnessPY_apply_zero, witnessPY_apply_one]
  · simp [Fin.sum_univ_two]
    norm_num

/-- `(witnessPY, witnessF, witnessAlpha)` is a complete CB-ICL model (`R = 0`). -/
theorem isCompleteModel_witnessPY : IsCompleteModel witnessPY witnessF witnessAlpha :=
  fun _ _ ↦ rfl

/-- At every query `x_Q`, `sortedProb witnessPY x_Q 0 = 3 / 4`. -/
@[simp]
theorem sortedProb_witnessPY_zero (x_Q : Fin 2) :
    sortedProb witnessPY x_Q 0 = 3 / 4 := by
  have hge : (3 / 4 : ℝ) ≤ sortedProb witnessPY x_Q 0 := by
    simpa using le_sortedProb_zero witnessPY x_Q 0
  have hle : sortedProb witnessPY x_Q 0 ≤ 3 / 4 := by
    rw [sortedProb_def]
    rcases fin2_eq_zero_or_one (Tuple.sortDesc (witnessPY x_Q) 0) with h | h <;>
      rw [h] <;> norm_num [witnessPY_apply_zero, witnessPY_apply_one]
  exact le_antisymm hle hge

/-- At every query `x_Q`, `sortedProb witnessPY x_Q 1 = 1 / 4`. -/
@[simp]
theorem sortedProb_witnessPY_one (x_Q : Fin 2) :
    sortedProb witnessPY x_Q 1 = 1 / 4 := by
  have hsum : sortedProb witnessPY x_Q 0 + sortedProb witnessPY x_Q 1 = 1 := by
    calc sortedProb witnessPY x_Q 0 + sortedProb witnessPY x_Q 1
        = ∑ j : Fin 2, witnessPY x_Q (Tuple.sortDesc (witnessPY x_Q) j) := by
          simp [Fin.sum_univ_two, sortedProb_def]
      _ = ∑ y : Fin 2, witnessPY x_Q y :=
          Equiv.sum_comp (Tuple.sortDesc (witnessPY x_Q)) (witnessPY x_Q)
      _ = 1 := isCondProbDist_witnessPY.sum_eq_one x_Q
  rw [sortedProb_witnessPY_zero] at hsum
  linarith

/-- Strict top posterior probability property `P_1 > P_2` for `witnessPY`. -/
theorem sortedProb_witnessPY_strictMax (x_Q : Fin 2) :
    ∀ t : Fin 2, t ≠ 0 → sortedProb witnessPY x_Q t < sortedProb witnessPY x_Q 0 := by
  intro t ht
  rcases fin2_eq_zero_or_one t with rfl | rfl
  · exact (ht rfl).elim
  · rw [sortedProb_witnessPY_one, sortedProb_witnessPY_zero]
    norm_num

/-- Joint intended-domain non-vacuity theorem for the two-class model:
`(witnessPX, witnessPY, witnessF, witnessAlpha)` simultaneously satisfies all standing model
hypotheses, sufficiency and positive-definiteness hypotheses, the covariance largest-eigenvalue
bound `maxEigenvalue (blockCovA witnessPY xSeq) ≤ 3 / 8`, the similarity score identity
`maxEigenvalue (gramF witnessF x_Q * (empGramF witnessF xSeq)⁻¹) = 1`, and `P_2 < P_1`. -/
theorem witness_complete_sufficient_joint_nonvacuity
    (xSeq : Fin 2 → Fin 2) (x_Q : Fin 2) :
    IsProbDist witnessPX ∧
      IsCondProbDist witnessPY ∧
      IsNormalizedCoord witnessF 0 ∧
      HasBiasPadding witnessF 1 ∧
      IsCompleteModel witnessPY witnessF witnessAlpha ∧
      IsSufficientDemos witnessF xSeq ∧
      (empGramF witnessF xSeq).PosDef ∧
      maxEigenvalue (gramF witnessF x_Q * (empGramF witnessF xSeq)⁻¹) = 1 ∧
      maxEigenvalue (blockCovA witnessPY xSeq) ≤ 3 / 8 ∧
      sortedProb witnessPY x_Q 1 < sortedProb witnessPY x_Q 0 := by
  have hmax : ∀ i y, witnessPY (xSeq i) y ≤ witnessPY (xSeq i) 0 := by
    intro i y
    rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      norm_num [witnessPY_apply_zero, witnessPY_apply_one]
  have hcov := lemma_lambda_1_ub isCondProbDist_witnessPY xSeq (fun _ ↦ 0) hmax
  have hblock_le : maxEigenvalue (blockCovA witnessPY xSeq) ≤ 3 / 8 := by
    rw [hcov.2.2]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hi := hcov.2.1 i
    rw [witnessPY_apply_zero] at hi
    linarith
  have hsim : maxEigenvalue (gramF witnessF x_Q * (empGramF witnessF xSeq)⁻¹) = 1 := by
    apply maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq witnessF xSeq x_Q
      (posDef_empGramF_witnessF xSeq) hasBiasPadding_witnessF_one
    rw [empGramF_witnessF, gramF_witnessF]
  refine ⟨isProbDist_witnessPX, isCondProbDist_witnessPY, isNormalizedCoord_witnessF_zero,
    hasBiasPadding_witnessF_one, isCompleteModel_witnessPY, isSufficientDemos_witnessF xSeq,
    posDef_empGramF_witnessF xSeq, hsim, hblock_le, ?_⟩
  exact sortedProb_witnessPY_strictMax x_Q 1 one_ne_zero

end NonVacuityWitness

/-! ### 2. Three-class witness (`X = Fin 2`, `M = 3`) for relaxation gap and error bounds -/

section ThreeClassWitness

/-- Uniform query input distribution `P_X(x) = 1 / 2` on the nontrivial domain `X = Fin 2`. -/
noncomputable def witness3PX : Fin 2 → ℝ := witnessPX

/-- `witness3PX` is a valid probability distribution on the nontrivial domain `Fin 2`. -/
theorem isProbDist_witness3PX : IsProbDist witness3PX := isProbDist_witnessPX

/-- `x`-dependent orthonormal three-class, three-concept semantic embedding `witness3F`
(`Fin 2 → Fin 3 → Fin 3 → ℝ`) with normalized coordinates `k = 0, 1` and bias coordinate `k = 2`.
At `x = 1`, coordinate `k = 0` reverses sign, so `witness3F 0 ≠ witness3F 1` while `gramF` remains
the identity. -/
noncomputable def witness3F : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  fun x y k ↦
    if k = 0 then
      (if x = 0 then 1 else -1) *
        (if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0)
    else if k = 1 then
      if y = 2 then -(2 / Real.sqrt 6) else 1 / Real.sqrt 6
    else
      1 / Real.sqrt 3

/-- Definitional unfolding of `witness3F`. -/
theorem witness3F_def (x : Fin 2) (y k : Fin 3) :
    witness3F x y k =
      if k = 0 then
        (if x = 0 then 1 else -1) *
          (if y = 0 then 1 / Real.sqrt 2 else if y = 1 then -(1 / Real.sqrt 2) else 0)
      else if k = 1 then
        if y = 2 then -(2 / Real.sqrt 6) else 1 / Real.sqrt 6
      else
        1 / Real.sqrt 3 := rfl

/-- The embedding `witness3F` depends nontrivially on the input `x`: `witness3F 0 ≠ witness3F 1`. -/
theorem witness3F_zero_ne_one : witness3F 0 ≠ witness3F 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [witness3F_def, ↓reduceIte, one_ne_zero, one_mul, neg_mul] at h00
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

/-- Every non-bias coordinate `k < 2` of `witness3F` satisfies `IsNormalizedCoord witness3F k`. -/
theorem isNormalizedCoord_witness3F (k : Fin 3) (hk : (k : ℕ) < 2) :
    IsNormalizedCoord witness3F k := by
  rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
  · refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rcases fin2_eq_zero_or_one x with rfl | rfl <;>
        simp [Fin.sum_univ_three, witness3F]
    · rcases fin2_eq_zero_or_one x with rfl | rfl <;>
        · simp [Fin.sum_univ_three, witness3F]; norm_num
  · refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [Fin.sum_univ_three, Fin.isValue, witness3F, one_ne_zero, ↓reduceIte,
        Fin.reduceEq]
      ring
    · simp [Fin.sum_univ_three, witness3F]
      ring_nf
      rw [sq, inv_sqrt_six_mul_self]
      norm_num
  · exact False.elim (by omega)

/-- Coordinate `k = 2` of `witness3F` satisfies `HasBiasPadding witness3F 2`. -/
theorem hasBiasPadding_witness3F : HasBiasPadding witness3F 2 := by
  intro x y
  simp [witness3F]

/-- Single-input Gram matrix `gramF witness3F x` is the `3 × 3` identity matrix for all `x`. -/
theorem gramF_witness3F (x : Fin 2) : gramF witness3F x = 1 := by
  have h26 : 2 * (Real.sqrt 6)⁻¹ * (2 * (Real.sqrt 6)⁻¹) = (2 / 3 : ℝ) := by
    calc 2 * (Real.sqrt 6)⁻¹ * (2 * (Real.sqrt 6)⁻¹)
        = 4 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) := by ring
      _ = 4 * 6⁻¹ := by rw [inv_sqrt_six_mul_self]
      _ = 2 / 3 := by norm_num
  ext i j
  rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl <;>
    simp only [Fin.isValue, gramF_def, embMat_def, witness3F, ↓reduceIte, div_eq_mul_inv,
      one_mul, mul_ite, mul_neg, mul_zero, Matrix.mul_apply, of_apply, transpose_apply, ite_mul,
      inv_sqrt_two_mul_self, neg_mul, zero_mul, Fin.sum_univ_three, one_ne_zero, neg_neg,
      Fin.reduceEq, add_zero, one_apply_eq, add_neg_cancel, neg_zero, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, h26, inv_sqrt_six_mul_self, inv_sqrt_three_mul_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      OfNat.ofNat_ne_zero, mul_inv_cancel₀, neg_add_cancel]
  all_goals first | (norm_num; done) | ring

private theorem transpose_embMat_witness3F_mul_embMat (x : Fin 2) :
    (embMat witness3F x)ᵀ * embMat witness3F x = 1 :=
  mul_eq_one_comm.mp (gramF_witness3F x)

/-- For any positive demonstration length `n`, `empGramF witness3F xSeq = 1`. -/
theorem empGramF_witness3F {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    empGramF witness3F xSeq = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empGramF_eq_sum_gramF]
  simp_rw [gramF_witness3F, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hn 1

/-- Ground-truth concept vector yielding strictly separated posteriors `(3 / 5, 3 / 10, 1 / 10)` at
`x = 0` and `(3 / 10, 3 / 5, 1 / 10)` at `x = 1`. -/
noncomputable def witness3Alpha : Fin 3 → ℝ :=
  fun k ↦
    if k = 0 then 3 / (10 * Real.sqrt 2)
    else if k = 1 then 7 / (10 * Real.sqrt 6)
    else 1 / Real.sqrt 3

/-- Ground-truth conditional label distribution
`P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y)` for the three-class witness. -/
noncomputable def witness3PY : Fin 2 → Fin 3 → ℝ :=
  fun x y ↦ witness3Alpha ⬝ᵥ witness3F x y

/-- At `x = 0`, label `0` probability under `witness3PY` equals `3 / 5`. -/
@[simp]
theorem witness3PY_zero_apply_zero : witness3PY 0 0 = 3 / 5 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_two_mul_self, sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- At `x = 0`, label `1` probability under `witness3PY` equals `3 / 10`. -/
@[simp]
theorem witness3PY_zero_apply_one : witness3PY 0 1 = 3 / 10 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_two_mul_self, sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- At `x = 0`, label `2` probability under `witness3PY` equals `1 / 10`. -/
@[simp]
theorem witness3PY_zero_apply_two : witness3PY 0 2 = 1 / 10 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- At `x = 1`, label `0` probability under `witness3PY` equals `3 / 10`. -/
@[simp]
theorem witness3PY_one_apply_zero : witness3PY 1 0 = 3 / 10 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_two_mul_self, sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- At `x = 1`, label `1` probability under `witness3PY` equals `3 / 5`. -/
@[simp]
theorem witness3PY_one_apply_one : witness3PY 1 1 = 3 / 5 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_two_mul_self, sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- At `x = 1`, label `2` probability under `witness3PY` equals `1 / 10`. -/
@[simp]
theorem witness3PY_one_apply_two : witness3PY 1 2 = 1 / 10 := by
  simp only [witness3PY, dotProduct, Fin.sum_univ_three, witness3Alpha, witness3F,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, one_div]
  ring_nf
  rw [sq, inv_sqrt_six_mul_self, sq, inv_sqrt_three_mul_self]
  norm_num

/-- `witness3PY` depends nontrivially on `x`: `witness3PY 0 ≠ witness3PY 1`. -/
theorem witness3PY_zero_ne_one : witness3PY 0 ≠ witness3PY 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- `witness3PY` is a valid conditional probability distribution on `Fin 3`. -/
theorem isCondProbDist_witness3PY : IsCondProbDist witness3PY := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin3_eq_zero_or_one_or_two y with rfl | rfl | rfl <;> norm_num
  · rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      · simp [Fin.sum_univ_three]; norm_num

/-- `(witness3PY, witness3F, witness3Alpha)` is a complete CB-ICL model. -/
theorem isCompleteModel_witness3PY : IsCompleteModel witness3PY witness3F witness3Alpha :=
  fun _ _ ↦ rfl

/-- At every query `x_Q : Fin 2`, `sortedProb witness3PY x_Q 0 = 3 / 5`. -/
@[simp]
theorem sortedProb_witness3PY_zero (x_Q : Fin 2) :
    sortedProb witness3PY x_Q 0 = 3 / 5 := by
  rcases fin2_eq_zero_or_one x_Q with rfl | rfl
  · have hge : (3 / 5 : ℝ) ≤ sortedProb witness3PY 0 0 := by
      simpa using le_sortedProb_zero witness3PY 0 0
    have hle : sortedProb witness3PY 0 0 ≤ 3 / 5 := by
      rw [sortedProb_def]
      rcases fin3_eq_zero_or_one_or_two (Tuple.sortDesc (witness3PY 0) 0) with h | h | h <;>
        rw [h] <;> norm_num
    exact le_antisymm hle hge
  · have hge : (3 / 5 : ℝ) ≤ sortedProb witness3PY 1 0 := by
      simpa using le_sortedProb_zero witness3PY 1 1
    have hle : sortedProb witness3PY 1 0 ≤ 3 / 5 := by
      rw [sortedProb_def]
      rcases fin3_eq_zero_or_one_or_two (Tuple.sortDesc (witness3PY 1) 0) with h | h | h <;>
        rw [h] <;> norm_num
    exact le_antisymm hle hge

/-- At every query `x_Q : Fin 2`, `sortedProb witness3PY x_Q 2 = 1 / 10`. -/
@[simp]
theorem sortedProb_witness3PY_two (x_Q : Fin 2) :
    sortedProb witness3PY x_Q 2 = 1 / 10 := by
  rcases fin2_eq_zero_or_one x_Q with rfl | rfl
  · have hle : sortedProb witness3PY 0 2 ≤ 1 / 10 := by
      have hrank : ((Tuple.sortDesc (witness3PY 0)).symm 2) ≤ (2 : Fin 3) :=
        Nat.le_of_lt_succ ((Tuple.sortDesc (witness3PY 0)).symm 2).isLt
      have hanti := antitone_sortedProb witness3PY 0 hrank
      simpa [sortedProb_symm_apply] using hanti
    have hge : (1 / 10 : ℝ) ≤ sortedProb witness3PY 0 2 := by
      rw [sortedProb_def]
      rcases fin3_eq_zero_or_one_or_two (Tuple.sortDesc (witness3PY 0) 2) with h | h | h <;>
        rw [h] <;> norm_num
    exact le_antisymm hle hge
  · have hle : sortedProb witness3PY 1 2 ≤ 1 / 10 := by
      have hrank : ((Tuple.sortDesc (witness3PY 1)).symm 2) ≤ (2 : Fin 3) :=
        Nat.le_of_lt_succ ((Tuple.sortDesc (witness3PY 1)).symm 2).isLt
      have hanti := antitone_sortedProb witness3PY 1 hrank
      simpa [sortedProb_symm_apply] using hanti
    have hge : (1 / 10 : ℝ) ≤ sortedProb witness3PY 1 2 := by
      rw [sortedProb_def]
      rcases fin3_eq_zero_or_one_or_two (Tuple.sortDesc (witness3PY 1) 2) with h | h | h <;>
        rw [h] <;> norm_num
    exact le_antisymm hle hge

/-- At every query `x_Q : Fin 2`, `sortedProb witness3PY x_Q 1 = 3 / 10`. -/
@[simp]
theorem sortedProb_witness3PY_one (x_Q : Fin 2) :
    sortedProb witness3PY x_Q 1 = 3 / 10 := by
  have hsum :
      sortedProb witness3PY x_Q 0 + sortedProb witness3PY x_Q 1 +
        sortedProb witness3PY x_Q 2 = 1 := by
    calc sortedProb witness3PY x_Q 0 + sortedProb witness3PY x_Q 1 +
          sortedProb witness3PY x_Q 2
        = ∑ j : Fin 3, witness3PY x_Q (Tuple.sortDesc (witness3PY x_Q) j) := by
          simp [Fin.sum_univ_three, sortedProb_def]
      _ = ∑ y : Fin 3, witness3PY x_Q y :=
          Equiv.sum_comp (Tuple.sortDesc (witness3PY x_Q)) (witness3PY x_Q)
      _ = 1 := isCondProbDist_witness3PY.sum_eq_one x_Q
  rw [sortedProb_witness3PY_zero, sortedProb_witness3PY_two] at hsum
  linarith

/-- The sorted posterior probabilities of `witness3PY` are strictly decreasing at every `x_Q`. -/
theorem strictAnti_sortedProb_witness3PY (x_Q : Fin 2) :
    StrictAnti (sortedProb witness3PY x_Q) := by
  intro i j hij
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
  all_goals try exact False.elim (by revert hij; decide)
  all_goals norm_num

/-- Threshold squared-risk levels for `witness3PY`: `0`, `9 / 200`, `1 / 8`. -/
@[simp]
theorem thresholdLoss_witness3PY_one (x_Q : Fin 2) :
    thresholdLoss witness3PY x_Q 1 = 9 / 200 := by
  simp [thresholdLoss_def]; norm_num

@[simp]
theorem thresholdLoss_witness3PY_two (x_Q : Fin 2) :
    thresholdLoss witness3PY x_Q 2 = 1 / 8 := by
  simp [thresholdLoss_def]; norm_num

/-- Trace of the covariance matrix `covA witness3PY x` equals `27 / 50` for all `x : Fin 2`. -/
theorem trace_covA_witness3PY (x : Fin 2) : (covA witness3PY x).trace = 27 / 50 := by
  rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    · simp [Matrix.trace, Fin.sum_univ_three, covA_def, Matrix.vecMulVec_apply]; norm_num

/-- Exact excessive risk of the three-class model equals `(27 / 50) / n` for any `n ≥ 1` and
arbitrary demonstration sequence `xSeq : Fin n → Fin 2`. -/
theorem excessiveRisk_witness3PY_eq_div {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2)
    (x_Q : Fin 2) :
    excessiveRisk witness3PY witness3F xSeq x_Q = (27 / 50 : ℝ) / (n : ℝ) := by
  have hSuf : IsSufficientDemos witness3F xSeq := by
    rw [isSufficientDemos_def, empGramF_witness3F]; exact isUnit_one
  rw [excessiveRisk_complete_sufficient_eq_trace_blockCovA isCondProbDist_witness3PY
    isCompleteModel_witness3PY hSuf x_Q, empGramF_witness3F, inv_one, gramF_witness3F,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hmat :
      demoEmbMat witness3F xSeq * blockCovA witness3PY xSeq * (demoEmbMat witness3F xSeq)ᵀ =
        ∑ i : Fin n,
          embMat witness3F (xSeq i) * covA witness3PY (xSeq i) *
            (embMat witness3F (xSeq i))ᵀ := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.sum_apply, blockCovA_def, of_apply, transpose_apply,
      Fintype.sum_prod_type, demoEmbMat_apply, embMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    simp [mul_ite]
  have htr_i : ∀ i : Fin n,
      (embMat witness3F (xSeq i) * covA witness3PY (xSeq i) *
        (embMat witness3F (xSeq i))ᵀ).trace = 27 / 50 := fun i ↦ by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      transpose_embMat_witness3F_mul_embMat (xSeq i), Matrix.one_mul,
      trace_covA_witness3PY (xSeq i)]
  rw [hmat, trace_sum]
  simp_rw [htr_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

private def witness3EffLabel (x : Fin 2) (y : Fin 3) : Fin 3 :=
  if x = 0 then y else if y = 0 then 1 else if y = 1 then 0 else 2

private theorem witness3F_eq_zero_effLabel (x : Fin 2) (y : Fin 3) :
    witness3F x y = witness3F 0 (witness3EffLabel x y) := by
  ext k
  rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two y with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl <;>
    simp [witness3F, witness3EffLabel]

private theorem embMat_mulVec_hatPY_witness3F {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) (ySeq : Fin n → Fin 3) (y : Fin 3) :
    hatPY witness3F xSeq ySeq 0 y =
      ((Finset.univ.filter fun i : Fin n ↦
        witness3EffLabel (xSeq i) (ySeq i) = y).card : ℝ) / (n : ℝ) := by
  rw [hatPY_def, hatAlpha_def, empGramF_witness3F, Matrix.pinv_one, one_mulVec, empMeanF_def]
  have hsum_eff :
      (∑ i : Fin n, witness3F (xSeq i) (ySeq i)) =
        ∑ i : Fin n, witness3F 0 (witness3EffLabel (xSeq i) (ySeq i)) :=
    Finset.sum_congr rfl fun i _ ↦ witness3F_eq_zero_effLabel (xSeq i) (ySeq i)
  rw [hsum_eff]
  simp_rw [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcol : ∀ y' : Fin 3,
      (∑ k : Fin 3, witness3F 0 y' k * witness3F 0 y k) = if y' = y then 1 else 0 := fun y' ↦ by
    have h := congrFun (congrFun (transpose_embMat_witness3F_mul_embMat 0) y') y
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
  have hsum :
      (∑ i : Fin n, ∑ k : Fin 3,
        (n : ℝ)⁻¹ * witness3F 0 (witness3EffLabel (xSeq i) (ySeq i)) k * witness3F 0 y k) =
        ∑ i : Fin n, (n : ℝ)⁻¹ * (if witness3EffLabel (xSeq i) (ySeq i) = y then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ k : Fin 3,
          (n : ℝ)⁻¹ * witness3F 0 (witness3EffLabel (xSeq i) (ySeq i)) k * witness3F 0 y k
        = (n : ℝ)⁻¹ * ∑ k : Fin 3,
            witness3F 0 (witness3EffLabel (xSeq i) (ySeq i)) k * witness3F 0 y k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (n : ℝ)⁻¹ * (if witness3EffLabel (xSeq i) (ySeq i) = y then 1 else 0) := by
          rw [hcol (witness3EffLabel (xSeq i) (ySeq i))]
  rw [hsum, ← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul]

/-- Concrete non-constant length-5 demonstration input sequence `(0, 0, 1, 0, 0)` on `Fin 2`. -/
def witness3XSeq5 : Fin 5 → Fin 2 := fun i ↦ if i.1 = 2 then 1 else 0

/-- `witness3XSeq5` is non-constant (`witness3XSeq5 0 ≠ witness3XSeq5 2`). -/
theorem witness3XSeq5_nonconst : witness3XSeq5 0 ≠ witness3XSeq5 2 := by decide

/-- Concrete length-5 demonstration label sequence `(0, 0, 1, 1, 2)` paired with
`witness3XSeq5`, yielding effective counts `(3, 1, 1)` and `mseRisk = 1 / 50 < 9 / 200` on
`witness3PY`. -/
def witness3YSeq : Fin 5 → Fin 3 :=
  fun i ↦ if i.1 < 2 then 0 else if i.1 < 4 then 1 else 2

/-- Mean-squared risk of `(witness3XSeq5, witness3YSeq)` at `n = 5` equals `1 / 50`. -/
theorem mseRisk_witness3YSeq_eq :
    mseRisk witness3PY witness3F witness3XSeq5 witness3YSeq 0 = 1 / 50 := by
  rw [mseRisk_def, Fin.sum_univ_three]
  simp_rw [embMat_mulVec_hatPY_witness3F]
  have h0 : (Finset.univ.filter fun i : Fin 5 ↦
      witness3EffLabel (witness3XSeq5 i) (witness3YSeq i) = 0).card = 3 := by decide
  have h1 : (Finset.univ.filter fun i : Fin 5 ↦
      witness3EffLabel (witness3XSeq5 i) (witness3YSeq i) = 1).card = 1 := by decide
  have h2 : (Finset.univ.filter fun i : Fin 5 ↦
      witness3EffLabel (witness3XSeq5 i) (witness3YSeq i) = 2).card = 1 := by decide
  rw [h0, h1, h2]; norm_num

/-- Concrete discrete minimizer `w₁* = (0, 1, 0)` for discrete assignment at `n = 1`,
`B = 1 / 20`. -/
def witness3W1 : Fin 3 → ℝ := fun t ↦ if t = 1 then 1 else 0

/-- Concrete continuous relaxation minimizer `w₂* = (0, 15 / 16, 1 / 16)` at `n = 1`,
`B = 1 / 20`. -/
noncomputable def witness3W2 : Fin 3 → ℝ :=
  fun t ↦ if t = 0 then 0 else if t = 1 then 15 / 16 else 1 / 16

/-- `witness3W1` belongs to the discrete assignment feasible set `\mathcal{S}_1` at `n = 1`,
`B = 1 / 20`. -/
theorem witness3W1_mem_discreteAssignSet :
    witness3W1 ∈ discreteAssignSet witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 (1 / 20) := by
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · ext t
    rcases fin3_eq_zero_or_one_or_two t with rfl | rfl | rfl
    · simp [discreteAssignWeight_def, witness3W1]
    · have hsum := isCondProbDist_witness3PY.sum_demoLabelProb_eq_one
        (fun _ : Fin 1 ↦ (0 : Fin 2))
      simpa [discreteAssignWeight_def, witness3W1] using hsum.symm
    · simp [discreteAssignWeight_def, witness3W1]
  · simp [witness3W1]; norm_num

/-- `witness3W1` minimizes the objective `∑_t w_t P_t` over `discreteAssignSet` at `n = 1`,
`B = 1 / 20` with optimal value `3 / 10`. -/
theorem witness3W1_isMinOn_discreteAssignSet :
    IsMinOn (fun w ↦ ∑ t : Fin 3, w t * sortedProb witness3PY 0 t)
      (discreteAssignSet witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 (1 / 20)) witness3W1 := by
  rw [isMinOn_iff]
  rintro w ⟨σ, rfl, hw_loss⟩
  have hdist := isCondProbDist_witness3PY.isProbDist_discreteAssignWeight
    (fun _ : Fin 1 ↦ (0 : Fin 2)) σ
  have hw_nn := hdist.nonneg
  have hwsum : discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 0 +
      discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 1 +
      discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hdist.sum_eq_one
  simp only [Fin.sum_univ_three, Fin.isValue, thresholdLoss_zero, mul_zero,
    thresholdLoss_witness3PY_one, thresholdLoss_witness3PY_two, zero_add] at hw_loss
  have hw1_val :
      ∑ t : Fin 3, witness3W1 t * sortedProb witness3PY 0 t = 3 / 10 := by
    simp [witness3W1]
  rw [hw1_val]
  by_contra! hlt
  simp only [Fin.sum_univ_three, Fin.isValue, sortedProb_witness3PY_zero,
    sortedProb_witness3PY_one, sortedProb_witness3PY_two] at hlt
  have hten :
      10 * discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 2 < 1 := by
    linarith [hw_nn 0, hw_nn 1, hw_nn 2]
  have hw2_zero :
      discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 2 = 0 := by
    let F := Finset.univ.filter fun ySeq : Fin 1 → Fin 3 ↦ σ ySeq = 2
    by_cases hne : F.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hge :
          demoLabelProb witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) y₀ ≤
            discreteAssignWeight witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) σ 2 :=
        Finset.single_le_sum (fun y _ ↦
          isCondProbDist_witness3PY.demoLabelProb_nonneg (fun _ : Fin 1 ↦ (0 : Fin 2)) y) hy₀
      have hmin : (1 / 10 : ℝ) ≤
          demoLabelProb witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) y₀ := by
        rw [demoLabelProb_def, Fin.prod_univ_one]
        rcases fin3_eq_zero_or_one_or_two (y₀ 0) with h | h | h <;>
          norm_num [h]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change ∑ ySeq ∈ F, demoLabelProb witness3PY (fun _ : Fin 1 ↦ (0 : Fin 2)) ySeq = 0
      rw [hne, Finset.sum_empty]
  linarith [hw_nn 0, hw_nn 1]

/-- `witness3W2` belongs to the continuous relaxation feasible set `\mathcal{S}_2` at
`B = 1 / 20`. -/
theorem witness3W2_mem_continuousAssignSet :
    witness3W2 ∈ continuousAssignSet witness3PY 0 (1 / 20) := by
  rw [continuousAssignSet_def, Set.mem_ofPred_eq, isContinuousAssignWeight_iff]
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · rcases fin3_eq_zero_or_one_or_two t with rfl | rfl | rfl <;> norm_num [witness3W2]
  · simp [Fin.sum_univ_three, witness3W2]; norm_num
  · simp [Fin.sum_univ_three, witness3W2]; norm_num

/-- `witness3W2` minimizes the objective `∑_t w_t P_t` over `continuousAssignSet` at `B = 1 / 20`
with optimal value `23 / 80`. -/
theorem witness3W2_isMinOn_continuousAssignSet :
    IsMinOn (fun w ↦ ∑ t : Fin 3, w t * sortedProb witness3PY 0 t)
      (continuousAssignSet witness3PY 0 (1 / 20)) witness3W2 := by
  rw [isMinOn_iff]
  intro w hw
  have hw2_val : ∑ t : Fin 3, witness3W2 t * sortedProb witness3PY 0 t = 23 / 80 := by
    simp [Fin.sum_univ_three, witness3W2]; norm_num
  rw [hw2_val]
  have hw' : IsContinuousAssignWeight witness3PY 0 (thresholdLoss witness3PY 0 1 + 1 / 200) w := by
    have heq : thresholdLoss witness3PY 0 1 + 1 / 200 = (1 / 20 : ℝ) := by
      rw [thresholdLoss_witness3PY_one]; norm_num
    rw [heq]; exact hw
  have hP1 : sortedProb witness3PY 0 ⟨(1 : Fin 3).1 + 1, by decide⟩ <
      sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ := by
    change sortedProb witness3PY 0 2 < sortedProb witness3PY 0 0; norm_num
  have hlb := adjacent_two_point_lower_bound witness3PY 0 (1 : Fin 3) (by decide) hP1 hw'
  change sortedProb witness3PY 0 1 -
      2 * (1 / 200 : ℝ) /
        (2 * sortedProb witness3PY 0 0 - sortedProb witness3PY 0 1 - sortedProb witness3PY 0 2) ≤
    ∑ t : Fin 3, w t * sortedProb witness3PY 0 t at hlb
  have hlb_val : sortedProb witness3PY 0 1 -
      2 * (1 / 200 : ℝ) /
        (2 * sortedProb witness3PY 0 0 - sortedProb witness3PY 0 1 - sortedProb witness3PY 0 2) =
      23 / 80 := by norm_num
  linarith

/-- Joint non-vacuity theorem for the three-class CB-ICL model on `X = Fin 2`, simultaneously
inhabiting `x`-dependence of `witness3F` and `witness3PY`, normalized/bias-padded embeddings,
completeness, similarity score `= 1` for non-constant `witness3XSeq5`, strictly decreasing sorted
probabilities, pointwise MAP recovery at `n = 5`, excessive-risk accuracy lower bound at `n = 5`,
discrete vs. continuous minimizers with strict gap `23 / 80 < 3 / 10` at `n = 1`, and adjacent
two-point support minimization. -/
theorem witness_three_class_joint_nonvacuity :
    let xSeq1 : Fin 1 → Fin 2 := fun _ ↦ 0
    IsProbDist witness3PX ∧
      IsCondProbDist witness3PY ∧
      witness3F 0 ≠ witness3F 1 ∧
      witness3PY 0 ≠ witness3PY 1 ∧
      witness3XSeq5 0 ≠ witness3XSeq5 2 ∧
      (∀ k : Fin 3, (k : ℕ) < 2 → IsNormalizedCoord witness3F k) ∧
      HasBiasPadding witness3F 2 ∧
      IsCompleteModel witness3PY witness3F witness3Alpha ∧
      StrictAnti (sortedProb witness3PY 0) ∧
      maxEigenvalue (gramF witness3F 0 * (empGramF witness3F witness3XSeq5)⁻¹) = 1 ∧
      mseRisk witness3PY witness3F witness3XSeq5 witness3YSeq 0 <
        (1 / 2 : ℝ) *
          (sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ -
            sortedProb witness3PY 0 ⟨1, by decide⟩) ^ 2 ∧
      witness3PY 0 (predLabel witness3F witness3XSeq5 witness3YSeq 0) =
        sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ ∧
      excessiveRisk witness3PY witness3F witness3XSeq5 0 = 27 / 250 ∧
      (57 / 400 : ℝ) ≤
        condExpectScalar witness3PY witness3XSeq5
          (fun ySeq ↦ witness3PY 0 (predLabel witness3F witness3XSeq5 ySeq 0)) ∧
      excessiveRisk witness3PY witness3F witness3XSeq5 0 ∈
        Set.Ico (thresholdLoss witness3PY 0 (1 : Fin 3))
          (thresholdLoss witness3PY 0 ⟨2, by decide⟩) ∧
      IsMinOn (fun w ↦ ∑ t : Fin 3, w t * sortedProb witness3PY 0 t)
        (discreteAssignSet witness3PY xSeq1 0 (1 / 20)) witness3W1 ∧
      IsMinOn (fun w ↦ ∑ t : Fin 3, w t * sortedProb witness3PY 0 t)
        (continuousAssignSet witness3PY 0 (1 / 20)) witness3W2 ∧
      ∑ t : Fin 3, witness3W2 t * sortedProb witness3PY 0 t <
        ∑ t : Fin 3, witness3W1 t * sortedProb witness3PY 0 t ∧
      ((@Finset.filter (Fin 3) (fun t : Fin 3 ↦ witness3W2 t ≠ 0)
        (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) Finset.univ).card ≤ 2 ∧
        ∃ j : Fin 3, ∀ t : Fin 3, witness3W2 t ≠ 0 → t = j ∨ (t : ℕ) = (j : ℕ) + 1) := by
  intro xSeq1
  have hPos5 : (empGramF witness3F witness3XSeq5).PosDef := by
    rw [empGramF_witness3F]; exact Matrix.PosDef.one
  have hSim5 : maxEigenvalue (gramF witness3F 0 * (empGramF witness3F witness3XSeq5)⁻¹) = 1 := by
    apply maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq witness3F witness3XSeq5 0
      hPos5 hasBiasPadding_witness3F
    rw [empGramF_witness3F, gramF_witness3F]
  have hMseLt :
      mseRisk witness3PY witness3F witness3XSeq5 witness3YSeq 0 <
        (1 / 2 : ℝ) *
          (sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ -
            sortedProb witness3PY 0 ⟨1, by decide⟩) ^ 2 := by
    rw [mseRisk_witness3YSeq_eq]
    change (1 / 50 : ℝ) < (1 / 2 : ℝ) * (sortedProb witness3PY 0 0 - sortedProb witness3PY 0 1) ^ 2
    norm_num
  have hMap := predLabel_prob_eq_max_of_mseRisk_lt witness3PY witness3F witness3XSeq5 witness3YSeq 0
    (by decide) hMseLt
  have hRisk5 : excessiveRisk witness3PY witness3F witness3XSeq5 0 = 27 / 250 := by
    rw [excessiveRisk_witness3PY_eq_div]; norm_num
  have hStrictMax : ∀ t : Fin 3, t ≠ ⟨0, NeZero.pos 3⟩ →
      sortedProb witness3PY 0 t < sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ :=
    fun t ht ↦ strictAnti_sortedProb_witness3PY 0 (Fin.pos_of_ne_zero ht)
  have hRiskEq :
      excessiveRisk witness3PY witness3F witness3XSeq5 0 = thresholdLoss witness3PY 0 (1 : Fin 3) +
        63 / 1000 := by
    rw [hRisk5, thresholdLoss_witness3PY_one]; norm_num
  have hGammaLt : (63 / 1000 : ℝ) <
      thresholdLoss witness3PY 0 ⟨(1 : Fin 3).1 + 1, by decide⟩ -
        thresholdLoss witness3PY 0 (1 : Fin 3) := by
    change (63 / 1000 : ℝ) < thresholdLoss witness3PY 0 2 - thresholdLoss witness3PY 0 1
    norm_num
  have hErr := expected_predLabel_prob_ge_of_strictMax isCondProbDist_witness3PY witness3F
    witness3XSeq5 0 hStrictMax (1 : Fin 3) (by decide) (by norm_num) hGammaLt hRiskEq
  have hErr57 : (57 / 400 : ℝ) ≤
      condExpectScalar witness3PY witness3XSeq5
        (fun ySeq ↦ witness3PY 0 (predLabel witness3F witness3XSeq5 ySeq 0)) := by
    have hval :
        sortedProb witness3PY 0 (1 : Fin 3) -
            2 * (63 / 1000 : ℝ) /
              (2 * sortedProb witness3PY 0 ⟨0, NeZero.pos 3⟩ -
                sortedProb witness3PY 0 (1 : Fin 3) -
                sortedProb witness3PY 0 ⟨(1 : Fin 3).1 + 1, by decide⟩) = 57 / 400 := by
      change sortedProb witness3PY 0 1 - 2 * (63 / 1000 : ℝ) /
        (2 * sortedProb witness3PY 0 0 - sortedProb witness3PY 0 1 - sortedProb witness3PY 0 2) =
        57 / 400
      norm_num
    linarith [hErr.1]
  have hGap :
      ∑ t : Fin 3, witness3W2 t * sortedProb witness3PY 0 t <
        ∑ t : Fin 3, witness3W1 t * sortedProb witness3PY 0 t := by
    simp [Fin.sum_univ_three, witness3W1, witness3W2]; norm_num
  have hSupp := lemma_extreme_two_support (strictAnti_sortedProb_witness3PY 0)
    witness3W2_mem_continuousAssignSet witness3W2_isMinOn_continuousAssignSet
  exact ⟨isProbDist_witness3PX, isCondProbDist_witness3PY, witness3F_zero_ne_one,
    witness3PY_zero_ne_one, witness3XSeq5_nonconst, isNormalizedCoord_witness3F,
    hasBiasPadding_witness3F, isCompleteModel_witness3PY, strictAnti_sortedProb_witness3PY 0,
    hSim5, hMseLt, hMap, hRisk5, hErr57, hErr.2, witness3W1_isMinOn_discreteAssignSet,
    witness3W2_isMinOn_continuousAssignSet, hGap, hSupp⟩

end ThreeClassWitness

end Papers.arxiv_2509_20882
