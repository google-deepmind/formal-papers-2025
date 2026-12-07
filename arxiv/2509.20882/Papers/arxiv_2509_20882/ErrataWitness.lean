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
public import Papers.arxiv_2509_20882.Witnesses

/-!
# Formalization Notes Counterexamples for Appendix A.4 (`arXiv:2509.20882v2`)

This module constructs compiling counterexamples on genuine CB-ICL carriers satisfying every
standing and local assumption of Section 3:

1. **Counterexample at `X = Fin 2`, `M = 2`, `K = 3`, `n = 1` (`errataXSeq`)**:
   an incomplete (`errataR ≠ 0`), rank-deficient (`¬ IsSufficientDemos errataF errataXSeq`) model
   on which the true conditional excessive risk equals `7 / 8` and coincides with the repaired
   formulas of Corollaries A.15 and A.17 (`corA15RepairedRHS`, `corA17RepairedRHS`), whereas
   the printed formulas in `arXiv:2509.20882v2` (with `- \mathsf{R}(x_Q)`) evaluate to
   `3 / 8 ≠ 7 / 8`. At `n = 1`, this also refutes the first printed intermediate spectral upper
   bound (`main.tex:1028`, `appA4Line1028PrintedRHS ≤ 3 / 8 < 7 / 8`).
2. **Counterexample at `X = Fin 2`, `M = 2`, `K = 3`, `n = 3` (`errataXSeq3`)**:
   keeping the same model `(witnessPX, errataPY, errataF, errataAlpha, errataR, errataXQ)` with
   `K / n = 3 / 3 = 1`, the true excessive risk equals `5 / 8` while both printed intermediate
   spectral upper bounds (`main.tex:1028` and `main.tex:1031`) are at most `3 / 8 < 5 / 8`,
   refuting both lines `1028` and `1031` simultaneously, whereas the repaired upper bounds
   `excessiveRisk_le_topEigenvalueSum_add_norm` and `excessiveRisk_le` hold (`5 / 8 ≤ 7 / 8`).

## Main declarations

* `Papers.arxiv_2509_20882.errataF`, `Papers.arxiv_2509_20882.errataAlpha`,
  `Papers.arxiv_2509_20882.errataR`, `Papers.arxiv_2509_20882.errataPY`,
  `Papers.arxiv_2509_20882.errataXSeq`, `Papers.arxiv_2509_20882.errataXSeq3`,
  `Papers.arxiv_2509_20882.errataXQ`.
* `Papers.arxiv_2509_20882.corA15PrintedRHS`, `Papers.arxiv_2509_20882.corA15RepairedRHS`,
  `Papers.arxiv_2509_20882.corA17PrintedRHS`, `Papers.arxiv_2509_20882.corA17RepairedRHS`,
  `Papers.arxiv_2509_20882.appA4Line1028PrintedRHS`,
  `Papers.arxiv_2509_20882.appA4Line1031PrintedRHS`.
* `Papers.arxiv_2509_20882.errata_corA15_corA17_counterexample`,
  `Papers.arxiv_2509_20882.errata_appA4_inequalities_counterexample`.

## Source correspondence

* Appendix A.4 (`\label{append:theorem3_proof}`, `main.tex`,
  lines 924–1033):
  - Corollary A.15 (`\label{col:excessive_risk_incomplete_insufficient}`, lines 924–947):
    `corA15PrintedRHS`, `corA15RepairedRHS`, `excessiveRisk_errata_eq_repairedCorA15RHS`,
    `excessiveRisk_errata_ne_printedCorA15RHS`.
  - Corollary A.17 (`\label{col:excessive_risk_incomplete_insufficient_simple}`, lines 980–1020):
    `corA17PrintedRHS`, `corA17RepairedRHS`, `excessiveRisk_errata_eq_repairedCorA17RHS`,
    `excessiveRisk_errata_ne_printedCorA17RHS`.
  - Intermediate spectral bounds (lines 1024–1032): `appA4Line1028PrintedRHS`,
    `appA4Line1031PrintedRHS`, `errata_appA4_inequalities_counterexample`.

## Formalization Notes

* In `arXiv:2509.20882v2`, Appendix A.4, line 940 expands
  `\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q)` with `+ R(x_Q, y)` instead of
  `- R(x_Q, y)`. This sign slip propagates into Corollary A.15 (lines 930–931), Corollary A.17
  (line 995), and both intermediate spectral upper bounds at lines 1028 and 1031. Averaging over
  `x_Q \sim P_X` under `IsOrthogonalResidual P_X f R` makes the linear cross-terms in
  `\mathsf{R}(x_Q)` vanish, so Theorem 4.4 is unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Compiling counterexample for Appendix A.4 sign discrepancies -/

section ErrataCounterexample

private theorem fin2_eq_zero_or_one' (y : Fin 2) : y = 0 ∨ y = 1 := by
  rcases y with ⟨_ | _ | n, hn⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private theorem fin3_eq_zero_or_one_or_two' (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | n, hn⟩ <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]

private theorem inv_sqrt_two_mul_self' :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem mul_self_transpose_mul_one_sub_pinv_mul {K M : ℕ}
    (E : Matrix (Fin K) (Fin M) ℝ) :
    (E * Eᵀ) * (1 - (E * Eᵀ).pinv * (E * Eᵀ)) = 0 := by
  rw [← PaperLib.Matrix.pinvNullProj_def]
  exact PaperLib.Matrix.mul_pinvNullProj (E * Eᵀ)

private theorem transpose_mul_one_sub_pinv_mul {K M : ℕ}
    (E : Matrix (Fin K) (Fin M) ℝ) :
    Eᵀ * (1 - (E * Eᵀ).pinv * (E * Eᵀ)) = 0 := by
  let P : Matrix (Fin K) (Fin K) ℝ := 1 - (E * Eᵀ).pinv * (E * Eᵀ)
  have hzero : ∀ w : Fin K → ℝ, (Eᵀ * P) *ᵥ w = 0 := fun w ↦ by
    let u : Fin M → ℝ := (Eᵀ * P) *ᵥ w
    have hu_eq : u = Eᵀ *ᵥ (P *ᵥ w) := by simp [u, mulVec_mulVec]
    have hstep : (P *ᵥ w) ⬝ᵥ (E *ᵥ (Eᵀ *ᵥ (P *ᵥ w))) =
        (Eᵀ *ᵥ (P *ᵥ w)) ⬝ᵥ (Eᵀ *ᵥ (P *ᵥ w)) := by rw [dotProduct_mulVec, ← mulVec_transpose]
    have hdot : u ⬝ᵥ u = 0 := by
      calc u ⬝ᵥ u
          = (Eᵀ *ᵥ (P *ᵥ w)) ⬝ᵥ (Eᵀ *ᵥ (P *ᵥ w)) := by rw [hu_eq]
        _ = (P *ᵥ w) ⬝ᵥ (E *ᵥ (Eᵀ *ᵥ (P *ᵥ w))) := hstep.symm
        _ = (P *ᵥ w) ⬝ᵥ (((E * Eᵀ) * P) *ᵥ w) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [mul_self_transpose_mul_one_sub_pinv_mul E, zero_mulVec, dotProduct_zero]
    have hy0 : ∀ y ∈ (Finset.univ : Finset (Fin M)), u y * u y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_self_nonneg (u y)).mp hdot
    ext y; exact mul_self_eq_zero.mp (hy0 y (Finset.mem_univ y))
  ext y k
  simpa [Matrix.mulVec_single] using congrFun (hzero (Pi.single k 1)) y

private theorem transpose_mul_pinv_mul_self_mul_transpose {K M : ℕ}
    (E : Matrix (Fin K) (Fin M) ℝ) : Eᵀ * (E * Eᵀ).pinv * (E * Eᵀ) = Eᵀ := by
  have h0 := transpose_mul_one_sub_pinv_mul E
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0; exact h0.symm

private theorem transpose_mul_pinv_mul_self_of_right_inv {K M : ℕ}
    {E B : Matrix (Fin K) (Fin M) ℝ} (hB : Eᵀ * B = 1) :
    Eᵀ * (E * Eᵀ).pinv * E = 1 := by
  calc Eᵀ * (E * Eᵀ).pinv * E
      = Eᵀ * (E * Eᵀ).pinv * E * (Eᵀ * B) := by rw [hB, Matrix.mul_one]
    _ = (Eᵀ * (E * Eᵀ).pinv * (E * Eᵀ)) * B := by simp only [Matrix.mul_assoc]
    _ = Eᵀ * B := by rw [transpose_mul_pinv_mul_self_mul_transpose]
    _ = 1 := hB

/-- Three-concept semantic embedding `errataF : Fin 2 → Fin 2 → Fin 3 → ℝ` for the incomplete,
insufficient-demonstration counterexample (`M = 2`, `K = 3`): coordinates `0` and `1` are
normalized contrast features and coordinate `2` is the bias-padding feature `1 / \sqrt{2}`. -/
noncomputable def errataF : Fin 2 → Fin 2 → Fin 3 → ℝ := fun _ y k ↦
  if k = 2 then 1 / Real.sqrt 2 else if y = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)

/-- Definitional unfolding of `errataF`. -/
theorem errataF_def (x y : Fin 2) (k : Fin 3) :
    errataF x y k =
      if k = 2 then 1 / Real.sqrt 2 else if y = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2) :=
  rfl

/-- All non-bias coordinates `k < 2` of `errataF` satisfy `IsNormalizedCoord errataF k`. -/
theorem isNormalizedCoord_errataF (k : Fin 3) (hk : (k : ℕ) < 2) :
    IsNormalizedCoord errataF k := by
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk
  refine ⟨fun x ↦ by simp [errataF, hk2], fun x ↦ ?_⟩
  simp [errataF, hk2, sq, inv_sqrt_two_mul_self']

/-- The last coordinate `k = 2` of `errataF` satisfies `HasBiasPadding errataF 2`. -/
theorem hasBiasPadding_errataF : HasBiasPadding errataF 2 := by
  intro x y; simp [errataF]

/-- Single-demonstration prompt sequence `xSeq = (0)` (`n = 1`). -/
def errataXSeq : Fin 1 → Fin 2 := fun _ ↦ 0

/-- Length-3 constant demonstration prompt sequence `xSeq = (0, 0, 0)` (`n = 3 = K`). -/
def errataXSeq3 : Fin 3 → Fin 2 := fun _ ↦ 0

/-- Query input `x_Q = 1` for the incomplete, insufficient counterexample. -/
def errataXQ : Fin 2 := 1

/-- Ground-truth concept vector `\underline{\alpha} = [0, 0, 1 / \sqrt{2}]^\top` for the
counterexample model. -/
noncomputable def errataAlpha : Fin 3 → ℝ := fun k ↦ if k = 2 then 1 / Real.sqrt 2 else 0

/-- Ground-truth residual function `R : Fin 2 → Fin 2 → ℝ` with `R(0, 0) = 1 / 4`,
`R(0, 1) = -1 / 4`, `R(1, 0) = -1 / 4`, and `R(1, 1) = 1 / 4`. -/
noncomputable def errataR : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 1 / 4 else -(1 / 4)

/-- Definitional unfolding of `errataR`. -/
theorem errataR_def (x y : Fin 2) : errataR x y = if x = y then 1 / 4 else -(1 / 4) := rfl

/-- The residual `errataR` is non-zero (`errataR 0 0 = 1 / 4 ≠ 0`), so the model is incomplete. -/
theorem errataR_ne_zero : errataR 0 0 ≠ 0 := by simp [errataR]

/-- Ground-truth conditional label distribution
`P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y) + R(x, y)` for the counterexample model. -/
noncomputable def errataPY : Fin 2 → Fin 2 → ℝ :=
  fun x y ↦ errataAlpha ⬝ᵥ errataF x y + errataR x y

/-- Definitional unfolding of `errataPY`. -/
theorem errataPY_def (x y : Fin 2) :
    errataPY x y = errataAlpha ⬝ᵥ errataF x y + errataR x y := rfl

/-- Explicit values of `errataPY`: `3 / 4` when `x = y` and `1 / 4` when `x ≠ y`. -/
theorem errataPY_apply (x y : Fin 2) : errataPY x y = if x = y then 3 / 4 else 1 / 4 := by
  have hdot : errataAlpha ⬝ᵥ errataF x y = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_three, errataAlpha, errataF, inv_sqrt_two_mul_self']
  rw [errataPY_def, hdot, errataR_def]; split_ifs <;> norm_num

/-- `errataPY` is a valid conditional probability distribution on `Fin 2`. -/
theorem isCondProbDist_errataPY : IsCondProbDist errataPY := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [errataPY_apply]; split_ifs <;> norm_num
  · rcases fin2_eq_zero_or_one' x with rfl | rfl <;>
      (simp [Fin.sum_univ_two, errataPY_apply]; norm_num)

/-- `(errataPY, errataF, errataAlpha, errataR)` satisfies the ground-truth concept decomposition
`P_{Y|X}(y \mid x) = \underline{\alpha}^\top f(x, y) + R(x, y)`. -/
theorem hasConceptDecomposition_errataPY :
    HasConceptDecomposition errataPY errataF errataAlpha errataR := fun _ _ ↦ rfl

/-- The residual `errataR` is orthogonal to `errataF` under `witnessPX`. -/
theorem isOrthogonalResidual_errataR : IsOrthogonalResidual witnessPX errataF errataR := by
  intro k
  rcases fin3_eq_zero_or_one_or_two' k with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_two, witnessPX_def, errataF, errataR]

/-- The single-input embedding matrix `embMat errataF x` is independent of `x`. -/
theorem embMat_errataF_eq (x : Fin 2) : embMat errataF x = embMat errataF 0 := rfl

/-- For any positive-length prompt sequence `xSeq`, `empGramF errataF xSeq` equals
`embMat errataF 0 * (embMat errataF 0)ᵀ`. -/
theorem empGramF_errataF_n {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    empGramF errataF xSeq = embMat errataF 0 * (embMat errataF 0)ᵀ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empGramF_eq_sum_gramF]
  simp_rw [gramF_def, embMat_errataF_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hn _

/-- Specialization of `empGramF_errataF_n` to `errataXSeq`. -/
theorem empGramF_errataF :
    empGramF errataF errataXSeq = embMat errataF 0 * (embMat errataF 0)ᵀ :=
  empGramF_errataF_n errataXSeq

/-- Any positive-length demonstration sequence is insufficient for `errataF` because the first
two rows of `empGramF errataF xSeq` are identical. -/
theorem not_isSufficientDemos_errataF_n {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    ¬ IsSufficientDemos errataF xSeq := by
  rw [isSufficientDemos_def, Matrix.isUnit_iff_isUnit_det]
  have hdet : (empGramF errataF xSeq).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
    ext j; simp [empGramF_errataF_n, Matrix.mul_apply, embMat_def, errataF]
  rw [hdet]; exact not_isUnit_zero

/-- The single-demonstration prompt `errataXSeq` is insufficient for `errataF`. -/
theorem not_isSufficientDemos_errataF : ¬ IsSufficientDemos errataF errataXSeq :=
  not_isSufficientDemos_errataF_n errataXSeq

private noncomputable def errataRightInv : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun k y ↦
    if k = 0 then (if y = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2))
    else if k = 1 then 0 else 1 / Real.sqrt 2

private theorem transpose_embMat_errataF_mul_rightInv :
    (embMat errataF 0)ᵀ * errataRightInv = 1 := by
  have h2 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  ext i j
  rcases fin2_eq_zero_or_one' i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one' j with rfl | rfl <;>
    simp [embMat_def, errataF, errataRightInv, Matrix.mul_apply, Fin.sum_univ_three, h2,
      inv_sqrt_two_mul_self']

private theorem transpose_embMat_mul_pinv_empGramF_mul_embMat_n {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) :
    (embMat errataF 0)ᵀ * (empGramF errataF xSeq).pinv * embMat errataF 0 = 1 := by
  rw [empGramF_errataF_n xSeq]
  exact transpose_mul_pinv_mul_self_of_right_inv transpose_embMat_errataF_mul_rightInv

private theorem transpose_embMat_mul_nullProjF_errataF_n {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) : (embMat errataF 0)ᵀ * nullProjF errataF xSeq = 0 := by
  rw [nullProjF_def, empGramF_errataF_n xSeq]
  exact transpose_mul_one_sub_pinv_mul (embMat errataF 0)

private theorem transpose_embMat_mul_pinv_empGramF_mul_empGramF :
    (embMat errataF 0)ᵀ * (empGramF errataF errataXSeq).pinv * empGramF errataF errataXSeq =
      (embMat errataF 0)ᵀ := by
  rw [empGramF_errataF]; exact transpose_mul_pinv_mul_self_mul_transpose (embMat errataF 0)

private theorem demoEmbMat_errataF_mulVec_n {n : ℕ} (xSeq : Fin n → Fin 2)
    (v : Fin n × Fin 2 → ℝ) :
    demoEmbMat errataF xSeq *ᵥ v =
      embMat errataF 0 *ᵥ (fun y ↦ ∑ i : Fin n, v (i, y)) := by
  ext k
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, demoEmbMat_apply, embMat_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

private noncomputable def unitVec2 (y₀ : Fin 2) : Fin 2 → ℝ := fun y ↦ if y = y₀ then 1 else 0

private theorem empMeanF_errataF_eq (ySeq : Fin 1 → Fin 2) :
    empMeanF errataF errataXSeq ySeq = embMat errataF 0 *ᵥ unitVec2 (ySeq 0) := by
  ext k
  rcases fin2_eq_zero_or_one' (ySeq 0) with h | h <;>
    simp [empMeanF_def, mulVec, dotProduct, unitVec2, errataXSeq, h]

/-- For the single-demonstration counterexample, the estimated label distribution at `errataXQ`
is the one-hot indicator `if y = ySeq 0 then 1 else 0`. -/
theorem hatPY_errataF_eq (ySeq : Fin 1 → Fin 2) (y : Fin 2) :
    hatPY errataF errataXSeq ySeq errataXQ y = if y = ySeq 0 then 1 else 0 := by
  have hstep : ∀ (w : Fin 3 → ℝ) (y' : Fin 2),
      w ⬝ᵥ errataF errataXQ y' = ((embMat errataF 0)ᵀ *ᵥ w) y' := fun w y' ↦ by
    simp [dotProduct, mulVec, embMat_def, errataF, mul_comm]
  have hvec : (fun y' ↦ hatPY errataF errataXSeq ySeq errataXQ y') =
      ((embMat errataF 0)ᵀ * (empGramF errataF errataXSeq).pinv * embMat errataF 0) *ᵥ
        unitVec2 (ySeq 0) := by
    ext y'; rw [hatPY_def, hstep, hatAlpha_def, empMeanF_errataF_eq, mulVec_mulVec, mulVec_mulVec]
  have hcongr := congrFun hvec y
  rw [transpose_embMat_mul_pinv_empGramF_mul_embMat_n errataXSeq, one_mulVec] at hcongr
  exact hcongr

/-- The true conditional excessive risk of the `n = 1` counterexample at `errataXQ = 1`
equals `7 / 8`. -/
theorem excessiveRisk_errata_eq :
    excessiveRisk errataPY errataF errataXSeq errataXQ = 7 / 8 := by
  let ySeq₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let ySeq₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {ySeq₀, ySeq₁} := by
    ext ySeq; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin2_eq_zero_or_one' (ySeq 0) with h0 | h1
    · left; ext x; rw [Fin.eq_zero x, h0]
    · right; ext x; rw [Fin.eq_zero x, h1]
  have hne : ySeq₀ ≠ ySeq₁ := fun h ↦ by have h0 := congrFun h 0; simp [ySeq₀, ySeq₁] at h0
  rw [excessiveRisk_def, condExpectScalar_def, huniv, Finset.sum_pair hne]
  have hprob₀ : demoLabelProb errataPY errataXSeq ySeq₀ = 3 / 4 := by
    simp [demoLabelProb_def, errataXSeq, ySeq₀, errataPY_apply]
  have hprob₁ : demoLabelProb errataPY errataXSeq ySeq₁ = 1 / 4 := by
    simp [demoLabelProb_def, errataXSeq, ySeq₁, errataPY_apply]
  have hmse₀ : mseRisk errataPY errataF errataXSeq ySeq₀ errataXQ = 9 / 8 := by
    rw [mseRisk_def, Fin.sum_univ_two, hatPY_errataF_eq, hatPY_errataF_eq]
    simp [ySeq₀, errataXQ, errataPY_apply]; norm_num
  have hmse₁ : mseRisk errataPY errataF errataXSeq ySeq₁ errataXQ = 1 / 8 := by
    rw [mseRisk_def, Fin.sum_univ_two, hatPY_errataF_eq, hatPY_errataF_eq]
    simp [ySeq₁, errataXQ, errataPY_apply]; norm_num
  rw [hprob₀, hprob₁, hmse₀, hmse₁]; norm_num

/-- Printed variance-plus-squared-bias right-hand side for the incomplete, insufficient excessive
risk decomposition carrying the sign `- \mathsf{R}(x_Q)` inside the squared Euclidean norm. -/
noncomputable def corA17PrintedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ *
      Matrix.trace ((empGramF f xSeq).pinv * gramF f x_Q * (empGramF f xSeq).pinv *
        (demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ)) +
    ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) - resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ
          ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))) ⬝ᵥ
      ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) - resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ
          ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq))))

/-- Repaired variance-plus-squared-bias right-hand side for the incomplete, insufficient excessive
risk decomposition carrying the sign `+ \mathsf{R}(x_Q)` inside the squared Euclidean norm. -/
noncomputable def corA17RepairedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ *
      Matrix.trace ((empGramF f xSeq).pinv * gramF f x_Q * (empGramF f xSeq).pinv *
        (demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ)) +
    ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) + resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ
          ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))) ⬝ᵥ
      ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) + resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ
          ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq))))

/-- Printed expanded second-moment right-hand side for the incomplete, insufficient excessive risk
decomposition carrying flipped signs on the two cross terms involving `\mathsf{R}(x_Q)`. -/
noncomputable def corA15PrintedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  Matrix.trace ((empGramF f xSeq).pinv * gramF f x_Q * (empGramF f xSeq).pinv *
      secondMomentF P_Y f xSeq) -
    2 * (alpha ⬝ᵥ ((gramF f x_Q * (empGramF f xSeq).pinv * empGramF f xSeq) *ᵥ alpha)) +
    alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha) -
    (2 / (n : ℝ)) * (demoResVec R xSeq ⬝ᵥ
      (((demoEmbMat f xSeq)ᵀ * (empGramF f xSeq).pinv * gramF f x_Q) *ᵥ alpha)) -
    2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha))) +
    (2 / (n : ℝ)) * (resVec R x_Q ⬝ᵥ
      ((embMat f x_Q)ᵀ *ᵥ
        ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))) +
    ∑ y : Fin M, (R x_Q y) ^ 2

/-- Repaired expanded second-moment right-hand side for the incomplete, insufficient excessive risk
decomposition with the corrected signs on the two cross terms involving `\mathsf{R}(x_Q)`. -/
noncomputable def corA15RepairedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  Matrix.trace ((empGramF f xSeq).pinv * gramF f x_Q * (empGramF f xSeq).pinv *
      secondMomentF P_Y f xSeq) -
    2 * (alpha ⬝ᵥ ((gramF f x_Q * (empGramF f xSeq).pinv * empGramF f xSeq) *ᵥ alpha)) +
    alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha) -
    (2 / (n : ℝ)) * (demoResVec R xSeq ⬝ᵥ
      (((demoEmbMat f xSeq)ᵀ * (empGramF f xSeq).pinv * gramF f x_Q) *ᵥ alpha)) +
    2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha))) -
    (2 / (n : ℝ)) * (resVec R x_Q ⬝ᵥ
      ((embMat f x_Q)ᵀ *ᵥ
        ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))) +
    ∑ y : Fin M, (R x_Q y) ^ 2

/-- Printed `topEigenvalueSum`-based intermediate spectral upper bound carrying the flipped
`- \mathsf{R}(x_Q)` sign inside the bias norm. -/
noncomputable def appA4Line1028PrintedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  let P := (empGramF f xSeq).pinv
  let printedBiasVec : Fin M → ℝ :=
    (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) - resVec R x_Q -
      ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))
  ((n : ℝ)⁻¹) * maxEigenvalue (gramF f x_Q * P) *
      topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) +
    (printedBiasVec ⬝ᵥ printedBiasVec)

/-- Printed `maxEigenvalue`-based intermediate spectral upper bound carrying the flipped
`- \mathsf{R}(x_Q)` sign inside the bias norm. -/
noncomputable def appA4Line1031PrintedRHS {X : Type*} {M K n : ℕ}
    (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ) (alpha : Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X) : ℝ :=
  let P := (empGramF f xSeq).pinv
  let printedBiasVec : Fin M → ℝ :=
    (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) - resVec R x_Q -
      ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))
  ((K : ℝ) / (n : ℝ)) * maxEigenvalue (gramF f x_Q * P) *
      maxEigenvalue (blockCovA P_Y xSeq) +
    (printedBiasVec ⬝ᵥ printedBiasVec)

private theorem gramF_errataF_eq_empGramF {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    gramF errataF errataXQ = empGramF errataF xSeq := by
  rw [empGramF_errataF_n xSeq, gramF_def, embMat_errataF_eq]

private theorem trace_covA_errataPY_zero : (covA errataPY 0).trace = 3 / 8 := by
  simp [Matrix.trace, Fin.sum_univ_two, covA_def, Matrix.vecMulVec_apply, errataPY_apply]
  norm_num

private theorem errata_variance_trace_eq_n {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) (hzero : ∀ i, xSeq i = 0) :
    (((n : ℝ) ^ 2)⁻¹) *
      Matrix.trace ((empGramF errataF xSeq).pinv * gramF errataF errataXQ *
        (empGramF errataF xSeq).pinv *
          (demoEmbMat errataF xSeq * blockCovA errataPY xSeq *
            (demoEmbMat errataF xSeq)ᵀ)) = (3 / 8 : ℝ) / (n : ℝ) := by
  let E := embMat errataF 0
  let G := empGramF errataF xSeq
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hblock :
      demoEmbMat errataF xSeq * blockCovA errataPY xSeq * (demoEmbMat errataF xSeq)ᵀ =
        (n : ℝ) • (E * covA errataPY 0 * Eᵀ) := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, blockCovA_def, of_apply, transpose_apply, Fintype.sum_prod_type,
      demoEmbMat_apply, Matrix.smul_apply, smul_eq_mul, E, embMat_apply]
    have hinner : ∀ (j : Fin n) (y₂ : Fin 2),
        (∑ i : Fin n, ∑ y₁ : Fin 2,
          errataF (xSeq i) y₁ k₁ * (if i = j then covA errataPY (xSeq i) y₁ y₂ else 0)) =
          ∑ y₁ : Fin 2, errataF 0 y₁ k₁ * covA errataPY 0 y₁ y₂ := fun j y₂ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₁ _ ↦ by simp [hzero, mul_ite]
    simp_rw [hinner, hzero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMP : G.pinv * G * G.pinv = G.pinv := (isMoorePenroseInverse_pinv G).2.1
  rw [gramF_errataF_eq_empGramF xSeq, hMP, hblock, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have htr : Matrix.trace (G.pinv * (E * covA errataPY 0 * Eᵀ)) =
      Matrix.trace ((Eᵀ * G.pinv * E) * covA errataPY 0) := by
    rw [← Matrix.mul_assoc G.pinv (E * covA errataPY 0) Eᵀ,
      Matrix.trace_mul_comm (G.pinv * (E * covA errataPY 0)) Eᵀ]
    simp only [Matrix.mul_assoc]
  rw [htr, transpose_embMat_mul_pinv_empGramF_mul_embMat_n xSeq, Matrix.one_mul,
    trace_covA_errataPY_zero]
  field_simp

private theorem errata_nullProj_term_eq_n {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    (embMat errataF errataXQ)ᵀ *ᵥ (nullProjF errataF xSeq *ᵥ errataAlpha) = 0 := by
  rw [embMat_errataF_eq, mulVec_mulVec, transpose_embMat_mul_nullProjF_errataF_n xSeq,
    zero_mulVec]

private theorem errata_pinv_resVec_term_eq_n {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) (hzero : ∀ i, xSeq i = 0) :
    ((n : ℝ)⁻¹) • ((embMat errataF errataXQ)ᵀ *ᵥ
      ((empGramF errataF xSeq).pinv *ᵥ (demoEmbMat errataF xSeq *ᵥ demoResVec errataR xSeq))) =
      resVec errataR 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hvec : (fun y ↦ ∑ i : Fin n, demoResVec errataR xSeq (i, y)) =
      (n : ℝ) • resVec errataR 0 := by
    ext y
    simp [demoResVec_def, resVec_def, hzero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [embMat_errataF_eq, demoEmbMat_errataF_mulVec_n, hvec, mulVec_smul, mulVec_smul,
    mulVec_smul, smul_smul, inv_mul_cancel₀ hn, one_smul, mulVec_mulVec, mulVec_mulVec,
    transpose_embMat_mul_pinv_empGramF_mul_embMat_n xSeq, one_mulVec]

/-- On the `n = 1` counterexample model, `corA17PrintedRHS` evaluates to `3 / 8`. -/
theorem corA17PrintedRHS_errata_eq :
    corA17PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ = 3 / 8 := by
  have hv := errata_variance_trace_eq_n errataXSeq (fun _ ↦ rfl)
  have hp := errata_pinv_resVec_term_eq_n errataXSeq (fun _ ↦ rfl)
  rw [corA17PrintedRHS]
  simp only [Matrix.mul_assoc, Nat.cast_one, one_pow, inv_one, one_mul, div_one,
    one_smul] at hv hp ⊢
  rw [hv, errata_nullProj_term_eq_n errataXSeq, hp]
  have hvec : (0 - resVec errataR errataXQ - resVec errataR 0) = 0 := by
    ext y; rcases fin2_eq_zero_or_one' y with rfl | rfl <;> simp [resVec_def, errataR, errataXQ]
  rw [hvec, dotProduct_zero, add_zero]

/-- On the `n = 1` counterexample model, `corA17RepairedRHS` evaluates to `7 / 8`. -/
theorem corA17RepairedRHS_errata_eq :
    corA17RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ = 7 / 8 := by
  have hv := errata_variance_trace_eq_n errataXSeq (fun _ ↦ rfl)
  have hp := errata_pinv_resVec_term_eq_n errataXSeq (fun _ ↦ rfl)
  rw [corA17RepairedRHS]
  simp only [Matrix.mul_assoc, Nat.cast_one, one_pow, inv_one, one_mul, div_one,
    one_smul] at hv hp ⊢
  rw [hv, errata_nullProj_term_eq_n errataXSeq, hp]
  have hdot :
      (0 + resVec errataR errataXQ - resVec errataR 0) ⬝ᵥ
        (0 + resVec errataR errataXQ - resVec errataR 0) = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_two, resVec_def, errataR, errataXQ]; norm_num
  rw [hdot]; norm_num

/-- The true excessive risk (`7 / 8`) equals `corA17RepairedRHS` (`7 / 8`). -/
theorem excessiveRisk_errata_eq_repairedCorA17RHS :
    excessiveRisk errataPY errataF errataXSeq errataXQ =
      corA17RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ := by
  rw [excessiveRisk_errata_eq, corA17RepairedRHS_errata_eq]

/-- The true excessive risk (`7 / 8`) does not equal `corA17PrintedRHS` (`3 / 8`). -/
theorem excessiveRisk_errata_ne_printedCorA17RHS :
    excessiveRisk errataPY errataF errataXSeq errataXQ ≠
      corA17PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ := by
  rw [excessiveRisk_errata_eq, corA17PrintedRHS_errata_eq]; norm_num

private theorem corA15RepairedRHS_sub_corA15PrintedRHS_errata :
    corA15RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ =
      corA15PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ + 1 / 2 := by
  have hp := errata_pinv_resVec_term_eq_n errataXSeq (fun _ ↦ rfl)
  simp only [Nat.cast_one, inv_one, one_smul] at hp
  have hdot : resVec errataR errataXQ ⬝ᵥ resVec errataR 0 = -(1 / 8 : ℝ) := by
    simp [dotProduct, Fin.sum_univ_two, resVec_def, errataR, errataXQ]; norm_num
  dsimp only [corA15RepairedRHS, corA15PrintedRHS]
  rw [errata_nullProj_term_eq_n errataXSeq, hp, dotProduct_zero, hdot]
  simp only [Nat.cast_one]; ring

private theorem secondMomentF_errata_trace_eq :
    Matrix.trace ((empGramF errataF errataXSeq).pinv * gramF errataF errataXQ *
      (empGramF errataF errataXSeq).pinv * secondMomentF errataPY errataF errataXSeq) = 1 := by
  let E := embMat errataF 0
  let G := empGramF errataF errataXSeq
  have hMP : G.pinv * G * G.pinv = G.pinv := (isMoorePenroseInverse_pinv G).2.1
  let ySeq₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let ySeq₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {ySeq₀, ySeq₁} := by
    ext ySeq; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin2_eq_zero_or_one' (ySeq 0) with h0 | h1
    · left; ext x; rw [Fin.eq_zero x, h0]
    · right; ext x; rw [Fin.eq_zero x, h1]
  have hne : ySeq₀ ≠ ySeq₁ := fun h ↦ by have h0 := congrFun h 0; simp [ySeq₀, ySeq₁] at h0
  have hsec :
      secondMomentF errataPY errataF errataXSeq = E * Matrix.diagonal (errataPY 0) * Eᵀ := by
    rw [secondMomentF_def, condExpectMat_def, huniv, Finset.sum_pair hne]
    ext k₁ k₂
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, empMeanF_errataF_eq,
      unitVec2, mulVec, dotProduct, demoLabelProb_def, errataXSeq, ySeq₀, ySeq₁, Matrix.mul_apply,
      Fin.sum_univ_two, E, embMat_def]
    ring
  rw [gramF_errataF_eq_empGramF errataXSeq, hMP, hsec]
  have htr : Matrix.trace (G.pinv * (E * Matrix.diagonal (errataPY 0) * Eᵀ)) =
      Matrix.trace ((Eᵀ * G.pinv * E) * Matrix.diagonal (errataPY 0)) := by
    rw [← Matrix.mul_assoc G.pinv (E * Matrix.diagonal (errataPY 0)) Eᵀ,
      Matrix.trace_mul_comm (G.pinv * (E * Matrix.diagonal (errataPY 0))) Eᵀ]
    simp only [Matrix.mul_assoc]
  rw [htr, transpose_embMat_mul_pinv_empGramF_mul_embMat_n errataXSeq, Matrix.one_mul]
  simp [Matrix.trace, Fin.sum_univ_two, errataPY_apply]; norm_num

/-- On the `n = 1` counterexample model, `corA15PrintedRHS` evaluates to `3 / 8`. -/
theorem corA15PrintedRHS_errata_eq :
    corA15PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ = 3 / 8 := by
  let G := empGramF errataF errataXSeq
  have hMP1 : G * G.pinv * G = G := (isMoorePenroseInverse_pinv G).1
  have halphaG : errataAlpha ⬝ᵥ (G *ᵥ errataAlpha) = 1 / 2 := by
    simp [G, empGramF_errataF, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two,
      embMat_def, errataF, errataAlpha, inv_sqrt_two_mul_self']
  have hcross1 : demoResVec errataR errataXSeq ⬝ᵥ
      (((demoEmbMat errataF errataXSeq)ᵀ * G.pinv * G) *ᵥ errataAlpha) = 0 := by
    have hvec : (((demoEmbMat errataF errataXSeq)ᵀ * G.pinv * G) *ᵥ errataAlpha) =
        fun p ↦ (((embMat errataF 0)ᵀ * G.pinv * G) *ᵥ errataAlpha) p.2 := rfl
    rw [hvec, transpose_embMat_mul_pinv_empGramF_mul_empGramF]
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      embMat_def, errataF, errataAlpha, demoResVec_def, errataR, errataXSeq]
  have hp := errata_pinv_resVec_term_eq_n errataXSeq (fun _ ↦ rfl)
  simp only [Nat.cast_one, inv_one, one_smul] at hp
  have hdot : resVec errataR errataXQ ⬝ᵥ resVec errataR 0 = -(1 / 8 : ℝ) := by
    simp [dotProduct, Fin.sum_univ_two, resVec_def, errataR, errataXQ]; norm_num
  have hRsq : ∑ y : Fin 2, (errataR errataXQ y) ^ 2 = 1 / 8 := by simp [errataR, errataXQ]; norm_num
  dsimp only [corA15PrintedRHS]
  rw [secondMomentF_errata_trace_eq, gramF_errataF_eq_empGramF errataXSeq, hMP1, halphaG,
    hcross1, errata_nullProj_term_eq_n errataXSeq, hp, dotProduct_zero, hdot, hRsq]
  norm_num

/-- On the `n = 1` counterexample model, `corA15RepairedRHS` evaluates to `7 / 8`. -/
theorem corA15RepairedRHS_errata_eq :
    corA15RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ = 7 / 8 := by
  rw [corA15RepairedRHS_sub_corA15PrintedRHS_errata, corA15PrintedRHS_errata_eq]; norm_num

/-- The true excessive risk (`7 / 8`) equals `corA15RepairedRHS` (`7 / 8`). -/
theorem excessiveRisk_errata_eq_repairedCorA15RHS :
    excessiveRisk errataPY errataF errataXSeq errataXQ =
      corA15RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ := by
  rw [excessiveRisk_errata_eq, corA15RepairedRHS_errata_eq]

/-- The true excessive risk (`7 / 8`) does not equal `corA15PrintedRHS` (`3 / 8`). -/
theorem excessiveRisk_errata_ne_printedCorA15RHS :
    excessiveRisk errataPY errataF errataXSeq errataXQ ≠
      corA15PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ := by
  rw [excessiveRisk_errata_eq, corA15PrintedRHS_errata_eq]; norm_num

/-- Packaged counterexample for the expanded and simplified incomplete, insufficient risk
decompositions at `n = 1`. -/
theorem errata_corA15_corA17_counterexample :
    IsProbDist witnessPX ∧
      IsCondProbDist errataPY ∧
      (∀ k : Fin 3, (k : ℕ) < 2 → IsNormalizedCoord errataF k) ∧
      HasBiasPadding errataF 2 ∧
      HasConceptDecomposition errataPY errataF errataAlpha errataR ∧
      IsOrthogonalResidual witnessPX errataF errataR ∧
      errataR 0 0 ≠ 0 ∧
      ¬ IsSufficientDemos errataF errataXSeq ∧
      excessiveRisk errataPY errataF errataXSeq errataXQ =
        corA15RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ ∧
      excessiveRisk errataPY errataF errataXSeq errataXQ =
        corA17RepairedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ ∧
      excessiveRisk errataPY errataF errataXSeq errataXQ ≠
        corA15PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ ∧
      excessiveRisk errataPY errataF errataXSeq errataXQ ≠
        corA17PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ :=
  ⟨isProbDist_witnessPX, isCondProbDist_errataPY, isNormalizedCoord_errataF,
    hasBiasPadding_errataF, hasConceptDecomposition_errataPY, isOrthogonalResidual_errataR,
    errataR_ne_zero, not_isSufficientDemos_errataF,
    excessiveRisk_errata_eq_repairedCorA15RHS, excessiveRisk_errata_eq_repairedCorA17RHS,
    excessiveRisk_errata_ne_printedCorA15RHS, excessiveRisk_errata_ne_printedCorA17RHS⟩

/-- The largest eigenvalue of `covA errataPY x` equals `3 / 8` for every `x : Fin 2`. -/
theorem maxEigenvalue_covA_errataPY (x : Fin 2) :
    maxEigenvalue (covA errataPY x) = 3 / 8 := by
  apply le_antisymm
  · have hmax : ∀ y : Fin 2, errataPY x y ≤ errataPY x x := fun y ↦ by
      simp only [errataPY_apply, ↓reduceIte]; split_ifs <;> norm_num
    have hle := maxEigenvalue_covA_le isCondProbDist_errataPY x hmax
    rw [errataPY_apply] at hle; simp only [↓reduceIte] at hle; linarith
  · let v : Fin 2 → ℝ := fun y ↦ if y = 0 then 1 else -1
    have hv_norm : v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    have hv_quad : v ⬝ᵥ (covA errataPY x *ᵥ v) = 3 / 4 := by
      rcases fin2_eq_zero_or_one' x with rfl | rfl <;>
        · simp [v, dotProduct, mulVec, Fin.sum_univ_two, covA_def, Matrix.vecMulVec_apply,
            errataPY_apply]
          norm_num
    have hRay := dotProduct_mulVec_le_maxEigenvalue (isHermitian_covA errataPY x) v
    rw [hv_quad, hv_norm] at hRay; linarith

/-- The largest eigenvalue of `blockCovA errataPY xSeq` equals `3 / 8` for any `n ≥ 1`. -/
theorem maxEigenvalue_blockCovA_errataPY {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    maxEigenvalue (blockCovA errataPY xSeq) = 3 / 8 := by
  rw [maxEigenvalue_blockCovA_eq_sup]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · rw [maxEigenvalue_covA_errataPY]
  · have h0 := Finset.le_sup' (fun i : Fin n ↦ maxEigenvalue (covA errataPY (xSeq i)))
      (Finset.mem_univ (0 : Fin n))
    rwa [maxEigenvalue_covA_errataPY] at h0

/-- The similarity score `maxEigenvalue (gramF errataF errataXQ * (empGramF errataF xSeq).pinv)`
equals `1` for any `n ≥ 1`. -/
theorem maxEigenvalue_gramF_mul_pinv_errataF {n : ℕ} [NeZero n] (xSeq : Fin n → Fin 2) :
    maxEigenvalue (gramF errataF errataXQ * (empGramF errataF xSeq).pinv) = 1 := by
  let G := empGramF errataF xSeq
  let Q := G * G.pinv
  have hQ_herm : Q.IsHermitian := (isMoorePenroseInverse_pinv G).2.2.1
  have hQ_sym : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ_herm.eq
  have hQ_idem : Q * Q = Q := by
    calc (G * G.pinv) * (G * G.pinv)
        = G * (G.pinv * G * G.pinv) := by simp only [Matrix.mul_assoc]
      _ = G * G.pinv := by rw [(isMoorePenroseInverse_pinv G).2.1]
  rw [gramF_errataF_eq_empGramF xSeq]
  change maxEigenvalue Q = 1
  apply le_antisymm
  · refine maxEigenvalue_le_of_dotProduct_mulVec_le hQ_herm fun v ↦ ?_
    have h1_sym : (1 - Q)ᵀ = 1 - Q := by rw [transpose_sub, transpose_one, hQ_sym]
    have h1_idem : (1 - Q) * (1 - Q) = 1 - Q := by
      calc (1 - Q) * (1 - Q) = 1 - Q - (Q - Q * Q) := by noncomm_ring
        _ = 1 - Q := by rw [hQ_idem, sub_self, sub_zero]
    have hnn : 0 ≤ ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hid : v ⬝ᵥ v - v ⬝ᵥ (Q *ᵥ v) = ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) := by
      calc v ⬝ᵥ v - v ⬝ᵥ (Q *ᵥ v)
          = v ⬝ᵥ ((1 - Q) *ᵥ v) := by rw [sub_mulVec, one_mulVec, dotProduct_sub]
        _ = v ⬝ᵥ (((1 - Q) * (1 - Q)) *ᵥ v) := by rw [h1_idem]
        _ = ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) := by
            rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h1_sym]
    linarith
  · let e : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
    have hGe : G *ᵥ e = e := by
      ext k
      rcases fin3_eq_zero_or_one_or_two' k with rfl | rfl | rfl <;>
        simp [G, empGramF_errataF_n xSeq, mulVec, dotProduct, Matrix.mul_apply, embMat_def,
          Fin.sum_univ_two, Fin.sum_univ_three, errataF, e, inv_sqrt_two_mul_self']
    have hQe : Q *ᵥ e = e := by
      calc Q *ᵥ e = (G * G.pinv) *ᵥ (G *ᵥ e) := by rw [hGe]
        _ = (G * G.pinv * G) *ᵥ e := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = G *ᵥ e := by rw [(isMoorePenroseInverse_pinv G).1]
        _ = e := hGe
    have he_norm : e ⬝ᵥ e = 1 := by simp [e]
    have hRay := dotProduct_mulVec_le_maxEigenvalue hQ_herm e
    rw [hQe, he_norm, mul_one] at hRay; exact hRay

private theorem topEigenvalueSum_le_trace {N : Type*} [Fintype N] [DecidableEq N]
    (K : ℕ) {A : Matrix N N ℝ} (hA : A.PosSemidef) :
    topEigenvalueSum K A hA.isHermitian ≤ A.trace := by
  let hH := hA.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  have hnn : ∀ r : Fin (Fintype.card N), 0 ≤ hH.eigenvalues₀ r := fun r ↦ by
    have h0 : hH.eigenvalues (e r) = hH.eigenvalues₀ r := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [← h0]; exact hA.eigenvalues_nonneg (e r)
  have hsum_all : ∑ r : Fin (Fintype.card N), hH.eigenvalues₀ r = A.trace := by
    calc ∑ r : Fin (Fintype.card N), hH.eigenvalues₀ r
        = ∑ r : Fin (Fintype.card N), hH.eigenvalues (e r) :=
          Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
      _ = ∑ i : N, hH.eigenvalues i := Equiv.sum_comp e hH.eigenvalues
      _ = A.trace := hH.trace_eq_sum_eigenvalues.symm
  rw [topEigenvalueSum_def, ← hsum_all]
  exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ hnn r

/-- On any constant-zero sequence `xSeq` of positive length `n`, the true conditional excessive
risk of the counterexample model at `errataXQ` equals `(3 / 8) / n + 1 / 2`. -/
theorem excessiveRisk_errata_eq_n {n : ℕ} [NeZero n]
    (xSeq : Fin n → Fin 2) (hzero : ∀ i, xSeq i = 0) :
    excessiveRisk errataPY errataF xSeq errataXQ = (3 / 8 : ℝ) / (n : ℝ) + 1 / 2 := by
  have hdec := excessiveRisk_eq_trace_blockCovA_add_norm isCondProbDist_errataPY
    hasConceptDecomposition_errataPY xSeq errataXQ
  dsimp only at hdec
  have hv := errata_variance_trace_eq_n xSeq hzero
  have hp := errata_pinv_resVec_term_eq_n xSeq hzero
  simp only [Matrix.mul_assoc] at hv hdec
  rw [hv, errata_nullProj_term_eq_n xSeq, hp] at hdec
  have hdot :
      (0 + resVec errataR errataXQ - resVec errataR 0) ⬝ᵥ
        (0 + resVec errataR errataXQ - resVec errataR 0) = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_two, resVec_def, errataR, errataXQ]; norm_num
  rw [hdec, hdot]

/-- At `n = 1` (`errataXSeq`), the printed first intermediate bound `appA4Line1028PrintedRHS` is at
most `3 / 8 < 7 / 8 = excessiveRisk`. -/
theorem appA4Line1028PrintedRHS_errata_lt :
    appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ ≤ 3 / 8 ∧
      appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ <
        excessiveRisk errataPY errataF errataXSeq errataXQ := by
  have hbias :
      (0 - resVec errataR errataXQ - resVec errataR 0) ⬝ᵥ
        (0 - resVec errataR errataXQ - resVec errataR 0) = 0 := by
    have hvec : (0 - resVec errataR errataXQ - resVec errataR 0) = 0 := by
      ext y; rcases fin2_eq_zero_or_one' y with rfl | rfl <;> simp [resVec_def, errataR, errataXQ]
    rw [hvec, dotProduct_zero]
  have htr : (blockCovA errataPY errataXSeq).trace = 3 / 8 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      blockCovA_def, of_apply, ↓reduceIte, errataXSeq]
    exact trace_covA_errataPY_zero
  have htop : topEigenvalueSum 3 (blockCovA errataPY errataXSeq)
      (isHermitian_blockCovA errataPY errataXSeq) ≤ 3 / 8 :=
    (topEigenvalueSum_le_trace 3 (posSemidef_blockCovA isCondProbDist_errataPY errataXSeq)).trans
      htr.le
  have hp := errata_pinv_resVec_term_eq_n errataXSeq (fun _ ↦ rfl)
  dsimp only [appA4Line1028PrintedRHS]
  rw [errata_nullProj_term_eq_n errataXSeq, maxEigenvalue_gramF_mul_pinv_errataF errataXSeq]
  simp only [Nat.cast_one, inv_one, one_mul, one_smul] at hp ⊢
  rw [hp, hbias, add_zero]
  exact ⟨htop, by rw [excessiveRisk_errata_eq]; linarith⟩

/-- At `n = 3` (`errataXSeq3`), `appA4Line1031PrintedRHS` evaluates to `3 / 8` and
`appA4Line1028PrintedRHS ≤ 3 / 8`, whereas the true excessive risk equals `5 / 8`, refuting both
printed intermediate spectral bounds while both repaired bounds hold (`5 / 8 ≤ 7 / 8`). -/
theorem errata_appA4_inequalities_counterexample :
    ¬ IsSufficientDemos errataF errataXSeq3 ∧
      excessiveRisk errataPY errataF errataXSeq3 errataXQ = 5 / 8 ∧
      appA4Line1031PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ = 3 / 8 ∧
      appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ ≤
        appA4Line1031PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ ∧
      appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq errataXQ <
        excessiveRisk errataPY errataF errataXSeq errataXQ ∧
      appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ <
        excessiveRisk errataPY errataF errataXSeq3 errataXQ ∧
      appA4Line1031PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ <
        excessiveRisk errataPY errataF errataXSeq3 errataXQ ∧
      excessiveRisk errataPY errataF errataXSeq3 errataXQ ≤ 7 / 8 := by
  have hRisk3 : excessiveRisk errataPY errataF errataXSeq3 errataXQ = 5 / 8 := by
    rw [excessiveRisk_errata_eq_n errataXSeq3 (fun _ ↦ rfl)]; norm_num
  have hp := errata_pinv_resVec_term_eq_n errataXSeq3 (fun _ ↦ rfl)
  have hbias3 :
      ((embMat errataF errataXQ)ᵀ *ᵥ (nullProjF errataF errataXSeq3 *ᵥ errataAlpha) -
          resVec errataR errataXQ - (((3 : ℕ) : ℝ)⁻¹) • ((embMat errataF errataXQ)ᵀ *ᵥ
            ((empGramF errataF errataXSeq3).pinv *ᵥ
              (demoEmbMat errataF errataXSeq3 *ᵥ demoResVec errataR errataXSeq3)))) ⬝ᵥ
        ((embMat errataF errataXQ)ᵀ *ᵥ (nullProjF errataF errataXSeq3 *ᵥ errataAlpha) -
          resVec errataR errataXQ - (((3 : ℕ) : ℝ)⁻¹) • ((embMat errataF errataXQ)ᵀ *ᵥ
            ((empGramF errataF errataXSeq3).pinv *ᵥ
              (demoEmbMat errataF errataXSeq3 *ᵥ demoResVec errataR errataXSeq3)))) = 0 := by
    rw [errata_nullProj_term_eq_n errataXSeq3, hp]
    have hvec : (0 - resVec errataR errataXQ - resVec errataR 0) = 0 := by
      ext y; rcases fin2_eq_zero_or_one' y with rfl | rfl <;> simp [resVec_def, errataR, errataXQ]
    rw [hvec, dotProduct_zero]
  have h1031 : appA4Line1031PrintedRHS
      errataPY errataF errataAlpha errataR errataXSeq3 errataXQ = 3 / 8 := by
    dsimp only [appA4Line1031PrintedRHS]
    rw [hbias3, maxEigenvalue_gramF_mul_pinv_errataF errataXSeq3,
      maxEigenvalue_blockCovA_errataPY errataXSeq3]
    norm_num
  have h1028_le :
      appA4Line1028PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ ≤
        appA4Line1031PrintedRHS errataPY errataF errataAlpha errataR errataXSeq3 errataXQ := by
    dsimp only [appA4Line1028PrintedRHS, appA4Line1031PrintedRHS]; simp only [Nat.cast_ofNat]
    have htop := topEigenvalueSum_le_card_mul_maxEigenvalue 3
      (posSemidef_blockCovA isCondProbDist_errataPY errataXSeq3)
    simp only [Nat.cast_ofNat] at htop
    have hmax_nn :
        0 ≤ maxEigenvalue (gramF errataF errataXQ * (empGramF errataF errataXSeq3).pinv) := by
      rw [maxEigenvalue_gramF_mul_pinv_errataF errataXSeq3]; norm_num
    have hstep := mul_le_mul_of_nonneg_left htop
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) hmax_nn)
    linarith [hstep]
  have hrep := excessiveRisk_le isCondProbDist_errataPY hasConceptDecomposition_errataPY
    errataXSeq3 errataXQ
  dsimp only at hrep
  have hrep_val : excessiveRisk errataPY errataF errataXSeq3 errataXQ ≤ 7 / 8 := by
    rw [maxEigenvalue_gramF_mul_pinv_errataF errataXSeq3,
      maxEigenvalue_blockCovA_errataPY errataXSeq3, errata_nullProj_term_eq_n errataXSeq3,
      hp] at hrep
    have hdot :
        (0 + resVec errataR errataXQ - resVec errataR 0) ⬝ᵥ
          (0 + resVec errataR errataXQ - resVec errataR 0) = 1 / 2 := by
      simp [dotProduct, Fin.sum_univ_two, resVec_def, errataR, errataXQ]; norm_num
    rw [hdot] at hrep; norm_num at hrep; exact hrep
  exact ⟨not_isSufficientDemos_errataF_n errataXSeq3, hRisk3, h1031, h1028_le,
    appA4Line1028PrintedRHS_errata_lt.2, by linarith, by linarith, hrep_val⟩

end ErrataCounterexample

end Papers.arxiv_2509_20882
