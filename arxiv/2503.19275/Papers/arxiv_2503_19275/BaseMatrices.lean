module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.ColumnOperations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Explicit Base-Case Constructions from Identity Matrices

This module proves explicit constructibility sequences from the identity matrices `I₂` and `I₃`
used as the base cases in Sections 4 and 5 of David Whiting, *Boundary measurements of positive
networks on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275`):

- `Papers.arxiv_2503_19275.isConstructibleFrom_one_fin2`: every nonnegative `2 × 2` matrix is
  constructible from `I₂`.
- `Papers.arxiv_2503_19275.isConstructibleFrom_one_fin3_monomial`: every nonnegative `3 × 3`
  matrix with positive determinant and a unique nonzero entry in each row and column is
  constructible from `I₃`.
- `Papers.arxiv_2503_19275.isConstructibleFrom_one_fin3_single_zero`: every nonnegative `3 × 3`
  matrix with positive determinant and a unique zero entry in each row and column is constructible
  from `I₃`.
-/

public section

namespace Papers.arxiv_2503_19275

section BaseMatrixConstructions

/-- Every nonnegative `2 × 2` matrix is constructible from `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isConstructibleFrom_one_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsNonnegMatrix M) :
    IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₁ := colDouble A₀ 1
  let A₂ := colDouble A₁ 0
  let A₃ := colShift^[3] A₂
  let A₄ := colRescale A₃ 0 (M 0 0)
  let A₅ := colRescale A₄ 1 (M 1 0)
  let A₆ := colRescale A₅ 2 (M 1 1)
  let A₇ := colRescale A₆ 3 (M 0 1)
  let A₈ := colJoin A₇ 0
  let A₉ := colJoin A₈ 1
  have hsh : ∀ r, A₃ r 0 = A₂ r 1 ∧ A₃ r 1 = A₂ r 2 ∧ A₃ r 2 = A₂ r 3 ∧ A₃ r 3 = A₂ r 0 := by
    intro r
    simp only [A₃, colShift_iterate_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
  have hA₉ : A₉ = M := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      simp only [A₉, A₈, A₇, A₆, A₅, A₄, colJoin_apply, colRescale_apply,
        (hsh _).1, (hsh _).2.1, (hsh _).2.2.1, (hsh _).2.2.2, A₂, A₁, A₀, colDouble_apply] <;>
      simp [Matrix.one_apply, Fin.ext_iff]
  rw [← hA₉]
  exact (ColOpStep.join A₈ 1).toIsConstructibleFrom.trans
    ((ColOpStep.join A₇ 0).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₆ 3 (hM 0 1)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₅ 2 (hM 1 1)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₄ 1 (hM 1 0)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₃ 0 (hM 0 0)).toIsConstructibleFrom.trans
    ((isConstructibleFrom_colShift_iterate 3 A₂).trans
    ((ColOpStep.double A₁ 0).toIsConstructibleFrom.trans
      (ColOpStep.double A₀ 1).toIsConstructibleFrom)))))))

private theorem fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem fin3_unique_entry_cases (P : Fin 3 → Fin 3 → Prop)
    (hrow : ∀ r, ∃! c, P r c) (hcol : ∀ c, ∃! r, P r c) :
    (P 0 0 ∧ P 1 1 ∧ P 2 2) ∨ (P 1 0 ∧ P 2 1 ∧ P 0 2) ∨ (P 2 0 ∧ P 0 1 ∧ P 1 2) ∨
      (P 0 0 ∧ P 2 1 ∧ P 1 2) ∨ (P 1 0 ∧ P 0 1 ∧ P 2 2) ∨ (P 2 0 ∧ P 1 1 ∧ P 0 2) := by
  obtain ⟨r₀, hr₀, _⟩ := hcol 0
  obtain ⟨r₁, hr₁, _⟩ := hcol 1
  obtain ⟨r₂, hr₂, _⟩ := hcol 2
  have h01 : r₀ ≠ r₁ := by
    rintro rfl; obtain ⟨_, _, hu⟩ := hrow r₀
    exact absurd ((hu 0 hr₀).trans (hu 1 hr₁).symm) (by decide)
  have h02 : r₀ ≠ r₂ := by
    rintro rfl; obtain ⟨_, _, hu⟩ := hrow r₀
    exact absurd ((hu 0 hr₀).trans (hu 2 hr₂).symm) (by decide)
  have h12 : r₁ ≠ r₂ := by
    rintro rfl; obtain ⟨_, _, hu⟩ := hrow r₁
    exact absurd ((hu 1 hr₁).trans (hu 2 hr₂).symm) (by decide)
  rcases fin3_eq_cases r₀ with rfl | rfl | rfl <;>
    rcases fin3_eq_cases r₁ with rfl | rfl | rfl <;>
    rcases fin3_eq_cases r₂ with rfl | rfl | rfl
  all_goals try contradiction
  · exact Or.inl ⟨hr₀, hr₁, hr₂⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₀, hr₁, hr₂⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₀, hr₁, hr₂⟩))))
  · exact Or.inr (Or.inl ⟨hr₀, hr₁, hr₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr₀, hr₁, hr₂⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr₀, hr₁, hr₂⟩))))

private theorem det_le_zero_of_odd_zeros (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsNonnegMatrix M)
    (h : (M 0 0 = 0 ∧ M 2 1 = 0 ∧ M 1 2 = 0) ∨ (M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 2 2 = 0) ∨
      (M 2 0 = 0 ∧ M 1 1 = 0 ∧ M 0 2 = 0)) : M.det ≤ 0 := by
  have hdet := Matrix.det_fin_three M
  rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [hdet, ha, hb, hc]
    have h1 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
    have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
    linarith
  · rw [hdet, ha, hb, hc]
    have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
    have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
    linarith
  · rw [hdet, ha, hb, hc]
    have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
    have h2 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
    linarith

/-- A nonnegative `3 × 3` matrix with positive determinant and a unique nonzero entry in each row
and column is constructible from `1 : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem isConstructibleFrom_one_fin3_monomial (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsNonnegMatrix M) (hdet : 0 < M.det) (hone : ∀ r, ∃! c, M r c ≠ 0)
    (hcol : ∀ c, ∃! r, M r c ≠ 0) :
    IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have huniq : ∀ {r c₀ c₁ : Fin 3}, M r c₀ ≠ 0 → c₁ ≠ c₀ → M r c₁ = 0 := fun h0 hne ↦ by
    obtain ⟨_, _, hu⟩ := hone _; exact by_contradiction fun h ↦ hne ((hu _ h).trans (hu _ h0).symm)
  rcases fin3_unique_entry_cases (fun r c ↦ M r c ≠ 0) hone hcol with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hM' :
        colRescale (colRescale (colRescale (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (M 0 0)) 1 (M 1 1))
          2 (M 2 2) = M := by
      ext r j
      have hv :
          colRescale (colRescale (colRescale (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (M 0 0)) 1 (M 1 1))
            2 (M 2 2) r j =
          if j = 0 then (if r = 0 then M 0 0 else 0)
          else if j = 1 then (if r = 1 then M 1 1 else 0)
          else (if r = 2 then M 2 2 else 0) := by
        fin_cases r <;> fin_cases j <;> dsimp only [] <;> simp [colRescale_apply, Fin.ext_iff]
      rw [hv]
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [huniq h0 (c₁ := 1) (by decide), huniq h0 (c₁ := 2) (by decide),
          huniq h1 (c₁ := 0) (by decide), huniq h1 (c₁ := 2) (by decide),
          huniq h2 (c₁ := 0) (by decide), huniq h2 (c₁ := 1) (by decide)]
    rw [← hM']
    exact (ColOpStep.rescale _ 2 (hM 2 2)).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ 1 (hM 1 1)).toIsConstructibleFrom.trans
        (ColOpStep.rescale _ 0 (hM 0 0)).toIsConstructibleFrom)
  · let B := colShift^[2] (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hsh : ∀ r, B r 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 1 ∧
        B r 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 2 ∧
        B r 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 0 := by
      intro r; simp only [B, colShift_iterate_apply]; refine ⟨?_, ?_, ?_⟩ <;> congr 1
    have hM' : colRescale (colRescale (colRescale B 0 (M 1 0)) 1 (M 2 1)) 2 (M 0 2) = M := by
      ext r j
      have hv : colRescale (colRescale (colRescale B 0 (M 1 0)) 1 (M 2 1)) 2 (M 0 2) r j =
          if j = 0 then (if r = 1 then M 1 0 else 0)
          else if j = 1 then (if r = 2 then M 2 1 else 0)
          else (if r = 0 then M 0 2 else 0) := by
        fin_cases r <;> fin_cases j <;> dsimp only [] <;>
          simp [colRescale_apply, (hsh _).1, (hsh _).2.1, (hsh _).2.2, Fin.ext_iff]
      rw [hv]
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [huniq h0 (c₁ := 1) (by decide), huniq h0 (c₁ := 2) (by decide),
          huniq h1 (c₁ := 0) (by decide), huniq h1 (c₁ := 2) (by decide),
          huniq h2 (c₁ := 0) (by decide), huniq h2 (c₁ := 1) (by decide)]
    rw [← hM']
    exact (ColOpStep.rescale _ 2 (hM 0 2)).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ 1 (hM 2 1)).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ 0 (hM 1 0)).toIsConstructibleFrom.trans
        (isConstructibleFrom_colShift_iterate 2 _)))
  · let B := colShift (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hsh : ∀ r, B r 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 2 ∧
        B r 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 0 ∧
        B r 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 1 := by
      intro r; simp only [B, colShift_apply]; refine ⟨?_, ?_, ?_⟩ <;> congr 1
    have hM' : colRescale (colRescale (colRescale B 0 (M 2 0)) 1 (M 0 1)) 2 (M 1 2) = M := by
      ext r j
      have hv : colRescale (colRescale (colRescale B 0 (M 2 0)) 1 (M 0 1)) 2 (M 1 2) r j =
          if j = 0 then (if r = 2 then M 2 0 else 0)
          else if j = 1 then (if r = 0 then M 0 1 else 0)
          else (if r = 1 then M 1 2 else 0) := by
        fin_cases r <;> fin_cases j <;> dsimp only [] <;>
          simp [colRescale_apply, (hsh _).1, (hsh _).2.1, (hsh _).2.2, Fin.ext_iff]
      rw [hv]
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [huniq h0 (c₁ := 1) (by decide), huniq h0 (c₁ := 2) (by decide),
          huniq h1 (c₁ := 0) (by decide), huniq h1 (c₁ := 2) (by decide),
          huniq h2 (c₁ := 0) (by decide), huniq h2 (c₁ := 1) (by decide)]
    rw [← hM']
    exact (ColOpStep.rescale _ 2 (hM 1 2)).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ 1 (hM 0 1)).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ 0 (hM 2 0)).toIsConstructibleFrom.trans
        (ColOpStep.shift _).toIsConstructibleFrom))
  · exfalso
    have := det_le_zero_of_odd_zeros M hM (Or.inr (Or.inl
      ⟨huniq h2 (c₁ := 0) (by decide), huniq h0 (c₁ := 1) (by decide),
       huniq h1 (c₁ := 2) (by decide)⟩))
    linarith
  · exfalso
    have := det_le_zero_of_odd_zeros M hM (Or.inl
      ⟨huniq h1 (c₁ := 0) (by decide), huniq h2 (c₁ := 1) (by decide),
       huniq h0 (c₁ := 2) (by decide)⟩)
    linarith
  · exfalso
    have := det_le_zero_of_odd_zeros M hM (Or.inl
      ⟨huniq h2 (c₁ := 0) (by decide), huniq h0 (c₁ := 1) (by decide),
       huniq h1 (c₁ := 2) (by decide)⟩)
    linarith

private theorem isConstructibleFrom_one_fin3_zero_diag (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsNonnegMatrix M) (hz0 : M 0 0 = 0) (hz1 : M 1 1 = 0) (hz2 : M 2 2 = 0) :
    IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let A₁ := colDouble A₀ 2
  let A₂ := colDouble A₁ 1
  let A₃ := colDouble A₂ 0
  let A₄ := colShift^[3] A₃
  let A₅ := colRescale A₄ 0 (M 1 0)
  let A₆ := colRescale A₅ 1 (M 2 0)
  let A₇ := colRescale A₆ 2 (M 2 1)
  let A₈ := colRescale A₇ 3 (M 0 1)
  let A₉ := colRescale A₈ 4 (M 0 2)
  let A₁₀ := colRescale A₉ 5 (M 1 2)
  let A₁₁ := colJoin A₁₀ 0
  let A₁₂ := colJoin A₁₁ 1
  let A₁₃ := colJoin A₁₂ 2
  have hsh : ∀ r, A₄ r 0 = A₃ r 3 ∧ A₄ r 1 = A₃ r 4 ∧ A₄ r 2 = A₃ r 5 ∧
      A₄ r 3 = A₃ r 0 ∧ A₄ r 4 = A₃ r 1 ∧ A₄ r 5 = A₃ r 2 := by
    intro r
    simp only [A₄, colShift_iterate_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1
  have hA₁₃ : A₁₃ = M := by
    ext r j
    have hv : A₁₃ r j =
        if j = 0 then (if r = 0 then 0 else if r = 1 then M 1 0 else M 2 0)
        else if j = 1 then (if r = 0 then M 0 1 else if r = 1 then 0 else M 2 1)
        else (if r = 0 then M 0 2 else if r = 1 then M 1 2 else 0) := by
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [A₁₃, A₁₂, A₁₁, A₁₀, A₉, A₈, A₇, A₆, A₅, colJoin_apply, colRescale_apply,
          (hsh _).1, (hsh _).2.1, (hsh _).2.2.1, (hsh _).2.2.2.1, (hsh _).2.2.2.2.1,
          (hsh _).2.2.2.2.2, A₃, A₂, A₁, A₀, colDouble_apply, Matrix.one_apply, Fin.ext_iff]
    rw [hv]
    fin_cases r <;> fin_cases j <;> dsimp only [] <;> simp [hz0, hz1, hz2]
  rw [← hA₁₃]
  exact (ColOpStep.join A₁₂ 2).toIsConstructibleFrom.trans
    ((ColOpStep.join A₁₁ 1).toIsConstructibleFrom.trans
    ((ColOpStep.join A₁₀ 0).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₉ 5 (hM 1 2)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₈ 4 (hM 0 2)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₇ 3 (hM 0 1)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₆ 2 (hM 2 1)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₅ 1 (hM 2 0)).toIsConstructibleFrom.trans
    ((ColOpStep.rescale A₄ 0 (hM 1 0)).toIsConstructibleFrom.trans
    ((isConstructibleFrom_colShift_iterate 3 A₃).trans
    ((ColOpStep.double A₂ 0).toIsConstructibleFrom.trans
    ((ColOpStep.double A₁ 1).toIsConstructibleFrom.trans
      (ColOpStep.double A₀ 2).toIsConstructibleFrom)))))))))))

/-- A nonnegative `3 × 3` matrix with positive determinant and a unique zero entry in each row and
column is constructible from `1 : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem isConstructibleFrom_one_fin3_single_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsNonnegMatrix M) (hdet : 0 < M.det) (hzero_row : ∀ r, ∃! c, M r c = 0)
    (hzero_col : ∀ c, ∃! r, M r c = 0) :
    IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rcases fin3_unique_entry_cases (fun r c ↦ M r c = 0) hzero_row hzero_col with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact isConstructibleFrom_one_fin3_zero_diag M hM h0 h1 h2
  · let M' := colShift M
    have hdiag := isConstructibleFrom_one_fin3_zero_diag M' hM.colShift
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 0 = 2)]; exact h2)
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 1 = 0)]; exact h0)
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 2 = 1)]; exact h1)
    exact (PosRescaleShiftStep.shift M).toIsPosRescaleShiftFrom.symm.toIsConstructibleFrom.trans
      hdiag
  · let M' := colShift^[2] M
    have hdiag := isConstructibleFrom_one_fin3_zero_diag M' hM.colShift.colShift
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 0 = 1)]; exact h1)
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 1 = 2)]; exact h2)
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 2 = 0)]; exact h0)
    exact (isPosRescaleShiftFrom_colShift_iterate 2 M).symm.toIsConstructibleFrom.trans hdiag
  · exfalso; have := det_le_zero_of_odd_zeros M hM (Or.inl ⟨h0, h1, h2⟩); linarith
  · exfalso; have := det_le_zero_of_odd_zeros M hM (Or.inr (Or.inl ⟨h0, h1, h2⟩)); linarith
  · exfalso; have := det_le_zero_of_odd_zeros M hM (Or.inr (Or.inr ⟨h0, h1, h2⟩)); linarith

end BaseMatrixConstructions

end Papers.arxiv_2503_19275
