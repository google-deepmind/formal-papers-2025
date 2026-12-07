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

public import Papers.arxiv_2503_19275.ZeroColumnNetworks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Classification Theorems for Cylindrical Boundary Measurement Matrices

This module completes the formalization of David Whiting, *Boundary measurements of positive
networks on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275`), uniting Sections 2–5:

- **Rank 3 odd-minor characterization (`Theorem 5.8`,
  `Theorem 1.1(ii)`)**: `Thm_main_3xn_nonneg` and `Thm_main_3xn_iff` extend `Thm_main_3xn` from
  strictly positive `3 × 3` minors to all nonnegative odd-dimensional minors (`HasNonnegOddMinors`)
  via `cor_3x3_pos_induction`.
- **Positive constructibility without zero columns**: `isPosConstructibleFrom_one_of_rank_two` and
  `isPosConstructibleFrom_one_of_rank_three` upgrade constructibility from `I_m` to strictly
  positive rescalings (`IsPosConstructibleFrom`), yielding explicit cylindrical networks via
  `isBoundaryMeasurementMatrix_of_isPosConstructibleFrom_one` (united with `Theorem 1.1` in
  `Papers.arxiv_2503_19275.BoundaryClassification`).
-/

public section

namespace Papers.arxiv_2503_19275

section MainTheorems

/-- **Theorem 5.8 (nonnegative odd minors)**: Every nonnegative `3 × n` real matrix `M` of rank `3`
whose `3 × 3` minors are nonnegative (`HasNonnegThreeMinors M`, equivalently
`HasNonnegOddMinors M`) can be constructed from `I₃` via elementary column operations. -/
theorem Thm_main_3xn_nonneg {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (h3 : HasNonnegThreeMinors M) (hrank : M.rank = 3) :
    IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  cor_3x3_pos_induction (fun _k A ↦ IsConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (fun A hA hpos hrk ↦ Thm_main_3xn A hA hpos hrk)
    (fun A i _a _b ha hb hcomb hrec ↦
      (isConstructibleFrom_colDelete_of_cone A i ha hb hcomb).trans hrec)
    M hM h3 hrank

/-- **Theorem 5.8 (full equivalence on `3 × n` matrices of rank `3`)**: For any `3 × n` real
matrix `M` with `M.rank = 3`, every odd-dimensional minor of `M` is nonnegative
(`HasNonnegOddMinors M`) if and only if `M` can be constructed from `I₃`. -/
theorem Thm_main_3xn_iff {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) (hrank : M.rank = 3) :
    HasNonnegOddMinors M ↔ IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [hasNonnegOddMinors_fin3_iff]
  constructor
  · rintro ⟨hM, h3⟩
    exact Thm_main_3xn_nonneg M hM h3 hrank
  · intro hcons
    have h1_nn : IsNonnegMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      intro r j; by_cases h : r = j <;> simp [Matrix.one_apply, h]
    have h1_3 : HasNonnegThreeMinors (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hasNonnegThreeMinors_fin3_iff]
      intro c
      rw [orderEmb_fin3_eq_id c, Matrix.submatrix_id_id, Matrix.det_one]
      exact zero_le_one
    have hdbl : ∀ {k : ℕ} (A : Matrix (Fin 3) (Fin k) ℝ) (i : Fin k),
        HasNonnegThreeMinors A → HasNonnegThreeMinors (colDouble A i) := by
      intro k A i hA3
      let f : Fin (k + 1) → Fin k := fun j ↦
        if h : j.val ≤ i.val then ⟨j.val, lt_of_le_of_lt h i.isLt⟩
        else ⟨j.val - 1, by omega⟩
      have hf : Monotone f := by
        intro a b hab
        simp only [Fin.le_def] at hab ⊢
        dsimp only [f]
        split_ifs <;> simp only [] <;> omega
      have heq_dbl : colDouble A i = A.submatrix id f := by
        ext r j
        simp only [colDouble_apply, Matrix.submatrix_apply, id_eq, f]
        split_ifs <;> rfl
      rw [heq_dbl]
      exact hasNonnegThreeMinors_submatrix_monotone hA3 hf
    have hpres : ∀ {n₁ n₂ : ℕ} {A : Matrix (Fin 3) (Fin n₁) ℝ} {B : Matrix (Fin 3) (Fin n₂) ℝ},
        IsConstructibleFrom B A →
        (IsNonnegMatrix A ∧ HasNonnegThreeMinors A) →
        (IsNonnegMatrix B ∧ HasNonnegThreeMinors B) := by
      intro n₁ n₂ A B hAB hA
      induction hAB with
      | refl => exact hA
      | step hstep _ ih =>
          apply ih
          cases hstep with
          | join M' i =>
              refine ⟨hA.1.colJoin i, ?_⟩
              convert hasNonnegThreeMinors_colJoin hA.2 i using 1
              ext r j
              simp only [colJoin_apply, Matrix.updateCol_apply]
              by_cases hj : j = i
              · subst hj
                simp only [lt_irrefl, ↓reduceIte]
                rfl
              · have hne : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
                simp only [hj, ↓reduceIte, hne, Matrix.submatrix_apply, id_eq]
                split_ifs with hlt
                · have hlt' : j.castSucc < i.succ :=
                    Fin.castSucc_lt_succ_iff.2 (Fin.le_def.2 (by omega))
                  rw [Fin.succAbove_of_castSucc_lt i.succ j hlt']
                  rfl
                · have hle' : i.succ ≤ j.castSucc := Fin.le_def.2 (by simp; omega)
                  rw [Fin.succAbove_of_le_castSucc i.succ j hle']
                  rfl
          | double M' i =>
              exact ⟨hA.1.colDouble i, hdbl _ i hA.2⟩
          | shift M' =>
              exact ⟨hA.1.colShift, hasNonnegThreeMinors_submatrix_finRotate_symm hA.2⟩
          | rescale M' i ha =>
              exact ⟨hA.1.colRescale i ha, hasNonnegThreeMinors_updateCol_smul hA.2 i ha⟩
    exact hpres hcons ⟨h1_nn, h1_3⟩

/-! ### Positive-Rescaling Constructibility Without Zero Columns -/

private theorem IsPosRescaleShiftFrom.toIsPosConstructibleFrom {m n : ℕ}
    {M M' : Matrix (Fin m) (Fin n) ℝ} (h : IsPosRescaleShiftFrom M M') :
    IsPosConstructibleFrom M M' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact IsPosConstructibleFrom.refl M
  | head hstep _ ih =>
      cases hstep with
      | shift => exact IsPosConstructibleFrom.step (PosColOpStep.shift _) ih
      | rescale i ha => exact IsPosConstructibleFrom.step (PosColOpStep.rescale _ i ha) ih

private theorem isPosConstructibleFrom_colDelete_of_cone_one {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 3)) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcol1 : M.col ⟨1, by omega⟩ ≠ 0)
    (hcone : ∀ r, M r ⟨1, by omega⟩ =
      a * M r (cycPrev ⟨1, by omega⟩) + b * M r (cycNext ⟨1, by omega⟩)) :
    IsPosConstructibleFrom M (colDelete M ⟨1, by omega⟩) := by
  let D := colDelete M ⟨1, by omega⟩
  let idx1 : Fin (n + 2) := ⟨1, by omega⟩
  let idx1' : Fin (n + 2 + 1) := ⟨1, by omega⟩
  let idx1'' : Fin (n + 2 + 1 + 1) := ⟨1, by omega⟩
  let idx2'' : Fin (n + 2 + 1 + 1) := ⟨2, by omega⟩
  have hprev1 : cycPrev (⟨1, by omega⟩ : Fin (n + 3)) = (0 : Fin (n + 3)) := by
    apply Fin.ext; simp [cycPrev_val]
  have hnext1 : cycNext (⟨1, by omega⟩ : Fin (n + 3)) = (⟨2, by omega⟩ : Fin (n + 3)) := by
    rw [cycNext_eq_add_one]
    apply Fin.ext
    simp [Fin.val_add]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_pos : 0 < b := by
      by_contra hle; have hbz : b = 0 := le_antisymm (not_lt.1 hle) hb
      apply hcol1; ext r; change M r ⟨1, by omega⟩ = 0; rw [hcone r, hbz]; ring
    let D₁ := colDouble D idx1
    let D₂ := colRescale D₁ idx1' b
    have heq : D₂ = M := by
      ext r j
      rcases j with ⟨_ | _ | jv, hjv⟩
      · simp [D₂, D₁, D, idx1, idx1', colRescale_apply, colDouble_apply, colDelete_apply]
      · dsimp only [D₂, D₁, D]
        rw [colRescale_apply, ite_eq_left (Fin.ext rfl),
          colDouble_apply, dite_eq_left le_rfl,
          colDelete_apply,
          Fin.succAbove_of_le_castSucc (⟨1, by omega⟩ : Fin (n + 3))
            (⟨(idx1' : ℕ), by dsimp only [idx1']; omega⟩ : Fin (n + 2))
            (by simp only [Fin.le_def, Fin.val_castSucc]; rfl)]
        have hc := hcone r; rw [hprev1, hnext1] at hc; simpa [idx1] using hc.symm
      · dsimp only [D₂, D₁, D]
        rw [colRescale_apply,
          ite_eq_right (fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [idx1'] at hv; omega),
          colDouble_apply, dite_eq_right (by dsimp only [idx1]; omega),
          colDelete_apply,
          Fin.succAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
        rfl
    conv_lhs => rw [← heq]
    have hstep1 : IsPosConstructibleFrom D₂ D₁ :=
      (PosColOpStep.rescale D₁ idx1' hb_pos).toIsPosConstructibleFrom
    have hstep2 : IsPosConstructibleFrom D₁ D :=
      (PosColOpStep.double D idx1).toIsPosConstructibleFrom
    exact hstep1.trans hstep2
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · let D₁ := colDouble D 0
      let D₂ := colRescale D₁ idx1' a
      have heq : D₂ = M := by
        ext r j
        rcases j with ⟨_ | _ | jv, hjv⟩
        · simp [D₂, D₁, D, idx1', colRescale_apply, colDouble_apply, colDelete_apply]
        · dsimp only [D₂, D₁, D]
          rw [colRescale_apply, ite_eq_left (Fin.ext rfl),
            colDouble_apply, dite_eq_right (by simp only [Fin.val_zero]; dsimp only [idx1']; omega),
            colDelete_apply,
            Fin.succAbove_of_castSucc_lt (⟨1, by omega⟩ : Fin (n + 3))
              (⟨(idx1' : ℕ) - 1, by dsimp only [idx1']; omega⟩ : Fin (n + 2))
              (by simp only [Fin.lt_def, Fin.val_castSucc]; dsimp only [idx1']; omega)]
          have hc := hcone r; rw [hprev1, hnext1] at hc; simpa [idx1'] using hc.symm
        · dsimp only [D₂, D₁, D]
          rw [colRescale_apply,
            ite_eq_right (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [idx1'] at hv; omega),
            colDouble_apply, dite_eq_right (by simp only [Fin.val_zero]; omega),
            colDelete_apply,
            Fin.succAbove_of_le_castSucc _ _
              (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
          rfl
      conv_lhs => rw [← heq]
      have hstep1 : IsPosConstructibleFrom D₂ D₁ :=
        (PosColOpStep.rescale D₁ idx1' ha_pos).toIsPosConstructibleFrom
      have hstep2 : IsPosConstructibleFrom D₁ D :=
        (PosColOpStep.double D 0).toIsPosConstructibleFrom
      exact hstep1.trans hstep2
    · let D₁ := colDouble D idx1
      let D₂ := colDouble D₁ 0
      let D₃ := colRescale D₂ idx1'' a
      let D₄ := colRescale D₃ idx2'' b
      let D₅ := colJoin D₄ idx1'
      have heq : D₅ = M := by
        ext r j
        rcases j with ⟨_ | _ | jv, hjv⟩
        · simp [D₅, D₄, D₃, D₂, D₁, D, idx1, idx1', idx1'', idx2'', colJoin_apply,
            colRescale_apply, colDouble_apply, colDelete_apply]
        · dsimp only [D₅, D₄, D₃, D₂, D₁, D]
          rw [colJoin_apply, ite_eq_right (by dsimp only [idx1']; omega),
            ite_eq_left rfl,
            colRescale_apply,
            ite_eq_right (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [idx1', idx2''] at hv; omega),
            colRescale_apply,
            ite_eq_left (Fin.ext rfl),
            colDouble_apply,
            dite_eq_right (by simp only [Fin.val_zero]; dsimp only [idx1'']; omega),
            colDouble_apply, dite_eq_left (by dsimp only [idx1', idx1'']; omega),
            colDelete_apply,
            Fin.succAbove_of_castSucc_lt _ _
              (by simp only [Fin.lt_def, Fin.val_castSucc]; dsimp only [idx1'']; omega),
            colRescale_apply,
            ite_eq_left (Fin.ext (by dsimp only [idx1', idx2''])),
            colRescale_apply,
            ite_eq_right (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [idx1'', idx2''] at hv; omega),
            colDouble_apply,
            dite_eq_right (by simp only [Fin.val_zero]; dsimp only [idx2'']; omega),
            colDouble_apply, dite_eq_left (by dsimp only [idx1, idx2'']; omega),
            colDelete_apply,
            Fin.succAbove_of_le_castSucc _ _
              (by simp only [Fin.le_def, Fin.val_castSucc]; dsimp only [idx2'']; omega)]
          have hc := hcone r
          rw [hprev1, hnext1] at hc
          have hidx0 :
              (⟨(idx1'' : ℕ) - 1, by dsimp only [idx1'']; omega⟩ : Fin (n + 2)).castSucc = 0 :=
            Fin.ext (by dsimp only [idx1'']; simp)
          have hidx2 : (⟨(idx2'' : ℕ) - 1, by omega⟩ : Fin (n + 2)).succ = ⟨2, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; dsimp only [idx2''])
          rw [hidx0, hidx2]
          linarith
        · dsimp only [D₅]
          rw [colJoin_apply, ite_eq_right (by dsimp only [idx1']; omega),
            ite_eq_right (by dsimp only [idx1']; omega)]
          dsimp only [D₄]
          rw [colRescale_apply,
            ite_eq_right (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [idx2''] at hv; omega)]
          dsimp only [D₃]
          rw [colRescale_apply,
            ite_eq_right (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [idx1''] at hv; omega)]
          dsimp only [D₂]
          rw [colDouble_apply, dite_eq_right (by simp only [Fin.val_zero]; omega)]
          dsimp only [D₁]
          rw [colDouble_apply, dite_eq_right (by dsimp only [idx1]; omega)]
          dsimp only [D]
          rw [colDelete_apply]
          rw [Fin.succAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
          rfl
      conv_lhs => rw [← heq]
      have hstep1 : IsPosConstructibleFrom D₅ D₄ :=
        (PosColOpStep.join D₄ idx1').toIsPosConstructibleFrom
      have hstep2 : IsPosConstructibleFrom D₄ D₃ :=
        (PosColOpStep.rescale D₃ idx2'' hb_pos).toIsPosConstructibleFrom
      have hstep3 : IsPosConstructibleFrom D₃ D₂ :=
        (PosColOpStep.rescale D₂ idx1'' ha_pos).toIsPosConstructibleFrom
      have hstep4 : IsPosConstructibleFrom D₂ D₁ :=
        (PosColOpStep.double D₁ 0).toIsPosConstructibleFrom
      have hstep5 : IsPosConstructibleFrom D₁ D :=
        (PosColOpStep.double D idx1).toIsPosConstructibleFrom
      exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

private theorem isPosRescaleShiftFrom_colDelete_colShift_iterate {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) (k : ℕ) :
    IsPosRescaleShiftFrom (colDelete (colShift^[k] M) (i + Fin.ofNat (n + 2) k))
      (colDelete M i) := by
  induction k generalizing M i with
  | zero =>
      have h0 : i + Fin.ofNat (n + 2) 0 = i := by apply Fin.ext; simp [Fin.ofNat]
      simp only [Function.iterate_zero, id_eq, h0]
      exact Relation.ReflTransGen.refl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk : i + Fin.ofNat (n + 2) (k + 1) = cycNext (i + Fin.ofNat (n + 2) k) := by
        rw [cycNext_eq_add_one]
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_assoc]
      rw [hk]
      have hih := ih M i
      generalize colShift^[k] M = M', i + Fin.ofNat (n + 2) k = j at hih ⊢
      rcases Fin.eq_or_lt_of_le j.le_last with rfl | hj
      · have h0 : cycNext (Fin.last (n + 1)) = 0 := by apply Fin.ext; simp
        rw [h0, colDelete_colShift_zero]; exact hih
      · obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last hj.ne
        rw [cycNext_castSucc, colDelete_colShift_succ]
        exact (PosRescaleShiftStep.shift _).toIsPosRescaleShiftFrom.trans hih

private lemma finRotate_symm_iterate_apply {n : ℕ} (k : ℕ) (j : Fin (n + 1)) :
    (finRotate (n + 1)).symm^[k] j = j - Fin.ofNat (n + 1) k := by
  induction k generalizing j with
  | zero =>
      have h0 : Fin.ofNat (n + 1) 0 = 0 := Fin.ext rfl
      rw [Function.iterate_zero, id_eq, h0, sub_zero]
  | succ k ih =>
      have h1 : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [Function.iterate_succ_apply, finRotate_symm_apply, ih, h1]
      abel

/-- Reconstruct a matrix via strictly positive column operations (`IsPosConstructibleFrom`) after
deleting a nonzero column lying in the nonnegative cone of its two cyclic neighbors. -/
private theorem isPosConstructibleFrom_colDelete_of_cone {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 3)) ℝ) (i : Fin (n + 3)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoli : M.col i ≠ 0)
    (hcone : ∀ r, M r i = a * M r (cycPrev i) + b * M r (cycNext i)) :
    IsPosConstructibleFrom M (colDelete M i) := by
  let i₀ : Fin (n + 3) := ⟨1, by omega⟩
  let k : ℕ := (i₀ - i).val
  have hk : Fin.ofNat (n + 3) k = i₀ - i := Fin.ext (Nat.mod_eq_of_lt (i₀ - i).isLt)
  have hik : i + Fin.ofNat (n + 3) k = i₀ := by rw [hk, add_sub_cancel]
  let M' := colShift^[k] M
  have h0 : i₀ - Fin.ofNat (n + 3) k = i := by rw [← hik, add_sub_cancel_right]
  have hcone' : ∀ r, M' r i₀ = a * M' r (cycPrev i₀) + b * M' r (cycNext i₀) := by
    intro r
    dsimp [M']
    simp only [colShift_iterate_apply, finRotate_symm_iterate_apply, cycPrev_eq_sub_one,
      cycNext_eq_add_one]
    have hm1 : i₀ - 1 - Fin.ofNat (n + 3) k = cycPrev i := by
      rw [cycPrev_eq_sub_one, ← h0]; abel
    have hp1 : i₀ + 1 - Fin.ofNat (n + 3) k = cycNext i := by
      rw [cycNext_eq_add_one, ← h0]; abel
    rw [h0, hm1, hp1]
    exact hcone r
  have hcoli' : M'.col i₀ ≠ 0 := by
    intro hzero; apply hcoli; ext r
    have hr := congrFun hzero r
    dsimp [M'] at hr
    rw [colShift_iterate_apply, finRotate_symm_iterate_apply, h0] at hr
    exact hr
  have hbase := isPosConstructibleFrom_colDelete_of_cone_one M' ha hb hcoli' hcone'
  have hs1 : IsPosRescaleShiftFrom M' M := isPosRescaleShiftFrom_colShift_iterate k M
  have hs2 : IsPosRescaleShiftFrom (colDelete M' i₀) (colDelete M i) := by
    dsimp only [M']
    rw [← hik]
    exact isPosRescaleShiftFrom_colDelete_colShift_iterate M i k
  exact hs1.symm.toIsPosConstructibleFrom.trans (hbase.trans hs2.toIsPosConstructibleFrom)

private theorem isPosConstructibleFrom_one_fin2 {n : ℕ} :
    ∀ (M : Matrix (Fin 2) (Fin n) ℝ),
      IsNonnegMatrix M → (∀ j : Fin n, M.col j ≠ 0) → M.rank = 2 → cvar M = 2 →
      IsPosConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hbase_2x2 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsNonnegMatrix A → A.rank = 2 →
      IsPosConstructibleFrom A (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro A hA hArk
    have hdet_ne : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
      intro hdet0
      have hdetA : A.det = 0 := by rw [Matrix.det_fin_two]; exact hdet0
      have hlt : A.rank < 2 := by
        by_contra hge
        obtain ⟨r0, c0, hne⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 (not_lt.1 hge)
        let σ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective r0 ((Fintype.bijective_iff_injective_and_card r0).2 ⟨r0.injective, rfl⟩)
        let τ : Equiv.Perm (Fin 2) :=
          Equiv.ofBijective c0 ((Fintype.bijective_iff_injective_and_card c0).2 ⟨c0.injective, rfl⟩)
        have hm : A.submatrix r0 c0 = (A.submatrix id τ).submatrix σ id := by
          ext x y; simp [σ, τ]
        rw [hm, Matrix.det_permute, Matrix.det_permute', hdetA] at hne; simp at hne
      omega
    have hdiag_or_anti : (0 < A 0 0 ∧ 0 < A 1 1) ∨ (0 < A 0 1 ∧ 0 < A 1 0) := by
      have h00 := hA 0 0; have h01 := hA 0 1; have h10 := hA 1 0; have h11 := hA 1 1
      by_cases hp00 : 0 < A 0 0
      · by_cases hp11 : 0 < A 1 1
        · exact Or.inl ⟨hp00, hp11⟩
        · have h11z : A 1 1 = 0 := le_antisymm (not_lt.1 hp11) h11
          rw [h11z, mul_zero, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hdet_ne
          exact Or.inr ⟨lt_of_le_of_ne h01 hdet_ne.1.symm, lt_of_le_of_ne h10 hdet_ne.2.symm⟩
      · have h00z : A 0 0 = 0 := le_antisymm (not_lt.1 hp00) h00
        rw [h00z, zero_mul, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hdet_ne
        exact Or.inr ⟨lt_of_le_of_ne h01 hdet_ne.1.symm, lt_of_le_of_ne h10 hdet_ne.2.symm⟩
    have hdiag_case : ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
        IsNonnegMatrix B → 0 < B 0 0 → 0 < B 1 1 →
        IsPosConstructibleFrom B (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro B hB hb00 hb11
      by_cases hb01 : 0 < B 0 1
      · by_cases hb10 : 0 < B 1 0
        · let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
          let M₁ := colDouble I₂ 0
          let M₂ := colDouble M₁ 2
          let M₃ := colShift M₂
          let M₄ := colRescale M₃ 0 (B 1 0)
          let M₅ := colRescale M₄ 1 (B 0 0)
          let M₆ := colRescale M₅ 2 (B 0 1)
          let M₇ := colRescale M₆ 3 (B 1 1)
          let M₈ := colJoin M₇ 0
          let M₉ := colJoin M₈ 1
          have heq : M₉ = B := by
            ext r j; fin_cases r <;> fin_cases j <;>
              simp [M₉, M₈, M₇, M₆, M₅, M₄, M₃, M₂, M₁, I₂, Matrix.one_apply, Fin.ext_iff,
                colJoin_apply, colRescale_apply, colShift_apply, colDouble_apply,
                show (finRotate 4).symm 0 = 3 by decide,
                show (finRotate 4).symm 1 = 0 by decide,
                show (finRotate 4).symm 2 = 1 by decide,
                show (finRotate 4).symm 3 = 2 by decide]
          rw [← heq]
          exact (PosColOpStep.join M₈ 1).toIsPosConstructibleFrom.trans
            ((PosColOpStep.join M₇ 0).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₆ 3 hb11).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₅ 2 hb01).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₄ 1 hb00).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₃ 0 hb10).toIsPosConstructibleFrom.trans
            ((PosColOpStep.shift M₂).toIsPosConstructibleFrom.trans
            ((PosColOpStep.double M₁ 2).toIsPosConstructibleFrom.trans
              (PosColOpStep.double I₂ 0).toIsPosConstructibleFrom)))))))
        · have hb10z : B 1 0 = 0 := le_antisymm (not_lt.1 hb10) (hB 1 0)
          let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
          let M₁ := colDouble I₂ 0
          let M₂ := colRescale M₁ 0 (B 0 0)
          let M₃ := colRescale M₂ 1 (B 0 1)
          let M₄ := colRescale M₃ 2 (B 1 1)
          let M₅ := colJoin M₄ 1
          have heq : M₅ = B := by
            ext r j; fin_cases r <;> fin_cases j <;>
              simp [M₅, M₄, M₃, M₂, M₁, I₂, hb10z, Matrix.one_apply, Fin.ext_iff,
                colJoin_apply, colRescale_apply, colDouble_apply]
          rw [← heq]
          exact (PosColOpStep.join M₄ 1).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₃ 2 hb11).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₂ 1 hb01).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₁ 0 hb00).toIsPosConstructibleFrom.trans
              (PosColOpStep.double I₂ 0).toIsPosConstructibleFrom)))
      · have hb01z : B 0 1 = 0 := le_antisymm (not_lt.1 hb01) (hB 0 1)
        by_cases hb10 : 0 < B 1 0
        · let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
          let M₁ := colDouble I₂ 1
          let M₂ := colRescale M₁ 0 (B 0 0)
          let M₃ := colRescale M₂ 1 (B 1 0)
          let M₄ := colRescale M₃ 2 (B 1 1)
          let M₅ := colJoin M₄ 0
          have heq : M₅ = B := by
            ext r j; fin_cases r <;> fin_cases j <;>
              simp [M₅, M₄, M₃, M₂, M₁, I₂, hb01z, Matrix.one_apply, Fin.ext_iff,
                colJoin_apply, colRescale_apply, colDouble_apply]
          rw [← heq]
          exact (PosColOpStep.join M₄ 0).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₃ 2 hb11).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₂ 1 hb10).toIsPosConstructibleFrom.trans
            ((PosColOpStep.rescale M₁ 0 hb00).toIsPosConstructibleFrom.trans
              (PosColOpStep.double I₂ 1).toIsPosConstructibleFrom)))
        · have hb10z : B 1 0 = 0 := le_antisymm (not_lt.1 hb10) (hB 1 0)
          let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
          let M₁ := colRescale I₂ 0 (B 0 0)
          let M₂ := colRescale M₁ 1 (B 1 1)
          have heq : M₂ = B := by
            ext r j; fin_cases r <;> fin_cases j <;>
              simp [M₂, M₁, I₂, hb01z, hb10z, colRescale_apply]
          rw [← heq]
          exact (PosColOpStep.rescale M₁ 1 hb11).toIsPosConstructibleFrom.trans
            (PosColOpStep.rescale I₂ 0 hb00).toIsPosConstructibleFrom
    rcases hdiag_or_anti with ⟨hp00, hp11⟩ | ⟨hp01, hp10⟩
    · exact hdiag_case A hA hp00 hp11
    · have hsh : colShift A = !![A 0 1, A 0 0; A 1 1, A 1 0] := by
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [colShift_apply, show (finRotate 2).symm 0 = 1 by decide,
            show (finRotate 2).symm 1 = 0 by decide]
      have hsh_cons := hdiag_case (colShift A) hA.colShift
        (by rw [hsh]; simpa using hp01) (by rw [hsh]; simpa using hp10)
      have hsh_back : colShift (colShift A) = A := by
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [colShift_apply, show (finRotate 2).symm 0 = 1 by decide,
            show (finRotate 2).symm 1 = 0 by decide]
      rw [← hsh_back]
      exact (PosColOpStep.shift (colShift A)).toIsPosConstructibleFrom.trans hsh_cons
  induction n with
  | zero =>
      intro M _ _ hrank _
      have hle := M.rank_le_card_width
      simp [hrank] at hle
  | succ m ih =>
      rcases m with _ | _ | k
      · intro M _ _ hrank _
        have hle := M.rank_le_card_width
        simp [hrank] at hle
      · intro M hM _ hrank _
        exact hbase_2x2 M hM hrank
      · intro M hM hnz hrank hcvar
        by_cases hmono_ex : ∃ i : Fin (k + 3),
            (colArg (M.col (cycPrev i)) ≤ colArg (M.col i) ∧
              colArg (M.col i) ≤ colArg (M.col (cycNext i))) ∨
            (colArg (M.col (cycNext i)) ≤ colArg (M.col i) ∧
              colArg (M.col i) ≤ colArg (M.col (cycPrev i)))
        · obtain ⟨i, hmono⟩ := hmono_ex
          obtain ⟨⟨a, ha, b, hb, hcomb⟩, _, hc_del⟩ := lem_2xm_reduction M hM hnz i hmono
          have hdel_step := isPosConstructibleFrom_colDelete_of_cone M i ha hb (hnz i) hcomb
          have hM_del : IsNonnegMatrix (colDelete M i) := fun r j ↦ hM r _
          have hnz_del : ∀ j : Fin (k + 2), (colDelete M i).col j ≠ 0 := fun j hcol ↦
            hnz (i.succAbove j)
              (by ext r; simpa [colDelete_apply, Matrix.col_apply] using congrFun hcol r)
          have hprev_ne : cycPrev i ≠ i := by
            intro h; have hv := congrArg Fin.val h; rw [cycPrev_val] at hv
            split_ifs at hv with hi0
            · subst hi0; simp at hv
            · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0); omega
          have hnext_ne : cycNext i ≠ i := by
            intro h; have hv := congrArg Fin.val h; rw [cycNext_val] at hv
            split_ifs at hv with hlast
            · rw [hlast, Fin.val_last] at hv; omega
            · omega
          have hspan : M.col i ∈ Submodule.span ℝ (Set.range (colDelete M i).col) := by
            obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hprev_ne
            obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hnext_ne
            have hcol_eq : M.col i = a • (colDelete M i).col j₁ + b • (colDelete M i).col j₂ := by
              ext r; simp [colDelete_apply, hj₁, hj₂, hcomb r]
            rw [hcol_eq]
            exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨j₁, rfl⟩))
              (Submodule.smul_mem _ b (Submodule.subset_span ⟨j₂, rfl⟩))
          have hrk_del : (colDelete M i).rank = 2 := by
            change (M.submatrix id i.succAbove).rank = 2
            rw [rank_submatrix_succAbove_of_col_mem_span M i hspan, hrank]
          exact hdel_step.trans (ih (colDelete M i) hM_del hnz_del hrk_del (hc_del ▸ hcvar))
        · push Not at hmono_ex
          have halt :
              ∀ i : Fin (k + 3), cyclicMinor M i * cyclicMinor M (finRotate (k + 3) i) < 0 := by
            intro i
            let j := finRotate (k + 3) i
            have hprev_j : cycPrev j = i := (finRotate (k + 3)).symm_apply_apply i
            obtain ⟨h1, h2⟩ := hmono_ex j
            rw [hprev_j] at h1 h2
            rcases lt_or_ge (colArg (M.col i)) (colArg (M.col j)) with hij | hji
            · have hjn : colArg (M.col (cycNext j)) < colArg (M.col j) := by
                by_contra hle; exact (h1 hij.le).not_ge (not_lt.mp hle)
              have hd1 : 0 < det2 (M.col i) (M.col j) :=
                (colArg_lt_iff_det2_pos (hM 0 i) (hM 1 i) (hnz i) (hM 0 j) (hM 1 j) (hnz j)).mp hij
              have hd2 : 0 < det2 (M.col (cycNext j)) (M.col j) :=
                (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 j) (hM 1 j) (hnz j)).mp hjn
              rw [cyclicMinor_eq_det2, cyclicMinor_eq_det2]
              change det2 (M.col i) (M.col j) * det2 (M.col j) (M.col (cycNext j)) < 0
              rw [det2_swap (M.col j) (M.col (cycNext j))]
              exact mul_neg_of_pos_of_neg hd1 (neg_lt_zero.mpr hd2)
            · have hij_gt : colArg (M.col j) < colArg (M.col i) := by
                refine lt_of_le_of_ne hji fun heq ↦ ?_
                rcases le_total (colArg (M.col j)) (colArg (M.col (cycNext j))) with hle | hge
                · exact (h1 (Eq.symm heq).le).not_ge hle
                · exact (h2 hge).not_ge (Eq.le heq)
              have hjn : colArg (M.col j) < colArg (M.col (cycNext j)) := by
                by_contra hle; exact (h2 (not_lt.mp hle)).not_ge hij_gt.le
              have hd1 : 0 < det2 (M.col j) (M.col i) :=
                (colArg_lt_iff_det2_pos (hM 0 j) (hM 1 j) (hnz j)
                  (hM 0 i) (hM 1 i) (hnz i)).mp hij_gt
              have hd2 : 0 < det2 (M.col j) (M.col (cycNext j)) :=
                (colArg_lt_iff_det2_pos (hM 0 j) (hM 1 j) (hnz j) (hM 0 _) (hM 1 _) (hnz _)).mp hjn
              rw [cyclicMinor_eq_det2, cyclicMinor_eq_det2]
              change det2 (M.col i) (M.col j) * det2 (M.col j) (M.col (cycNext j)) < 0
              rw [det2_swap (M.col i) (M.col j)]
              exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd1) hd2
          have hcard := cvar_eq_col_card_of_alternating M halt
          omega

/-- Every nonnegative `2 × n` matrix of rank `2` with no zero columns and `cvar M = 2` is
constructible from `I₂` using strictly positive rescalings (`IsPosConstructibleFrom`). -/
theorem isPosConstructibleFrom_one_of_rank_two {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin n, M.col j ≠ 0) (hrank : M.rank = 2)
    (hcvar : cvar M = 2) :
    IsPosConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  isPosConstructibleFrom_one_fin2 M hM hnz hrank hcvar

private theorem isPosConstructibleFrom_one_fin3_monomial (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsNonnegMatrix M) (hdet : 0 < M.det) (hone : ∀ r, ∃! c, M r c ≠ 0)
    (hcol : ∀ c, ∃! r, M r c ≠ 0) :
    IsPosConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have huniq : ∀ {r c₀ c₁ : Fin 3}, M r c₀ ≠ 0 → c₁ ≠ c₀ → M r c₁ = 0 := fun h0 hne ↦ by
    obtain ⟨_, _, hu⟩ := hone _; exact by_contradiction fun h ↦ hne ((hu _ h).trans (hu _ h0).symm)
  have hpos_of_ne : ∀ {r c}, M r c ≠ 0 → 0 < M r c := fun {r c} h ↦ lt_of_le_of_ne (hM r c) h.symm
  have hdet_le : ∀ {r₀ c₀ r₁ c₁ r₂ c₂ : Fin 3},
      M r₀ c₀ = 0 → M r₁ c₁ = 0 → M r₂ c₂ = 0 →
      ((r₀ = 0 ∧ c₀ = 0 ∧ r₁ = 2 ∧ c₁ = 1 ∧ r₂ = 1 ∧ c₂ = 2) ∨
       (r₀ = 1 ∧ c₀ = 0 ∧ r₁ = 0 ∧ c₁ = 1 ∧ r₂ = 2 ∧ c₂ = 2) ∨
       (r₀ = 2 ∧ c₀ = 0 ∧ r₁ = 1 ∧ c₁ = 1 ∧ r₂ = 0 ∧ c₂ = 2)) → M.det ≤ 0 := by
    intro r₀ c₀ r₁ c₁ r₂ c₂ hz0 hz1 hz2 hcfg
    have hd := Matrix.det_fin_three M
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
      have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
      linarith
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
      have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
      linarith
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
      have h2 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
      linarith
  obtain ⟨r₀, hr₀, _⟩ := hcol 0; obtain ⟨r₁, hr₁, _⟩ := hcol 1; obtain ⟨r₂, hr₂, _⟩ := hcol 2
  have h01 : r₀ ≠ r₁ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hone r₀
    exact absurd ((hu 0 hr₀).trans (hu 1 hr₁).symm) (by decide)
  have h02 : r₀ ≠ r₂ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hone r₀
    exact absurd ((hu 0 hr₀).trans (hu 2 hr₂).symm) (by decide)
  have h12 : r₁ ≠ r₂ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hone r₁
    exact absurd ((hu 1 hr₁).trans (hu 2 hr₂).symm) (by decide)
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂
  all_goals try contradiction
  · have hz01 : M 0 1 = 0 := huniq hr₀ (by decide)
    have hz02 : M 0 2 = 0 := huniq hr₀ (by decide)
    have hz10 : M 1 0 = 0 := huniq hr₁ (by decide)
    have hz12 : M 1 2 = 0 := huniq hr₁ (by decide)
    have hz20 : M 2 0 = 0 := huniq hr₂ (by decide)
    have hz21 : M 2 1 = 0 := huniq hr₂ (by decide)
    have hM' :
        colRescale (colRescale (colRescale (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (M 0 0)) 1 (M 1 1))
          2 (M 2 2) = M := by
      ext r j
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [colRescale_apply, Fin.ext_iff, hz01, hz02, hz10, hz12, hz20, hz21]
    rw [← hM']
    exact (PosColOpStep.rescale _ 2 (hpos_of_ne hr₂)).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ 1 (hpos_of_ne hr₁)).toIsPosConstructibleFrom.trans
        (PosColOpStep.rescale _ 0 (hpos_of_ne hr₀)).toIsPosConstructibleFrom)
  · exfalso
    have := hdet_le (huniq hr₂ (c₁ := 0) (by decide)) (huniq hr₀ (c₁ := 1) (by decide))
      (huniq hr₁ (c₁ := 2) (by decide)) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
    linarith
  · exfalso
    have := hdet_le (huniq hr₁ (c₁ := 0) (by decide)) (huniq hr₂ (c₁ := 1) (by decide))
      (huniq hr₀ (c₁ := 2) (by decide)) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    linarith
  · have hz11 : M 1 1 = 0 := huniq hr₀ (by decide)
    have hz12 : M 1 2 = 0 := huniq hr₀ (by decide)
    have hz20 : M 2 0 = 0 := huniq hr₁ (by decide)
    have hz22 : M 2 2 = 0 := huniq hr₁ (by decide)
    have hz00 : M 0 0 = 0 := huniq hr₂ (by decide)
    have hz01 : M 0 1 = 0 := huniq hr₂ (by decide)
    let B := colShift^[2] (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hsh : ∀ r, B r 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 1 ∧
        B r 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 2 ∧
        B r 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 0 := by
      intro r; simp only [B, colShift_iterate_apply]; refine ⟨?_, ?_, ?_⟩ <;> congr 1
    have hM' : colRescale (colRescale (colRescale B 0 (M 1 0)) 1 (M 2 1)) 2 (M 0 2) = M := by
      ext r j
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [colRescale_apply, (hsh _).1, (hsh _).2.1, (hsh _).2.2, Fin.ext_iff,
          hz11, hz12, hz20, hz22, hz00, hz01]
    rw [← hM']
    exact (PosColOpStep.rescale _ 2 (hpos_of_ne hr₂)).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ 1 (hpos_of_ne hr₁)).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ 0 (hpos_of_ne hr₀)).toIsPosConstructibleFrom.trans
        (isPosRescaleShiftFrom_colShift_iterate 2 _).toIsPosConstructibleFrom))
  · have hz21 : M 2 1 = 0 := huniq hr₀ (by decide)
    have hz22 : M 2 2 = 0 := huniq hr₀ (by decide)
    have hz00 : M 0 0 = 0 := huniq hr₁ (by decide)
    have hz02 : M 0 2 = 0 := huniq hr₁ (by decide)
    have hz10 : M 1 0 = 0 := huniq hr₂ (by decide)
    have hz11 : M 1 1 = 0 := huniq hr₂ (by decide)
    let B := colShift (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hsh : ∀ r, B r 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 2 ∧
        B r 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 0 ∧
        B r 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) r 1 := by
      intro r; simp only [B, colShift_apply]; refine ⟨?_, ?_, ?_⟩ <;> congr 1
    have hM' : colRescale (colRescale (colRescale B 0 (M 2 0)) 1 (M 0 1)) 2 (M 1 2) = M := by
      ext r j
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [colRescale_apply, (hsh _).1, (hsh _).2.1, (hsh _).2.2, Fin.ext_iff,
          hz21, hz22, hz00, hz02, hz10, hz11]
    rw [← hM']
    exact (PosColOpStep.rescale _ 2 (hpos_of_ne hr₂)).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ 1 (hpos_of_ne hr₁)).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ 0 (hpos_of_ne hr₀)).toIsPosConstructibleFrom.trans
        (PosColOpStep.shift _).toIsPosConstructibleFrom))
  · exfalso
    have := hdet_le (huniq hr₂ (c₁ := 0) (by decide)) (huniq hr₀ (c₁ := 1) (by decide))
      (huniq hr₁ (c₁ := 2) (by decide)) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    linarith

private theorem isPosConstructibleFrom_one_fin3_single_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsNonnegMatrix M) (hdet : 0 < M.det) (hzero_row : ∀ r, ∃! c, M r c = 0)
    (hzero_col : ∀ c, ∃! r, M r c = 0) :
    IsPosConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hdiag_helper : ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
      IsNonnegMatrix B → B 0 0 = 0 → B 1 1 = 0 → B 2 2 = 0 →
      (∀ r c, r ≠ c → B r c ≠ 0) →
      IsPosConstructibleFrom B (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro B hB bz0 bz1 bz2 hoff
    have hp : ∀ {r c}, r ≠ c → 0 < B r c := fun {r c} h ↦ lt_of_le_of_ne (hB r c) (hoff r c h).symm
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let A₁ := colDouble A₀ 2
    let A₂ := colDouble A₁ 1
    let A₃ := colDouble A₂ 0
    let A₄ := colShift^[3] A₃
    let A₅ := colRescale A₄ 0 (B 1 0)
    let A₆ := colRescale A₅ 1 (B 2 0)
    let A₇ := colRescale A₆ 2 (B 2 1)
    let A₈ := colRescale A₇ 3 (B 0 1)
    let A₉ := colRescale A₈ 4 (B 0 2)
    let A₁₀ := colRescale A₉ 5 (B 1 2)
    let A₁₁ := colJoin A₁₀ 0
    let A₁₂ := colJoin A₁₁ 1
    let A₁₃ := colJoin A₁₂ 2
    have hsh : ∀ r, A₄ r 0 = A₃ r 3 ∧ A₄ r 1 = A₃ r 4 ∧ A₄ r 2 = A₃ r 5 ∧
        A₄ r 3 = A₃ r 0 ∧ A₄ r 4 = A₃ r 1 ∧ A₄ r 5 = A₃ r 2 := by
      intro r; simp only [A₄, colShift_iterate_apply]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1
    have hA₁₃ : A₁₃ = B := by
      ext r j
      fin_cases r <;> fin_cases j <;> dsimp only [] <;>
        simp [A₁₃, A₁₂, A₁₁, A₁₀, A₉, A₈, A₇, A₆, A₅, colJoin_apply, colRescale_apply,
          (hsh _).1, (hsh _).2.1, (hsh _).2.2.1, (hsh _).2.2.2.1, (hsh _).2.2.2.2.1,
          (hsh _).2.2.2.2.2, A₃, A₂, A₁, A₀, colDouble_apply, Matrix.one_apply, Fin.ext_iff,
          bz0, bz1, bz2]
    rw [← hA₁₃]
    exact (PosColOpStep.join A₁₂ 2).toIsPosConstructibleFrom.trans
      ((PosColOpStep.join A₁₁ 1).toIsPosConstructibleFrom.trans
      ((PosColOpStep.join A₁₀ 0).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₉ 5 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₈ 4 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₇ 3 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₆ 2 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₅ 1 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale A₄ 0 (hp (by decide))).toIsPosConstructibleFrom.trans
      ((isPosRescaleShiftFrom_colShift_iterate 3 A₃).toIsPosConstructibleFrom.trans
      ((PosColOpStep.double A₂ 0).toIsPosConstructibleFrom.trans
      ((PosColOpStep.double A₁ 1).toIsPosConstructibleFrom.trans
        (PosColOpStep.double A₀ 2).toIsPosConstructibleFrom)))))))))))
  have huniq_z : ∀ {r c₀ c₁ : Fin 3}, M r c₀ = 0 → c₁ ≠ c₀ → M r c₁ ≠ 0 :=
    fun {r c₀ c₁} h0 hne hz ↦ by
      obtain ⟨_, _, hu⟩ := hzero_row r; exact hne ((hu c₁ hz).trans (hu c₀ h0).symm)
  obtain ⟨r₀, hr₀, _⟩ := hzero_col 0
  obtain ⟨r₁, hr₁, _⟩ := hzero_col 1
  obtain ⟨r₂, hr₂, _⟩ := hzero_col 2
  have h01 : r₀ ≠ r₁ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hzero_row r₀
    exact absurd ((hu 0 hr₀).trans (hu 1 hr₁).symm) (by decide)
  have h02 : r₀ ≠ r₂ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hzero_row r₀
    exact absurd ((hu 0 hr₀).trans (hu 2 hr₂).symm) (by decide)
  have h12 : r₁ ≠ r₂ := fun h ↦ by
    subst h; obtain ⟨_, _, hu⟩ := hzero_row r₁
    exact absurd ((hu 1 hr₁).trans (hu 2 hr₂).symm) (by decide)
  have hdet_le : ∀ {r₀ c₀ r₁ c₁ r₂ c₂ : Fin 3},
      M r₀ c₀ = 0 → M r₁ c₁ = 0 → M r₂ c₂ = 0 →
      ((r₀ = 0 ∧ c₀ = 0 ∧ r₁ = 2 ∧ c₁ = 1 ∧ r₂ = 1 ∧ c₂ = 2) ∨
       (r₀ = 1 ∧ c₀ = 0 ∧ r₁ = 0 ∧ c₁ = 1 ∧ r₂ = 2 ∧ c₂ = 2) ∨
       (r₀ = 2 ∧ c₀ = 0 ∧ r₁ = 1 ∧ c₁ = 1 ∧ r₂ = 0 ∧ c₂ = 2)) → M.det ≤ 0 := by
    intro r₀ c₀ r₁ c₁ r₂ c₂ hz0 hz1 hz2 hcfg
    have hd := Matrix.det_fin_three M
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
      have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
      linarith
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
      have h2 : 0 ≤ M 0 2 * M 1 1 * M 2 0 := mul_nonneg (mul_nonneg (hM 0 2) (hM 1 1)) (hM 2 0)
      linarith
    · rw [hd, hz0, hz1, hz2]
      have h1 : 0 ≤ M 0 0 * M 1 2 * M 2 1 := mul_nonneg (mul_nonneg (hM 0 0) (hM 1 2)) (hM 2 1)
      have h2 : 0 ≤ M 0 1 * M 1 0 * M 2 2 := mul_nonneg (mul_nonneg (hM 0 1) (hM 1 0)) (hM 2 2)
      linarith
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂
  all_goals try contradiction
  · have hn01 : M 0 1 ≠ 0 := huniq_z hr₀ (by decide)
    have hn02 : M 0 2 ≠ 0 := huniq_z hr₀ (by decide)
    have hn10 : M 1 0 ≠ 0 := huniq_z hr₁ (by decide)
    have hn12 : M 1 2 ≠ 0 := huniq_z hr₁ (by decide)
    have hn20 : M 2 0 ≠ 0 := huniq_z hr₂ (by decide)
    have hn21 : M 2 1 ≠ 0 := huniq_z hr₂ (by decide)
    refine hdiag_helper M hM hr₀ hr₁ hr₂ fun r c hrc ↦ ?_
    fin_cases r <;> fin_cases c <;>
      first
      | exact absurd rfl hrc
      | exact hn01 | exact hn02 | exact hn10 | exact hn12 | exact hn20 | exact hn21
  · exfalso; have := hdet_le hr₀ hr₁ hr₂ (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩); linarith
  · exfalso; have := hdet_le hr₀ hr₁ hr₂ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)); linarith
  · have hn11 : M 1 1 ≠ 0 := huniq_z hr₀ (by decide)
    have hn12 : M 1 2 ≠ 0 := huniq_z hr₀ (by decide)
    have hn20 : M 2 0 ≠ 0 := huniq_z hr₁ (by decide)
    have hn22 : M 2 2 ≠ 0 := huniq_z hr₁ (by decide)
    have hn00 : M 0 0 ≠ 0 := huniq_z hr₂ (by decide)
    have hn01 : M 0 1 ≠ 0 := huniq_z hr₂ (by decide)
    let M' := colShift M
    have hdiag := hdiag_helper M' hM.colShift
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 0 = 2)]; exact hr₂)
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 1 = 0)]; exact hr₀)
      (by simp only [M', colShift_apply, (by decide : (finRotate 3).symm 2 = 1)]; exact hr₁)
      (fun r c hrc ↦ by
        simp only [M', colShift_apply]
        fin_cases r <;> fin_cases c <;>
          first
          | exact absurd rfl hrc
          | exact hn00 | exact hn01 | exact hn11 | exact hn12 | exact hn20 | exact hn22)
    exact (PosRescaleShiftStep.shift M).toIsPosRescaleShiftFrom.symm.toIsPosConstructibleFrom.trans
      hdiag
  · have hn21 : M 2 1 ≠ 0 := huniq_z hr₀ (by decide)
    have hn22 : M 2 2 ≠ 0 := huniq_z hr₀ (by decide)
    have hn00 : M 0 0 ≠ 0 := huniq_z hr₁ (by decide)
    have hn02 : M 0 2 ≠ 0 := huniq_z hr₁ (by decide)
    have hn10 : M 1 0 ≠ 0 := huniq_z hr₂ (by decide)
    have hn11 : M 1 1 ≠ 0 := huniq_z hr₂ (by decide)
    let M' := colShift^[2] M
    have hdiag := hdiag_helper M' hM.colShift.colShift
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 0 = 1)]; exact hr₁)
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 1 = 2)]; exact hr₂)
      (by simp only [M', colShift_iterate_apply,
        (by decide : ((finRotate 3).symm)^[2] 2 = 0)]; exact hr₀)
      (fun r c hrc ↦ by
        simp only [M', colShift_iterate_apply]
        fin_cases r <;> fin_cases c <;>
          first
          | exact absurd rfl hrc
          | exact hn21 | exact hn22 | exact hn00 | exact hn02 | exact hn10 | exact hn11)
    exact (isPosRescaleShiftFrom_colShift_iterate 2 M).symm.toIsPosConstructibleFrom.trans hdiag
  · exfalso; have := hdet_le hr₀ hr₁ hr₂ (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)); linarith

private theorem isPosConstructibleFrom_colSub_of_cycNext_or_cycPrev {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i j : Fin (n + 2)) {ε : ℝ} (hε : 0 < ε)
    (hij : j = cycNext i ∨ j = cycPrev i) :
    IsPosConstructibleFrom M (colSub M i j ε) := by
  have hne : i ≠ j := by
    rcases hij with rfl | rfl
    · intro h; have hv := congrArg Fin.val h; rw [cycNext_val] at hv
      split_ifs at hv with hlast
      · rw [hlast, Fin.val_last] at hv; omega
      · omega
    · intro h; have hv := congrArg Fin.val h; rw [cycPrev_val] at hv
      split_ifs at hv with hi0
      · subst hi0; simp at hv
      · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0); omega
  have hM_eq : M = Matrix.updateCol (colSub M i j ε) i
      ((colSub M i j ε).col i + ε • (colSub M i j ε).col j) := by
    ext r c
    simp only [Matrix.updateCol_apply, colSub_apply, Matrix.col_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 h2
    · exact False.elim (hne h2.symm)
    · subst h1; ring
    · rfl
  have hcast : ∀ (B : Matrix (Fin m) (Fin (n + 2)) ℝ) (k : Fin (n + 1)),
      IsPosConstructibleFrom
        (Matrix.updateCol B k.castSucc (B.col k.castSucc + ε • B.col k.succ)) B := by
    intro B k
    have heq : colJoin (colRescale (colDouble B k.succ) ⟨k.val + 1, by omega⟩ ε) k.castSucc =
        Matrix.updateCol B k.castSucc (B.col k.castSucc + ε • B.col k.succ) := by
      ext r c
      simp only [colJoin_apply, colRescale_apply, colDouble_apply, Matrix.updateCol_apply,
        Fin.val_castSucc, Fin.val_succ, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;>
        simp only [Fin.ext_iff, Fin.val_castSucc] at * <;>
        first | omega | congr 1
    rw [← heq]
    exact (PosColOpStep.join _ k.castSucc).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ ⟨k.val + 1, by omega⟩ hε).toIsPosConstructibleFrom.trans
        (PosColOpStep.double B k.succ).toIsPosConstructibleFrom)
  have hsucc : ∀ (B : Matrix (Fin m) (Fin (n + 2)) ℝ) (k : Fin (n + 1)),
      IsPosConstructibleFrom
        (Matrix.updateCol B k.succ (B.col k.succ + ε • B.col k.castSucc)) B := by
    intro B k
    have heq : colJoin (colRescale (colDouble B k.castSucc) ⟨k.val + 1, by omega⟩ ε) k.succ =
        Matrix.updateCol B k.succ (B.col k.succ + ε • B.col k.castSucc) := by
      ext r c
      simp only [colJoin_apply, colRescale_apply, colDouble_apply, Matrix.updateCol_apply,
        Fin.val_castSucc, Fin.val_succ, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;>
        simp only [Fin.ext_iff, Fin.val_succ] at *
      all_goals first
        | omega
        | exact congrArg (B r)
            (Fin.ext (by simp) : (⟨c.val + 1 - 1, by omega⟩ : Fin (n + 1 + 1)) = c)
        | (rw [add_comm (B r _)]; congr 1)
    rw [← heq]
    exact (PosColOpStep.join _ k.succ).toIsPosConstructibleFrom.trans
      ((PosColOpStep.rescale _ ⟨k.val + 1, by omega⟩ hε).toIsPosConstructibleFrom.trans
        (PosColOpStep.double B k.castSucc).toIsPosConstructibleFrom)
  conv_lhs => rw [hM_eq]
  generalize colSub M i j ε = B
  rcases hij with rfl | rfl
  · by_cases hlast : i.val + 1 < n + 2
    · let k : Fin (n + 1) := ⟨i.val, by omega⟩
      have hi_eq : i = k.castSucc := Fin.ext rfl
      have hn_eq : cycNext k.castSucc = k.succ := by
        apply Fin.ext; rw [cycNext_val]
        split_ifs with h
        · have hv := congrArg Fin.val h; simp [k] at hv; omega
        · simp [k]
      conv_lhs => rw [hi_eq, hn_eq]
      exact hcast B k
    · have hi_last : i = Fin.last (n + 1) :=
        Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      have hnext_zero : cycNext (Fin.last (n + 1)) = 0 := by apply Fin.ext; simp
      let B_rot := colShiftLeft B
      let k_rot : Fin (n + 1) := ⟨n, by omega⟩
      have hf1 : finRotate (n + 2) k_rot.castSucc = Fin.last (n + 1) := by
        apply Fin.ext
        have hilt : k_rot.castSucc < Fin.last (n + 1) := Fin.lt_def.2 (by simp [k_rot])
        rw [finRotate_apply, Fin.val_add_one_of_lt hilt]; simp [k_rot]
      have hf2 : finRotate (n + 2) k_rot.succ = 0 := by
        have hs : k_rot.succ = Fin.last (n + 1) := Fin.ext (by simp [k_rot])
        rw [hs]; apply Fin.ext; simp [finRotate_apply]
      have hback : colShift (Matrix.updateCol (colShiftLeft B) k_rot.castSucc
          ((colShiftLeft B).col k_rot.castSucc + ε • (colShiftLeft B).col k_rot.succ)) =
          Matrix.updateCol B (Fin.last (n + 1))
            (B.col (Fin.last (n + 1)) + ε • B.col (cycNext (Fin.last (n + 1)))) := by
        ext r c
        simp only [colShift_apply, hnext_zero, Matrix.updateCol_apply]
        by_cases hc : c = Fin.last (n + 1)
        · have hprev_last : (finRotate (n + 2)).symm (Fin.last (n + 1)) = k_rot.castSucc :=
            (finRotate (n + 2)).symm_apply_eq.2 hf1.symm
          rw [hc, hprev_last]
          simp only [↓reduceIte, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            colShiftLeft_apply, hf1, hf2]
        · have hne_rot : (finRotate (n + 2)).symm c ≠ k_rot.castSucc := fun h ↦
            hc (((finRotate (n + 2)).symm_apply_eq.1 h).trans hf1)
          simp only [hc, hne_rot, ↓reduceIte, colShiftLeft_apply]
          congr 1; exact (finRotate (n + 2)).apply_symm_apply c
      rw [hi_last, ← hback]
      exact (PosColOpStep.shift _).toIsPosConstructibleFrom.trans
        ((hcast B_rot k_rot).trans (isPosRescaleShiftFrom_colShiftLeft B).toIsPosConstructibleFrom)
  · by_cases hi0 : 0 < i.val
    · let k : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have hi_eq : i = k.succ := Fin.ext (by simp [k]; omega)
      have hp_eq : cycPrev k.succ = k.castSucc := by
        rw [cycPrev_def, (finRotate (n + 2)).symm_apply_eq]
        apply Fin.ext; rw [finRotate_apply]
        have hilt : k.castSucc < Fin.last (n + 1) := Fin.lt_def.2 (by simp [k]; omega)
        rw [Fin.val_add_one_of_lt hilt]; rfl
      conv_lhs => rw [hi_eq, hp_eq]
      exact hsucc B k
    · have hi_zero : i = 0 := Fin.ext (by change i.val = 0; omega)
      have hsym0 : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) :=
        (finRotate (n + 2)).symm_apply_eq.2 (by apply Fin.ext; simp [finRotate_apply])
      have hp_zero : cycPrev (0 : Fin (n + 2)) = Fin.last (n + 1) := hsym0
      let B_rot := colShift B
      let k_rot : Fin (n + 1) := 0
      have hf1 : (finRotate (n + 2)).symm k_rot.succ = 0 :=
        (finRotate (n + 2)).symm_apply_eq.2 (by
          apply Fin.ext
          have hilt : (0 : Fin (n + 2)) < Fin.last (n + 1) := Fin.lt_def.2 (by simp)
          rw [finRotate_apply, Fin.val_add_one_of_lt hilt]; simp [k_rot])
      have hf2 : (finRotate (n + 2)).symm k_rot.castSucc = Fin.last (n + 1) := hsym0
      have hback : colShiftLeft (Matrix.updateCol (colShift B) k_rot.succ
          ((colShift B).col k_rot.succ + ε • (colShift B).col k_rot.castSucc)) =
          Matrix.updateCol B 0 (B.col 0 + ε • B.col (cycPrev 0)) := by
        ext r c
        simp only [colShiftLeft_apply, hp_zero, Matrix.updateCol_apply]
        by_cases hc : c = 0
        · have hrot0 : finRotate (n + 2) 0 = k_rot.succ :=
            ((finRotate (n + 2)).symm_apply_eq.1 hf1).symm
          rw [hc, hrot0]
          simp only [↓reduceIte, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            colShift_apply, hf1, hf2]
        · have hne_rot : finRotate (n + 2) c ≠ k_rot.succ := fun h ↦
            hc (((finRotate (n + 2)).eq_symm_apply.2 h).trans hf1)
          simp only [hc, hne_rot, ↓reduceIte, colShift_apply]
          congr 1; exact (finRotate (n + 2)).symm_apply_apply c
      rw [hi_zero, ← hback]
      exact (isPosRescaleShiftFrom_colShiftLeft _).toIsPosConstructibleFrom.trans
        ((hsucc B_rot k_rot).trans (PosColOpStep.shift B).toIsPosConstructibleFrom)

private noncomputable def zeroCount3' {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) : ℕ :=
  let := Classical.propDecidable
  (Finset.univ.filter fun p : Fin 3 × Fin n ↦ M p.1 p.2 = 0).card

private theorem zeroCount3'_le {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    zeroCount3' M ≤ 3 * n := by
  unfold zeroCount3'
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem zeroCount3'_lt_of_colSub {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (i j : Fin n) (ε : ℝ) (hle : ColZeroLe M i j) (hnle : ¬ ColZeroLe (colSub M i j ε) i j) :
    zeroCount3' M < zeroCount3' (colSub M i j ε) := by
  classical
  unfold zeroCount3'
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simp only [colSub_apply]
    split_ifs with hci
    · subst hci; have h0j : M p.1 j = 0 := hle p.1 hp; rw [hp, h0j]; ring
    · exact hp
  · simp only [colZeroLe_def, not_forall] at hnle
    obtain ⟨k, hki', hkj'⟩ := hnle
    have hmem := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ (k, i), hki'⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    apply hkj'
    simp only [colSub_apply] at hki' ⊢
    split_ifs with hij
    · subst hij; simp only [↓reduceIte] at hki'
      have h0 : M k j = 0 := hmem; simp [h0]
    · exact hle k hmem

private theorem isPosConstructibleFrom_one_of_posMaximalThreeMinors :
    ∀ (bound : ℕ) {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ),
      n * (3 * n + 2) - zeroCount3' M ≤ bound →
      IsNonnegMatrix M → HasPosMaximalThreeMinors M → M.rank = 3 →
      IsPosConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro bound
  induction bound with
  | zero =>
    intro n M hbound hM hpos hrank
    have hn3 : 3 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
    have hz : zeroCount3' M ≤ 3 * n := zeroCount3'_le M
    have hlt : 3 * n < n * (3 * n + 2) := by nlinarith
    omega
  | succ b ih =>
    intro n M hbound hM hpos hrank
    have hn3 : 3 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have hnz_of_pos : ∀ {k : ℕ} (A : Matrix (Fin 3) (Fin (k + 3)) ℝ),
        HasPosMaximalThreeMinors A → ∀ j : Fin (k + 3), A.col j ≠ 0 := by
      intro k A hp j hcol
      have hex : ∃ c : Fin 3 ↪o Fin (k + 3), j ∈ Set.range c := by
        by_cases hj0 : j.val = 0
        · refine ⟨orderEmbFin3
            (by simp only [Fin.lt_def]; omega : (⟨0, by omega⟩ : Fin (k + 3)) < ⟨1, by omega⟩)
            (by simp only [Fin.lt_def]; omega : (⟨1, by omega⟩ : Fin (k + 3)) < ⟨2, by omega⟩),
            ⟨0, ?_⟩⟩
          ext; rw [orderEmbFin3_def]; exact hj0.symm
        · by_cases hj1 : j.val = 1
          · refine ⟨orderEmbFin3
              (by simp only [Fin.lt_def]; omega : (⟨0, by omega⟩ : Fin (k + 3)) < ⟨1, by omega⟩)
              (by simp only [Fin.lt_def]; omega : (⟨1, by omega⟩ : Fin (k + 3)) < ⟨2, by omega⟩),
              ⟨1, ?_⟩⟩
            ext; rw [orderEmbFin3_def]; exact hj1.symm
          · refine ⟨orderEmbFin3
              (by simp only [Fin.lt_def]; omega : (⟨0, by omega⟩ : Fin (k + 3)) < ⟨1, by omega⟩)
              (by simp only [Fin.lt_def]; omega : (⟨1, by omega⟩ : Fin (k + 3)) < j),
              ⟨2, ?_⟩⟩
            ext; rw [orderEmbFin3_def]; rfl
      obtain ⟨c, p, rfl⟩ := hex
      have hdet0 : (A.submatrix id c).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero p (fun r ↦ by
          simpa [Matrix.submatrix_apply, Matrix.col_apply] using congrFun hcol r)
      exact (hp c).ne' hdet0
    by_cases hcomp : ∃ i : Fin (m + 3), ColZeroLe M i (cycNext i) ∨ ColZeroLe M i (cycPrev i)
    · obtain ⟨i, hci⟩ := hcomp
      obtain ⟨j, hj_adj, hle⟩ : ∃ j : Fin (m + 3),
          (j = cycPrev i ∨ j = cycNext i) ∧ ColZeroLe M i j := by
        rcases hci with h1 | h2
        · exact ⟨cycNext i, Or.inr rfl, h1⟩
        · exact ⟨cycPrev i, Or.inl rfl, h2⟩
      obtain ⟨ε, hε_pos, hM', h3', _, hterm⟩ :=
        lem_col_subtract M hM hpos hrank i j hj_adj hle
      have hpos_step := isPosConstructibleFrom_colSub_of_cycNext_or_cycPrev M i j hε_pos hj_adj.symm
      have hrank' : (colSub M i j ε).rank = 3 := by
        have hij_ne : i ≠ j := by
          rcases hj_adj with rfl | rfl
          · intro h; have := congrArg Fin.val h; rw [cycPrev_val] at this
            split_ifs at this with hi0
            · subst hi0; simp at this
            · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0); omega
          · intro h; have := congrArg Fin.val h; rw [cycNext_val] at this
            split_ifs at this with hlast
            · rw [hlast, Fin.val_last] at this; omega
            · omega
        have hM_eq : M = (colSub M i j ε).updateCol i
            ((colSub M i j ε).col i + ε • (colSub M i j ε).col j) := by
          ext r c
          simp only [Matrix.updateCol_apply, colSub_apply, Matrix.col_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          split_ifs with h1 h2
          · exact False.elim (hij_ne h2.symm)
          · subst h1; ring
          · rfl
        have hle_rk : M.rank ≤ (colSub M i j ε).rank := by
          conv_lhs => rw [hM_eq]
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
          rintro _ ⟨c, rfl⟩
          by_cases hci' : c = i
          · subst hci'
            let B := colSub M c j ε
            have hcol : (B.updateCol c (B.col c + ε • B.col j)).col c = B.col c + ε • B.col j := by
              ext r; simp
            have hcolj : (B.updateCol c (B.col c + ε • B.col j)).col j = B.col j := by
              ext r; simp [hij_ne.symm]
            have hj_mem : B.col j ∈ Submodule.span ℝ (Set.range B.col) :=
              Submodule.subset_span ⟨j, rfl⟩
            change (B.updateCol c (B.col c + ε • B.col j)).col c ∈
              Submodule.span ℝ (Set.range B.col)
            rw [hcol]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨c, rfl⟩)
              (Submodule.smul_mem _ ε (hcolj ▸ hj_mem))
          · let B := colSub M i j ε
            have hcol : (B.updateCol i (B.col i + ε • B.col j)).col c = B.col c := by
              ext r; simp [hci']
            change (B.updateCol i (B.col i + ε • B.col j)).col c ∈
              Submodule.span ℝ (Set.range B.col)
            rw [hcol]; exact Submodule.subset_span ⟨c, rfl⟩
        have hge_rk : (colSub M i j ε).rank ≤ M.rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
          rintro _ ⟨c, rfl⟩
          by_cases hci' : c = i
          · subst hci'
            have hcol : (colSub M c j ε).col c = M.col c + (-ε) • M.col j := by
              ext r; simp [colSub_apply]; ring
            rw [hcol]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨c, rfl⟩)
              (Submodule.smul_mem _ (-ε) (Submodule.subset_span ⟨j, rfl⟩))
          · have hcol : (colSub M i j ε).col c = M.col c := by ext r; simp [colSub_apply, hci']
            rw [hcol]; exact Submodule.subset_span ⟨c, rfl⟩
        omega
      have hnot_prop : ∀ {c₁ c₂ : Fin (m + 3)}, c₁ ≠ c₂ → M.col c₁ ≠ ε • M.col c₂ := by
        intro c₁ c₂ hne12 hprop
        have hex3 : ∃ c₃ : Fin (m + 3), c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin (m + 3))) ⊆ {c₁, c₂} := fun x _ ↦ by
            by_cases h1 : x = c₁
            · simp [h1]
            · simp [hall x h1]
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp at hcard
        obtain ⟨c₃, hc₃1, hc₃2⟩ := hex3
        let f : Fin 3 → Fin (m + 3) := ![c₁, c₂, c₃]
        have hf_inj : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp [f] at hab
          all_goals first
            | rfl
            | exact absurd hab hne12
            | exact absurd hab hne12.symm
            | exact absurd hab hc₃1
            | exact absurd hab hc₃1.symm
            | exact absurd hab hc₃2
            | exact absurd hab hc₃2.symm
        let S : Finset (Fin (m + 3)) := Finset.univ.image f
        have hScard : S.card = 3 := by rw [Finset.card_image_of_injective _ hf_inj]; simp
        let emb := S.orderEmbOfFin hScard
        have hmem_range : ∀ p : Fin 3, f p ∈ Set.range emb := fun p ↦ by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ p)
        choose σ hσ using hmem_range
        have hσ_inj : Function.Injective σ := fun a b h ↦
          hf_inj ((hσ a).symm.trans ((congrArg emb h).trans (hσ b)))
        let τ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ_inj, rfl⟩)
        have hsub_eq : M.submatrix id f = (M.submatrix id emb).submatrix id τ := by
          ext r p; simp [τ, hσ p]
        have hdet_f : (M.submatrix id f).det = 0 := by
          have h01 : (0 : Fin 3) ≠ 1 := by decide
          rw [← Matrix.det_updateCol_add_smul_self (M.submatrix id f) h01 (-ε)]
          refine Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ ?_
          have hr := congrFun hprop r
          simp only [Matrix.updateCol_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            Matrix.submatrix_apply, id_eq, Matrix.col_apply, f, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hr ⊢
          linarith
        rw [hsub_eq, Matrix.det_permute', mul_eq_zero] at hdet_f
        rcases hdet_f with hsign | hdet0
        · exact absurd hsign (by exact_mod_cast (Equiv.Perm.sign τ).ne_zero)
        · exact (hpos emb).ne' hdet0
      have hij_ne' : i ≠ j := by
        rcases hj_adj with rfl | rfl
        · intro h; have := congrArg Fin.val h; rw [cycPrev_val] at this
          split_ifs at this with hi0
          · subst hi0; simp at this
          · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0); omega
        · intro h; have := congrArg Fin.val h; rw [cycNext_val] at this
          split_ifs at this with hlast
          · rw [hlast, Fin.val_last] at this; omega
          · omega
      rcases hterm with ⟨c₀, hc₀⟩ | hnle
      · have hnotpos0 : ¬ HasPosMaximalThreeMinors (colSub M i j ε) :=
          fun hp ↦ (hp c₀).ne' hc₀
        let P : ∀ k : ℕ, Matrix (Fin 3) (Fin k) ℝ → Prop := fun k A ↦
          IsNonnegMatrix A → k ≤ m + 3 → ¬ HasPosMaximalThreeMinors A →
            (∀ c : Fin k, A.col c ≠ 0) →
            IsPosConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ)
        have hnz' : ∀ c : Fin (m + 3), (colSub M i j ε).col c ≠ 0 := by
          intro c hcol
          by_cases hci' : c = i
          · subst hci'
            have hcol_eq : M.col c = ε • M.col j := by
              ext r; have hr := congrFun hcol r
              simp only [colSub_apply, ↓reduceIte, Matrix.col_apply, Pi.zero_apply] at hr
              simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul]; linarith
            exact hnot_prop hij_ne' hcol_eq
          · exact hnz_of_pos M hpos c (by
              ext r; have hr := congrFun hcol r
              simpa [colSub_apply, hci', Matrix.col_apply] using hr)
        have hP : P (m + 3) (colSub M i j ε) := by
          refine cor_3x3_pos_induction P
            (fun {k} A _ hposA _ _ _ hnotposA _ ↦ False.elim (hnotposA hposA))
            (fun {k} A idx α β hα hβ hcomb hrec hA hk4_le _ hnzA ↦ ?_)
            (colSub M i j ε) hM' h3' hrank'
          have hsub_nn : IsNonnegMatrix (A.submatrix id idx.succAbove) := fun r c ↦ hA r _
          have hsub_nz : ∀ c : Fin (k + 3), (A.submatrix id idx.succAbove).col c ≠ 0 :=
            fun c h0 ↦ hnzA (idx.succAbove c)
              (by ext r; simpa [Matrix.submatrix_apply, Matrix.col_apply] using congrFun h0 r)
          have hsub_const : IsPosConstructibleFrom (A.submatrix id idx.succAbove)
              (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            by_cases hpos_sub : HasPosMaximalThreeMinors (A.submatrix id idx.succAbove)
            · have hsub_rk : (A.submatrix id idx.succAbove).rank = 3 := by
                have hle3 : (A.submatrix id idx.succAbove).rank ≤ 3 := by
                  simpa using (A.submatrix id idx.succAbove).rank_le_card_height
                have hge3 : 3 ≤ (A.submatrix id idx.succAbove).rank := by
                  let c₁ : Fin 3 ↪o Fin (k + 3) :=
                    orderEmbFin3
                      (by simp only [Fin.lt_def]; omega :
                        (⟨0, by omega⟩ : Fin (k + 3)) < ⟨1, by omega⟩)
                      (by simp only [Fin.lt_def]; omega :
                        (⟨1, by omega⟩ : Fin (k + 3)) < ⟨2, by omega⟩)
                  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
                    ⟨(RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding, c₁.toEmbedding,
                      (hpos_sub c₁).ne'⟩
                omega
              have hlt_b : (k + 3) * (3 * (k + 3) + 2) -
                  zeroCount3' (A.submatrix id idx.succAbove) ≤ b := by
                have hz_le : zeroCount3' M ≤ 3 * (m + 3) := zeroCount3'_le M
                have hk_lt : k + 3 < m + 3 := by omega
                have h1 : (k + 3) * (3 * (k + 3) + 2) + 3 * (m + 3) <
                    (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
              exact ih (A.submatrix id idx.succAbove) hlt_b hsub_nn hpos_sub hsub_rk
            · exact hrec hsub_nn (by omega) hpos_sub hsub_nz
          exact (isPosConstructibleFrom_colDelete_of_cone A idx hα hβ (hnzA idx) hcomb).trans
            hsub_const
        exact hpos_step.trans (hP hM' (le_refl _) hnotpos0 hnz')
      · let P : ∀ k : ℕ, Matrix (Fin 3) (Fin k) ℝ → Prop := fun k A ↦
          IsNonnegMatrix A → k ≤ m + 3 → (∀ h : k = m + 3, h ▸ A = colSub M i j ε) →
            (∀ c : Fin k, A.col c ≠ 0) →
            IsPosConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ)
        have hnz' : ∀ c : Fin (m + 3), (colSub M i j ε).col c ≠ 0 := by
          intro c hcol
          by_cases hci' : c = i
          · subst hci'
            have hcol_eq : M.col c = ε • M.col j := by
              ext r; have hr := congrFun hcol r
              simp only [colSub_apply, ↓reduceIte, Matrix.col_apply, Pi.zero_apply] at hr
              simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul]; linarith
            exact hnot_prop hij_ne' hcol_eq
          · exact hnz_of_pos M hpos c (by
              ext r; have hr := congrFun hcol r
              simpa [colSub_apply, hci', Matrix.col_apply] using hr)
        have hP : P (m + 3) (colSub M i j ε) := by
          refine cor_3x3_pos_induction P
            (fun {k} A hA hposA hrankA _ hk_le heq _ ↦ ?_)
            (fun {k} A idx α β hα hβ hcomb hrec hA hk4_le _ hnzA ↦ ?_)
            (colSub M i j ε) hM' h3' hrank'
          · have hlt_b : k * (3 * k + 2) - zeroCount3' A ≤ b := by
              by_cases hkn : k < m + 3
              · have hz_le : zeroCount3' M ≤ 3 * (m + 3) := zeroCount3'_le M
                have hk3 : 3 ≤ k := hrankA ▸ (by simpa using A.rank_le_card_width)
                have hk_le' : k + 1 ≤ m + 3 := hkn
                have h1 : k * (3 * k + 2) + 3 * (m + 3) < (m + 3) * (3 * (m + 3) + 2) := by
                  nlinarith
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
              · have hkn_eq : k = m + 3 := by omega
                subst hkn_eq
                obtain rfl := heq rfl
                have hz_lt : zeroCount3' M < zeroCount3' (colSub M i j ε) :=
                  zeroCount3'_lt_of_colSub M i j ε hle hnle
                have hz_le : zeroCount3' (colSub M i j ε) ≤ 3 * (m + 3) := zeroCount3'_le _
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
            exact ih A hlt_b hA hposA hrankA
          · have hsub_nn : IsNonnegMatrix (A.submatrix id idx.succAbove) := fun r c ↦ hA r _
            have hsub_nz : ∀ c : Fin (k + 3), (A.submatrix id idx.succAbove).col c ≠ 0 :=
              fun c h0 ↦ hnzA (idx.succAbove c)
                (by ext r; simpa [Matrix.submatrix_apply, Matrix.col_apply] using congrFun h0 r)
            exact (isPosConstructibleFrom_colDelete_of_cone A idx hα hβ (hnzA idx) hcomb).trans
              (hrec hsub_nn (by omega) (fun h ↦ False.elim (by omega)) hsub_nz)
        exact hpos_step.trans (hP hM' (le_refl _) (fun _ ↦ rfl) hnz')
    · push Not at hcomp
      obtain ⟨hn_eq, hcases⟩ := lem_three_cols M hM hpos hrank hcomp
      have hm0 : m = 0 := by omega
      subst hm0
      rcases hcases with ⟨hrow0, hcol0⟩ | ⟨hrow1, hcol1⟩
      · have hdet : 0 < M.det := by simpa using hpos (RelEmbedding.refl (· ≤ ·))
        exact isPosConstructibleFrom_one_fin3_single_zero M hM hdet hrow0 hcol0
      · have hdet : 0 < M.det := by simpa using hpos (RelEmbedding.refl (· ≤ ·))
        exact isPosConstructibleFrom_one_fin3_monomial M hM hdet hrow1 hcol1

/-- Every `3 × n` real matrix `M` of rank `3` with no zero columns and nonnegative odd-dimensional
minors (`HasNonnegOddMinors M`) is constructible from `I₃` using strictly positive rescalings
(`IsPosConstructibleFrom`). -/
theorem isPosConstructibleFrom_one_of_rank_three {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (hnz : ∀ j : Fin n, M.col j ≠ 0) (hodd : HasNonnegOddMinors M) (hrank : M.rank = 3) :
    IsPosConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [hasNonnegOddMinors_fin3_iff] at hodd
  obtain ⟨hM, h3⟩ := hodd
  let P : ∀ k : ℕ, Matrix (Fin 3) (Fin k) ℝ → Prop := fun k A ↦
    IsNonnegMatrix A → (∀ j : Fin k, A.col j ≠ 0) →
      IsPosConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hP : P n M :=
    cor_3x3_pos_induction P
      (fun {k} A hA hpos hrk _ _ ↦
        isPosConstructibleFrom_one_of_posMaximalThreeMinors
          (k * (3 * k + 2) - zeroCount3' A) A (le_refl _) hA hpos hrk)
      (fun A i a b ha hb hcomb hrec hA hnzA ↦ by
        have hsub_nn : IsNonnegMatrix (A.submatrix id i.succAbove) := fun r c ↦ hA r _
        have hsub_nz : ∀ j, (A.submatrix id i.succAbove).col j ≠ 0 := fun j h0 ↦
          hnzA (i.succAbove j)
            (by ext r; simpa [Matrix.submatrix_apply, Matrix.col_apply] using congrFun h0 r)
        exact (isPosConstructibleFrom_colDelete_of_cone A i ha hb (hnzA i) hcomb).trans
          (hrec hsub_nn hsub_nz))
      M hM h3 hrank
  exact hP hM hnz

end MainTheorems

end Papers.arxiv_2503_19275
