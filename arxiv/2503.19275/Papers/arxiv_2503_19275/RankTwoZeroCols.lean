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

public import Papers.arxiv_2503_19275.RankTwoMonotone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Column Filtering and Cyclic Sign Variation Bounds for `2 × n` Matrices

This module provides the column-list and zero-column filtering infrastructure supporting
Section 4 of David Whiting, *Boundary measurements of positive networks
on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275`), proving general cyclic sign
variation monotonicity `cvar (nonzeroColsMatrix M) ≤ cvar (nonzeroColsMatrix M')` (and
`cvar M ≤ cvar M'` when `M'` has no zero columns) under all elementary column operations
(`Remark 4.5`), together with a counterexample when `M'` has zero columns.
-/

public section

namespace Papers.arxiv_2503_19275

section ZeroColumnFiltering

/-- List of columns of an `m × n` matrix. -/
@[expose]
def colList {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : List (Fin m → ℝ) :=
  List.ofFn fun j : Fin n ↦ M.col j

/-- Definitional unfolding of `colList`. -/
theorem colList_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colList M = List.ofFn fun j : Fin n ↦ M.col j := rfl

private theorem colList_getElem {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hk : k < (colList M).length) :
    (colList M)[k] = M.col ⟨k, by simpa [colList] using hk⟩ := by
  simp [colList]

private theorem list_getElem_congr {α : Type*} {L₁ L₂ : List α} {k₁ k₂ : ℕ}
    {h₁ : k₁ < L₁.length} (h₂ : k₂ < L₂.length)
    (hL : L₁ = L₂) (hk : k₁ = k₂) :
    L₁[k₁] = L₂[k₂] := by
  subst hL hk; rfl

/-- List of nonzero columns of an `m × n` matrix, preserving left-to-right order. -/
@[expose]
noncomputable def nonzeroColList {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : List (Fin m → ℝ) :=
  let := Classical.propDecidable
  (colList M).filter fun v ↦ v ≠ 0

/-- Definitional unfolding of `nonzeroColList`. -/
theorem nonzeroColList_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroColList M =
      let := Classical.propDecidable
      (colList M).filter fun v ↦ v ≠ 0 := rfl

/-- Matrix formed from a list of column vectors in `ℝ^m`. -/
@[expose]
def ofColList {m : ℕ} (L : List (Fin m → ℝ)) : Matrix (Fin m) (Fin L.length) ℝ :=
  Matrix.of fun r j ↦ L[j.val] r

/-- Definitional unfolding of `ofColList`. -/
theorem ofColList_def {m : ℕ} (L : List (Fin m → ℝ)) :
    ofColList L = Matrix.of fun r j ↦ L[j.val] r := rfl

/-- Submatrix of `M` obtained by deleting all zero columns. -/
@[expose]
noncomputable def nonzeroColsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (nonzeroColList M).length) ℝ :=
  ofColList (nonzeroColList M)

/-- Definitional unfolding of `nonzeroColsMatrix`. -/
theorem nonzeroColsMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroColsMatrix M = ofColList (nonzeroColList M) := rfl

private noncomputable def filterNonzeroCols {m : ℕ} (L : List (Fin m → ℝ)) : List (Fin m → ℝ) :=
  let := Classical.propDecidable
  L.filter fun v ↦ v ≠ 0

private theorem filterNonzeroCols_append {m : ℕ} (L₁ L₂ : List (Fin m → ℝ)) :
    filterNonzeroCols (L₁ ++ L₂) = filterNonzeroCols L₁ ++ filterNonzeroCols L₂ := by
  unfold filterNonzeroCols
  rw [List.filter_append]

private theorem filterNonzeroCols_cons_zero {m : ℕ} (L : List (Fin m → ℝ)) :
    filterNonzeroCols (0 :: L) = filterNonzeroCols L := by
  unfold filterNonzeroCols
  exact List.filter_cons_of_neg (by simp)

private theorem filterNonzeroCols_cons_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0)
    (L : List (Fin m → ℝ)) :
    filterNonzeroCols (v :: L) = v :: filterNonzeroCols L := by
  unfold filterNonzeroCols
  exact List.filter_cons_of_pos (by simp [hv])

private theorem isConstructibleFrom_submatrix_finCongr {m n₁ n₂ : ℕ}
    (M : Matrix (Fin m) (Fin n₁) ℝ) (h : n₂ = n₁) :
    IsConstructibleFrom M (M.submatrix id (finCongr h)) := by
  subst h; exact IsConstructibleFrom.refl M

theorem nonzeroColsMatrix_isNonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) : IsNonnegMatrix (nonzeroColsMatrix M) := by
  intro r j
  have hmem : (nonzeroColList M)[j.val] ∈ filterNonzeroCols (colList M) := List.getElem_mem j.isLt
  have hmem' : (nonzeroColList M)[j.val] ∈ colList M := (List.mem_filter.mp hmem).1
  rcases List.mem_ofFn.mp hmem' with ⟨c, hc⟩
  simpa [nonzeroColsMatrix, ofColList, ← hc] using hM r c

theorem nonzeroColsMatrix_col_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin (nonzeroColList M).length) : (nonzeroColsMatrix M).col j ≠ 0 := by
  have hmem : (nonzeroColList M)[j.val] ∈ filterNonzeroCols (colList M) := List.getElem_mem j.isLt
  have hne : (nonzeroColList M)[j.val] ≠ 0 := by
    intro h0
    have := (List.mem_filter.mp hmem).2
    simp [h0] at this
  intro hcol
  apply hne
  ext r
  simpa [nonzeroColsMatrix, ofColList, Matrix.col_apply] using congrFun hcol r

theorem nonzeroColsMatrix_eq_of_forall_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hnz : ∀ j : Fin n, M.col j ≠ 0) :
    ∃ h : (nonzeroColList M).length = n,
      nonzeroColsMatrix M = M.submatrix id (finCongr h) := by
  have hfilt : nonzeroColList M = colList M := by
    change filterNonzeroCols (colList M) = colList M
    unfold filterNonzeroCols
    rw [List.filter_eq_self]
    simp only [colList, List.mem_ofFn]
    rintro _ ⟨j, rfl⟩; simp [hnz j]
  refine ⟨by simp [hfilt, colList], ?_⟩
  ext r j
  simp only [nonzeroColsMatrix, ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
    finCongr_apply]
  have hget : (nonzeroColList M)[j.val] = (colList M)[j.val]'(by
      simpa [hfilt, colList] using j.isLt) := by
    simp [hfilt]
  rw [hget, colList_getElem]
  rfl

private theorem nonzeroColList_colDelete_zero {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (hz : M.col i = 0) :
    nonzeroColList (colDelete M i) = nonzeroColList M := by
  have hi_lt : i.val < (colList M).length := by simp only [colList, List.length_ofFn]; exact i.isLt
  have hcol_del : colList (colDelete M i) = (colList M).eraseIdx i.val := by
    apply List.ext_getElem
    · rw [List.length_eraseIdx_of_lt hi_lt]
      simp only [colList, List.length_ofFn, Nat.add_sub_cancel]
    · intro k hk₁ hk₂
      simp only [colList, List.getElem_ofFn, List.getElem_eraseIdx]
      ext r
      simp only [colDelete_apply, Matrix.col_apply]
      split_ifs with hlt
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact hlt)]; rfl
      · have hge : i.val ≤ k := Nat.not_lt.mp hlt
        rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; exact hge)]; rfl
  have hcol_get : (colList M)[i.val]'hi_lt = 0 := by
    simp only [colList, List.getElem_ofFn]; exact hz
  have hsplit : colList M = (colList M).take i.val ++ 0 :: (colList M).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (colList M)]
    rw [List.drop_eq_getElem_cons hi_lt, hcol_get]
  have herase : (colList M).eraseIdx i.val =
      (colList M).take i.val ++ (colList M).drop (i.val + 1) := by
    rw [List.eraseIdx_eq_take_drop_succ]
  change filterNonzeroCols (colList (colDelete M i)) = filterNonzeroCols (colList M)
  rw [hcol_del, herase]
  conv_rhs => rw [hsplit]
  rw [filterNonzeroCols_append, filterNonzeroCols_append, filterNonzeroCols_cons_zero]

theorem isConstructibleFrom_nonzeroColsMatrix_of_pos {m : ℕ} :
    ∀ {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ), 0 < (nonzeroColList M).length →
      IsConstructibleFrom M (nonzeroColsMatrix M)
  | 0, M, hpos => by simp [nonzeroColList, colList] at hpos
  | 1, M, hpos => by
    have hnz0 : M.col 0 ≠ 0 := by
      intro hz
      have : nonzeroColList M = [] := by
        classical
        simp [nonzeroColList, colList, hz]
      simp [this] at hpos
    obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M fun j ↦ by
      fin_cases j; exact hnz0
    rw [heq]; exact isConstructibleFrom_submatrix_finCongr M hlen
  | k + 2, M, hpos => by
    by_cases hall : ∀ j : Fin (k + 2), M.col j ≠ 0
    · obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M hall
      rw [heq]; exact isConstructibleFrom_submatrix_finCongr M hlen
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hdel := isConstructibleFrom_colDelete_zero M i (fun r ↦ congrFun hi r)
      have hlist_eq := nonzeroColList_colDelete_zero M i hi
      have ih := isConstructibleFrom_nonzeroColsMatrix_of_pos (colDelete M i) (hlist_eq ▸ hpos)
      have hlen_eq : (nonzeroColList (colDelete M i)).length = (nonzeroColList M).length :=
        congrArg List.length hlist_eq
      have hmat_eq : nonzeroColsMatrix (colDelete M i) =
          (nonzeroColsMatrix M).submatrix id (finCongr hlen_eq) := by
        ext r j
        simp only [nonzeroColsMatrix, ofColList, Matrix.submatrix_apply, id_eq, finCongr_apply]
        have hget : (nonzeroColList (colDelete M i))[j.val] = (nonzeroColList M)[j.val]'(by
            have := j.isLt; omega) := by
          simp [hlist_eq]
        exact congrFun hget r
      rw [hmat_eq] at ih
      exact hdel.trans (ih.trans (isConstructibleFrom_submatrix_finCongr _ hlen_eq.symm))

end ZeroColumnFiltering

section CvarMonotonicity

private theorem cvar_submatrix_finCongr {m n₁ n₂ : ℕ} (M : Matrix (Fin m) (Fin n₁) ℝ)
    (h : n₂ = n₁) : cvar (M.submatrix id (finCongr h)) = cvar M := by
  subst h; rfl

private theorem cvar_colRescale_le {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ) (i : Fin n) {a : ℝ}
    (ha : 0 ≤ a) : cvar (colRescale M i a) ≤ cvar M := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [cvar_def, vecCvar_def, cvar_def, vecCvar_def]
    apply listCvar_le_of_zero_or_eq _ _ (by simp)
    intro k hk₁ hk₂
    simp only [List.length_ofFn] at hk₁ hk₂
    have : NeZero n := ⟨by omega⟩
    simp only [List.getElem_ofFn, cyclicMinor_fin_two, colRescale_apply]
    by_cases h0 : (⟨k, hk₁⟩ : Fin n) = i
    · left; simp [h0]
    · by_cases h1 : (⟨k, hk₁⟩ : Fin n) + 1 = i
      · left; simp [h0, h1]
      · right; simp [h0, h1]
  · have heq : colRescale M i a = Matrix.of fun r j ↦ (if j = i then a else 1) * M r j := by
      ext r j; simp only [colRescale_apply, Matrix.of_apply]
      split_ifs with h <;> simp [h]
    rw [heq]
    refine (cvar_pos_rescale_cols M _ fun j ↦ ?_).le
    split_ifs
    · exact ha_pos
    · exact zero_lt_one

private theorem cvar_colDouble_eq {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ) (i : Fin n) :
    cvar (colDouble M i) = cvar M := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [cvar_def, vecCvar_def, cvar_def, vecCvar_def]
    let l := List.ofFn (cyclicMinor M)
    have hlen_l : l.length = m + 1 := List.length_ofFn
    have hlist : List.ofFn (cyclicMinor (colDouble M i)) = l.take i.val ++ 0 :: l.drop i.val := by
      apply List.ext_getElem
      · simp [hlen_l]; omega
      · intro k hk₁ hk₂
        simp only [List.length_ofFn] at hk₁
        rcases lt_trichotomy k i.val with hlt | heq | hgt
        · rw [List.getElem_append_left (by simp [hlen_l]; omega),
            List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
          simp only [cyclicMinor_fin_two, colDouble_apply]
          have hle : (⟨k, hk₁⟩ : Fin (m + 2)).val ≤ i.val := Nat.le_of_lt hlt
          have hrot1 : finRotate (m + 2) ⟨k, hk₁⟩ = ⟨k + 1, by omega⟩ := by
            ext; rw [finRotate_val_of_lt_last _ (by simp; omega)]
          have hrot2 : finRotate (m + 1) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
            ext; rw [finRotate_val_of_lt_last _ (by simp; omega)]
          simp [hle, hrot1, hrot2, Nat.le_of_lt_succ (Nat.succ_lt_succ hlt)]
        · rw [List.getElem_append_right (by simp [hlen_l]; omega)]
          have htake_len : (l.take i.val).length = i.val := by
            rw [List.length_take, hlen_l]; exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
          simp only [heq, htake_len, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn,
            cyclicMinor_fin_two, colDouble_apply, le_refl, ↓reduceDIte]
          have hrot1 : finRotate (m + 2) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
            ext; rw [finRotate_val_of_lt_last _ (by simp; omega)]
          have hi_eq : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
          simp only [hrot1, hi_eq, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero,
            ↓reduceDIte]
          have hi_eq' : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
          rw [hi_eq']; ring
        · rw [List.getElem_append_right (by simp [hlen_l]; omega)]
          have htake_len : (l.take i.val).length = i.val := by
            rw [List.length_take, hlen_l]; exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
          have hsub_pos : k - (l.take i.val).length = (k - i.val - 1) + 1 := by omega
          have helem : (0 :: l.drop i.val)[k - (l.take i.val).length]'(by
              simp [hlen_l, htake_len]; omega) = (cyclicMinor M) ⟨k - 1, by omega⟩ := by
            simp only [hsub_pos, List.getElem_cons_succ, List.getElem_drop, l, List.getElem_ofFn]
            congr 1; exact Fin.ext (by simp; omega)
          rw [List.getElem_ofFn, helem]
          simp only [cyclicMinor_fin_two, colDouble_apply]
          have hnle : ¬ (⟨k, hk₁⟩ : Fin (m + 2)).val ≤ i.val := by simp; omega
          simp only [hnle, ↓reduceDIte]
          by_cases hlast : k = m + 1
          · subst k
            have hrot1 : finRotate (m + 2) ⟨m + 1, hk₁⟩ = 0 := by
              ext; rw [finRotate_val_mod, Nat.mod_self]; rfl
            have hm_succ : (⟨m, by omega⟩ : Fin (m + 1)) + 1 = 0 := by
              ext; simp [Fin.val_add]
            simp [hrot1, hm_succ]
          · have hrot1 : finRotate (m + 2) ⟨k, hk₁⟩ = ⟨k + 1, by omega⟩ := by
              ext; rw [finRotate_val_of_lt_last _ (by simp; omega)]
            have hrot2 : finRotate (m + 1) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
              ext; rw [finRotate_val_of_lt_last _ (by simp; omega)]; simp; omega
            have hnle' : ¬ (k + 1 ≤ i.val) := by omega
            simp [hrot1, hrot2, hnle']
    rw [hlist, listCvar_insert_zero, List.take_append_drop]

private theorem cvar_colDelete_one_le_of_neg_mul {r : ℕ} (M' : Matrix (Fin 2) (Fin (r + 3)) ℝ)
    (hab_neg : cyclicMinor M' 0 * cyclicMinor M' ⟨1, by omega⟩ < 0) :
    cvar (colDelete M' ⟨1, by omega⟩) ≤ cvar M' := by
  let i₁ : Fin (r + 3) := ⟨1, by omega⟩
  have hsucc0 : i₁.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [i₁])
  let a := cyclicMinor M' 0
  let b := cyclicMinor M' i₁
  let c := cyclicMinor (colDelete M' i₁) 0
  let tail := List.ofFn fun j : Fin (r + 1) ↦ cyclicMinor M' j.succ.succ
  have hlistM : List.ofFn (cyclicMinor M') = a :: b :: tail := by
    apply List.ext_getElem
    · simp [tail]
    · intro k' hk₁ hk₂
      rcases k' with _ | _ | k'
      · simp [a]
      · simp [b, i₁]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]; congr 1
  have hlistD : List.ofFn (cyclicMinor (colDelete M' i₁)) = c :: tail := by
    apply List.ext_getElem
    · simp [tail]
    · intro k' hk₁ hk₂
      rcases k' with _ | k'
      · simp [c]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]
        have hk_le : k' ≤ r := by simp at hk₁; omega
        have hrot_succ : finRotate (r + 2) (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ =
            ⟨(k' + 2) % (r + 2), Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [finRotate_val_mod]; simp [Nat.add_assoc]
        have hsucc_k : i₁.succAbove (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ =
            (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [i₁])
        have hsucc_rot :
            i₁.succAbove
              (finRotate (r + 2) (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ) =
            finRotate (r + 3) (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ.succ := by
          rw [hrot_succ]
          ext
          rw [finRotate_val_mod]
          by_cases hlast : k' = r
          · have hm1 : (k' + 2) % (r + 2) = 0 := by rw [hlast]; exact Nat.mod_self _
            have hm2 :
                ((⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ.succ.val + 1) % (r + 3) =
                  0 := by
              simp only [Fin.val_succ]; rw [hlast]; exact Nat.mod_self _
            rw [hm2]
            have h0eq : (⟨(k' + 2) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)) = 0 :=
              Fin.ext hm1
            rw [h0eq, hsucc0]; rfl
          · have hk_lt : k' < r := Nat.lt_of_le_of_ne hk_le hlast
            have hm1 : (k' + 2) % (r + 2) = k' + 2 := Nat.mod_eq_of_lt (by omega)
            have hm2 :
                ((⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ.succ.val + 1) % (r + 3) =
                  k' + 3 := by
              simp only [Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
            rw [hm2]
            have hle : i₁ ≤
                (⟨(k' + 2) % (r + 2), Nat.mod_lt _ (by omega)⟩ : Fin (r + 2)).castSucc := by
              rw [Fin.le_def]; simp [i₁, hm1]
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            simp [hm1, Nat.add_assoc]
        simp only [cyclicMinor_fin_two, colDelete_apply]
        have hidx_eq : (⟨k' + 1, by simp at hk₁; omega⟩ : Fin (r + 2)) =
            (⟨k', Nat.lt_succ_of_le hk_le⟩ : Fin (r + 1)).succ := Fin.ext rfl
        rw [hidx_eq, hsucc_k, hsucc_rot]
  rw [cvar_def, vecCvar_def, hlistD, cvar_def, vecCvar_def, hlistM]
  exact listCvar_cons_le_of_neg_mul tail hab_neg

private theorem cvar_colDelete_le {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 1)) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin (n + 1), M.col j ≠ 0) (i : Fin (n + 1)) :
    cvar (colDelete M i) ≤ cvar M := by
  cases n with
  | zero =>
    rw [cvar_def, vecCvar_def]; simp
  | succ m =>
    cases m with
    | zero =>
      rw [cvar_def, vecCvar_def, List.ofFn_succ, List.ofFn_zero, listCvar_singleton]
      exact Nat.zero_le _
    | succ r =>
      let i₁ : Fin (r + 3) := ⟨1, by omega⟩
      let k : ℕ := (i₁ - i).val
      have hk : Fin.ofNat (r + 3) k = i₁ - i := Fin.ext (Nat.mod_eq_of_lt (i₁ - i).isLt)
      have hik : i + Fin.ofNat (r + 3) k = i₁ := by rw [hk, add_sub_cancel]
      let M' := colShift^[k] M
      have hM' : IsNonnegMatrix M' := fun row col ↦ by
        simpa [M', colShift_iterate_apply] using hM row _
      have hnz' : ∀ j : Fin (r + 3), M'.col j ≠ 0 := fun j hcol ↦
        hnz _ (by
          ext row; simpa [M', colShift_iterate_apply, Matrix.col_apply] using congrFun hcol row)
      have hc_eq : cvar M' = cvar M := cvar_colShift_iterate k M
      have hc_hs1 : cvar (colDelete M' i₁) = cvar (colDelete M i) := by
        dsimp only [M']; rw [← hik]
        generalize k = t
        induction t with
        | zero => simp
        | succ t ih =>
          have hsucc : Fin.ofNat (r + 3) (t + 1) = Fin.ofNat (r + 3) t + 1 :=
            Fin.ext (by simp [Fin.ofNat, Fin.val_add])
          rw [Function.iterate_succ_apply', hsucc, ← add_assoc]
          have hprev : cycPrev (i + Fin.ofNat (r + 3) t + 1) = i + Fin.ofNat (r + 3) t := by
            rw [cycPrev_eq_sub_one, add_sub_cancel_right]
          have hstep : ∀ (A : Matrix (Fin 2) (Fin (r + 3)) ℝ) (j : Fin (r + 3)),
              cvar (colDelete (colShift A) j) = cvar (colDelete A (cycPrev j)) := by
            intro A j
            induction j using Fin.cases with
            | zero => rw [cycPrev_zero, colDelete_colShift_zero]
            | succ q =>
              rw [cycPrev_succ, colDelete_colShift_succ]
              exact cvar_colShift_iterate 1 (colDelete A q.castSucc)
          rw [hstep, hprev, ih]
      rw [← hc_hs1, ← hc_eq]
      let i₂ : Fin (r + 3) := ⟨2, by omega⟩
      have h01_rot : finRotate (r + 3) 0 = i₁ := Fin.ext (by rw [finRotate_val_mod]; simp [i₁])
      have h12_rot : finRotate (r + 3) i₁ = i₂ := Fin.ext (by rw [finRotate_val_mod]; simp [i₁, i₂])
      rcases le_total (colArg (M'.col 0)) (colArg (M'.col i₁)) with h01 | h10 <;>
        rcases le_total (colArg (M'.col i₁)) (colArg (M'.col i₂)) with h12 | h21
      · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inl ⟨h01, h12⟩)]
      · by_cases heq12 : colArg (M'.col i₁) = colArg (M'.col i₂)
        · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inl ⟨h01, heq12.le⟩)]
        · by_cases heq01 : colArg (M'.col 0) = colArg (M'.col i₁)
          · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inr ⟨h21, heq01.ge⟩)]
          · have hlt01 : colArg (M'.col 0) < colArg (M'.col i₁) := lt_of_le_of_ne h01 heq01
            have hlt21 : colArg (M'.col i₂) < colArg (M'.col i₁) :=
              lt_of_le_of_ne h21 (Ne.symm heq12)
            have hd01 : 0 < det2 (M'.col 0) (M'.col i₁) :=
              (colArg_lt_iff_det2_pos (hM' 0 0) (hM' 1 0) (hnz' 0)
                (hM' 0 i₁) (hM' 1 i₁) (hnz' i₁)).mp hlt01
            have hd21 : 0 < det2 (M'.col i₂) (M'.col i₁) :=
              (colArg_lt_iff_det2_pos (hM' 0 i₂) (hM' 1 i₂) (hnz' i₂)
                (hM' 0 i₁) (hM' 1 i₁) (hnz' i₁)).mp hlt21
            apply cvar_colDelete_one_le_of_neg_mul M'
            simp only [cyclicMinor_fin_two, h01_rot]
            change det2 (M'.col 0) (M'.col i₁) * det2 (M'.col i₁) (M'.col i₂) < 0
            rw [det2_swap (M'.col i₁) (M'.col i₂)]
            exact mul_neg_of_pos_of_neg hd01 (neg_lt_zero.mpr hd21)
      · by_cases heq12 : colArg (M'.col i₁) = colArg (M'.col i₂)
        · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inr ⟨heq12.ge, h10⟩)]
        · by_cases heq01 : colArg (M'.col 0) = colArg (M'.col i₁)
          · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inl ⟨heq01.le, h12⟩)]
          · have hlt10 : colArg (M'.col i₁) < colArg (M'.col 0) :=
              lt_of_le_of_ne h10 (Ne.symm heq01)
            have hlt12 : colArg (M'.col i₁) < colArg (M'.col i₂) := lt_of_le_of_ne h12 heq12
            have hd10 : 0 < det2 (M'.col i₁) (M'.col 0) :=
              (colArg_lt_iff_det2_pos (hM' 0 i₁) (hM' 1 i₁) (hnz' i₁)
                (hM' 0 0) (hM' 1 0) (hnz' 0)).mp hlt10
            have hd12 : 0 < det2 (M'.col i₁) (M'.col i₂) :=
              (colArg_lt_iff_det2_pos (hM' 0 i₁) (hM' 1 i₁) (hnz' i₁)
                (hM' 0 i₂) (hM' 1 i₂) (hnz' i₂)).mp hlt12
            apply cvar_colDelete_one_le_of_neg_mul M'
            simp only [cyclicMinor_fin_two, h01_rot]
            change det2 (M'.col 0) (M'.col i₁) * det2 (M'.col i₁) (M'.col i₂) < 0
            rw [det2_swap (M'.col 0) (M'.col i₁)]
            exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd10) hd12
      · rw [cvar_colDelete_one_eq_of_monotone M' hM' hnz' (Or.inr ⟨h21, h10⟩)]

private theorem cvar_colJoin_le {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 2)) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin (n + 2), M.col j ≠ 0) (i : Fin (n + 1)) :
    cvar (colJoin M i) ≤ cvar M := by
  let u := M.col i.castSucc
  let w := M.col i.succ
  have huw : u + w ≠ 0 := by
    intro h0; apply hnz i.castSucc; ext r
    have hr := congrFun h0 r
    simp only [Pi.add_apply, Pi.zero_apply, u, w, Matrix.col_apply] at hr
    have hu0 := hM r i.castSucc
    have hw0 := hM r i.succ
    change M r i.castSucc = 0; linarith
  let M_ins : Matrix (Fin 2) (Fin (n + 3)) ℝ := Matrix.of fun r j ↦
    if hle : j.val ≤ i.val then M r ⟨j.val, by omega⟩
    else if heq : j.val = i.val + 1 then u r + w r
    else M r ⟨j.val - 1, by omega⟩
  have hM_ins : IsNonnegMatrix M_ins := by
    intro r j
    simp only [M_ins, Matrix.of_apply]
    split_ifs
    · exact hM r _
    · exact add_nonneg (hM r _) (hM r _)
    · exact hM r _
  have hnz_ins : ∀ j : Fin (n + 3), M_ins.col j ≠ 0 := by
    intro j h0
    simp only [M_ins] at h0
    by_cases hle : j.val ≤ i.val
    · apply hnz ⟨j.val, by omega⟩; ext r
      have := congrFun h0 r; simpa [hle] using this
    · by_cases heq : j.val = i.val + 1
      · apply huw; ext r
        have := congrFun h0 r; simpa [hle, heq] using this
      · apply hnz ⟨j.val - 1, by omega⟩; ext r
        have := congrFun h0 r; simpa [hle, heq] using this
  let idx : Fin (n + 3) := ⟨i.val + 1, by omega⟩
  have hprev_val : (cycPrev idx).val = i.val := by
    rw [cycPrev_eq_sub_one, Fin.val_sub]
    simp only [idx, Fin.val_one]
    have hdecomp : n + 2 + 1 - 1 + (i.val + 1) = i.val + (n + 2 + 1) := by omega
    rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnext_val : (cycNext idx).val = i.val + 2 := by
    rw [cycNext_eq_add_one, Fin.val_add]
    simp [idx, Nat.mod_eq_of_lt (by omega : i.val + 2 < n + 3)]
  have hcol_prev : M_ins.col (cycPrev idx) = u := by
    ext r; simp only [M_ins, Matrix.col_apply, Matrix.of_apply, hprev_val, le_refl, ↓reduceDIte]
    rfl
  have hcol_idx : M_ins.col idx = u + w := by
    ext r
    have hnle : ¬ (idx.val ≤ i.val) := by simp [idx]
    simp only [M_ins, Matrix.col_apply, Matrix.of_apply, hnle, ↓reduceDIte, idx]
    rfl
  have hcol_next : M_ins.col (cycNext idx) = w := by
    ext r
    have hnle : ¬ (i.val + 2 ≤ i.val) := by omega
    have hne : ¬ (i.val + 2 = i.val + 1) := by omega
    simp only [M_ins, Matrix.col_apply, Matrix.of_apply, hnext_val, hnle, hne, ↓reduceDIte]
    rfl
  have hmono :
      (colArg (M_ins.col (cycPrev idx)) ≤ colArg (M_ins.col idx) ∧
        colArg (M_ins.col idx) ≤ colArg (M_ins.col (cycNext idx))) ∨
      (colArg (M_ins.col (cycNext idx)) ≤ colArg (M_ins.col idx) ∧
        colArg (M_ins.col idx) ≤ colArg (M_ins.col (cycPrev idx))) := by
    rw [hcol_prev, hcol_idx, hcol_next]
    have hbtw := colArg_add_between (hM 0 i.castSucc) (hM 1 i.castSucc) (hnz i.castSucc)
      (hM 0 i.succ) (hM 1 i.succ) (hnz i.succ)
    rcases le_total (colArg u) (colArg w) with huw_le | hwu_le
    · exact Or.inl (hbtw.2.1 huw_le)
    · exact Or.inr (hbtw.2.2 hwu_le)
  have hdel_mid : colDelete M_ins idx = M := by
    ext r j
    simp only [colDelete_apply, M_ins, Matrix.of_apply]
    by_cases hle : j.val ≤ i.val
    · have hlt : j.castSucc < idx := by rw [Fin.lt_def]; simp [idx]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      simp [hle]
    · have hge : idx ≤ j.castSucc := by rw [Fin.le_def]; simp [idx]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hnle : ¬ (j.val + 1 ≤ i.val) := by omega
      have hne : ¬ (j.val = i.val) := by omega
      simp [hnle, hne]
  have hc_ins : cvar M_ins = cvar M := by
    have hred := (lem_2xm_reduction M_ins hM_ins hnz_ins idx hmono).2.2
    rw [hdel_mid] at hred
    exact hred.symm
  let M_del1 := colDelete M_ins i.castSucc.castSucc
  have hM_del1 : IsNonnegMatrix M_del1 := fun r j ↦ hM_ins r _
  have hnz_del1 : ∀ j : Fin (n + 2), M_del1.col j ≠ 0 := fun j hj ↦
    hnz_ins _ (by ext r; exact congrFun hj r)
  have hc_del1 : cvar M_del1 ≤ cvar M_ins :=
    cvar_colDelete_le M_ins hM_ins hnz_ins i.castSucc.castSucc
  have hdel_join : colDelete M_del1 i.succ = colJoin M i := by
    ext r j
    simp only [M_del1, colDelete_apply, M_ins, Matrix.of_apply, colJoin_apply]
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · have h1 : j.castSucc < i.succ := by rw [Fin.lt_def]; simp; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      have h2 : j.castSucc.castSucc < i.castSucc.castSucc := by rw [Fin.lt_def]; simp; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h2]
      simp [hlt, Nat.le_of_lt hlt]
    · have h1 : j.castSucc < i.succ := by rw [Fin.lt_def]; simp; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      have h2 : i.castSucc.castSucc ≤ j.castSucc.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h2]
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> try omega
      simp only [u, w, Matrix.col_apply]
      rfl
    · have h1 : i.succ ≤ j.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1]
      have h2 : i.castSucc.castSucc ≤ j.succ.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h2]
      have hnle : ¬ (j.val + 1 + 1 ≤ i.val) := by omega
      have hne1 : ¬ (j.val + 1 + 1 = i.val + 1) := by omega
      have hnlt : ¬ (j.val < i.val) := by omega
      have hne : ¬ (j.val = i.val) := by omega
      simp only [Fin.val_succ, hnle, hne1, hnlt, hne, ↓reduceDIte, ↓reduceIte]
      rfl
  rw [← hdel_join]
  exact (cvar_colDelete_le M_del1 hM_del1 hnz_del1 i.succ).trans (hc_del1.trans hc_ins.le)

private theorem cvar_ofColList_eq_of_eq {m : ℕ} {L₁ L₂ : List (Fin m → ℝ)} (h : L₁ = L₂) :
    cvar (ofColList L₁) = cvar (ofColList L₂) := by
  subst h; rfl

private theorem ofColList_isNonneg_of_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) {L : List (Fin m → ℝ)} (hL : nonzeroColList M = L) :
    IsNonnegMatrix (ofColList L) := by
  subst hL; exact nonzeroColsMatrix_isNonneg hM

private theorem ofColList_col_ne_zero_of_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {L : List (Fin m → ℝ)} (hL : nonzeroColList M = L) (j : Fin L.length) :
    (ofColList L).col j ≠ 0 := by
  subst hL; exact nonzeroColsMatrix_col_ne_zero M j

private theorem cvar_nonzeroColsMatrix_colShiftLeft_le {n : ℕ}
    (M : Matrix (Fin 2) (Fin n) ℝ) :
    cvar (nonzeroColsMatrix (colShiftLeft M)) ≤ cvar (nonzeroColsMatrix M) := by
  cases n with
  | zero =>
    rw [cvar_def, vecCvar_def]
    simp [nonzeroColList, colList]
  | succ m =>
    let v₀ := M.col 0
    let L := List.ofFn fun j : Fin m ↦ M.col j.succ
    have hcolM : colList M = v₀ :: L := by
      apply List.ext_getElem
      · simp [colList, L]
      · intro k hk₁ hk₂
        cases k with
        | zero => simp [colList_getElem, v₀]
        | succ k => simp [colList_getElem, L]
    have hcolS : colList (colShiftLeft M) = L ++ [v₀] := by
      apply List.ext_getElem
      · simp [colList, L]
      · intro k hk₁ hk₂
        simp only [colList, List.length_ofFn] at hk₁
        by_cases hlt : k < m
        · rw [List.getElem_append_left (by simp only [L, List.length_ofFn]; exact hlt)]
          simp only [colList_getElem, L, List.getElem_ofFn]
          ext r
          simp only [colShiftLeft_apply, Matrix.col_apply]
          congr 1; apply Fin.ext
          rw [finRotate_val_of_lt_last _ (by simp; omega)]
          rfl
        · have hk_eq : k = m := by omega
          subst hk_eq
          rw [List.getElem_append_right (by simp [L])]
          simp only [L, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, colList_getElem, v₀]
          ext r
          simp only [colShiftLeft_apply, Matrix.col_apply]
          congr 1; apply Fin.ext
          rw [finRotate_val_mod, Nat.mod_self]
          rfl
    by_cases hv₀ : v₀ = 0
    · have hlist_eq : nonzeroColList (colShiftLeft M) = nonzeroColList M := by
        change filterNonzeroCols (colList (colShiftLeft M)) = filterNonzeroCols (colList M)
        rw [hcolS, hcolM, hv₀, filterNonzeroCols_append, filterNonzeroCols_cons_zero,
          filterNonzeroCols_cons_zero]
        simp [filterNonzeroCols]
      exact (cvar_ofColList_eq_of_eq hlist_eq).le
    · let L' := filterNonzeroCols L
      have hL_M : nonzeroColList M = v₀ :: L' := by
        change filterNonzeroCols (colList M) = v₀ :: L'
        rw [hcolM, filterNonzeroCols_cons_of_ne_zero hv₀]
      have hL_S : nonzeroColList (colShiftLeft M) = L' ++ [v₀] := by
        change filterNonzeroCols (colList (colShiftLeft M)) = L' ++ [v₀]
        rw [hcolS, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hv₀]
        rfl
      have hlen_eq : (L' ++ [v₀]).length = (v₀ :: L').length := by simp
      have hshift_eq : ofColList (L' ++ [v₀]) =
          (colShiftLeft (ofColList (v₀ :: L'))).submatrix id (finCongr hlen_eq) := by
        ext r j
        simp only [ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
          colShiftLeft_apply]
        let j' : Fin (v₀ :: L').length := Fin.cast hlen_eq j
        by_cases hlt : j.val < L'.length
        · rw [List.getElem_append_left hlt]
          have hrot_val : (finRotate (v₀ :: L').length j').val = j.val + 1 := by
            rw [finRotate_val_mod, Nat.mod_eq_of_lt (by simp [j']; omega)]; simp [j']
          have hget : (v₀ :: L')[(finRotate (v₀ :: L').length j').val] = L'[j.val] :=
            (list_getElem_congr (L₂ := v₀ :: L') (k₂ := j.val + 1) (by simp; omega)
              rfl hrot_val).trans (List.getElem_cons_succ _ _ _ _)
          rw [hget]
        · have hj_eq : j.val = L'.length := by
            have hlt' : j.val < L'.length + 1 := by simpa using j.isLt
            omega
          rw [List.getElem_append_right (by omega)]
          have hrot_val : (finRotate (v₀ :: L').length j').val = 0 := by
            rw [finRotate_val_mod]
            have hval : j'.val + 1 = (v₀ :: L').length := by simp [j', hj_eq]
            rw [hval, Nat.mod_self]
          have hget : (v₀ :: L')[(finRotate (v₀ :: L').length j').val] = v₀ :=
            (list_getElem_congr (L₂ := v₀ :: L') (k₂ := 0) (by simp) rfl hrot_val).trans
              (List.getElem_cons_zero _ _ _)
          have h0' : [v₀][j.val - L'.length]'(by rw [hj_eq]; simp) = v₀ :=
            (list_getElem_congr (L₂ := [v₀]) (k₂ := 0) (by simp) rfl (by rw [hj_eq]; simp)).trans
              (List.getElem_cons_zero _ _ _)
          rw [h0']
          exact congrFun hget.symm r
      have hc_S : cvar (ofColList (L' ++ [v₀])) = cvar (ofColList (v₀ :: L')) := by
        rw [hshift_eq, cvar_submatrix_finCongr, colShiftLeft_def, cvar_submatrix_finRotate]
      exact le_of_eq
        (((cvar_ofColList_eq_of_eq hL_S).trans hc_S).trans (cvar_ofColList_eq_of_eq hL_M).symm)

private theorem cvar_nonzeroColsMatrix_le_of_colOpStep {n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin 2) (Fin n₁) ℝ} {M₂ : Matrix (Fin 2) (Fin n₂) ℝ}
    (hM₁ : IsNonnegMatrix M₁) (hstep : ColOpStep M₁ M₂) :
    cvar (nonzeroColsMatrix M₂) ≤ cvar (nonzeroColsMatrix M₁) := by
  cases hstep with
  | @join n A i =>
    let u := Matrix.col A i.castSucc
    let w := Matrix.col A i.succ
    have hsplit : colList A =
        (colList A).take i.val ++ u :: w :: (colList A).drop (i.val + 2) := by
      have hi1 : i.val < (colList A).length := by simp [colList]
      have hi2 : i.val + 1 < (colList A).length := by simp [colList]; omega
      have h1 : (colList A).drop i.val = u :: (colList A).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi1]
        simp only [colList_getElem]; rfl
      have h2 : (colList A).drop (i.val + 1) = w :: (colList A).drop (i.val + 2) := by
        rw [List.drop_eq_getElem_cons hi2]
        simp only [colList_getElem]; rfl
      conv_lhs => rw [← List.take_append_drop i.val (colList A), h1, h2]
    have hsplit_join : colList (colJoin A i) =
        (colList A).take i.val ++ (u + w) :: (colList A).drop (i.val + 2) := by
      apply List.ext_getElem
      · simp [colList]; omega
      · intro k hk₁ hk₂
        simp only [colList, List.length_ofFn] at hk₁
        rcases lt_trichotomy k i.val with hlt | heq | hgt
        · rw [List.getElem_append_left (by simp [colList]; omega), List.getElem_take]
          simp only [colList_getElem]
          ext r; simp [colJoin_apply, hlt]
        · subst k
          rw [List.getElem_append_right (List.length_take_le i.val (colList A))]
          have htake_len : ((colList A).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]; omega
          simp only [htake_len, Nat.sub_self, List.getElem_cons_zero, colList_getElem]
          ext r; simp [colJoin_apply, u, w]; rfl
        · rw [List.getElem_append_right (by simp [colList]; omega)]
          have htake_len : ((colList A).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]; omega
          have hsub_pos : k - ((colList A).take i.val).length = (k - i.val - 1) + 1 := by omega
          simp only [hsub_pos, List.getElem_cons_succ, List.getElem_drop, colList_getElem]
          ext r
          simp only [colJoin_apply, Matrix.col_apply]
          split_ifs with h1 h2
          · omega
          · omega
          · congr 1; apply Fin.ext; simp; omega
    by_cases hu : u = 0
    · have hlist_eq : nonzeroColList (colJoin A i) = nonzeroColList A := by
        change filterNonzeroCols (colList (colJoin A i)) = filterNonzeroCols (colList A)
        conv_lhs => rw [hsplit_join]
        conv_rhs => rw [hsplit]
        rw [filterNonzeroCols_append, filterNonzeroCols_append, hu, zero_add,
          filterNonzeroCols_cons_zero]
      exact (cvar_ofColList_eq_of_eq hlist_eq).le
    · by_cases hw : w = 0
      · have hlist_eq : nonzeroColList (colJoin A i) = nonzeroColList A := by
          change filterNonzeroCols (colList (colJoin A i)) = filterNonzeroCols (colList A)
          conv_lhs => rw [hsplit_join]
          conv_rhs => rw [hsplit]
          rw [filterNonzeroCols_append, filterNonzeroCols_append, hw, add_zero,
            filterNonzeroCols_cons_of_ne_zero hu, filterNonzeroCols_cons_of_ne_zero hu,
            filterNonzeroCols_cons_zero]
        exact (cvar_ofColList_eq_of_eq hlist_eq).le
      · have huw : u + w ≠ 0 := by
          intro hsum; apply hu; ext r
          have hr : u r + w r = 0 := congrFun hsum r
          have hu0 : 0 ≤ u r := hM₁ r i.castSucc
          have hw0 : 0 ≤ w r := hM₁ r i.succ
          change u r = 0; linarith
        let L₁ := filterNonzeroCols ((colList A).take i.val)
        let L₂ := filterNonzeroCols ((colList A).drop (i.val + 2))
        have hL_A : nonzeroColList A = L₁ ++ u :: w :: L₂ := by
          change filterNonzeroCols (colList A) = L₁ ++ u :: w :: L₂
          rw [hsplit, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hu,
            filterNonzeroCols_cons_of_ne_zero hw]
        have hL_J : nonzeroColList (colJoin A i) = L₁ ++ (u + w) :: L₂ := by
          change filterNonzeroCols (colList (colJoin A i)) = L₁ ++ (u + w) :: L₂
          rw [hsplit_join, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero huw]
        let M_A := ofColList (L₁ ++ u :: w :: L₂)
        have hlen_MA : (L₁ ++ u :: w :: L₂).length = L₁.length + L₂.length + 2 := by simp; omega
        have hM_A_nonneg : IsNonnegMatrix M_A := ofColList_isNonneg_of_eq hM₁ hL_A
        have hM_A_nz : ∀ j, M_A.col j ≠ 0 := ofColList_col_ne_zero_of_eq A hL_A
        have hjoin_eq : ofColList (L₁ ++ (u + w) :: L₂) =
            (colJoin (n := L₁.length + L₂.length)
              (M_A.submatrix id (finCongr hlen_MA.symm))
              ⟨L₁.length, by omega⟩).submatrix id
              (finCongr (by simp; omega)) := by
          ext r j
          dsimp only [M_A]
          simp only [ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
            Fin.val_cast, colJoin_apply]
          rcases lt_trichotomy j.val L₁.length with hlt | heq | hgt
          · simp [hlt, List.getElem_append_left]
          · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
            have h0 : (L₁ ++ (u + w) :: L₂)[j.val]'(j.isLt) = u + w :=
              (list_getElem_congr (L₂ := L₁ ++ (u + w) :: L₂) (k₂ := L₁.length)
                (by simp) rfl heq).trans <| by
                rw [List.getElem_append_right (le_refl _)]; simp
            have h1 : (L₁ ++ u :: w :: L₂)[L₁.length]'(by simp) = u := by
              rw [List.getElem_append_right (le_refl _)]; simp
            have h2 : (L₁ ++ u :: w :: L₂)[L₁.length + 1]'(by simp) = w := by
              rw [List.getElem_append_right (by omega)]; simp
            rw [h0, h1, h2]; rfl
          · have hnlt : ¬ (j.val < L₁.length) := by omega
            have hne : ¬ (j.val = L₁.length) := by omega
            simp only [hnlt, hne, ↓reduceIte]
            have hidx : j.val - L₁.length - 1 < L₂.length := by
              have hlt' : j.val < L₁.length + (L₂.length + 1) := by simpa using j.isLt
              omega
            have hL : (L₁ ++ (u + w) :: L₂)[j.val]'(j.isLt) = L₂[j.val - L₁.length - 1] := by
              rw [List.getElem_append_right (by omega)]
              have hs : j.val - L₁.length = (j.val - L₁.length - 1) + 1 := by omega
              exact (list_getElem_congr (L₂ := (u + w) :: L₂)
                (k₂ := (j.val - L₁.length - 1) + 1) (by simp; omega) rfl hs).trans
                (List.getElem_cons_succ _ _ _ _)
            have hR : (L₁ ++ u :: w :: L₂)[j.val + 1]'(by simp; omega) =
                L₂[j.val - L₁.length - 1] := by
              rw [List.getElem_append_right (by omega)]
              have hs : j.val + 1 - L₁.length = (j.val - L₁.length - 1) + 2 := by omega
              exact (list_getElem_congr (L₂ := u :: w :: L₂)
                (k₂ := (j.val - L₁.length - 1) + 2) (by simp; omega) rfl hs).trans
                ((List.getElem_cons_succ _ _ _ _).trans (List.getElem_cons_succ _ _ _ _))
            rw [hL, hR]
        have hc_MA : cvar M_A = cvar (nonzeroColsMatrix A) := (cvar_ofColList_eq_of_eq hL_A).symm
        have hc_MA' : cvar (M_A.submatrix id (finCongr hlen_MA.symm)) = cvar M_A :=
          cvar_submatrix_finCongr M_A hlen_MA.symm
        have hc_J : cvar (ofColList (L₁ ++ (u + w) :: L₂)) ≤
            cvar (M_A.submatrix id (finCongr hlen_MA.symm)) := by
          rw [hjoin_eq, cvar_submatrix_finCongr]
          exact cvar_colJoin_le _ (fun r j ↦ hM_A_nonneg r _)
            (fun j hj ↦ hM_A_nz _ (by ext r; exact congrFun hj r))
            ⟨L₁.length, by omega⟩
        exact (cvar_ofColList_eq_of_eq hL_J).trans_le (hc_J.trans (hc_MA'.trans hc_MA).le)
  | double _ i =>
    let u := Matrix.col M₁ i
    have hsplit : colList M₁ =
        (colList M₁).take i.val ++ u :: (colList M₁).drop (i.val + 1) := by
      conv_lhs => rw [← List.take_append_drop i.val (colList M₁)]
      have hi_lt : i.val < (colList M₁).length := by simp [colList]
      rw [List.drop_eq_getElem_cons hi_lt]; simp only [colList_getElem]; rfl
    have hsplit_dbl : colList (colDouble M₁ i) =
        (colList M₁).take i.val ++ u :: u :: (colList M₁).drop (i.val + 1) := by
      apply List.ext_getElem
      · simp [colList]; omega
      · intro k hk₁ hk₂
        simp only [colList, List.length_ofFn] at hk₁
        rcases lt_trichotomy k i.val with hlt | heq | hgt
        · rw [List.getElem_append_left (by simp [colList]; omega), List.getElem_take]
          simp only [colList_getElem]
          ext r; simp [colDouble_apply, Nat.le_of_lt hlt]
        · subst k
          rw [List.getElem_append_right (List.length_take_le i.val (colList M₁))]
          have htake_len : ((colList M₁).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]
          simp only [htake_len, Nat.sub_self, List.getElem_cons_zero, colList_getElem]
          ext r; simp [colDouble_apply, u]
        · rw [List.getElem_append_right (by simp [colList]; omega)]
          have htake_len : ((colList M₁).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]
          have hsub_pos : k - ((colList M₁).take i.val).length = (k - i.val - 1) + 1 := by omega
          by_cases hk1 : k - i.val - 1 = 0
          · simp only [hsub_pos, hk1, List.getElem_cons_succ, List.getElem_cons_zero,
              colList_getElem]
            ext r; have hk_eq : k = i.val + 1 := by omega
            simp [colDouble_apply, hk_eq, u]
          · have hsub2 : k - i.val - 1 = (k - i.val - 2) + 1 := by omega
            simp only [hsub_pos, hsub2, List.getElem_cons_succ, List.getElem_drop, colList_getElem]
            ext r
            have hnle : ¬ (k ≤ i.val) := by omega
            simp only [colDouble_apply, Matrix.col_apply, hnle, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
    by_cases hu : u = 0
    · have hlist_eq : nonzeroColList (colDouble M₁ i) = nonzeroColList M₁ := by
        change filterNonzeroCols (colList (colDouble M₁ i)) = filterNonzeroCols (colList M₁)
        conv_lhs => rw [hsplit_dbl]
        conv_rhs => rw [hsplit]
        rw [filterNonzeroCols_append, filterNonzeroCols_append, hu,
          filterNonzeroCols_cons_zero]
      exact (cvar_ofColList_eq_of_eq hlist_eq).le
    · let L₁ := filterNonzeroCols ((colList M₁).take i.val)
      let L₂ := filterNonzeroCols ((colList M₁).drop (i.val + 1))
      have hL_A : nonzeroColList M₁ = L₁ ++ u :: L₂ := by
        change filterNonzeroCols (colList M₁) = L₁ ++ u :: L₂
        rw [hsplit, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hu]
      have hL_D : nonzeroColList (colDouble M₁ i) = L₁ ++ u :: u :: L₂ := by
        change filterNonzeroCols (colList (colDouble M₁ i)) = L₁ ++ u :: u :: L₂
        rw [hsplit_dbl, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hu,
          filterNonzeroCols_cons_of_ne_zero hu]
      let M_A := ofColList (L₁ ++ u :: L₂)
      have hlen_MA : (L₁ ++ u :: L₂).length = L₁.length + L₂.length + 1 := by simp; omega
      have hdbl_eq : ofColList (L₁ ++ u :: u :: L₂) =
          (colDouble (n := L₁.length + L₂.length + 1)
            (M_A.submatrix id (finCongr hlen_MA.symm))
            ⟨L₁.length, by omega⟩).submatrix id
            (finCongr (by simp; omega)) := by
        ext r j
        dsimp only [M_A]
        simp only [ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
          Fin.val_cast, colDouble_apply]
        split_ifs with hle
        · rcases lt_or_eq_of_le hle with hlt | heq
          · simp [hlt, List.getElem_append_left]
          · have hL : (L₁ ++ u :: u :: L₂)[j.val]'(j.isLt) = u :=
              (list_getElem_congr (L₂ := L₁ ++ u :: u :: L₂) (k₂ := L₁.length)
                (by simp) rfl heq).trans <| by
                rw [List.getElem_append_right (le_refl _)]; simp
            have hR : (L₁ ++ u :: L₂)[j.val]'(by simp; omega) = u :=
              (list_getElem_congr (L₂ := L₁ ++ u :: L₂) (k₂ := L₁.length)
                (by simp) rfl heq).trans <| by
                rw [List.getElem_append_right (le_refl _)]; simp
            rw [hL, hR]
        · have hgt' : L₁.length < j.val := Nat.lt_of_not_ge hle
          have hge : L₁.length ≤ j.val := Nat.le_of_lt hgt'
          have hge1 : L₁.length ≤ j.val - 1 := Nat.le_sub_one_of_lt hgt'
          have hpos_d : 1 ≤ j.val - L₁.length := Nat.sub_pos_of_lt hgt'
          have hidx_lt : j.val - L₁.length - 1 < (u :: L₂).length := by
            have hjlt := j.isLt
            simp only [List.length_append, List.length_cons] at hjlt ⊢
            have h1 := Nat.sub_add_cancel hge
            have h2 := Nat.sub_add_cancel hpos_d
            omega
          have hL : (L₁ ++ u :: u :: L₂)[j.val]'(j.isLt) =
              (u :: L₂)[j.val - L₁.length - 1]'hidx_lt := by
            rw [List.getElem_append_right hge]
            have hs : j.val - L₁.length = (j.val - L₁.length - 1) + 1 :=
              (Nat.sub_add_cancel hpos_d).symm
            have hb : (j.val - L₁.length - 1) + 1 < (u :: u :: L₂).length := by
              simp only [List.length_cons] at hidx_lt ⊢; omega
            exact (list_getElem_congr (L₂ := u :: u :: L₂)
              (k₂ := (j.val - L₁.length - 1) + 1) hb rfl hs).trans
              (List.getElem_cons_succ _ _ _ _)
          have hR : (L₁ ++ u :: L₂)[j.val - 1]'(by
              have hjlt := j.isLt
              simp only [List.length_append, List.length_cons] at hjlt ⊢; omega) =
              (u :: L₂)[j.val - L₁.length - 1]'hidx_lt := by
            rw [List.getElem_append_right hge1]
            exact list_getElem_congr (L₂ := u :: L₂)
              (k₂ := j.val - L₁.length - 1) hidx_lt rfl (Nat.sub_right_comm _ _ _)
          rw [hL, hR]
      have hc_MA : cvar M_A = cvar (nonzeroColsMatrix M₁) := (cvar_ofColList_eq_of_eq hL_A).symm
      have hc_D : cvar (ofColList (L₁ ++ u :: u :: L₂)) = cvar M_A := by
        rw [hdbl_eq, cvar_submatrix_finCongr, cvar_colDouble_eq, cvar_submatrix_finCongr]
      exact ((cvar_ofColList_eq_of_eq hL_D).trans (hc_D.trans hc_MA)).le
  | shift _ =>
    cases n₁ with
    | zero =>
      rw [cvar_def, vecCvar_def]
      simp [nonzeroColList, colList]
    | succ m =>
      have hshift_eq : colShift M₁ = colShiftLeft^[m] M₁ := by
        ext r j
        have hiter : ∀ (t : ℕ) (B : Matrix (Fin 2) (Fin (m + 1)) ℝ) (col : Fin (m + 1)),
            (colShiftLeft^[t] B) r col =
              B r ⟨(col.val + t) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
          intro t
          induction t with
          | zero => intro B col; simp [Nat.mod_eq_of_lt col.isLt]
          | succ t ih =>
            intro B col
            rw [Function.iterate_succ_apply', colShiftLeft_apply, ih]
            congr 1; apply Fin.ext
            rw [finRotate_val_mod]
            change ((col.val + 1) % (m + 1) + t) % (m + 1) = (col.val + (t + 1)) % (m + 1)
            rw [Nat.mod_add_mod]
            congr 1; omega
        rw [colShift_apply, hiter]
        congr 1; apply Fin.ext
        by_cases hj0 : j.val = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          rw [hj_eq, finRotate_symm_apply]; simp
        · have hne : j ≠ 0 := Fin.ne_of_val_ne hj0
          rw [finRotate_symm_apply, Fin.val_sub_one_of_ne_zero hne]
          have : (j.val + m) % (m + 1) = j.val - 1 := by
            have : j.val + m = (j.val - 1) + (m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact this.symm
      rw [hshift_eq]
      have hiter_le : ∀ t : ℕ,
          cvar (nonzeroColsMatrix (colShiftLeft^[t] M₁)) ≤ cvar (nonzeroColsMatrix M₁) := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          exact (cvar_nonzeroColsMatrix_colShiftLeft_le _).trans ih
      exact hiter_le m
  | @rescale _ _ i a ha =>
    let u := Matrix.col M₁ i
    have hsplit : colList M₁ =
        (colList M₁).take i.val ++ u :: (colList M₁).drop (i.val + 1) := by
      conv_lhs => rw [← List.take_append_drop i.val (colList M₁)]
      have hi_lt : i.val < (colList M₁).length := by simp [colList]
      rw [List.drop_eq_getElem_cons hi_lt]; simp only [colList_getElem]; rfl
    have hsplit_res : colList (colRescale M₁ i a) =
        (colList M₁).take i.val ++ (a • u) :: (colList M₁).drop (i.val + 1) := by
      apply List.ext_getElem
      · simp [colList]; omega
      · intro k hk₁ hk₂
        simp only [colList, List.length_ofFn] at hk₁
        rcases lt_trichotomy k i.val with hlt | heq | hgt
        · rw [List.getElem_append_left (by simp [colList]; omega), List.getElem_take]
          simp only [colList_getElem]
          ext r
          simp only [colRescale_apply, Matrix.col_apply]
          split_ifs with heq'
          · have := congrArg Fin.val heq'; simp at this; omega
          · rfl
        · subst k
          rw [List.getElem_append_right (List.length_take_le i.val (colList M₁))]
          have htake_len : ((colList M₁).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]
          simp only [htake_len, Nat.sub_self, List.getElem_cons_zero, colList_getElem]
          ext r
          simp only [colRescale_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with heq'
          · rfl
          · exact False.elim (heq' trivial)
        · rw [List.getElem_append_right (by simp [colList]; omega)]
          have htake_len : ((colList M₁).take i.val).length = i.val := by
            rw [List.length_take]; simp [colList]
          have hsub_pos : k - ((colList M₁).take i.val).length = (k - i.val - 1) + 1 := by omega
          simp only [hsub_pos, List.getElem_cons_succ, List.getElem_drop, colList_getElem]
          ext r
          simp only [colRescale_apply, Matrix.col_apply]
          split_ifs with heq'
          · have := congrArg Fin.val heq'; simp at this; omega
          · congr 1; apply Fin.ext; simp; omega
    by_cases hu : u = 0
    · have hlist_eq : nonzeroColList (colRescale M₁ i a) = nonzeroColList M₁ := by
        change filterNonzeroCols (colList (colRescale M₁ i a)) = filterNonzeroCols (colList M₁)
        conv_lhs => rw [hsplit_res]
        conv_rhs => rw [hsplit]
        rw [filterNonzeroCols_append, filterNonzeroCols_append, hu, smul_zero,
          filterNonzeroCols_cons_zero]
      exact (cvar_ofColList_eq_of_eq hlist_eq).le
    · let L₁ := filterNonzeroCols ((colList M₁).take i.val)
      let L₂ := filterNonzeroCols ((colList M₁).drop (i.val + 1))
      have hL_A : nonzeroColList M₁ = L₁ ++ u :: L₂ := by
        change filterNonzeroCols (colList M₁) = L₁ ++ u :: L₂
        rw [hsplit, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hu]
      let M_A := ofColList (L₁ ++ u :: L₂)
      have hlen_MA : (L₁ ++ u :: L₂).length = L₁.length + L₂.length + 1 := by simp; omega
      have hM_A_nonneg : IsNonnegMatrix M_A := ofColList_isNonneg_of_eq hM₁ hL_A
      have hM_A_nz : ∀ j, M_A.col j ≠ 0 := ofColList_col_ne_zero_of_eq M₁ hL_A
      have hc_MA : cvar M_A = cvar (nonzeroColsMatrix M₁) := (cvar_ofColList_eq_of_eq hL_A).symm
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hL_R : nonzeroColList (colRescale M₁ i 0) = L₁ ++ L₂ := by
          change filterNonzeroCols (colList (colRescale M₁ i 0)) = L₁ ++ L₂
          rw [hsplit_res, filterNonzeroCols_append, zero_smul, filterNonzeroCols_cons_zero]
        let idx_d : Fin (L₁.length + L₂.length + 1) := ⟨L₁.length, by omega⟩
        have hdel_eq : ofColList (L₁ ++ L₂) =
            (colDelete (n := L₁.length + L₂.length)
              (M_A.submatrix id (finCongr hlen_MA.symm))
              idx_d).submatrix id
              (finCongr (by simp)) := by
          ext r j
          dsimp only [M_A, idx_d]
          simp only [ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
            Fin.val_cast, colDelete_apply]
          by_cases hlt : j.val < L₁.length
          · rw [List.getElem_append_left hlt]
            have hsucc : (idx_d.succAbove (Fin.cast (by simp) j)).val = j.val := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [idx_d]; omega)]
              rfl
            have h1 := list_getElem_congr (L₁ := L₁ ++ u :: L₂) (L₂ := L₁ ++ u :: L₂)
              (h₁ := by simp; omega) (by simp; omega) rfl hsucc
            rw [h1, List.getElem_append_left hlt]
          · have hge : L₁.length ≤ j.val := Nat.not_lt.mp hlt
            have hidx : j.val - L₁.length < L₂.length := by
              have hlt' : j.val < L₁.length + L₂.length := by simpa using j.isLt
              omega
            rw [List.getElem_append_right hge]
            have hsucc : (idx_d.succAbove (Fin.cast (by simp) j)).val = j.val + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [idx_d]; omega)]
              rfl
            have h1 := list_getElem_congr (L₁ := L₁ ++ u :: L₂) (L₂ := L₁ ++ u :: L₂)
              (h₁ := by simp; omega) (by simp; omega) rfl hsucc
            rw [h1, List.getElem_append_right (by omega)]
            have hs : j.val + 1 - L₁.length = (j.val - L₁.length) + 1 := by omega
            have h2 := (list_getElem_congr (L₂ := u :: L₂)
              (h₁ := by simp only [List.length_cons]; omega)
              (k₂ := (j.val - L₁.length) + 1) (by simp only [List.length_cons]; omega) rfl hs).trans
              (List.getElem_cons_succ _ _ _ _)
            exact congrFun h2.symm r
        have hc_MA' : cvar (M_A.submatrix id (finCongr hlen_MA.symm)) = cvar M_A :=
          cvar_submatrix_finCongr M_A hlen_MA.symm
        have hc_R : cvar (ofColList (L₁ ++ L₂)) ≤
            cvar (M_A.submatrix id (finCongr hlen_MA.symm)) := by
          rw [hdel_eq, cvar_submatrix_finCongr]
          exact cvar_colDelete_le _ (fun r j ↦ hM_A_nonneg r _)
            (fun j hj ↦ hM_A_nz _ (by ext r; exact congrFun hj r)) idx_d
        exact (cvar_ofColList_eq_of_eq hL_R).trans_le (hc_R.trans (hc_MA'.trans hc_MA).le)
      · have hau : a • u ≠ 0 := smul_ne_zero ha_pos.ne' hu
        have hL_R : nonzeroColList (colRescale M₁ i a) = L₁ ++ (a • u) :: L₂ := by
          change filterNonzeroCols (colList (colRescale M₁ i a)) = L₁ ++ (a • u) :: L₂
          rw [hsplit_res, filterNonzeroCols_append, filterNonzeroCols_cons_of_ne_zero hau]
        let idx_r : Fin (L₁ ++ u :: L₂).length := ⟨L₁.length, by simp⟩
        have hres_eq : ofColList (L₁ ++ (a • u) :: L₂) =
            (colRescale M_A idx_r a).submatrix id (finCongr (by simp)) := by
          ext r j
          dsimp only [M_A, idx_r]
          simp only [ofColList, Matrix.of_apply, Matrix.submatrix_apply, id_eq, finCongr_apply,
            Fin.val_cast, colRescale_apply]
          rcases lt_trichotomy j.val L₁.length with hlt | heq | hgt
          · rw [List.getElem_append_left hlt]
            split_ifs with heq'
            · have := congrArg Fin.val heq'; simp at this; omega
            · rw [List.getElem_append_left hlt]
          · split_ifs with heq'
            · have hL : (L₁ ++ (a • u) :: L₂)[j.val]'(j.isLt) = a • u :=
                (list_getElem_congr (L₂ := L₁ ++ (a • u) :: L₂)
                  (k₂ := L₁.length) (by simp) rfl heq).trans <| by
                  rw [List.getElem_append_right (le_refl _)]; simp
              have hR : (L₁ ++ u :: L₂)[L₁.length]'(by simp) = u := by
                rw [List.getElem_append_right (le_refl _)]; simp
              rw [hL, hR]; rfl
            · exfalso; apply heq'; ext; simp [heq]
          · split_ifs with heq'
            · have := congrArg Fin.val heq'; simp at this; omega
            · have hidx : j.val - L₁.length - 1 < L₂.length := by
                have hlt' : j.val < L₁.length + (L₂.length + 1) := by simpa using j.isLt
                omega
              have hL : (L₁ ++ (a • u) :: L₂)[j.val]'(j.isLt) = L₂[j.val - L₁.length - 1] := by
                rw [List.getElem_append_right (by omega)]
                have hs : j.val - L₁.length = (j.val - L₁.length - 1) + 1 := by omega
                exact (list_getElem_congr (L₂ := (a • u) :: L₂)
                  (k₂ := (j.val - L₁.length - 1) + 1) (by simp; omega) rfl hs).trans
                  (List.getElem_cons_succ _ _ _ _)
              have hR : (L₁ ++ u :: L₂)[j.val]'(by
                  simp only [List.length_append, List.length_cons]; omega) =
                  L₂[j.val - L₁.length - 1] := by
                rw [List.getElem_append_right (by omega)]
                have hs : j.val - L₁.length = (j.val - L₁.length - 1) + 1 := by omega
                exact (list_getElem_congr (L₂ := u :: L₂)
                  (k₂ := (j.val - L₁.length - 1) + 1) (by simp; omega) rfl hs).trans
                  (List.getElem_cons_succ _ _ _ _)
              rw [hL, hR]
        have hc_R : cvar (ofColList (L₁ ++ (a • u) :: L₂)) ≤ cvar M_A := by
          rw [hres_eq, cvar_submatrix_finCongr]
          exact cvar_colRescale_le M_A idx_r ha_pos.le
        exact (cvar_ofColList_eq_of_eq hL_R).trans_le (hc_R.trans hc_MA.le)

private theorem cvar_le_colDelete_of_col_eq_zero {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (hz : M.col i = 0) :
    cvar M ≤ cvar (colDelete M i) := by
  cases n with
  | zero =>
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have h00 : M 0 0 = 0 := congrFun hz 0
    have h10 : M 1 0 = 0 := congrFun hz 1
    have hcm0 : cyclicMinor M 0 = 0 := by
      simp [cyclicMinor_fin_two, h00, h10]
    rw [cvar_def, vecCvar_def, List.ofFn_succ, List.ofFn_zero, hcm0, listCvar_singleton]
    exact Nat.zero_le _
  | succ m =>
    let i₁ : Fin (m + 2) := ⟨1, by omega⟩
    let k : ℕ := (i₁ - i).val
    have hk : Fin.ofNat (m + 2) k = i₁ - i := Fin.ext (Nat.mod_eq_of_lt (i₁ - i).isLt)
    have hik : i + Fin.ofNat (m + 2) k = i₁ := by rw [hk, add_sub_cancel]
    let M' := colShift^[k] M
    have hcol_eq : ∀ x : Fin (m + 2),
        M'.col x = M.col (x - Fin.ofNat (m + 2) k) := fun x ↦ by
      ext r
      simp only [M', colShift_iterate_apply, Matrix.col_apply]
      congr 1; apply Fin.ext
      rw [finRotate_symm_iterate_val, Fin.val_sub]
      simp only [Fin.ofNat, Nat.add_assoc]
      rw [Nat.add_comm x.val _]
    have hi₁_sub : i₁ - Fin.ofNat (m + 2) k = i := by rw [← hik, add_sub_cancel_right]
    have hz' : M'.col i₁ = 0 := by rw [hcol_eq i₁, hi₁_sub, hz]
    have hc_eq : cvar M' = cvar M := cvar_colShift_iterate k M
    have hc_hs1 : cvar (colDelete M' i₁) = cvar (colDelete M i) := by
      dsimp only [M']; rw [← hik]
      generalize k = t
      induction t with
      | zero => simp
      | succ t ih =>
        have hsucc : Fin.ofNat (m + 2) (t + 1) = Fin.ofNat (m + 2) t + 1 :=
          Fin.ext (by simp [Fin.ofNat, Fin.val_add])
        rw [Function.iterate_succ_apply', hsucc, ← add_assoc]
        have hprev : cycPrev (i + Fin.ofNat (m + 2) t + 1) = i + Fin.ofNat (m + 2) t := by
          rw [cycPrev_eq_sub_one, add_sub_cancel_right]
        have hstep : ∀ (A : Matrix (Fin 2) (Fin (m + 2)) ℝ) (j : Fin (m + 2)),
            cvar (colDelete (colShift A) j) = cvar (colDelete A (cycPrev j)) := by
          intro A j
          induction j using Fin.cases with
          | zero => rw [cycPrev_zero, colDelete_colShift_zero]
          | succ q =>
            rw [cycPrev_succ, colDelete_colShift_succ]
            exact cvar_colShift_iterate 1 (colDelete A q.castSucc)
        rw [hstep, hprev, ih]
    rw [← hc_eq, ← hc_hs1]
    have hrot0 : finRotate (m + 2) 0 = i₁ := Fin.ext (by rw [finRotate_val_mod]; simp [i₁])
    have h0i : M' 0 i₁ = 0 := congrFun hz' 0
    have h1i : M' 1 i₁ = 0 := congrFun hz' 1
    have hcm0 : cyclicMinor M' 0 = 0 := by
      simp [cyclicMinor_fin_two, hrot0, h0i, h1i]
    have hcm1 : cyclicMinor M' i₁ = 0 := by
      simp [cyclicMinor_fin_two, h0i, h1i]
    let c := cyclicMinor (colDelete M' i₁) 0
    let tail := List.ofFn fun j : Fin m ↦ cyclicMinor M' j.succ.succ
    have hlistM : List.ofFn (cyclicMinor M') = 0 :: 0 :: tail := by
      apply List.ext_getElem
      · simp [tail]
      · intro k' hk₁ hk₂
        rcases k' with _ | _ | k'
        · simp [hcm0]
        · simpa [i₁] using hcm1
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]; congr 1
    have hsucc0 : i₁.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [i₁])
    have hlistD : List.ofFn (cyclicMinor (colDelete M' i₁)) = c :: tail := by
      apply List.ext_getElem
      · simp [tail]
      · intro k' hk₁ hk₂
        rcases k' with _ | k'
        · simp [c]
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]
          have hk_lt : k' < m := by simp at hk₁; omega
          have hrot_succ : finRotate (m + 1) (⟨k', hk_lt⟩ : Fin m).succ =
              ⟨(k' + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
            ext; rw [finRotate_val_mod]; simp [Nat.add_assoc]
          have hsucc_k : i₁.succAbove (⟨k', hk_lt⟩ : Fin m).succ =
              (⟨k', hk_lt⟩ : Fin m).succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [i₁])
          have hsucc_rot :
              i₁.succAbove (finRotate (m + 1) (⟨k', hk_lt⟩ : Fin m).succ) =
              finRotate (m + 2) (⟨k', hk_lt⟩ : Fin m).succ.succ := by
            rw [hrot_succ]
            ext
            rw [finRotate_val_mod]
            by_cases hlast : k' + 1 = m
            · have hm1 : (k' + 2) % (m + 1) = 0 := by
                have : k' + 2 = m + 1 := by omega
                rw [this, Nat.mod_self]
              have hm2 : ((⟨k', hk_lt⟩ : Fin m).succ.succ.val + 1) % (m + 2) = 0 := by
                simp only [Fin.val_succ]
                have : k' + 1 + 1 + 1 = m + 2 := by omega
                rw [this, Nat.mod_self]
              rw [hm2]
              have h0eq : (⟨(k' + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 :=
                Fin.ext hm1
              rw [h0eq, hsucc0]; rfl
            · have hm1 : (k' + 2) % (m + 1) = k' + 2 := Nat.mod_eq_of_lt (by omega)
              have hm2 : ((⟨k', hk_lt⟩ : Fin m).succ.succ.val + 1) % (m + 2) = k' + 3 := by
                simp only [Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm2]
              have hle : i₁ ≤
                  (⟨(k' + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)).castSucc := by
                rw [Fin.le_def]; simp [i₁, hm1]
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              simp [hm1, Nat.add_assoc]
          simp only [cyclicMinor_fin_two, colDelete_apply]
          have hidx_eq : (⟨k' + 1, by simp at hk₁; omega⟩ : Fin (m + 1)) =
              (⟨k', hk_lt⟩ : Fin m).succ := Fin.ext rfl
          rw [hidx_eq, hsucc_k, hsucc_rot]
    rw [cvar_def, vecCvar_def, hlistM, cvar_def, vecCvar_def, hlistD,
      listCvar_zero_cons, listCvar_zero_cons]
    exact listCvar_le_cons c tail

/-- Cyclic sign variation of a `2 × n` matrix is bounded above by the cyclic sign variation of
its nonzero-column submatrix `nonzeroColsMatrix M`. -/
theorem cvar_le_cvar_nonzeroColsMatrix :
    ∀ {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ),
      cvar M ≤ cvar (nonzeroColsMatrix M)
  | 0, M => by
    obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M (fun j ↦ j.elim0)
    rw [heq, cvar_submatrix_finCongr]
  | k + 1, M => by
    by_cases hall : ∀ j : Fin (k + 1), M.col j ≠ 0
    · obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M hall
      rw [heq, cvar_submatrix_finCongr]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 := cvar_le_colDelete_of_col_eq_zero M i hi
      have ih := cvar_le_cvar_nonzeroColsMatrix (colDelete M i)
      have hlist_eq := nonzeroColList_colDelete_zero M i hi
      have hlen_eq : (nonzeroColList (colDelete M i)).length = (nonzeroColList M).length :=
        congrArg List.length hlist_eq
      have hmat_eq : nonzeroColsMatrix (colDelete M i) =
          (nonzeroColsMatrix M).submatrix id (finCongr hlen_eq) := by
        ext r j
        simp only [nonzeroColsMatrix, ofColList, Matrix.submatrix_apply, id_eq, finCongr_apply]
        have hget : (nonzeroColList (colDelete M i))[j.val] = (nonzeroColList M)[j.val]'(by
            have := j.isLt; omega) := by
          simp [hlist_eq]
        exact congrFun hget r
      rw [hmat_eq, cvar_submatrix_finCongr] at ih
      exact h1.trans ih

/-- **Remark 4.5**: Any matrix `M` constructible from a nonnegative
`2 × n'` matrix `M'` satisfies `cvar (nonzeroColsMatrix M) ≤ cvar (nonzeroColsMatrix M')`. -/
theorem cvar_nonzeroColsMatrix_le_of_isConstructibleFrom {n₂ n₁ : ℕ}
    {M : Matrix (Fin 2) (Fin n₂) ℝ} {M' : Matrix (Fin 2) (Fin n₁) ℝ}
    (hM' : IsNonnegMatrix M') (h : IsConstructibleFrom M M') :
    cvar (nonzeroColsMatrix M) ≤ cvar (nonzeroColsMatrix M') := by
  induction h with
  | refl => exact le_rfl
  | step hstep hrest ih =>
    exact (ih (hstep.isNonnegMatrix hM')).trans (cvar_nonzeroColsMatrix_le_of_colOpStep hM' hstep)

/-- **Remark 4.5**: If `M` is constructible from a nonnegative `2 × n'`
matrix `M'` having no zero columns, then `cvar M ≤ cvar M'` unconditionally. -/
theorem cvar_le_of_isConstructibleFrom {n₂ n₁ : ℕ}
    {M : Matrix (Fin 2) (Fin n₂) ℝ} {M' : Matrix (Fin 2) (Fin n₁) ℝ}
    (hM' : IsNonnegMatrix M') (hnz' : ∀ j : Fin n₁, M'.col j ≠ 0)
    (h : IsConstructibleFrom M M') : cvar M ≤ cvar M' := by
  have h1 := cvar_le_cvar_nonzeroColsMatrix M
  have h2 := cvar_nonzeroColsMatrix_le_of_isConstructibleFrom hM' h
  obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M' hnz'
  rw [heq, cvar_submatrix_finCongr] at h2
  exact h1.trans h2

/-- **Remark 4.5**: Any matrix constructible from a nonnegative `2 × n'`
matrix `M'` with `cvar (nonzeroColsMatrix M') ≤ 2` satisfies `cvar (nonzeroColsMatrix M) ≤ 2`. -/
theorem cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom {n₂ n₁ : ℕ}
    {M : Matrix (Fin 2) (Fin n₂) ℝ} {M' : Matrix (Fin 2) (Fin n₁) ℝ}
    (hM' : IsNonnegMatrix M') (hc' : cvar (nonzeroColsMatrix M') ≤ 2)
    (h : IsConstructibleFrom M M') : cvar (nonzeroColsMatrix M) ≤ 2 :=
  (cvar_nonzeroColsMatrix_le_of_isConstructibleFrom hM' h).trans hc'

/-- **Remark 4.5**: Every `2 × n` matrix constructible from `I₂`
satisfies `cvar (nonzeroColsMatrix M) ≤ 2`, and `cvar M ≤ 2` whenever `M` has no zero columns. -/
theorem cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom_one {n : ℕ}
    {M : Matrix (Fin 2) (Fin n) ℝ}
    (h : IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    cvar (nonzeroColsMatrix M) ≤ 2 := by
  have hM₁ : IsNonnegMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun r j ↦ by
    fin_cases r <;> fin_cases j <;> simp
  have hnz₁ : ∀ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ).col j ≠ 0 := by
    intro j hj
    fin_cases j
    · have := congrFun hj 0; simp at this
    · have := congrFun hj 1; simp at this
  obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero (1 : Matrix (Fin 2) (Fin 2) ℝ) hnz₁
  have hc₁ : cvar (nonzeroColsMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 2 := by
    rw [heq, cvar_submatrix_finCongr]
    simp [cvar_one_fin2]
  exact cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom hM₁ hc₁ h

theorem cvar_le_two_of_isConstructibleFrom_one {n : ℕ}
    {M : Matrix (Fin 2) (Fin n) ℝ} (hnz : ∀ j : Fin n, M.col j ≠ 0)
    (h : IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    cvar M ≤ 2 := by
  have hc := cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom_one h
  obtain ⟨hlen, heq⟩ := nonzeroColsMatrix_eq_of_forall_ne_zero M hnz
  rw [heq, cvar_submatrix_finCongr] at hc
  exact hc

/-- Counterexample showing that without filtering zero columns (or requiring `M'` to have no zero
columns), raw cyclic sign variation need not be monotone under elementary column operations:
joining the first two columns of `M' = !![1, 0, 0, 1, 0; 0, 0, 1, 0, 1]` increases `cvar` from
`2` to `4` (while `cvar (nonzeroColsMatrix _)` remains `4`). -/
theorem exists_zeroCol_cvar_increase_of_isConstructibleFrom :
    ∃ (M' : Matrix (Fin 2) (Fin 5) ℝ) (M : Matrix (Fin 2) (Fin 4) ℝ),
      IsNonnegMatrix M' ∧ IsConstructibleFrom M M' ∧ cvar M' = 2 ∧ cvar M = 4 := by
  let M' : Matrix (Fin 2) (Fin 5) ℝ := !![1, 0, 0, 1, 0; 0, 0, 1, 0, 1]
  let M : Matrix (Fin 2) (Fin 4) ℝ := colJoin M' 0
  refine ⟨M', M, ?_, ?_, ?_, ?_⟩
  · intro r j
    fin_cases r <;> fin_cases j <;> simp [M']
  · exact IsConstructibleFrom.step (ColOpStep.join M' 0) (IsConstructibleFrom.refl M)
  · have hlist : List.ofFn (cyclicMinor M') = [0, 0, -1, 1, -1] := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        have hk : k < 5 := by simpa using hk₁
        rcases k with _ | _ | _ | _ | _ | k
        · simp [M', cyclicMinor_fin_two, finRotate_apply]
        · simp [M', cyclicMinor_fin_two, finRotate_apply]
        · simp [M', cyclicMinor_fin_two, finRotate_apply]
        · simp [M', cyclicMinor_fin_two, finRotate_apply]
        · simp [M', cyclicMinor_fin_two, finRotate_apply]
        · omega
    rw [cvar_def, vecCvar_def, hlist, listCvar_zero_cons, listCvar_zero_cons]
    have hnz : nonzeroList [(-1 : ℝ), 1, -1] = [-1, 1, -1] := by
      rw [nonzeroList_cons_of_ne_zero (by norm_num),
        nonzeroList_cons_of_ne_zero (by norm_num),
        nonzeroList_cons_of_ne_zero (by norm_num), nonzeroList_nil]
    rw [listCvar_def, hnz]
    dsimp only
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      adjSignChanges_cons_cons, adjSignChanges_cons_cons, adjSignChanges_cons_cons]
    norm_num
  · refine cvar_eq_col_card_of_alternating M fun i ↦ ?_
    fin_cases i <;>
      simp [M, M', colJoin_apply, cyclicMinor_fin_two, finRotate_apply]

end CvarMonotonicity

end Papers.arxiv_2503_19275
