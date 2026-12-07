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

public import Papers.arxiv_2503_19275.RankTwoZeroCols
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Maximal Rank 2 Cylindrical Boundary Matrices (Section 4 of arXiv:2503.19275)

This module completes the formalization of Section 4 of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`):

- `Papers.arxiv_2503_19275.cor_2x2_const` (`Corollary 4.8`):
  every nonnegative `2 × n` matrix with nonzero columns and `cvar M ≤ 2` can be constructed from
  a nonnegative `2 × 2` matrix.
- `Papers.arxiv_2503_19275.Thm_main_2xn` (`Theorem 4.9`):
  for a nonnegative `2 × n` real matrix `M` of rank `2` with nonzero columns, `cvar M = 2` if and
  only if `M` can be constructed from `I₂`.
- `Papers.arxiv_2503_19275.Thm_main_2xn_general`:
  generalization allowing zero columns via `cvar (nonzeroColsMatrix M) = 2`.
- Explicit boundary counterexamples (`cvar_drop_under_construction`,
  `rank_two_necessary_in_Thm_main_2xn`, `nonneg_necessary_in_Thm_main_2xn`,
  `nonzero_col_necessary_in_Thm_main_2xn`).
-/

public section

namespace Papers.arxiv_2503_19275

section Corollary48AndTheorem49

/-- **Corollary 4.8**: Let `M = [v₁ | ⋯ | vₙ]` be a nonnegative
`2 × (n + 1)` real matrix with no zero columns. If `cvar M ≤ 2`, then `M` can be constructed from
some nonnegative `2 × 2` real matrix. -/
theorem cor_2x2_const :
    ∀ {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 1)) ℝ),
      IsNonnegMatrix M → (∀ j : Fin (n + 1), M.col j ≠ 0) → cvar M ≤ 2 →
      ∃ M' : Matrix (Fin 2) (Fin 2) ℝ, IsNonnegMatrix M' ∧ IsConstructibleFrom M M'
  | 0, M, hM, _, _ => by
    let M' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r j ↦ if j = 0 then M r 0 else 0
    refine ⟨M', fun r j ↦ by by_cases hj : j = 0 <;> simp [M', hj, hM r 0], ?_⟩
    have hj : colJoin M' 0 = M := by
      ext r j; fin_cases j; simp [M', colJoin_apply]
    rw [← hj]
    exact (ColOpStep.join M' 0).toIsConstructibleFrom
  | 1, M, hM, _, _ => ⟨M, hM, IsConstructibleFrom.refl M⟩
  | k + 2, M, hM, hnz, hc => by
    by_cases hmono_ex : ∃ i : Fin (k + 3),
        (colArg (M.col (cycPrev i)) ≤ colArg (M.col i) ∧
          colArg (M.col i) ≤ colArg (M.col (cycNext i))) ∨
        (colArg (M.col (cycNext i)) ≤ colArg (M.col i) ∧
          colArg (M.col i) ≤ colArg (M.col (cycPrev i)))
    · obtain ⟨i, hmono⟩ := hmono_ex
      obtain ⟨_, hcons, hc_del⟩ := lem_2xm_reduction M hM hnz i hmono
      have hM_del : IsNonnegMatrix (colDelete M i) := fun r j ↦ hM r _
      have hnz_del : ∀ j : Fin (k + 2), (colDelete M i).col j ≠ 0 := fun j hcol ↦
        hnz (i.succAbove j)
          (by ext r; simpa [colDelete_apply, Matrix.col_apply] using congrFun hcol r)
      obtain ⟨M', hM', hcons'⟩ := cor_2x2_const (colDelete M i) hM_del hnz_del (hc_del ▸ hc)
      exact ⟨M', hM', hcons.trans hcons'⟩
    · push Not at hmono_ex
      have halt : ∀ i : Fin (k + 3), cyclicMinor M i * cyclicMinor M (finRotate (k + 3) i) < 0 := by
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
            (colArg_lt_iff_det2_pos (hM 0 j) (hM 1 j) (hnz j) (hM 0 i) (hM 1 i) (hnz i)).mp hij_gt
          have hd2 : 0 < det2 (M.col j) (M.col (cycNext j)) :=
            (colArg_lt_iff_det2_pos (hM 0 j) (hM 1 j) (hnz j) (hM 0 _) (hM 1 _) (hnz _)).mp hjn
          rw [cyclicMinor_eq_det2, cyclicMinor_eq_det2]
          change det2 (M.col i) (M.col j) * det2 (M.col j) (M.col (cycNext j)) < 0
          rw [det2_swap (M.col i) (M.col j)]
          exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd1) hd2
      have hcard := cvar_eq_col_card_of_alternating M halt
      omega

private theorem cvar_ne_zero_of_rank_eq_two_of_nonzero {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin n, M.col j ≠ 0) (hrank : M.rank = 2) :
    cvar M ≠ 0 := by
  intro hc0
  have hn : 2 ≤ n := by
    have hle := M.rank_le_card_width
    simpa [hrank] using hle
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r_emb, c_emb, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := M) (p := 2)).mp
      (by omega : 2 ≤ M.rank)
  let p := c_emb 0
  let q := c_emb 1
  have hpq_ne : det2 (M.col p) (M.col q) ≠ 0 := by
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply] at hdet
    have hne : r_emb 0 ≠ r_emb 1 := r_emb.injective.ne (by decide)
    rcases Fin.exists_fin_two.mp ⟨r_emb 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨r_emb 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1] at hdet
      simp only [det2_def, Matrix.col_apply, p, q]
      intro hzero; apply hdet; linarith
    · rw [h0, h1] at hdet
      simp only [det2_def, Matrix.col_apply, p, q]
      intro hzero; apply hdet; linarith
    · exact absurd (h0.trans h1.symm) hne
  have hpq_arg_ne : colArg (M.col p) ≠ colArg (M.col q) := fun heq ↦
    hpq_ne ((colArg_eq_iff_det2_eq_zero (hM 0 p) (hM 1 p) (hnz p)
      (hM 0 q) (hM 1 q) (hnz q)).mp heq)
  have hwalk_nonneg : (∀ i : Fin (m + 1), 0 ≤ cyclicMinor M i) →
      ∀ (steps : ℕ) (start : Fin (m + 1)),
        colArg (M.col start) ≤ colArg (M.col ((finRotate (m + 1))^[steps] start)) := by
    intro hall steps
    induction steps with
    | zero => intro start; simp
    | succ s ih =>
      intro start
      let mid := (finRotate (m + 1))^[s] start
      have hrot_mid : finRotate (m + 1) mid = (finRotate (m + 1))^[s + 1] start :=
        (Function.iterate_succ_apply' (finRotate (m + 1)) s start).symm
      have hstep_le : colArg (M.col mid) ≤ colArg (M.col (finRotate (m + 1) mid)) :=
        (colArg_le_iff_det2_nonneg (hM 0 mid) (hM 1 mid) (hnz mid)
          (hM 0 _) (hM 1 _) (hnz _)).mpr (cyclicMinor_eq_det2 M mid ▸ hall mid)
      exact (ih start).trans (hrot_mid ▸ hstep_le)
  have hwalk_nonpos : (∀ i : Fin (m + 1), cyclicMinor M i ≤ 0) →
      ∀ (steps : ℕ) (start : Fin (m + 1)),
        colArg (M.col ((finRotate (m + 1))^[steps] start)) ≤ colArg (M.col start) := by
    intro hall steps
    induction steps with
    | zero => intro start; simp
    | succ s ih =>
      intro start
      let mid := (finRotate (m + 1))^[s] start
      have hrot_mid : finRotate (m + 1) mid = (finRotate (m + 1))^[s + 1] start :=
        (Function.iterate_succ_apply' (finRotate (m + 1)) s start).symm
      have hmid_le := hall mid
      rw [cyclicMinor_eq_det2, det2_swap] at hmid_le
      change -det2 (M.col (finRotate (m + 1) mid)) (M.col mid) ≤ 0 at hmid_le
      have hstep_le : colArg (M.col (finRotate (m + 1) mid)) ≤ colArg (M.col mid) :=
        (colArg_le_iff_det2_nonneg (hM 0 _) (hM 1 _) (hnz _)
          (hM 0 mid) (hM 1 mid) (hnz mid)).mpr (by linarith)
      exact (hrot_mid ▸ hstep_le).trans (ih start)
  have hrot_iter : ∀ (k : ℕ) (a : Fin (m + 1)),
      (finRotate (m + 1))^[k] a = ⟨(a.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
    intro k
    induction k with
    | zero => intro a; exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', ih, finRotate_apply]
      apply Fin.ext
      have h1 : (1 : Fin (m + 1)).val = 1 % (m + 1) := rfl
      rw [Fin.val_add, h1, ← Nat.add_mod, Nat.add_assoc]
  have hreach : ∀ a b : Fin (m + 1), ∃ steps : ℕ, (finRotate (m + 1))^[steps] a = b := by
    intro a b
    refine ⟨b.val + (m + 1) - a.val, ?_⟩
    rw [hrot_iter]
    apply Fin.ext
    dsimp only
    have ha : a.val < m + 1 := a.isLt
    have hb : b.val < m + 1 := b.isLt
    have heq : a.val + (b.val + (m + 1) - a.val) = b.val + (m + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  obtain ⟨spq, hspq⟩ := hreach p q
  obtain ⟨sqp, hsqp⟩ := hreach q p
  rcases (vecCvar_eq_zero_iff (cyclicMinor M)).mp (cvar_def M ▸ hc0) with hpos | hneg
  · have h1 := hspq ▸ hwalk_nonneg hpos spq p
    have h2 := hsqp ▸ hwalk_nonneg hpos sqp q
    exact hpq_arg_ne (le_antisymm h1 h2)
  · have h1 := hspq ▸ hwalk_nonpos hneg spq p
    have h2 := hsqp ▸ hwalk_nonpos hneg sqp q
    exact hpq_arg_ne (le_antisymm h2 h1)

/-- **Theorem 4.9**: Let `M = [v₁ | ⋯ | vₙ]` be a nonnegative `2 × n`
real-valued matrix with no zero columns and `rank(M) = 2`. Then `cvar(M) = 2` if and only if `M`
can be constructed from the `2 × 2` identity matrix `I₂`. -/
theorem Thm_main_2xn {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin n, M.col j ≠ 0) (hrank : M.rank = 2) :
    cvar M = 2 ↔ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hn : 2 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · intro hc
    obtain ⟨M', hM', hcons⟩ := cor_2x2_const M hM hnz (by omega)
    exact hcons.trans (isConstructibleFrom_one_fin2 M' hM')
  · intro hcons
    have hle : cvar M ≤ 2 := cvar_le_two_of_isConstructibleFrom_one hnz hcons
    have hne : cvar M ≠ 0 := cvar_ne_zero_of_rank_eq_two_of_nonzero M hM hnz hrank
    rcases even_cvar M with ⟨k, hk⟩
    omega

/-- **Theorem 4.9 (generalized to matrices with zero columns)**: For any nonnegative `2 × n`
real matrix `M` of rank `2`, `M` can be constructed from `I₂` if and only if the nonzero-column
submatrix `nonzeroColsMatrix M` satisfies `cvar (nonzeroColsMatrix M) = 2`. -/
theorem Thm_main_2xn_general {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hrank : M.rank = 2) :
    cvar (nonzeroColsMatrix M) = 2 ↔ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hM_nz : IsNonnegMatrix (nonzeroColsMatrix M) := nonzeroColsMatrix_isNonneg hM
  have hnz_nz := nonzeroColsMatrix_col_ne_zero M
  have hrank_nz : (nonzeroColsMatrix M).rank = 2 := by
    have hspan : Submodule.span ℝ (Set.range (nonzeroColsMatrix M).col) =
        Submodule.span ℝ (Set.range M.col) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        classical
        have hmem : (nonzeroColList M)[j.val] ∈ colList M :=
          (List.mem_filter.mp (List.getElem_mem j.isLt)).1
        rcases List.mem_ofFn.mp hmem with ⟨c, hc⟩
        have hcol_eq : (nonzeroColsMatrix M).col j = M.col c := by
          ext r; simp [nonzeroColsMatrix_def, ofColList_def, Matrix.col_apply, ← hc]
        rw [hcol_eq]
        exact Submodule.subset_span ⟨c, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        by_cases hc0 : M.col c = 0
        · rw [hc0]; exact Submodule.zero_mem _
        · have hmem : M.col c ∈ nonzeroColList M := by
            rw [nonzeroColList_def]
            exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨c, rfl⟩, by simp [hc0]⟩
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
          have hcol_eq : (nonzeroColsMatrix M).col ⟨k, hk⟩ = M.col c := by
            ext r; simp [nonzeroColsMatrix_def, ofColList_def, Matrix.col_apply, hget]
          rw [← hcol_eq]
          exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    rw [Matrix.rank_eq_finrank_span_cols, hspan, ← Matrix.rank_eq_finrank_span_cols, hrank]
  have hpos : 0 < (nonzeroColList M).length := by
    by_contra h0
    have hlen0 : (nonzeroColList M).length = 0 := by omega
    have hr0 : (nonzeroColsMatrix M).rank = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hlen0] using (nonzeroColsMatrix M).rank_le_card_width)
    omega
  constructor
  · intro hc
    have hcons_nz := (Thm_main_2xn (nonzeroColsMatrix M) hM_nz hnz_nz hrank_nz).mp hc
    exact (isConstructibleFrom_nonzeroColsMatrix_of_pos M hpos).trans hcons_nz
  · intro hcons
    have hle : cvar (nonzeroColsMatrix M) ≤ 2 :=
      cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom_one hcons
    have hne : cvar (nonzeroColsMatrix M) ≠ 0 :=
      cvar_ne_zero_of_rank_eq_two_of_nonzero (nonzeroColsMatrix M) hM_nz hnz_nz hrank_nz
    rcases even_cvar (nonzeroColsMatrix M) with ⟨k, hk⟩
    omega

end Corollary48AndTheorem49

section Section4Counterexamples

/-- **Remark 4.5 strict decrease**: `cvar` can strictly decrease along elementary column
operations (`cvar M = 0 < 4 = cvar M'`), as shown by joining adjacent columns of
`M' = [[1, 0, 1, 0], [0, 1, 0, 1]]` to form `M = [[1, 1], [1, 1]]`. -/
theorem cvar_drop_under_construction :
    let M' : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    IsNonnegMatrix M' ∧ IsConstructibleFrom M M' ∧ cvar M' = 4 ∧ cvar M = 0 := by
  intro M' M
  refine ⟨fun r j ↦ by fin_cases r <;> fin_cases j <;> simp [M'], ?_, ?_, ?_⟩
  · have hjoin : colJoin (colJoin M' 0) 1 = M := by
      ext r j; fin_cases r <;> fin_cases j <;> simp [M', M, colJoin_apply]
    rw [← hjoin]
    exact (ColOpStep.join _ 1).toIsConstructibleFrom.trans
      (ColOpStep.join _ 0).toIsConstructibleFrom
  · apply cvar_eq_col_card_of_alternating M'
    intro i
    fin_cases i <;>
      simp [M', cyclicMinor_fin_two, show finRotate 4 0 = 1 by decide,
        show finRotate 4 1 = 2 by decide, show finRotate 4 2 = 3 by decide,
        show finRotate 4 3 = 0 by decide]
  · rw [cvar_def, vecCvar_eq_zero_iff]
    left; intro i
    fin_cases i <;>
      simp [M, cyclicMinor_fin_two, show finRotate 2 0 = 1 by decide,
        show finRotate 2 1 = 0 by decide]

/-- **Necessity of `rank(M) = 2` in Theorem 4.9**: `M = [[1, 0], [0, 0]]` is constructible from
`I₂` via zero rescaling, yet `cvar M = 0 ≠ 2` because `rank(M) = 1`. -/
theorem rank_two_necessary_in_Thm_main_2xn :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    IsNonnegMatrix M ∧ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ cvar M = 0 := by
  intro M
  refine ⟨fun r j ↦ by fin_cases r <;> fin_cases j <;> simp [M], ?_, ?_⟩
  · have hres : colRescale (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = M := by
      ext r j; fin_cases r <;> fin_cases j <;> simp [M, colRescale_apply]
    rw [← hres]
    exact (ColOpStep.rescale _ 1 le_rfl).toIsConstructibleFrom
  · rw [cvar_def, vecCvar_eq_zero_iff]
    left; intro i
    fin_cases i <;>
      simp [M, cyclicMinor_fin_two, show finRotate 2 0 = 1 by decide,
        show finRotate 2 1 = 0 by decide]

/-- **Necessity of entrywise nonnegativity in Theorem 4.9**: `M = [[1, 0], [0, -1]]` has
`rank(M) = 2` and `cvar(M) = 2`, yet cannot be constructed from `I₂`. -/
theorem nonneg_necessary_in_Thm_main_2xn :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    cvar M = 2 ∧ ¬ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro M
  refine ⟨?_, ?_⟩
  · have halt : ∀ i : Fin 2, cyclicMinor M i * cyclicMinor M (finRotate 2 i) < 0 := by
      intro i
      fin_cases i <;>
        simp [M, cyclicMinor_fin_two, show finRotate 2 0 = 1 by decide,
          show finRotate 2 1 = 0 by decide]
    exact cvar_eq_col_card_of_alternating M halt
  · intro hcons
    have hnn := hcons.isNonnegMatrix (fun r j ↦ by fin_cases r <;> fin_cases j <;> simp)
    have h11 : (0 : ℝ) ≤ M 1 1 := hnn 1 1
    norm_num [M] at h11

/-- **Necessity of nonzero columns in Theorem 4.9 when using raw `cvar(M)`**:
`M = [[1, 0, 1, 0, 0], [0, 1, 0, 1, 0]]` is a nonnegative `2 × 5` matrix of rank `2` with
`cvar(M) = 2` (since its cyclic minors are `(1, -1, 1, 0, 0)`), yet `M` cannot be constructed
from `I₂` because its nonzero columns `[[1, 0, 1, 0], [0, 1, 0, 1]]` have `cvar = 4 > 2`. -/
theorem nonzero_col_necessary_in_Thm_main_2xn :
    let M : Matrix (Fin 2) (Fin 5) ℝ := !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0]
    IsNonnegMatrix M ∧ M.rank = 2 ∧ cvar M = 2 ∧
      ¬ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro M
  have hM : IsNonnegMatrix M := fun r j ↦ by fin_cases r <;> fin_cases j <;> simp [M]
  have hrank : M.rank = 2 := by
    apply le_antisymm
    · simpa using M.rank_le_card_height
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨(RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2).toEmbedding,
        ⟨![0, 1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩, ?_⟩
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
      change ¬ ((1 : ℝ) * 1 - 0 * 0 = 0)
      norm_num
  have hcvar : cvar M = 2 := by
    rw [cvar_def, vecCvar_def]
    have hlist : List.ofFn (cyclicMinor M) = [1, -1, 1, 0, 0] := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      rcases k with _ | _ | _ | _ | _ | k
      · simp [M, cyclicMinor_fin_two, show finRotate 5 0 = 1 by decide]
      · simp [M, cyclicMinor_fin_two]
      · simp [M, cyclicMinor_fin_two]
      · simp [M, cyclicMinor_fin_two]
      · simp [M, cyclicMinor_fin_two]
      · simp at hk₂; omega
    rw [hlist, listCvar_def, nonzeroList_cons_of_ne_zero one_ne_zero,
      nonzeroList_cons_of_ne_zero (by norm_num), nonzeroList_cons_of_ne_zero one_ne_zero,
      nonzeroList_cons_zero, nonzeroList_cons_zero, nonzeroList_nil]
    dsimp only
    simp only [List.cons_append, List.nil_append, adjSignChanges_cons_cons,
      adjSignChanges_singleton]
    norm_num
  refine ⟨hM, hrank, hcvar, fun hcons ↦ ?_⟩
  have hle := cvar_nonzeroColsMatrix_le_two_of_isConstructibleFrom_one hcons
  have hnz_list : nonzeroColList M = [M.col 0, M.col 1, M.col 2, M.col 3] := by
    classical
    have hcl : colList M = [M.col 0, M.col 1, M.col 2, M.col 3, M.col 4] := by
      apply List.ext_getElem (by simp [colList_def])
      intro k hk₁ hk₂
      rcases k with _ | _ | _ | _ | _ | k
      · simp [colList_def]
      · simp [colList_def]
      · simp [colList_def]
      · simp [colList_def]
      · simp [colList_def]
      · simp [colList_def] at hk₁; omega
    have h0 : M.col 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [M] at this
    have h1 : M.col 1 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [M] at this
    have h2 : M.col 2 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [M] at this
    have h3 : M.col 3 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [M] at this
    have h4 : M.col 4 = 0 := by ext r; fin_cases r <;> simp [M, Matrix.col_apply]
    simp [nonzeroColList_def, hcl, h0, h1, h2, h3, h4]
  have hlen : (nonzeroColList M).length = 4 := by simp [hnz_list]
  have hcol_val : ∀ (r : Fin 2) (j : Fin (nonzeroColList M).length),
      nonzeroColsMatrix M r j =
        (!![1, 0, 1, 0; 0, 1, 0, 1] : Matrix (Fin 2) (Fin 4) ℝ) r ⟨j.val, by omega⟩ := by
    intro r j
    simp only [nonzeroColsMatrix_def, ofColList_def, Matrix.of_apply]
    rcases j with ⟨_ | _ | _ | _ | jv, hjv⟩
    · dsimp only; rw [List.getElem_of_eq hnz_list]; fin_cases r <;> simp [M]
    · dsimp only; rw [List.getElem_of_eq hnz_list]; fin_cases r <;> simp [M]
    · dsimp only; rw [List.getElem_of_eq hnz_list]; fin_cases r <;> simp [M]
    · dsimp only; rw [List.getElem_of_eq hnz_list]; fin_cases r <;> simp [M]
    · omega
  have hrot_val : ∀ x : Fin (nonzeroColList M).length,
      (finRotate (nonzeroColList M).length x).val = (x.val + 1) % 4 := by
    intro x
    have : NeZero (nonzeroColList M).length := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin (nonzeroColList M).length).val = 1 % (nonzeroColList M).length := rfl
    rw [h1]
    revert x
    rw [hlen]
    intro x
    omega
  have hc4 : cvar (nonzeroColsMatrix M) = 4 := by
    rw [cvar_eq_col_card_of_alternating (nonzeroColsMatrix M)]
    · exact hlen
    · intro i
      simp only [cyclicMinor_fin_two, hcol_val, hrot_val]
      rcases i with ⟨_ | _ | _ | _ | iv, hiv⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · omega
  omega

end Section4Counterexamples

end Papers.arxiv_2503_19275
