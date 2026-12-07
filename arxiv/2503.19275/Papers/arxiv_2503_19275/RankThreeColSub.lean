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

public import Papers.arxiv_2503_19275.BaseMatrices
public import Papers.arxiv_2503_19275.RankThreeReduction

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column Zero Preorder, Minimal Subtraction, and Cyclic Zero Order (`Section 5.4–5.6`)

Formalization of `Definition 5.4`, `Lemma 5.5`, and `Lemma 5.6` of David Whiting, *Boundary
measurements of positive networks on a cylinder of maximal rank 2 and 3*, `arXiv:2503.19275`.

## Main declarations

- `ColZeroLe`, `ColZeroComparable`: support/zero-pattern preorder (`Definition 5.4`).
- `colSub`, `isConstructibleFrom_colSub_of_cycNext_or_cycPrev`, and `lem_col_subtract`
  (`Lemma 5.5`): minimal positive subtraction `v_i - ε v_j` preserving entrywise nonnegativity
  and nonnegativity of `3 × 3` minors until either a `3 × 3` minor vanishes or `v_i - ε v_j ⋠ v_j`.
- `lem_zero_order` (`Lemma 5.6`) and `exists_counterexample_lem_zero_order_without_nonneg_minors`:
  cyclic consecutiveness of zeros in each row when every `3 × 3` minor is nonnegative and every
  three distinct columns are linearly independent, plus the `3 × 4` counterexample showing
  nonnegativity of `3 × 3` minors cannot be omitted.
-/

public section

namespace Papers.arxiv_2503_19275

/-! ### Column Zero Preorder (`Definition 5.4`) -/

/-- `Definition 5.4`: `ColZeroLe M i j` (`v_i ⪯ v_j`) holds when every row where column `i` vanishes
also vanishes in column `j`. -/
@[expose]
def ColZeroLe {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∀ k : Fin m, M k i = 0 → M k j = 0

theorem colZeroLe_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ColZeroLe M i j ↔ ∀ k : Fin m, M k i = 0 → M k j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem colZeroLe_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ColZeroLe M i j ↔ ∀ k : Fin m, M k i = 0 → M k j = 0 :=
  Iff.rfl

/-- `Definition 5.4`: two columns `i, j` are comparable if `v_i ⪯ v_j` or `v_j ⪯ v_i`. -/
@[expose]
def ColZeroComparable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Prop :=
  ColZeroLe M i j ∨ ColZeroLe M j i

theorem colZeroComparable_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ColZeroComparable M i j ↔ ColZeroLe M i j ∨ ColZeroLe M j i :=
  Iff.rfl

@[simp, grind =]
theorem colZeroComparable_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ColZeroComparable M i j ↔ ColZeroLe M i j ∨ ColZeroLe M j i :=
  Iff.rfl

theorem colZeroLe_refl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    ColZeroLe M i i := fun _ h ↦ h

theorem colZeroLe_trans {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {i j k : Fin n}
    (hij : ColZeroLe M i j) (hjk : ColZeroLe M j k) : ColZeroLe M i k :=
  fun r hr ↦ hjk r (hij r hr)

theorem colZeroLe_of_forall_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {i : Fin n}
    (hi : ∀ r : Fin m, M r i ≠ 0) (j : Fin n) : ColZeroLe M i j :=
  fun r hr ↦ False.elim (hi r hr)

/-! ### Column Subtraction (`Lemma 5.5`) -/

/-- Replace column `i` of `M` by `v_i - ε • v_j`. -/
def colSub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) (ε : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.updateCol M i (M.col i - ε • M.col j)

@[simp]
theorem colSub_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) (ε : ℝ)
    (r : Fin m) (c : Fin n) :
    colSub M i j ε r c = if c = i then M r i - ε * M r j else M r c := by
  simp only [colSub]
  split_ifs with h
  · subst h; simp [Matrix.updateCol_self]
  · simp [Matrix.updateCol_ne h]

lemma cycNext_val {n : ℕ} (i : Fin (n + 1)) :
    (cycNext i).val = if i = Fin.last n then 0 else i.val + 1 := by
  rw [cycNext_def, finRotate_apply]
  split_ifs with h
  · subst h; simp
  · exact Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last i) h)

lemma cycPrev_val {n : ℕ} (i : Fin (n + 1)) :
    (cycPrev i).val = if i = 0 then n else i.val - 1 := by
  cases n with
  | zero => fin_cases i; simp [cycPrev_def]
  | succ m =>
    have hrot : ∀ x : Fin (m + 2), finRotate (m + 2) x = x + 1 := by
      intro x; apply Fin.ext
      rw [finRotate_apply, Fin.val_add]
    have hprev : cycPrev i = i - 1 :=
      (finRotate (m + 2)).symm_apply_eq.2 (by rw [hrot, sub_add_cancel])
    rw [hprev]
    split_ifs with hi0
    · subst hi0; simp
    · rw [Fin.val_sub_one_of_ne_zero hi0]

private theorem colJoin_colRescale_colDouble_castSucc {m n : ℕ}
    (B : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) (ε : ℝ) :
    colJoin (colRescale (colDouble B i.succ) ⟨i.val + 1, by omega⟩ ε) i.castSucc =
      Matrix.updateCol B i.castSucc (B.col i.castSucc + ε • B.col i.succ) := by
  ext r c
  simp only [colJoin_apply, colRescale_apply, colDouble_apply, Matrix.updateCol_apply,
    Fin.val_castSucc, Fin.val_succ, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [Fin.ext_iff] <;> try omega
  have h1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i.succ := Fin.ext rfl
  have h2 : (⟨i.val, by omega⟩ : Fin (n + 2)) = i.castSucc := Fin.ext rfl
  rw [h1, h2]

private theorem colJoin_colRescale_colDouble_succ {m n : ℕ}
    (B : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) (ε : ℝ) :
    colJoin (colRescale (colDouble B i.castSucc) ⟨i.val + 1, by omega⟩ ε) i.succ =
      Matrix.updateCol B i.succ (B.col i.succ + ε • B.col i.castSucc) := by
  ext r c
  simp only [colJoin_apply, colRescale_apply, colDouble_apply, Matrix.updateCol_apply,
    Fin.val_castSucc, Fin.val_succ, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [Fin.ext_iff] <;> try omega
  have h1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i.succ := Fin.ext rfl
  have h2 : (⟨i.val, by omega⟩ : Fin (n + 2)) = i.castSucc := Fin.ext rfl
  rw [h1, h2]; ring

private theorem isConstructibleFrom_updateCol_add_cycNext {m n : ℕ}
    (B : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConstructibleFrom (Matrix.updateCol B i (B.col i + ε • B.col (cycNext i))) B := by
  by_cases hlast : i.val + 1 < n + 2
  · let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    have hnext_eq : cycNext i'.castSucc = i'.succ := by
      apply Fin.ext
      rw [cycNext_val]
      split_ifs with h
      · have hv := congrArg Fin.val h; simp [i'] at hv; omega
      · simp [i']
    rw [hi_eq, hnext_eq]
    have hstep := colJoin_colRescale_colDouble_castSucc B i' ε
    rw [← hstep]
    exact (ColOpStep.join _ i'.castSucc).toIsConstructibleFrom.trans
      ((ColOpStep.rescale _ ⟨i'.val + 1, by omega⟩ hε).toIsConstructibleFrom.trans
        (ColOpStep.double B i'.succ).toIsConstructibleFrom)
  · have hi_last : i = Fin.last (n + 1) :=
      Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
    have hnext_zero : cycNext (Fin.last (n + 1)) = 0 := by
      apply Fin.ext; simp
    let B_rot := colShiftLeft B
    let i_rot : Fin (n + 1) := ⟨n, by omega⟩
    let B_rot' := Matrix.updateCol B_rot i_rot.castSucc
      (B_rot.col i_rot.castSucc + ε • B_rot.col i_rot.succ)
    have hstep_rot : IsConstructibleFrom B_rot' B_rot := by
      dsimp only [B_rot']
      have hstep := colJoin_colRescale_colDouble_castSucc B_rot i_rot ε
      rw [← hstep]
      exact (ColOpStep.join _ i_rot.castSucc).toIsConstructibleFrom.trans
        ((ColOpStep.rescale _ ⟨i_rot.val + 1, by omega⟩ hε).toIsConstructibleFrom.trans
          (ColOpStep.double B_rot i_rot.succ).toIsConstructibleFrom)
    have hf1 : finRotate (n + 2) i_rot.castSucc = Fin.last (n + 1) := by
      apply Fin.ext
      have hilt : i_rot.castSucc < Fin.last (n + 1) := Fin.lt_def.2 (by simp [i_rot])
      rw [finRotate_apply, Fin.val_add_one_of_lt hilt]; simp [i_rot]
    have hf2 : finRotate (n + 2) i_rot.succ = 0 := by
      have hs : i_rot.succ = Fin.last (n + 1) := Fin.ext (by simp [i_rot])
      rw [hs]; apply Fin.ext; simp [finRotate_apply]
    have hback : colShift B_rot' =
        Matrix.updateCol B (Fin.last (n + 1))
          (B.col (Fin.last (n + 1)) + ε • B.col (cycNext (Fin.last (n + 1)))) := by
      ext r c
      simp only [colShift_apply, B_rot', B_rot, hnext_zero, Matrix.updateCol_apply]
      by_cases hc : c = Fin.last (n + 1)
      · have hprev_last : (finRotate (n + 2)).symm (Fin.last (n + 1)) = i_rot.castSucc :=
          (finRotate (n + 2)).symm_apply_eq.2 hf1.symm
        rw [hc, hprev_last]
        simp only [↓reduceIte, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          colShiftLeft_apply, hf1, hf2]
      · have hne_rot : (finRotate (n + 2)).symm c ≠ i_rot.castSucc := fun h ↦
          hc (((finRotate (n + 2)).symm_apply_eq.1 h).trans hf1)
        simp only [hc, hne_rot, ↓reduceIte, colShiftLeft_apply]
        congr 1; exact (finRotate (n + 2)).apply_symm_apply c
    rw [hi_last, ← hback]
    exact (ColOpStep.shift B_rot').toIsConstructibleFrom.trans
      (hstep_rot.trans (isConstructibleFrom_colShiftLeft B))

/-- If `0 ≤ ε` and `j ∈ {cycNext i, cycPrev i}`, then `M` is constructible from `colSub M i j ε`. -/
theorem isConstructibleFrom_colSub_of_cycNext_or_cycPrev {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i j : Fin (n + 2)) {ε : ℝ} (hε : 0 ≤ ε)
    (hij : j = cycNext i ∨ j = cycPrev i) :
    IsConstructibleFrom M (colSub M i j ε) := by
  have hne : i ≠ j := by
    rcases hij with rfl | rfl
    · intro h
      have hv := congrArg Fin.val h
      rw [cycNext_val] at hv
      split_ifs at hv with hlast
      · rw [hlast, Fin.val_last] at hv; omega
      · omega
    · intro h
      have hv := congrArg Fin.val h
      rw [cycPrev_val] at hv
      split_ifs at hv with hi0
      · subst hi0; simp at hv
      · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
        omega
  have hrestore : M =
      Matrix.updateCol (colSub M i j ε) i
        ((colSub M i j ε).col i + ε • (colSub M i j ε).col j) := by
    ext r c
    simp only [Matrix.updateCol_apply, colSub_apply, Matrix.col_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs with h1 h2
    · exact False.elim (hne h2.symm)
    · subst h1; ring
    · rfl
  conv_lhs => rw [hrestore]
  rcases hij with h1 | h2
  · subst h1
    exact isConstructibleFrom_updateCol_add_cycNext (colSub M i (cycNext i) ε) i hε
  · subst h2
    have hcyc : cycNext (cycPrev i) = i := (finRotate (n + 2)).apply_symm_apply i
    let B := colSub M i (cycPrev i) ε
    let i_prev := cycPrev i
    have hi_eq : cycNext i_prev = i := hcyc
    have hrest2 : Matrix.updateCol B i (B.col i + ε • B.col i_prev) =
        Matrix.updateCol B (cycNext i_prev) (B.col (cycNext i_prev) + ε • B.col i_prev) := by
      rw [hi_eq]
    have hgoal : IsConstructibleFrom
        (Matrix.updateCol B (cycNext i_prev) (B.col (cycNext i_prev) + ε • B.col i_prev)) B := by
      by_cases hlast : i_prev.val + 1 < n + 2
      · let p' : Fin (n + 1) := ⟨i_prev.val, by omega⟩
        have hp_eq : i_prev = p'.castSucc := Fin.ext rfl
        have hi_succ : cycNext p'.castSucc = p'.succ := by
          apply Fin.ext
          rw [cycNext_val]
          split_ifs with h
          · have hv := congrArg Fin.val h; simp [p'] at hv; omega
          · simp [p']
        rw [hp_eq, hi_succ]
        have hstep := colJoin_colRescale_colDouble_succ B p' ε
        rw [← hstep]
        exact (ColOpStep.join _ p'.succ).toIsConstructibleFrom.trans
          ((ColOpStep.rescale _ ⟨p'.val + 1, by omega⟩ hε).toIsConstructibleFrom.trans
            (ColOpStep.double B p'.castSucc).toIsConstructibleFrom)
      · have hp_last : i_prev = Fin.last (n + 1) :=
          Fin.ext (by have := i_prev.isLt; simp [Fin.val_last]; omega)
        have hi_zero : cycNext (Fin.last (n + 1)) = 0 := by
          apply Fin.ext; simp
        let B_rot := colShiftLeft B
        let p_rot : Fin (n + 1) := ⟨n, by omega⟩
        let B_rot' := Matrix.updateCol B_rot p_rot.succ
          (B_rot.col p_rot.succ + ε • B_rot.col p_rot.castSucc)
        have hstep_rot : IsConstructibleFrom B_rot' B_rot := by
          dsimp only [B_rot']
          have hstep := colJoin_colRescale_colDouble_succ B_rot p_rot ε
          rw [← hstep]
          exact (ColOpStep.join _ p_rot.succ).toIsConstructibleFrom.trans
            ((ColOpStep.rescale _ ⟨p_rot.val + 1, by omega⟩ hε).toIsConstructibleFrom.trans
              (ColOpStep.double B_rot p_rot.castSucc).toIsConstructibleFrom)
        have hf1 : finRotate (n + 2) p_rot.succ = 0 := by
          have hs : p_rot.succ = Fin.last (n + 1) := Fin.ext (by simp [p_rot])
          rw [hs]; apply Fin.ext; simp [finRotate_apply]
        have hf2 : finRotate (n + 2) p_rot.castSucc = Fin.last (n + 1) := by
          apply Fin.ext
          have hilt : p_rot.castSucc < Fin.last (n + 1) := Fin.lt_def.2 (by simp [p_rot])
          rw [finRotate_apply, Fin.val_add_one_of_lt hilt]; simp [p_rot]
        have hback : colShift B_rot' =
            Matrix.updateCol B (cycNext (Fin.last (n + 1)))
              (B.col (cycNext (Fin.last (n + 1))) + ε • B.col (Fin.last (n + 1))) := by
          ext r c
          simp only [colShift_apply, B_rot', B_rot, hi_zero, Matrix.updateCol_apply]
          by_cases hc0 : c = 0
          · have hprev0 : (finRotate (n + 2)).symm 0 = p_rot.succ :=
              (finRotate (n + 2)).symm_apply_eq.2 hf1.symm
            rw [hc0, hprev0]
            simp only [↓reduceIte, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              colShiftLeft_apply, hf1, hf2]
          · have hne_rot : (finRotate (n + 2)).symm c ≠ p_rot.succ := fun h ↦
              hc0 (((finRotate (n + 2)).symm_apply_eq.1 h).trans hf1)
            simp only [hc0, hne_rot, ↓reduceIte, colShiftLeft_apply]
            congr 1; exact (finRotate (n + 2)).apply_symm_apply c
        rw [hp_last, ← hback]
        exact (ColOpStep.shift B_rot').toIsConstructibleFrom.trans
          (hstep_rot.trans (isConstructibleFrom_colShiftLeft B))
    rw [← hrest2] at hgoal
    exact hgoal

private theorem det_submatrix_colSub_eq {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (i j : Fin n) (hij : i ≠ j) (ε : ℝ) (c : Fin 3 ↪o Fin n) :
    ((colSub M i j ε).submatrix id c).det =
      if h : ∃ p : Fin 3, c p = i then
        if j ∈ Set.range c then (M.submatrix id c).det
        else (M.submatrix id c).det -
          ε * (M.submatrix id (Function.update c (Classical.choose h) j)).det
      else (M.submatrix id c).det := by
  split_ifs with hi hj
  · obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := hj
    have hpq : p ≠ q := fun h ↦ hij (hp.symm.trans (h ▸ hq))
    have hmat : (colSub M i j ε).submatrix id c =
        (M.submatrix id c).updateCol p
          ((M.submatrix id c).col p + (-ε) • (M.submatrix id c).col q) := by
      ext r y
      by_cases hy : y = p
      · subst hy; simp [hp, hq]; ring
      · have hcy : c y ≠ i := fun h ↦ hy (c.injective (h.trans hp.symm))
        simp [Matrix.updateCol_ne hy, hcy]
    rw [hmat]
    exact Matrix.det_updateCol_add_smul_self (M.submatrix id c) hpq (-ε)
  · have hp := Classical.choose_spec hi
    set p := Classical.choose hi
    have hmat : (colSub M i j ε).submatrix id c =
        (M.submatrix id c).updateCol p
          ((M.submatrix id c).col p + (-ε) • (fun r ↦ M r j)) := by
      ext r y
      by_cases hy : y = p
      · subst hy; simp [hp]; ring
      · have hcy : c y ≠ i := fun h ↦ hy (c.injective (h.trans hp.symm))
        simp [Matrix.updateCol_ne hy, hcy]
    rw [hmat, Matrix.det_updateCol_add _ p, Matrix.det_updateCol_smul]
    have hfirst : (M.submatrix id c).updateCol p ((M.submatrix id c).col p) = M.submatrix id c := by
      ext r y
      by_cases hy : y = p
      · subst hy; simp
      · simp [Matrix.updateCol_ne hy]
    have hsecond : (M.submatrix id c).updateCol p (fun r ↦ M r j) =
        M.submatrix id (Function.update c p j) := by
      ext r y
      by_cases hy : y = p
      · subst hy; simp
      · simp [Matrix.updateCol_ne hy, Function.update_of_ne hy]
    rw [hfirst, hsecond]; ring
  · have hmat : (colSub M i j ε).submatrix id c = M.submatrix id c := by
      ext r y
      have hcy : c y ≠ i := fun h ↦ hi ⟨y, h⟩
      simp [hcy]
    rw [hmat]

private theorem exists_orderEmb_containing {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ c : Fin 3 ↪o Fin n, j ∈ Set.range c := by
  have hcard : ({j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hja : j ≠ a := fun h ↦ ha (Finset.mem_singleton.2 h.symm)
  have hcard2 : ({j, a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have := Finset.card_insert_le j ({a} : Finset (Fin n))
    simp at this ⊢; omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  let s : Finset (Fin n) := {j, a, b}
  have hs : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.2 (Ne.symm hb.2)
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hja, Ne.symm hb.1⟩
  refine ⟨s.orderEmbOfFin hs, ?_⟩
  rw [Finset.range_orderEmbOfFin]
  simp [s]

/-- `Lemma 5.5`: If `M` is a nonnegative `3 × (n + 1)` matrix of rank
`3` with strictly positive `3 × 3` minors and `v_i ⪯ v_j` for an adjacent column
`v_j ∈ {v_{i-1}, v_{i+1}}`, then there exists `ε > 0` such that `M' = colSub M i j ε` is
nonnegative, has nonnegative `3 × 3` minors, constructs `M`, and either has a zero `3 × 3` minor
or satisfies `v_i - ε v_j ⋠ v_j`. -/
theorem lem_col_subtract {n : ℕ} (M : Matrix (Fin 3) (Fin (n + 1)) ℝ)
    (hM : IsNonnegMatrix M) (hpos : HasPosMaximalThreeMinors M) (hrank : M.rank = 3)
    (i j : Fin (n + 1)) (hij : j = cycPrev i ∨ j = cycNext i) (hle : ColZeroLe M i j) :
    ∃ ε : ℝ, 0 < ε ∧
      IsNonnegMatrix (colSub M i j ε) ∧
      HasNonnegThreeMinors (colSub M i j ε) ∧
      IsConstructibleFrom M (colSub M i j ε) ∧
      ((∃ c : Fin 3 ↪o Fin (n + 1), ((colSub M i j ε).submatrix id c).det = 0) ∨
        ¬ ColZeroLe (colSub M i j ε) i j) := by
  have hn3 : 3 ≤ n + 1 := hrank ▸ (by simpa using M.rank_le_card_width)
  have hij_ne : i ≠ j := by
    rcases hij with rfl | rfl
    · intro h
      have hv := congrArg Fin.val h
      rw [cycPrev_val] at hv
      split_ifs at hv with hi0
      · subst hi0
        have h0 : (0 : Fin (n + 1)).val = 0 := rfl
        rw [h0] at hv
        omega
      · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
        omega
    · intro h
      have hv := congrArg Fin.val h
      rw [cycNext_val] at hv
      split_ifs at hv with hlast
      · rw [hlast, Fin.val_last] at hv; omega
      · omega
  have hj_ne_zero : M.col j ≠ 0 := by
    intro hzero
    obtain ⟨c, p, hp⟩ := exists_orderEmb_containing hn3 j
    have hdet0 : (M.submatrix id c).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero p (fun r ↦ by
        simp only [Matrix.submatrix_apply, id_eq, hp]
        exact congrFun hzero r)
    exact (hpos c).ne' hdet0
  have hk0_ex : ∃ k₀ : Fin 3, 0 < M k₀ j := by
    by_contra hcon; push Not at hcon
    apply hj_ne_zero; ext k
    exact le_antisymm (hcon k) (hM k j)
  obtain ⟨k₀, hk₀⟩ := hk0_ex
  let rowFilter : Finset (Fin 3) := Finset.univ.filter fun k : Fin 3 ↦ 0 < M k j
  let S_row : Finset ℝ := rowFilter.image fun k ↦ M k i / M k j
  have hS_row : S_row.Nonempty := ⟨M k₀ i / M k₀ j, Finset.mem_image.2
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀⟩, rfl⟩⟩
  let detFilter : Finset ((Fin 3 ↪o Fin (n + 1)) × Fin 3) :=
    (Finset.univ ×ˢ Finset.univ).filter fun cp ↦
      cp.1 cp.2 = i ∧ j ∉ Set.range cp.1 ∧
        0 < (M.submatrix id (Function.update cp.1 cp.2 j)).det
  let S_det : Finset ℝ := detFilter.image fun cp ↦
    (M.submatrix id cp.1).det / (M.submatrix id (Function.update cp.1 cp.2 j)).det
  let S : Finset ℝ := S_row ∪ S_det
  have hS : S.Nonempty := hS_row.inl
  let ε : ℝ := S.inf' hS id
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_union.1 hx with hxr | hxd
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hxr
      have hkj : 0 < M k j := (Finset.mem_filter.1 hk).2
      have hki_ne : M k i ≠ 0 := fun h0 ↦ hkj.ne' (hle k h0)
      have hki : 0 < M k i := lt_of_le_of_ne (hM k i) hki_ne.symm
      exact div_pos hki hkj
    · obtain ⟨cp, hcp, rfl⟩ := Finset.mem_image.1 hxd
      have hden : 0 < (M.submatrix id (Function.update cp.1 cp.2 j)).det :=
        (Finset.mem_filter.1 hcp).2.2.2
      exact div_pos (hpos cp.1) hden
  refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩
  · intro r c
    simp only [colSub_apply]
    split_ifs with hci
    · subst hci
      rcases eq_or_lt_of_le (hM r j) with h0 | hpos_j
      · rw [← h0]; simp [hM r c]
      · have hmem : M r c / M r j ∈ S := Finset.mem_union_left _
          (Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hpos_j⟩, rfl⟩)
        have hle_ε : ε ≤ M r c / M r j := Finset.inf'_le id hmem
        have hmul : ε * M r j ≤ M r c := (le_div_iff₀ hpos_j).1 hle_ε
        linarith
    · exact hM r c
  · rw [hasNonnegThreeMinors_fin3_iff]
    intro c
    rw [det_submatrix_colSub_eq M i j hij_ne ε c]
    split_ifs with hi hj
    · exact (hpos c).le
    · set p := Classical.choose hi
      have hp : c p = i := Classical.choose_spec hi
      set D₀ := (M.submatrix id c).det
      set D₁ := (M.submatrix id (Function.update c p j)).det
      by_cases hD₁ : 0 < D₁
      · have hmem : D₀ / D₁ ∈ S := Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(c, p),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hj, hD₁⟩, rfl⟩)
        have hle_ε : ε ≤ D₀ / D₁ := Finset.inf'_le id hmem
        have hmul : ε * D₁ ≤ D₀ := (le_div_iff₀ hD₁).1 hle_ε
        linarith
      · have hD₁_le : D₁ ≤ 0 := not_lt.1 hD₁
        have hmul : ε * D₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hD₁_le
        have hD₀ : 0 < D₀ := hpos c
        linarith
    · exact (hpos c).le
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hn3
    have hn_eq : n = m + 2 := by omega
    subst hn_eq
    exact isConstructibleFrom_colSub_of_cycNext_or_cycPrev M i j hε_pos.le
      (hij.elim Or.inr Or.inl)
  · have hmem_inf : ε ∈ S := Finset.inf'_mem (S : Set ℝ) (fun x hx y hy ↦ by
      rcases le_total x y with hxy | hyx
      · rwa [inf_of_le_left hxy]
      · rwa [inf_of_le_right hyx]) S hS id (fun _ hx ↦ hx)
    rcases Finset.mem_union.1 hmem_inf with hxr | hxd
    · right
      obtain ⟨k, hk, hε_eq⟩ := Finset.mem_image.1 hxr
      have hkj : 0 < M k j := (Finset.mem_filter.1 hk).2
      intro hle'
      have h0i : colSub M i j ε k i = 0 := by
        simp only [colSub_apply, ↓reduceIte, ← hε_eq]
        field_simp [hkj.ne']; ring
      have h0j : colSub M i j ε k j = 0 := hle' k h0i
      simp only [colSub_apply, hij_ne.symm, ↓reduceIte] at h0j
      exact hkj.ne' h0j
    · left
      obtain ⟨⟨c, p⟩, hcp, hε_eq⟩ := Finset.mem_image.1 hxd
      obtain ⟨_, hp, hj, hD₁⟩ := Finset.mem_filter.1 hcp
      refine ⟨c, ?_⟩
      rw [det_submatrix_colSub_eq M i j hij_ne ε c]
      have hi_ex : ∃ q : Fin 3, c q = i := ⟨p, hp⟩
      simp only [hi_ex, hj, ↓reduceDIte, ↓reduceIte]
      have hchoose : Classical.choose hi_ex = p :=
        c.injective ((Classical.choose_spec hi_ex).trans hp.symm)
      rw [hchoose, ← hε_eq]
      field_simp [hD₁.ne']; ring

/-! ### Cyclic Ordering of Zeros (`Lemma 5.6`) -/

private theorem exists_row_pair_det2_ne_zero {m : ℕ} (u v : Fin m → ℝ)
    (hli : LinearIndependent ℝ ![u, v]) :
    ∃ k₁ k₂ : Fin m, k₁ < k₂ ∧ u k₁ * v k₂ - u k₂ * v k₁ ≠ 0 := by
  have hu0 : u ≠ 0 := by
    intro h0
    have h0' := Fintype.linearIndependent_iff.1 hli ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0
    simp at h0'
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m, u r₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  have hex : ∃ r₁ : Fin m, u r₀ * v r₁ - u r₁ * v r₀ ≠ 0 := by
    by_contra h; push Not at h
    have hv_eq : v = (v r₀ / u r₀) • u := by
      ext r
      have hr := h r
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr₀]; linarith
    have h0' := Fintype.linearIndependent_iff.1 hli ![-(v r₀ / u r₀), 1] (by
      ext r
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hv_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr₀]; ring) 1
    simp at h0'
  obtain ⟨r₁, hr₁⟩ := hex
  rcases lt_trichotomy r₀ r₁ with hlt | rfl | hgt
  · exact ⟨r₀, r₁, hlt, hr₁⟩
  · simp at hr₁
  · exact ⟨r₁, r₀, hgt, by intro h; apply hr₁; linarith⟩

private theorem det_fin3_row_zero_pair_rel {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (k k' k'' : Fin m) (hk' : k' < k'') (hkn1 : k ≠ k') (hkn2 : k ≠ k'')
    (i s j t : Fin n) (his : i < s) (hsj : s < j) (hjt : j < t)
    (hki : M k i = 0) (hkj : M k j = 0) :
    (∃ r : Fin 3 ↪o Fin m,
      (M.submatrix r (orderEmbFin3 his hsj)).det ≠ 0 ∧
      (M.submatrix r (orderEmbFin3 (his.trans hsj) hjt)).det ≠ 0 ∧
      M k t * (M.submatrix r (orderEmbFin3 his hsj)).det +
        M k s * (M.submatrix r (orderEmbFin3 (his.trans hsj) hjt)).det = 0) ∨
      (M k' i * M k'' j - M k'' i * M k' j = 0 ∨ M k s = 0 ∨ M k t = 0) := by
  by_cases hd2 : M k' i * M k'' j - M k'' i * M k' j = 0
  · exact Or.inr (Or.inl hd2)
  by_cases hks : M k s = 0
  · exact Or.inr (Or.inr (Or.inl hks))
  by_cases hkt : M k t = 0
  · exact Or.inr (Or.inr (Or.inr hkt))
  left
  let c1 := orderEmbFin3 his hsj
  let c2 := orderEmbFin3 (his.trans hsj) hjt
  have hc1_0 : c1 0 = i := rfl
  have hc1_1 : c1 1 = s := rfl
  have hc1_2 : c1 2 = j := rfl
  have hc2_0 : c2 0 = i := rfl
  have hc2_1 : c2 1 = j := rfl
  have hc2_2 : c2 2 = t := rfl
  rcases lt_trichotomy k k' with hk1 | rfl | hk1
  · let r := orderEmbFin3 hk1 hk'
    have hr0 : r 0 = k := rfl
    have hr1 : r 1 = k' := rfl
    have hr2 : r 2 = k'' := rfl
    refine ⟨r, ?_, ?_, ?_⟩
    · have hval : (M.submatrix r c1).det = -M k s * (M k' i * M k'' j - M k'' i * M k' j) := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2, hc1_0, hc1_1, hc1_2,
          hki, hkj]; ring
      rw [hval]; exact mul_ne_zero (neg_ne_zero.2 hks) hd2
    · have hval : (M.submatrix r c2).det = M k t * (M k' i * M k'' j - M k'' i * M k' j) := by
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2, hc2_0, hc2_1, hc2_2,
          hki, hkj]; ring
      rw [hval]; exact mul_ne_zero hkt hd2
    · simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
      rw [hr0, hr1, hr2, hc1_0, hc1_1, hc1_2, hc2_0, hc2_1, hc2_2, hki, hkj]; ring
  · exact absurd rfl hkn1
  · rcases lt_trichotomy k k'' with hk2 | rfl | hk2
    · let r := orderEmbFin3 hk1 hk2
      have hr0 : r 0 = k' := rfl
      have hr1 : r 1 = k := rfl
      have hr2 : r 2 = k'' := rfl
      refine ⟨r, ?_, ?_, ?_⟩
      · have hval : (M.submatrix r c1).det = M k s * (M k' i * M k'' j - M k'' i * M k' j) := by
          simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2,
            hc1_0, hc1_1, hc1_2, hki, hkj]; ring
        rw [hval]; exact mul_ne_zero hks hd2
      · have hval : (M.submatrix r c2).det = -M k t * (M k' i * M k'' j - M k'' i * M k' j) := by
          simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2,
            hc2_0, hc2_1, hc2_2, hki, hkj]; ring
        rw [hval]; exact mul_ne_zero (neg_ne_zero.2 hkt) hd2
      · simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
        rw [hr0, hr1, hr2, hc1_0, hc1_1, hc1_2, hc2_0, hc2_1, hc2_2, hki, hkj]; ring
    · exact absurd rfl hkn2
    · let r := orderEmbFin3 hk' hk2
      have hr0 : r 0 = k' := rfl
      have hr1 : r 1 = k'' := rfl
      have hr2 : r 2 = k := rfl
      refine ⟨r, ?_, ?_, ?_⟩
      · have hval : (M.submatrix r c1).det = -M k s * (M k' i * M k'' j - M k'' i * M k' j) := by
          simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2,
            hc1_0, hc1_1, hc1_2, hki, hkj]; ring
        rw [hval]; exact mul_ne_zero (neg_ne_zero.2 hks) hd2
      · have hval : (M.submatrix r c2).det = M k t * (M k' i * M k'' j - M k'' i * M k' j) := by
          simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hr0, hr1, hr2,
            hc2_0, hc2_1, hc2_2, hki, hkj]; ring
        rw [hval]; exact mul_ne_zero hkt hd2
      · simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
        rw [hr0, hr1, hr2, hc1_0, hc1_1, hc1_2, hc2_0, hc2_1, hc2_2, hki, hkj]; ring

private theorem not_zero_nonzero_zero_nonzero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (h3 : HasNonnegThreeMinors M)
    (hli : ∀ c : Fin 3 ↪o Fin n, LinearIndependent ℝ (fun p r ↦ M r (c p)))
    (k : Fin m) {i s j t : Fin n} (his : i < s) (hsj : s < j) (hjt : j < t)
    (hki : M k i = 0) (hkj : M k j = 0) (hks : M k s ≠ 0) (hkt : M k t ≠ 0) : False := by
  let c1 := orderEmbFin3 his hsj
  have hli1 := hli c1
  have hli_ij : LinearIndependent ℝ ![M.col i, M.col j] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hsum : d 0 • (fun r ↦ M r (c1 0)) + d 1 • (fun r ↦ M r (c1 2)) = 0 := by
      ext r
      have h0 := congrFun hd r
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      exact h0
    have hz := Fintype.linearIndependent_iff.1 hli1 ![d 0, 0, d 1] (by
      simpa [Fin.sum_univ_three] using hsum)
    intro p; fin_cases p
    · exact hz 0
    · exact hz 2
  obtain ⟨k', k'', hk', hd2⟩ := exists_row_pair_det2_ne_zero (M.col i) (M.col j) hli_ij
  have hkn1 : k ≠ k' := fun h ↦ hd2 (by subst h; simp [hki, hkj])
  have hkn2 : k ≠ k'' := fun h ↦ hd2 (by subst h; simp [hki, hkj])
  rcases det_fin3_row_zero_pair_rel M k k' k'' hk' hkn1 hkn2 i s j t his hsj hjt hki hkj with
    ⟨r, hdet1_ne, hdet2_ne, hrel⟩ | hbad
  · have hdet1_pos : 0 < (M.submatrix r c1).det := lt_of_le_of_ne (h3 r c1) hdet1_ne.symm
    have hdet2_pos : 0 < (M.submatrix r (orderEmbFin3 (his.trans hsj) hjt)).det :=
      lt_of_le_of_ne (h3 r _) hdet2_ne.symm
    have hks_pos : 0 < M k s := lt_of_le_of_ne (hM k s) hks.symm
    have hkt_pos : 0 < M k t := lt_of_le_of_ne (hM k t) hkt.symm
    nlinarith
  · rcases hbad with h1 | h2 | h3'
    · exact hd2 h1
    · exact hks h2
    · exact hkt h3'

private theorem linearIndependent_submatrix_finCycle {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hli : ∀ c : Fin 3 ↪o Fin n, LinearIndependent ℝ (fun p r ↦ M r (c p)))
    (sh : Fin n) (c : Fin 3 ↪o Fin n) :
    LinearIndependent ℝ (fun p r ↦ (M.submatrix id (finCycle sh)) r (c p)) := by
  let s : Finset (Fin n) := Finset.univ.image fun p : Fin 3 ↦ finCycle sh (c p)
  have hs : s.card = 3 := by
    dsimp only [s]
    rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin 3))
      (fun a b hab ↦ c.injective ((finCycle sh).injective hab)), Finset.card_fin]
  let c' : Fin 3 ↪o Fin n := s.orderEmbOfFin hs
  have hrange : ∀ p : Fin 3, finCycle sh (c p) ∈ Set.range c' := by
    intro p
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  choose σf hσf using hrange
  have hσinj : Function.Injective σf := fun a b hab ↦
    c.injective ((finCycle sh).injective ((hσf a).symm.trans ((congrArg c' hab).trans (hσf b))))
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective σf ((Fintype.bijective_iff_injective_and_card σf).2 ⟨hσinj, rfl⟩)
  have hp : (fun p r ↦ (M.submatrix id (finCycle sh)) r (c p)) =
      (fun p r ↦ M r (c' p)) ∘ σ := by
    ext p r
    simp [σ, hσf p]
  rw [hp]
  exact (hli c').comp σ σ.injective

private lemma finCycle_symm_val_of_ge {n : ℕ} [NeZero n] (sh x : Fin n) (h : sh.val ≤ x.val) :
    ((finCycle sh).symm x).val = x.val - sh.val := by
  have hadd : ((x - sh) + sh).val = x.val := congrArg Fin.val (sub_add_cancel x sh)
  rw [Fin.val_add] at hadd
  have hlt1 : (x - sh).val < n := (x - sh).isLt
  have hlt2 : sh.val < n := sh.isLt
  by_cases hsum : (x - sh).val + sh.val < n
  · rw [Nat.mod_eq_of_lt hsum] at hadd
    rw [finCycle_symm_apply]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
    rw [finCycle_symm_apply]; omega

private lemma finCycle_symm_val_of_lt {n : ℕ} [NeZero n] (sh x : Fin n) (h : x.val < sh.val) :
    ((finCycle sh).symm x).val = n - sh.val + x.val := by
  have hadd : ((x - sh) + sh).val = x.val := congrArg Fin.val (sub_add_cancel x sh)
  rw [Fin.val_add] at hadd
  have hlt1 : (x - sh).val < n := (x - sh).isLt
  have hlt2 : sh.val < n := sh.isLt
  by_cases hsum : (x - sh).val + sh.val < n
  · rw [Nat.mod_eq_of_lt hsum] at hadd
    rw [finCycle_symm_apply]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
    rw [finCycle_symm_apply]; omega

/-- `Lemma 5.6`: If `M` is a nonnegative `m × (n + 1)` matrix with
`3 ≤ m`, every `3 × 3` minor nonnegative, and every three distinct columns linearly independent,
then the zeros in each row are cyclically consecutive: whenever `(v_i)_k = 0` and `(v_j)_k = 0`
for `i ≠ j`, either `(v_{i-1})_k = 0` or `(v_{i+1})_k = 0`. -/
theorem lem_zero_order {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hM : IsNonnegMatrix M) (h3 : HasNonnegThreeMinors M)
    (hli : ∀ c : Fin 3 ↪o Fin (n + 1), LinearIndependent ℝ (fun p r ↦ M r (c p)))
    (k : Fin m) {i j : Fin (n + 1)} (hij : i ≠ j) (hki : M k i = 0) (hkj : M k j = 0) :
    M k (cycPrev i) = 0 ∨ M k (cycNext i) = 0 := by
  have hn2 : 2 ≤ n + 1 := by
    by_contra hlt
    have hi : i.val < n + 1 := i.isLt; have hj : j.val < n + 1 := j.isLt
    exact hij (Fin.ext (by omega))
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le' hn2
  have hrot_inv : ∀ (N : Matrix (Fin m) (Fin (n + 1)) ℝ),
      IsNonnegMatrix N → HasNonnegThreeMinors N →
      (∀ c : Fin 3 ↪o Fin (n + 1), LinearIndependent ℝ (fun p r ↦ N r (c p))) →
      ∀ {a b c e : Fin (n + 1)}, a < b → b < c → c < e →
      N k a ≠ 0 → N k b = 0 → N k c ≠ 0 → N k e = 0 → False := by
    intro N hN hN3 hNli a b c e hab hbc hce hka hkb hkc hke
    have ha_lt : a.val + 1 < n + 1 := by
      have : a.val < b.val := hab
      have : b.val < e.val := hbc.trans hce
      have : e.val < n + 1 := e.isLt
      omega
    let sh : Fin (n + 1) := ⟨a.val + 1, ha_lt⟩
    let N' := N.submatrix id (finCycle sh)
    let b' := (finCycle sh).symm b; let c' := (finCycle sh).symm c
    let e' := (finCycle sh).symm e; let a' := (finCycle sh).symm a
    have ha'_val : a'.val = n := by
      rw [finCycle_symm_val_of_lt sh a (by simp [sh])]; simp [sh]; omega
    have hb'_val : b'.val = b.val - (a.val + 1) :=
      finCycle_symm_val_of_ge sh b (Nat.succ_le_of_lt hab)
    have hc'_val : c'.val = c.val - (a.val + 1) :=
      finCycle_symm_val_of_ge sh c (Nat.succ_le_of_lt (hab.trans hbc))
    have he'_val : e'.val = e.val - (a.val + 1) :=
      finCycle_symm_val_of_ge sh e (Nat.succ_le_of_lt ((hab.trans hbc).trans hce))
    have hb_lt' : b' < c' := by
      rw [Fin.lt_def, hb'_val, hc'_val]
      have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
    have hc_lt' : c' < e' := by
      rw [Fin.lt_def, hc'_val, he'_val]
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < e.val := hce; omega
    have he_lt' : e' < a' := by
      rw [Fin.lt_def, he'_val, ha'_val]
      have : a.val < b.val := hab; have : e.val < n + 1 := e.isLt; omega
    exact not_zero_nonzero_zero_nonzero N' (fun r col ↦ hN r _)
      ((hasNonnegThreeMinors_submatrix_finCycle_iff N sh).2 hN3)
      (linearIndependent_submatrix_finCycle N hNli sh) k
      hb_lt' hc_lt' he_lt'
      (by change N k (finCycle sh ((finCycle sh).symm b)) = 0; rwa [(finCycle sh).apply_symm_apply])
      (by change N k (finCycle sh ((finCycle sh).symm e)) = 0; rwa [(finCycle sh).apply_symm_apply])
      (by change N k (finCycle sh ((finCycle sh).symm c)) ≠ 0; rwa [(finCycle sh).apply_symm_apply])
      (by change N k (finCycle sh ((finCycle sh).symm a)) ≠ 0; rwa [(finCycle sh).apply_symm_apply])
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · by_cases hmid : ∀ x : Fin (n + 1), i < x → x < j → M k x = 0
    · right
      by_cases hadj : i.val + 1 < j.val
      · have hnext : cycNext i = ⟨i.val + 1, by omega⟩ := by
          apply Fin.ext
          rw [cycNext_val]
          split_ifs with h
          · rw [h, Fin.val_last] at hadj; omega
          · rfl
        rw [hnext]
        exact hmid ⟨i.val + 1, by omega⟩
          (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def]; simp; omega)
      · have hj_next : cycNext i = j := by
          apply Fin.ext
          rw [cycNext_val]
          split_ifs with h
          · subst h; exact absurd (Fin.le_last j) (not_le.2 hij_lt)
          · have : i.val < j.val := hij_lt; omega
        rw [hj_next]; exact hkj
    · push Not at hmid
      obtain ⟨s, his, hsj, hks⟩ := hmid
      have hout : ∀ x : Fin (n + 1), x < i ∨ j < x → M k x = 0 := by
        intro x hx
        by_contra hkx
        rcases hx with hxi | hjx
        · exact hrot_inv M hM h3 hli hxi his hsj hkx hki hks hkj
        · exact not_zero_nonzero_zero_nonzero M hM h3 hli k his hsj hjx hki hkj hks hkx
      left
      by_cases hi0 : i = 0
      · subst hi0
        have hprev0 : cycPrev (0 : Fin (n + 1)) = Fin.last n := by
          apply Fin.ext; simp
        rw [hprev0]
        by_cases hj_last : j = Fin.last n
        · rw [hj_last] at hkj; exact hkj
        · apply hout (Fin.last n) (Or.inr ?_)
          rw [Fin.lt_def, Fin.val_last]
          have hne : j.val ≠ n := fun h ↦ hj_last (Fin.ext h)
          have := j.isLt; omega
      · have hprev : cycPrev i = ⟨i.val - 1, by omega⟩ := by
          apply Fin.ext; simp [cycPrev_val, hi0]
        rw [hprev]
        apply hout ⟨i.val - 1, by omega⟩ (Or.inl ?_)
        rw [Fin.lt_def]; dsimp only
        have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        omega
  · exact absurd rfl hij
  · by_cases hmid : ∀ x : Fin (n + 1), j < x → x < i → M k x = 0
    · left
      by_cases hadj : j.val + 1 < i.val
      · have hprev : cycPrev i = ⟨i.val - 1, by omega⟩ := by
          apply Fin.ext
          have hi0 : i ≠ 0 := fun h ↦ by subst h; exact not_lt_of_ge (Fin.zero_le j) hji_lt
          simp [cycPrev_val, hi0]
        rw [hprev]
        have hlt1 : j < ⟨i.val - 1, by omega⟩ := by
          rw [Fin.lt_def]; dsimp only; have : j.val + 1 < i.val := hadj; omega
        have hlt2 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) < i := by
          rw [Fin.lt_def]; dsimp only; have : j.val + 1 < i.val := hadj; omega
        exact hmid ⟨i.val - 1, by omega⟩ hlt1 hlt2
      · have hj_prev : cycPrev i = j := by
          apply Fin.ext
          have hi0 : i ≠ 0 := fun h ↦ by subst h; exact not_lt_of_ge (Fin.zero_le j) hji_lt
          simp [cycPrev_val, hi0]
          have : j.val < i.val := hji_lt; omega
        rw [hj_prev]; exact hkj
    · push Not at hmid
      obtain ⟨s, hjs, hsi, hks⟩ := hmid
      have hout : ∀ x : Fin (n + 1), x < j ∨ i < x → M k x = 0 := by
        intro x hx
        by_contra hkx
        rcases hx with hxj | hix
        · exact hrot_inv M hM h3 hli hxj hjs hsi hkx hkj hks hki
        · have hi_lt : i.val + 1 < n + 1 := lt_of_le_of_lt (Nat.succ_le_of_lt hix) x.isLt
          let sh : Fin (n + 1) := ⟨i.val + 1, hi_lt⟩
          let M' := M.submatrix id (finCycle sh)
          let j' := (finCycle sh).symm j; let s' := (finCycle sh).symm s
          let i' := (finCycle sh).symm i; let x' := (finCycle sh).symm x
          have hi'_val : i'.val = n := by
            rw [finCycle_symm_val_of_lt sh i (by simp [sh])]; simp [sh]; omega
          have hx'_val : x'.val = x.val - (i.val + 1) :=
            finCycle_symm_val_of_ge sh x (Nat.succ_le_of_lt hix)
          have hj'_val : j'.val = n + 1 - (i.val + 1) + j.val :=
            finCycle_symm_val_of_lt sh j (by simp [sh]; have : j.val < i.val := hji_lt; omega)
          have hs'_val : s'.val = n + 1 - (i.val + 1) + s.val :=
            finCycle_symm_val_of_lt sh s (by simp [sh]; have : s.val < i.val := hsi; omega)
          have hx_lt' : x' < j' := by
            rw [Fin.lt_def, hx'_val, hj'_val]
            have : i.val < x.val := hix; have : x.val < n + 1 := x.isLt; omega
          have hj_lt' : j' < s' := by
            rw [Fin.lt_def, hj'_val, hs'_val]
            have : j.val < s.val := hjs; omega
          have hs_lt' : s' < i' := by
            rw [Fin.lt_def, hs'_val, hi'_val]
            have : s.val < i.val := hsi; omega
          exact hrot_inv M' (fun r col ↦ hM r _)
            ((hasNonnegThreeMinors_submatrix_finCycle_iff M sh).2 h3)
            (linearIndependent_submatrix_finCycle M hli sh)
            hx_lt' hj_lt' hs_lt'
            (by
              change M k (finCycle sh ((finCycle sh).symm x)) ≠ 0
              rwa [(finCycle sh).apply_symm_apply])
            (by
              change M k (finCycle sh ((finCycle sh).symm j)) = 0
              rwa [(finCycle sh).apply_symm_apply])
            (by
              change M k (finCycle sh ((finCycle sh).symm s)) ≠ 0
              rwa [(finCycle sh).apply_symm_apply])
            (by
              change M k (finCycle sh ((finCycle sh).symm i)) = 0
              rwa [(finCycle sh).apply_symm_apply])
      right
      by_cases hilast : i = Fin.last n
      · subst hilast
        have hnext_last : cycNext (Fin.last n) = 0 := by
          apply Fin.ext; simp
        rw [hnext_last]
        by_cases hj0 : j = 0
        · rw [hj0] at hkj; exact hkj
        · apply hout 0 (Or.inl ?_)
          have h0_val : (0 : Fin (n + 1)).val = 0 := rfl
          rw [Fin.lt_def, h0_val]
          have hne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hj_lt : j.val < n + 1 := j.isLt
          omega
      · have hilt : i.val < n := by
          have hne : i.val ≠ n := fun h ↦ hilast (Fin.ext h)
          have := i.isLt; omega
        have hnext : cycNext i = ⟨i.val + 1, by omega⟩ := by
          apply Fin.ext; simp [cycNext_val, hilast]
        rw [hnext]
        apply hout ⟨i.val + 1, by omega⟩ (Or.inr ?_)
        rw [Fin.lt_def]; simp

/-- Counterexample showing that `Lemma 5.6` requires nonnegativity of
all `3 × 3` minors: the `3 × 4` nonnegative matrix
`[[0, 1, 0, 1], [1, 0, 0, 1], [0, 0, 1, 1]]` has every three distinct columns linearly
independent, yet row `0` is `[0, 1, 0, 1]`, whose zeros at columns `0` and `2` are not cyclically
adjacent. -/
theorem exists_counterexample_lem_zero_order_without_nonneg_minors :
    ∃ M : Matrix (Fin 3) (Fin 4) ℝ,
      IsNonnegMatrix M ∧
      (∀ c : Fin 3 ↪o Fin 4, LinearIndependent ℝ (fun p r ↦ M r (c p))) ∧
      M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 0 (cycPrev (0 : Fin 4)) ≠ 0 ∧ M 0 (cycNext (0 : Fin 4)) ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 4) ℝ :=
    !![0, 1, 0, 1;
       1, 0, 0, 1;
       0, 0, 1, 1]
  refine ⟨M, ?_, ?_, by simp [M], by simp [M], ?_, ?_⟩
  · intro r c; fin_cases r <;> fin_cases c <;> simp [M]
  · intro c
    have hdet : (M.submatrix id c).det ≠ 0 := by
      have h01 : c 0 < c 1 := c.strictMono (by decide)
      have h12 : c 1 < c 2 := c.strictMono (by decide)
      have h0v := (c 0).isLt; have h1v := (c 1).isLt; have h2v := (c 2).isLt
      have hlt1 : (c 0).val < (c 1).val := h01
      have hlt2 : (c 1).val < (c 2).val := h12
      have hcases : (c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 2) ∨
          (c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 3) ∨
          (c 0 = 0 ∧ c 1 = 2 ∧ c 2 = 3) ∨
          (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3) := by
        rcases Nat.lt_or_eq_of_le (by omega : (c 0).val ≤ 1) with h0 | h0
        · have hc0 : c 0 = 0 := Fin.ext (by omega)
          rcases Nat.lt_or_eq_of_le (by omega : (c 1).val ≤ 2) with h1 | h1
          · have hc1 : c 1 = 1 := Fin.ext (by omega)
            rcases Nat.lt_or_eq_of_le (by omega : (c 2).val ≤ 3) with h2 | h2
            · left; exact ⟨hc0, hc1, Fin.ext (by omega)⟩
            · right; left; exact ⟨hc0, hc1, Fin.ext h2⟩
          · right; right; left; exact ⟨hc0, Fin.ext h1, Fin.ext (by omega)⟩
        · right; right; right; exact ⟨Fin.ext h0, Fin.ext (by omega), Fin.ext (by omega)⟩
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        (simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, h0, h1, h2, M]; norm_num)
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hmul : (M.submatrix id c).mulVec d = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.submatrix_apply, id_eq]
      have h0 := congrFun hd r
      simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h0 ⊢
      linarith
    have h0 := congrArg ((M.submatrix id c)⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    intro p; exact congrFun h0 p
  · have hp : cycPrev (0 : Fin 4) = 3 := by decide
    rw [hp]; simp [M]
  · have hn : cycNext (0 : Fin 4) = 1 := by decide
    rw [hn]; simp [M]

end Papers.arxiv_2503_19275
