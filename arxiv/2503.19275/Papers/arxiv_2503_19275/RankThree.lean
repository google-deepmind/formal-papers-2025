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

public import Papers.arxiv_2503_19275.RankThreeColSub

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Rank 3 Positive Cylinder Characterization (`Section 5.7–5.8`)

Formalization of `Lemma 5.7` and `Theorem 5.8`
of David Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and
3*, `arXiv:2503.19275`.

## Main declarations

- `lem_three_cols` (`Lemma 5.7`): reduction of incomparable positive-minor `3 × n` matrices to
  `3 × 3` single-zero or monomial matrices.
- `Thm_main_3xn` (`Theorem 5.8`): every non-negative `3 × n` real matrix `M` of rank `3` with
  strictly positive `3 × 3` minors is constructible from `I₃` by elementary column operations.
-/

public section

namespace Papers.arxiv_2503_19275

/-! ### Three-Column Reduction (`Lemma 5.7`) -/

private lemma finRotate_eq_add_one {n : ℕ} (x : Fin (n + 1)) :
    finRotate (n + 1) x = x + 1 := by
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add]

private lemma finRotate_symm_eq_sub_one {n : ℕ} (x : Fin (n + 1)) :
    (finRotate (n + 1)).symm x = x - 1 :=
  (finRotate (n + 1)).symm_apply_eq.2 (by rw [finRotate_eq_add_one, sub_add_cancel])

private theorem linearIndependent_three_of_hasPosMaximalThreeMinors {n : ℕ}
    {M : Matrix (Fin 3) (Fin n) ℝ} (hpos : HasPosMaximalThreeMinors M)
    (c : Fin 3 ↪o Fin n) : LinearIndependent ℝ (fun p r ↦ M r (c p)) := by
  have hdet : (M.submatrix id c).det ≠ 0 := (hpos c).ne'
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

private lemma fin3_eq_or_eq_or_eq (r k k' k'' : Fin 3)
    (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k' ≠ k'') :
    r = k ∨ r = k' ∨ r = k'' := by
  fin_cases r <;> fin_cases k <;> fin_cases k' <;> fin_cases k'' <;> simp_all

/-- `Lemma 5.7`: If `M` is a nonnegative `3 × (n + 1)` matrix of rank `3`
with strictly positive `3 × 3` minors and no column is `⪯`-below either of its cyclic neighbors,
then `n + 1 = 3` and either every row and column has a unique zero entry, or every row and column
has a unique nonzero entry. -/
theorem lem_three_cols {n : ℕ} (M : Matrix (Fin 3) (Fin (n + 1)) ℝ)
    (hM : IsNonnegMatrix M) (hpos : HasPosMaximalThreeMinors M) (hrank : M.rank = 3)
    (hnocomp : ∀ i : Fin (n + 1), ¬ ColZeroLe M i (cycNext i) ∧ ¬ ColZeroLe M i (cycPrev i)) :
    n + 1 = 3 ∧
      (((∀ r : Fin 3, ∃! c : Fin (n + 1), M r c = 0) ∧
          (∀ c : Fin (n + 1), ∃! r : Fin 3, M r c = 0)) ∨
       ((∀ r : Fin 3, ∃! c : Fin (n + 1), M r c ≠ 0) ∧
          (∀ c : Fin (n + 1), ∃! r : Fin 3, M r c ≠ 0))) := by
  have hn3 : 3 ≤ n + 1 := hrank ▸ (by simpa using M.rank_le_card_width)
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hn3
  have hcol_has_zero : ∀ j : Fin (n + 1), ∃ r : Fin 3, M r j = 0 := by
    intro j
    by_contra hno; push Not at hno
    exact (hnocomp j).1 (colZeroLe_of_forall_ne_zero M hno (cycNext j))
  have hrow_zeros_le_two : ∀ r : Fin 3,
      (Finset.univ.filter fun j : Fin (n + 1) ↦ M r j = 0).card ≤ 2 := by
    intro r
    by_contra hgt; push Not at hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hgt
    let c : Fin 3 ↪o Fin (n + 1) := s.orderEmbOfFin hs_card
    have hc_mem : ∀ p : Fin 3, M r (c p) = 0 := fun p ↦
      (Finset.mem_filter.1 (hs_sub (Finset.orderEmbOfFin_mem s hs_card p))).2
    have hdet0 : (M.submatrix id c).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r (fun p ↦ by simp [hc_mem p])
    exact (hpos c).ne' hdet0
  by_cases hrow_le_one : ∀ r : Fin 3,
      (Finset.univ.filter fun j : Fin (n + 1) ↦ M r j = 0).card ≤ 1
  · let rowZeros : Fin 3 → ℕ := fun r ↦ (Finset.univ.filter fun j : Fin (n + 1) ↦ M r j = 0).card
    let colZeros : Fin (n + 1) → ℕ := fun j ↦ (Finset.univ.filter fun r : Fin 3 ↦ M r j = 0).card
    have hsum_eq : (∑ j : Fin (n + 1), colZeros j) = ∑ r : Fin 3, rowZeros r := by
      dsimp only [colZeros, rowZeros]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : n + 1 ≤ ∑ j : Fin (n + 1), colZeros j := by
      calc n + 1 = ∑ _j : Fin (n + 1), 1 := by simp
        _ ≤ ∑ j : Fin (n + 1), colZeros j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨r, hr⟩ := hcol_has_zero j
          exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
    have hhigh : (∑ r : Fin 3, rowZeros r) ≤ 3 := by
      calc (∑ r : Fin 3, rowZeros r)
          ≤ ∑ _r : Fin 3, 1 := Finset.sum_le_sum fun r _ ↦ hrow_le_one r
        _ = 3 := by simp
    have hn_eq : n + 1 = 3 := by omega
    refine ⟨hn_eq, Or.inl ⟨?_, ?_⟩⟩
    · intro r
      have hcard1 : rowZeros r = 1 := by
        have h1 : rowZeros r ≤ 1 := hrow_le_one r
        by_contra hne
        have h0 : rowZeros r = 0 := by omega
        have hsum_erase : (∑ r' ∈ Finset.univ.erase r, rowZeros r') ≤ 2 := by
          calc (∑ r' ∈ Finset.univ.erase r, rowZeros r')
              ≤ ∑ _r' ∈ Finset.univ.erase r, 1 := Finset.sum_le_sum fun r' _ ↦ hrow_le_one r'
            _ = 2 := by simp
        have hsum_eq' : (∑ r' : Fin 3, rowZeros r') =
            rowZeros r + ∑ r' ∈ Finset.univ.erase r, rowZeros r' :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
        omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.1 hcard1
      refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
      · have hm : c₀ ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ M r j = 0 := by rw [hc₀]; simp
        exact (Finset.mem_filter.1 hm).2
      · have hm : c ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ M r j = 0 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
        rw [hc₀, Finset.mem_singleton] at hm; exact hm
    · intro c
      have hcard1 : colZeros c = 1 := by
        obtain ⟨r₀, hr₀⟩ := hcol_has_zero c
        have hge1 : 1 ≤ colZeros c :=
          Finset.card_pos.2 ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀⟩⟩
        by_contra hne
        have hge2 : 2 ≤ colZeros c := by omega
        have hrest : 2 ≤ ∑ j ∈ Finset.univ.erase c, colZeros j := by
          calc 2 = n + 1 - 1 := by omega
            _ = (Finset.univ.erase c : Finset (Fin (n + 1))).card := by simp
            _ = ∑ _j ∈ Finset.univ.erase c, 1 := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase c, colZeros j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              obtain ⟨r', hr'⟩ := hcol_has_zero j
              exact Finset.card_pos.2 ⟨r', Finset.mem_filter.2 ⟨Finset.mem_univ r', hr'⟩⟩
        have hsum_eq' : (∑ j : Fin (n + 1), colZeros j) =
            colZeros c + ∑ j ∈ Finset.univ.erase c, colZeros j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
        omega
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1 hcard1
      refine ⟨r₀, ?_, fun r hr ↦ ?_⟩
      · have hm : r₀ ∈ Finset.univ.filter fun r : Fin 3 ↦ M r c = 0 := by rw [hr₀]; simp
        exact (Finset.mem_filter.1 hm).2
      · have hm : r ∈ Finset.univ.filter fun r : Fin 3 ↦ M r c = 0 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩
        rw [hr₀, Finset.mem_singleton] at hm; exact hm
  · push Not at hrow_le_one
    obtain ⟨k, hk_gt⟩ := hrow_le_one
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hk_gt
    obtain ⟨j₁, j₂, hj₁₂, hs_eq⟩ := Finset.card_eq_two.1 hs_card
    have hkj₁ : M k j₁ = 0 := (Finset.mem_filter.1 (hs_sub (by rw [hs_eq]; simp))).2
    have hkj₂ : M k j₂ = 0 := (Finset.mem_filter.1 (hs_sub (by rw [hs_eq]; simp))).2
    have h3 : HasNonnegThreeMinors M := (hasNonnegThreeMinors_fin3_iff M).2 fun c ↦ (hpos c).le
    have hli : ∀ c : Fin 3 ↪o Fin (n + 1), LinearIndependent ℝ (fun p r ↦ M r (c p)) :=
      linearIndependent_three_of_hasPosMaximalThreeMinors hpos
    have hadj_j₁ : M k (cycPrev j₁) = 0 ∨ M k (cycNext j₁) = 0 :=
      lem_zero_order M hM h3 hli k hj₁₂ hkj₁ hkj₂
    obtain ⟨sh, h0z, h1z⟩ : ∃ sh : Fin (n + 1),
        (M.submatrix id (finCycle sh)) k ⟨0, by omega⟩ = 0 ∧
        (M.submatrix id (finCycle sh)) k ⟨1, by omega⟩ = 0 := by
      rcases hadj_j₁ with hp | hn
      · refine ⟨cycPrev j₁, ?_, ?_⟩
        · simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
          have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
          rw [h0, zero_add]; exact hp
        · simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
          have h1 : (⟨1, by omega⟩ : Fin (n + 1)) + cycPrev j₁ = j₁ := by
            calc (⟨1, by omega⟩ : Fin (n + 1)) + cycPrev j₁
                = cycPrev j₁ + ⟨1, by omega⟩ := add_comm _ _
              _ = cycPrev j₁ + 1 :=
                  congrArg (cycPrev j₁ + ·) (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
              _ = finRotate (n + 1) (cycPrev j₁) := (finRotate_eq_add_one _).symm
              _ = j₁ := (finRotate (n + 1)).apply_symm_apply j₁
          rw [h1]; exact hkj₁
      · refine ⟨j₁, ?_, ?_⟩
        · simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
          have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
          rw [h0, zero_add]; exact hkj₁
        · simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
          have h1 : (⟨1, by omega⟩ : Fin (n + 1)) + j₁ = cycNext j₁ := by
            calc (⟨1, by omega⟩ : Fin (n + 1)) + j₁
                = j₁ + ⟨1, by omega⟩ := add_comm _ _
              _ = j₁ + 1 :=
                  congrArg (j₁ + ·) (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
              _ = finRotate (n + 1) j₁ := (finRotate_eq_add_one _).symm
              _ = cycNext j₁ := rfl
          rw [h1]; exact hn
    let M₁ := M.submatrix id (finCycle sh)
    have hM₁ : IsNonnegMatrix M₁ := fun r c ↦ hM r _
    have hpos₁ : HasPosMaximalThreeMinors M₁ :=
      (hasPosMaximalThreeMinors_submatrix_finCycle_iff M sh).2 hpos
    have h3₁ : HasNonnegThreeMinors M₁ := (hasNonnegThreeMinors_fin3_iff M₁).2 fun c ↦ (hpos₁ c).le
    have hli₁ : ∀ c : Fin 3 ↪o Fin (n + 1), LinearIndependent ℝ (fun p r ↦ M₁ r (c p)) :=
      linearIndependent_three_of_hasPosMaximalThreeMinors hpos₁
    let c₀ : Fin (n + 1) := ⟨0, by omega⟩
    let c₁ : Fin (n + 1) := ⟨1, by omega⟩
    let c₂ : Fin (n + 1) := ⟨2, by omega⟩
    have hcyc01 : cycNext c₀ = c₁ := by
      apply Fin.ext; rw [cycNext_val]
      split_ifs with h <;> simp_all [Fin.ext_iff, c₀, c₁]; omega
    have hcyc10 : cycPrev c₁ = c₀ := by
      rw [← hcyc01, cycPrev_def, cycNext_def, (finRotate (n + 1)).symm_apply_apply]
    have hnocomp₁ : ∀ i : Fin (n + 1),
        ¬ ColZeroLe M₁ i (cycNext i) ∧ ¬ ColZeroLe M₁ i (cycPrev i) := by
      intro i
      obtain ⟨h1, h2⟩ := hnocomp (finCycle sh i)
      refine ⟨fun h ↦ h1 fun r hr ↦ ?_, fun h ↦ h2 fun r hr ↦ ?_⟩
      · have heq : finCycle sh (cycNext i) = cycNext (finCycle sh i) := by
          simp only [cycNext_def, finRotate_eq_add_one, finCycle_apply]
          exact add_right_comm i 1 sh
        rw [← heq]; exact h r hr
      · have heq : finCycle sh (cycPrev i) = cycPrev (finCycle sh i) := by
          simp only [cycPrev_def, finRotate_symm_eq_sub_one, finCycle_apply]
          exact sub_add_eq_add_sub i 1 sh
        rw [← heq]; exact h r hr
    have hnot_le_10 : ¬ ColZeroLe M₁ c₁ c₀ := by
      rw [← hcyc10]; exact (hnocomp₁ c₁).2
    have hnot_le_01 : ¬ ColZeroLe M₁ c₀ c₁ := by
      rw [← hcyc01]; exact (hnocomp₁ c₀).1
    simp only [colZeroLe_def, not_forall] at hnot_le_10 hnot_le_01
    obtain ⟨k', hk'1, hk'0⟩ := hnot_le_10
    obtain ⟨k'', hk''0, hk''1⟩ := hnot_le_01
    have hkk' : k ≠ k' := fun h ↦ hk'0 (h ▸ h0z)
    have hkk'' : k ≠ k'' := fun h ↦ hk''1 (h ▸ h1z)
    have hk'k'' : k' ≠ k'' := fun h ↦ hk'0 (h ▸ hk''0)
    have hcyc12 : cycNext c₁ = c₂ := by
      apply Fin.ext; simp [cycNext_val, Fin.ext_iff, Fin.val_last, c₁, c₂]; omega
    have hcyc21 : cycPrev c₂ = c₁ := by
      rw [← hcyc12, cycPrev_def, cycNext_def, (finRotate (n + 1)).symm_apply_apply]
    have hnot_le_21 : ¬ ColZeroLe M₁ c₂ c₁ := by
      rw [← hcyc21]; exact (hnocomp₁ c₂).2
    have hk''2 : M₁ k'' c₂ = 0 := by
      by_contra hne
      apply hnot_le_21
      intro r hr
      rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
      · exact h1z
      · exact hk'1
      · exact False.elim (hne hr)
    have hc02_ne : c₀ ≠ c₂ := fun h ↦ by
      have := congrArg Fin.val h; simp [c₀, c₂] at this
    have hadj_02 : M₁ k'' (cycPrev c₀) = 0 ∨ M₁ k'' (cycNext c₀) = 0 :=
      lem_zero_order M₁ hM₁ h3₁ hli₁ k'' hc02_ne hk''0 hk''2
    have hprev0_z : M₁ k'' (cycPrev c₀) = 0 := by
      rcases hadj_02 with hp | hn
      · exact hp
      · rw [hcyc01] at hn; exact absurd hn hk''1
    have hm_eq0 : m = 0 := by
      by_contra hne0
      have hm1 : 1 ≤ m := by omega
      have hprev0 : cycPrev c₀ = ⟨n, by omega⟩ := by
        apply Fin.ext; simp [c₀]
      let c_last := cycPrev c₀
      have hc02 : c₀ < c₂ := by rw [Fin.lt_def]; simp [c₀, c₂]
      have hc2_last : c₂ < c_last := by
        dsimp only [c_last]; rw [Fin.lt_def, hprev0]; simp [c₂]; omega
      let c_emb := orderEmbFin3 hc02 hc2_last
      have hdet0 : (M₁.submatrix id c_emb).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero k'' (fun p ↦ by
          fin_cases p
          · change M₁ k'' c₀ = 0; exact hk''0
          · change M₁ k'' c₂ = 0; exact hk''2
          · change M₁ k'' c_last = 0; exact hprev0_z)
      exact (hpos₁ c_emb).ne' hdet0
    have hn2 : n = 2 := by omega
    subst hn2
    have hk'2 : M₁ k' c₂ = 0 := by
      by_contra hne
      have hcyc20 : cycNext c₂ = c₀ := by apply Fin.ext; simp [cycNext_val, c₂, c₀]
      apply (hnocomp₁ c₂).1
      rw [hcyc20]
      intro r hr
      rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
      · exact h0z
      · exact False.elim (hne hr)
      · exact hk''0
    have hk2 : M₁ k c₂ ≠ 0 := by
      intro h0
      have hdet0 : (M₁.submatrix id (RelEmbedding.refl (· ≤ ·))).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero (2 : Fin 3) (fun r ↦ by
          rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
          · exact h0
          · exact hk'2
          · exact hk''2)
      exact (hpos₁ (RelEmbedding.refl (· ≤ ·))).ne' hdet0
    refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
    · intro r
      let c_r : Fin 3 := if r = k' then c₀ else if r = k'' then c₁ else c₂
      refine ⟨(finCycle sh) c_r, ?_, fun c (hc : M r c ≠ 0) ↦ ?_⟩
      · dsimp only
        have hval : M r ((finCycle sh) c_r) = M₁ r c_r := rfl
        rw [hval]
        rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
        · simp [c_r, hkk', hkk'', hk2]
        · simp [c_r, hk'0]
        · simp [c_r, hk'k''.symm, hk''1]
      · have hc' : M₁ r ((finCycle sh).symm c) ≠ 0 := by
          intro h0; apply hc
          have h1 : M r ((finCycle sh) ((finCycle sh).symm c)) = 0 := h0
          rwa [(finCycle sh).apply_symm_apply] at h1
        have hsub : (finCycle sh).symm c = c_r := by
          have hall := fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k''
          generalize hx : (finCycle sh).symm c = x at hc' ⊢
          rcases hall with rfl | rfl | rfl
          · simp only [c_r, hkk', hkk'', ↓reduceIte]
            fin_cases x
            · exact False.elim (hc' h0z)
            · exact False.elim (hc' h1z)
            · rfl
          · simp only [c_r, ↓reduceIte]
            fin_cases x
            · rfl
            · exact False.elim (hc' hk'1)
            · exact False.elim (hc' hk'2)
          · simp only [c_r, hk'k''.symm, ↓reduceIte]
            fin_cases x
            · exact False.elim (hc' hk''0)
            · rfl
            · exact False.elim (hc' hk''2)
        rw [← hsub, (finCycle sh).apply_symm_apply]
    · intro c
      let x := (finCycle sh).symm c
      have hc_eq : ∀ r : Fin 3, M r c = M₁ r x := by
        intro r
        have h1 : M r ((finCycle sh) ((finCycle sh).symm c)) = M₁ r x := rfl
        rwa [(finCycle sh).apply_symm_apply] at h1
      let r_x : Fin 3 := if x = c₀ then k' else if x = c₁ then k'' else k
      refine ⟨r_x, ?_, fun r (hr : M r c ≠ 0) ↦ ?_⟩
      · rcases x with ⟨_ | _ | _ | _, hx⟩
        · simp only [r_x, c₀, ↓reduceIte, hc_eq]; exact hk'0
        · simp only [r_x, c₀, c₁, ↓reduceIte, hc_eq]; exact hk''1
        · simp only [r_x, c₀, c₁, hc_eq]; exact hk2
        · omega
      · rcases x with ⟨_ | _ | _ | _, hx⟩
        · have hr' : M₁ r c₀ ≠ 0 := by
            have h0eq : (⟨0, hx⟩ : Fin (2 + 1)) = c₀ := rfl
            rwa [hc_eq, h0eq] at hr
          have hrx : r_x = k' := by simp [r_x, c₀]
          rw [hrx]
          rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
          · exact absurd h0z hr'
          · rfl
          · exact absurd hk''0 hr'
        · have hr' : M₁ r c₁ ≠ 0 := by
            have h1eq : (⟨1, hx⟩ : Fin (2 + 1)) = c₁ := rfl
            rwa [hc_eq, h1eq] at hr
          have hrx : r_x = k'' := by simp [r_x, c₀, c₁]
          rw [hrx]
          rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
          · exact absurd h1z hr'
          · exact absurd hk'1 hr'
          · rfl
        · have hr' : M₁ r c₂ ≠ 0 := by
            have h2eq : (⟨2, hx⟩ : Fin (2 + 1)) = c₂ := rfl
            rwa [hc_eq, h2eq] at hr
          have hrx : r_x = k := by simp [r_x, c₀, c₁]
          rw [hrx]
          rcases fin3_eq_or_eq_or_eq r k k' k'' hkk' hkk'' hk'k'' with rfl | rfl | rfl
          · rfl
          · exact absurd hk'2 hr'
          · exact absurd hk''2 hr'
        · omega

/-! ### Main Rank 3 Characterization (`Theorem 5.8`) -/

private noncomputable def zeroCount3 {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) : ℕ :=
  let := Classical.propDecidable
  (Finset.univ.filter fun p : Fin 3 × Fin n ↦ M p.1 p.2 = 0).card

private theorem zeroCount3_le {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) :
    zeroCount3 M ≤ 3 * n := by
  unfold zeroCount3
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem zeroCount3_lt_of_colSub {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (i j : Fin n) (ε : ℝ) (hle : ColZeroLe M i j) (hnle : ¬ ColZeroLe (colSub M i j ε) i j) :
    zeroCount3 M < zeroCount3 (colSub M i j ε) := by
  classical
  unfold zeroCount3
  refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simp only [colSub_apply]
    split_ifs with hci
    · subst hci
      have h0j : M p.1 j = 0 := hle p.1 hp
      rw [hp, h0j]; ring
    · exact hp
  · simp only [colZeroLe_def, not_forall] at hnle
    obtain ⟨k, hki', hkj'⟩ := hnle
    have hmem := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ (k, i), hki'⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    apply hkj'
    simp only [colSub_apply] at hki' ⊢
    split_ifs with hij
    · subst hij
      simp only [↓reduceIte] at hki'
      have h0 : M k j = 0 := hmem
      simp [h0]
    · exact hle k hmem

private theorem isConstructibleFrom_one_of_posMaximalThreeMinors :
    ∀ (bound : ℕ) {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ),
      n * (3 * n + 2) - zeroCount3 M ≤ bound →
      IsNonnegMatrix M → HasPosMaximalThreeMinors M → M.rank = 3 →
      IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro bound
  induction bound with
  | zero =>
    intro n M hbound hM hpos hrank
    have hn3 : 3 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
    have hz : zeroCount3 M ≤ 3 * n := zeroCount3_le M
    have hlt : 3 * n < n * (3 * n + 2) := by nlinarith
    omega
  | succ b ih =>
    intro n M hbound hM hpos hrank
    have hn3 : 3 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    by_cases hcomp : ∃ i : Fin (m + 3), ColZeroLe M i (cycNext i) ∨ ColZeroLe M i (cycPrev i)
    · obtain ⟨i, hci⟩ := hcomp
      obtain ⟨j, hj_adj, hle⟩ : ∃ j : Fin (m + 3),
          (j = cycPrev i ∨ j = cycNext i) ∧ ColZeroLe M i j := by
        rcases hci with h1 | h2
        · exact ⟨cycNext i, Or.inr rfl, h1⟩
        · exact ⟨cycPrev i, Or.inl rfl, h2⟩
      obtain ⟨ε, hε_pos, hM', h3', hconst', hterm⟩ :=
        lem_col_subtract M hM hpos hrank i j hj_adj hle
      have hrank' : (colSub M i j ε).rank = 3 := by
        have hij_ne : i ≠ j := by
          rcases hj_adj with rfl | rfl
          · intro h; have := congrArg Fin.val h; rw [cycPrev_val] at this
            split_ifs at this with hi0
            · subst hi0; simp at this
            · have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
              omega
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
            rw [hcol]
            exact Submodule.subset_span ⟨c, rfl⟩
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
          · have hcol : (colSub M i j ε).col c = M.col c := by
              ext r; simp [colSub_apply, hci']
            rw [hcol]
            exact Submodule.subset_span ⟨c, rfl⟩
        omega
      rcases hterm with ⟨c₀, hc₀⟩ | hnle
      · have hnotpos0 : ¬ HasPosMaximalThreeMinors (colSub M i j ε) :=
          fun hp ↦ (hp c₀).ne' hc₀
        let P : ∀ k : ℕ, Matrix (Fin 3) (Fin k) ℝ → Prop := fun k A ↦
          IsNonnegMatrix A → k ≤ m + 3 → ¬ HasPosMaximalThreeMinors A →
            IsConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ)
        have hP : P (m + 3) (colSub M i j ε) := by
          refine cor_3x3_pos_induction P
            (fun {k} A _ hposA _ _ _ hnotposA ↦ False.elim (hnotposA hposA))
            (fun {k} A idx α β hα hβ hcomb hrec hA hk4_le _ ↦ ?_) (colSub M i j ε) hM' h3' hrank'
          have hsub_nn : IsNonnegMatrix (A.submatrix id idx.succAbove) := fun r c ↦ hA r _
          have hsub_const : IsConstructibleFrom (A.submatrix id idx.succAbove)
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
                  zeroCount3 (A.submatrix id idx.succAbove) ≤ b := by
                have hz_le : zeroCount3 M ≤ 3 * (m + 3) := zeroCount3_le M
                have hk_lt : k + 3 < m + 3 := by omega
                have h1 : (k + 3) * (3 * (k + 3) + 2) + 3 * (m + 3) <
                    (m + 3) * (3 * (m + 3) + 2) := by
                  nlinarith
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
              exact ih (A.submatrix id idx.succAbove) hlt_b hsub_nn hpos_sub hsub_rk
            · exact hrec hsub_nn (by omega) hpos_sub
          exact (isConstructibleFrom_colDelete_of_cone A idx hα hβ hcomb).trans hsub_const
        exact hconst'.trans (hP hM' (le_refl _) hnotpos0)
      · let P : ∀ k : ℕ, Matrix (Fin 3) (Fin k) ℝ → Prop := fun k A ↦
          IsNonnegMatrix A → k ≤ m + 3 → (∀ h : k = m + 3, h ▸ A = colSub M i j ε) →
            IsConstructibleFrom A (1 : Matrix (Fin 3) (Fin 3) ℝ)
        have hP : P (m + 3) (colSub M i j ε) := by
          refine cor_3x3_pos_induction P
            (fun {k} A hA hposA hrankA _ hk_le heq ↦ ?_)
            (fun {k} A idx α β hα hβ hcomb hrec hA hk4_le _ ↦ ?_) (colSub M i j ε) hM' h3' hrank'
          · have hlt_b : k * (3 * k + 2) - zeroCount3 A ≤ b := by
              by_cases hkn : k < m + 3
              · have hz_le : zeroCount3 M ≤ 3 * (m + 3) := zeroCount3_le M
                have hk3 : 3 ≤ k := hrankA ▸ (by simpa using A.rank_le_card_width)
                have hk_le' : k + 1 ≤ m + 3 := hkn
                have h1 : k * (3 * k + 2) + 3 * (m + 3) < (m + 3) * (3 * (m + 3) + 2) := by
                  nlinarith
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
              · have hkn_eq : k = m + 3 := by omega
                subst hkn_eq
                obtain rfl := heq rfl
                have hz_lt : zeroCount3 M < zeroCount3 (colSub M i j ε) :=
                  zeroCount3_lt_of_colSub M i j ε hle hnle
                have hz_le : zeroCount3 (colSub M i j ε) ≤ 3 * (m + 3) := zeroCount3_le _
                have hnonlin : 3 * (m + 3) ≤ (m + 3) * (3 * (m + 3) + 2) := by nlinarith
                omega
            exact ih A hlt_b hA hposA hrankA
          · have hsub_nn : IsNonnegMatrix (A.submatrix id idx.succAbove) := fun r c ↦ hA r _
            exact (isConstructibleFrom_colDelete_of_cone A idx hα hβ hcomb).trans
              (hrec hsub_nn (by omega) (fun h ↦ False.elim (by omega)))
        exact hconst'.trans (hP hM' (le_refl _) (fun _ ↦ rfl))
    · push Not at hcomp
      obtain ⟨hn_eq, hcases⟩ := lem_three_cols M hM hpos hrank hcomp
      have hm0 : m = 0 := by omega
      subst hm0
      rcases hcases with ⟨hrow0, hcol0⟩ | ⟨hrow1, hcol1⟩
      · have hdet : 0 < M.det := by
          simpa using hpos (RelEmbedding.refl (· ≤ ·))
        exact isConstructibleFrom_one_fin3_single_zero M hM hdet hrow0 hcol0
      · have hdet : 0 < M.det := by
          simpa using hpos (RelEmbedding.refl (· ≤ ·))
        exact isConstructibleFrom_one_fin3_monomial M hM hdet hrow1 hcol1

/-- **Theorem 5.8**: Every non-negative `3 × n` real matrix `M` of rank `3`
with strictly positive maximal (`3 × 3`) minors can be constructed from `I₃` by elementary column
operations (`ColOpStep`). -/
theorem Thm_main_3xn {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hpos : HasPosMaximalThreeMinors M) (hrank : M.rank = 3) :
    IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  isConstructibleFrom_one_of_posMaximalThreeMinors (n * (3 * n + 2) - zeroCount3 M) M
    (le_refl _) hM hpos hrank

end Papers.arxiv_2503_19275
