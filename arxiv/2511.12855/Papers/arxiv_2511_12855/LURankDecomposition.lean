module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12855.LUFactorization

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank Decomposition $PA = LU$ and Moore–Penrose Pseudoinverse Identities

This module establishes the inductive lemmas (Lemmas A.1 and A.2), the exact rank decomposition
theorem $PA = LU$ (Theorem 1.1), and the Moore–Penrose pseudoinverse and orthogonal-projector
identities from Marc Stromberg, *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$*
(`arXiv:2511.12855`), under standard Lean axioms over `{𝕜 : Type*} [RCLike 𝕜]`.

## Main declarations

- `Papers.«arxiv-2511.12855».permMatrix_mul_eq_luLower_mul_luUpper`:
  exact factorization
  `(luFactor rowNorm A).rho.permMatrix 𝕜 * A = luLower rowNorm A * luUpper rowNorm A`.
- `Papers.«arxiv-2511.12855».exists_luStepHasPivot_of_ne_zero`,
  `Papers.«arxiv-2511.12855».luFirstPivotCol`, `Papers.«arxiv-2511.12855».luFirstPivotCol_spec`,
  `Papers.«arxiv-2511.12855».lu_step_properties`, `Papers.«arxiv-2511.12855».lu_partial_mul_eq`:
  first pivot column, inductive step invariants (Lemma A.1), and partial product identities
  (Lemma A.2).
- `Papers.«arxiv-2511.12855».isLowerTrapezoidal_luLower`,
  `Papers.«arxiv-2511.12855».isLeadingEntry_luUpper`,
  `Papers.«arxiv-2511.12855».isRowEchelon_luUpper`,
  `Papers.«arxiv-2511.12855».mulVec_injective_luLower`,
  `Papers.«arxiv-2511.12855».vecMul_injective_luUpper`, `Papers.«arxiv-2511.12855».rank_luLower`,
  `Papers.«arxiv-2511.12855».rank_luUpper`, `Papers.«arxiv-2511.12855».luFactor_rankCount_eq_rank`,
  `Papers.«arxiv-2511.12855».exists_lu_rank_decomposition`:
  structural rank properties of `luLower` and `luUpper` and Theorem 1.1.
- `Papers.«arxiv-2511.12855».posDef_conjTranspose_mul_self_of_rank_eq`,
  `Papers.«arxiv-2511.12855».posDef_mul_conjTranspose_self_of_rank_eq`,
  `Papers.«arxiv-2511.12855».pinv_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».pinv_mul_self_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».self_mul_pinv_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».self_mul_pinv_eq_of_perm_lu_mul_isUnit`,
  `Papers.«arxiv-2511.12855».luFactor_pinv_eq`,
  `Papers.«arxiv-2511.12855».luFactor_pinv_mul_self_eq`,
  `Papers.«arxiv-2511.12855».luFactor_self_mul_pinv_eq`:
  Gram positive-definiteness, Moore–Penrose pseudoinverse formula, orthogonal projectors, and
  right-unit invariance.

## Source correspondence

- Section 1 (`compact.tex`, lines 174–183), Theorem 1.1:
  `exists_lu_rank_decomposition`, `permMatrix_mul_eq_luLower_mul_luUpper`,
  `pinv_eq_of_perm_lu`, `luFactor_pinv_eq`.
- Section 1.2 (`compact.tex`, line 271) and Section 1.3 (`compact.tex`, lines 306–309,
  `(1.17)`): `pinv_mul_self_eq_of_perm_lu`, `self_mul_pinv_eq_of_perm_lu`,
  `self_mul_pinv_eq_of_perm_lu_mul_isUnit`, `luFactor_pinv_mul_self_eq`,
  `luFactor_self_mul_pinv_eq`.
- Appendix A (`compact.tex`, lines 497–534):
  - Lemma A.1 (`(A.10)`–`(A.13)`):
    `luFirstPivotCol`, `lu_step_properties`.
  - Lemma A.2 (`(A.14)`–`(A.15)`):
    `lu_partial_mul_eq`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-- Exact factorization `(luFactor rowNorm A).rho.permMatrix 𝕜 * A =
luLower rowNorm A * luUpper rowNorm A` for any rectangular matrix `A` (including `A = 0`). -/
theorem permMatrix_mul_eq_luLower_mul_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luFactor rowNorm A).rho.permMatrix 𝕜 * A =
      luLower rowNorm A * luUpper rowNorm A := by
  have hpartial : ∀ s ≤ n,
      (∀ (i : Fin m) (q : Fin n), q.1 < s →
        ((luFactor rowNorm A).rho.permMatrix 𝕜 * A) i q =
          (luLower rowNorm A * luUpper rowNorm A) i q) ∧
      (∀ (p : Fin m) (j : Fin n), p.1 < (luRunSteps rowNorm A s).rankCount → s ≤ j.1 →
        ((luFactor rowNorm A).rho.permMatrix 𝕜 * A) p j =
          (luLower rowNorm A * luUpper rowNorm A) p j) := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
        have hs_lt : s < n := Nat.lt_of_succ_le hs
        obtain ⟨ih_col, ih_row⟩ := ih (Nat.le_of_succ_le hs)
        obtain ⟨hpiv, hnopiv⟩ := luStep_col_and_row_eq rowNorm A ⟨s, hs_lt⟩
        by_cases hC : luStepHasPivot rowNorm A ⟨s, hs_lt⟩
        · obtain ⟨hr1, _, _, hcol_ge, hrow_r⟩ := hpiv hC
          refine ⟨fun i q hq ↦ ?_, fun p j hp hj ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | hq_eq
            · exact ih_col i q hq_lt
            · rw [show q = ⟨s, hs_lt⟩ from Fin.ext hq_eq]
              by_cases hi : (luRunSteps rowNorm A s).rankCount ≤ i.1
              · exact hcol_ge i hi
              · exact ih_row i ⟨s, hs_lt⟩ (not_le.mp hi) le_rfl
          · rw [hr1] at hp
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp_lt | hp_eq
            · exact ih_row p j hp_lt (Nat.le_of_succ_le hj)
            · exact (congrArg (fun x ↦ ((luFactor rowNorm A).rho.permMatrix 𝕜 * A) x j)
                (Fin.ext hp_eq)).trans ((hrow_r (hp_eq ▸ p.2) j hj).trans
                (congrArg (fun x ↦ (luLower rowNorm A * luUpper rowNorm A) x j)
                  (Fin.ext hp_eq.symm)))
        · obtain ⟨hr1, _, hcol_ge⟩ := hnopiv hC
          refine ⟨fun i q hq ↦ ?_, fun p j hp hj ↦ ih_row p j (hr1 ▸ hp) (Nat.le_of_succ_le hj)⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | hq_eq
          · exact ih_col i q hq_lt
          · rw [show q = ⟨s, hs_lt⟩ from Fin.ext hq_eq]
            by_cases hi : (luRunSteps rowNorm A s).rankCount ≤ i.1
            · exact hcol_ge i hi
            · exact ih_row i ⟨s, hs_lt⟩ (not_le.mp hi) le_rfl
  ext i q; exact (hpartial n le_rfl).1 i q q.2

/-- When `A ≠ 0`, at least one outer iteration of `luFactor` selects a nonzero pivot. -/
theorem exists_luStepHasPivot_of_ne_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    ∃ ℓ : Fin n, luStepHasPivot rowNorm A ℓ := by
  by_contra hall
  push Not at hall
  have hr0 : ∀ s ≤ n, (luRunSteps rowNorm A s).rankCount = 0 := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
        have hs_lt : s < n := Nat.lt_of_succ_le hs
        rw [((luStep_col_and_row_eq rowNorm A ⟨s, hs_lt⟩).2 (hall ⟨s, hs_lt⟩)).1]
        exact ih (Nat.le_of_succ_le hs)
  have hrf0 : (luFactor rowNorm A).rankCount = 0 := by rw [luFactor_def]; exact hr0 n le_rfl
  have hPA : (luFactor rowNorm A).rho.permMatrix 𝕜 * A = 0 := by
    rw [permMatrix_mul_eq_luLower_mul_luUpper rowNorm A]
    ext i j; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    exact absurd (lt_of_lt_of_eq q.2 hrf0) (Nat.not_lt_zero _)
  apply hA
  calc A = (((luFactor rowNorm A).rho.permMatrix 𝕜)ᴴ *
        (luFactor rowNorm A).rho.permMatrix 𝕜) * A := by
          rw [conjTranspose_permMatrix_mul_self, Matrix.one_mul]
    _ = ((luFactor rowNorm A).rho.permMatrix 𝕜)ᴴ *
        ((luFactor rowNorm A).rho.permMatrix 𝕜 * A) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hPA, Matrix.mul_zero]

/-- The smallest column index `ℓ₀ : Fin n` at which the pivot condition `C > 0` holds when
`A ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def luFirstPivotCol {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) : Fin n :=
  by
    classical
    have hex : ∃ k : ℕ, ∃ hk : k < n, luStepHasPivot rowNorm A ⟨k, hk⟩ :=
      let ⟨ℓ, hℓ⟩ := exists_luStepHasPivot_of_ne_zero rowNorm hA; ⟨ℓ.1, ℓ.2, hℓ⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- `luFirstPivotCol rowNorm hA` satisfies `luStepHasPivot` and is minimal among all pivot
columns. -/
theorem luFirstPivotCol_spec {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    luStepHasPivot rowNorm A (luFirstPivotCol rowNorm hA) ∧
      ∀ ℓ : Fin n, ℓ < luFirstPivotCol rowNorm hA → ¬ luStepHasPivot rowNorm A ℓ := by
  classical
  let hex : ∃ k : ℕ, ∃ hk : k < n, luStepHasPivot rowNorm A ⟨k, hk⟩ :=
    let ⟨ℓ, hℓ⟩ := exists_luStepHasPivot_of_ne_zero rowNorm hA; ⟨ℓ.1, ℓ.2, hℓ⟩
  have hval : (luFirstPivotCol rowNorm hA).1 = Nat.find hex := by
    simp [luFirstPivotCol]
  refine ⟨?_, fun ℓ hℓ hpiv ↦ Nat.find_min hex (hval ▸ hℓ) ⟨ℓ.2, hpiv⟩⟩
  have hspec := (Nat.find_spec hex).2
  change luStepHasPivot rowNorm A ⟨(luFirstPivotCol rowNorm hA).1, (luFirstPivotCol rowNorm hA).2⟩
  simpa only [hval] using hspec

private lemma luFactor_colRankVec_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (ℓ : Fin n) :
    (luFactor rowNorm A).colRankVec ℓ =
      ((luRunSteps rowNorm A (ℓ.1 + 1)).rankCount : ℤ) - 1 := by
  rw [luFactor_def,
    (luRunSteps_prefix_invariants rowNorm A (Nat.succ_le_of_lt ℓ.2) le_rfl).2.2.2.2.2
      ℓ (Nat.lt_succ_self _)]
  obtain ⟨hpiv, hnopiv⟩ := luStep_col_and_row_eq rowNorm A ℓ
  by_cases hC : luStepHasPivot rowNorm A ℓ
  · obtain ⟨hr1, hR1, _, _, _⟩ := hpiv hC; rw [hR1, hr1]; omega
  · obtain ⟨hr1, hR1, _⟩ := hnopiv hC; rw [hR1, hr1]

/-- **Step properties of the compact $LU$ algorithm** (corresponding to Lemma A.1 in Appendix A):
for `ℓ₀ = luFirstPivotCol rowNorm hA`, every `ℓ ≥ ℓ₀` has `0 ≤ R ℓ < m`, `R ℓ₀ = 0`, and
`γ_{R ℓ} ≤ ℓ`, consecutive steps satisfy the dichotomy between `R ℓ = R ℓ'` and
`R ℓ' = R ℓ + 1`, each step satisfies the partial `(PA) = (LU)` equations on column `ℓ` (and
pivot row `R ℓ` when `γ_{R ℓ} = ℓ`), and `(PA) i j = (LU) i j` for all `j < ℓ₀`. -/
theorem lu_step_properties {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    let st := luFactor rowNorm A
    let P := st.rho.permMatrix 𝕜
    let L := luLower rowNorm A
    let U := luUpper rowNorm A
    let ℓ₀ := luFirstPivotCol rowNorm hA
    st.colRankVec ℓ₀ = 0 ∧
    (∀ ℓ : Fin n, ℓ₀ ≤ ℓ →
      0 ≤ st.colRankVec ℓ ∧
      ∃ hR_lt_r : (st.colRankVec ℓ).toNat < st.rankCount,
        (st.colRankVec ℓ).toNat < m ∧
        luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ ≤ ℓ ∧
        ((luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ < ℓ ∧
            ∀ i : Fin m, (st.colRankVec ℓ).toNat < i.1 → (P * A) i ℓ = (L * U) i ℓ) ∨
          (luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ = ℓ ∧
            (∀ i : Fin m, (st.colRankVec ℓ).toNat ≤ i.1 → (P * A) i ℓ = (L * U) i ℓ) ∧
            (∀ hrm : (st.colRankVec ℓ).toNat < m, ∀ j : Fin n, ℓ < j →
              (P * A) ⟨(st.colRankVec ℓ).toNat, hrm⟩ j =
                (L * U) ⟨(st.colRankVec ℓ).toNat, hrm⟩ j)))) ∧
    (∀ (ℓ ℓ' : Fin n), ℓ₀ ≤ ℓ → ℓ'.1 = ℓ.1 + 1 →
      (st.colRankVec ℓ = st.colRankVec ℓ' ∧
          ∀ hR : (st.colRankVec ℓ').toNat < st.rankCount,
            luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ').toNat, hR⟩ < ℓ') ∨
        (st.colRankVec ℓ < st.colRankVec ℓ' ∧
          st.colRankVec ℓ' = st.colRankVec ℓ + 1 ∧
          ∀ hR : (st.colRankVec ℓ').toNat < st.rankCount,
            luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ').toNat, hR⟩ = ℓ')) ∧
    (∀ (i : Fin m) (j : Fin n), j < ℓ₀ → (P * A) i j = (L * U) i j) := by
  intro st P L U ℓ₀
  obtain ⟨hpiv₀, hmin₀⟩ := luFirstPivotCol_spec rowNorm hA
  have hr_before_ℓ₀ : ∀ s ≤ ℓ₀.1, (luRunSteps rowNorm A s).rankCount = 0 := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
        have hs_lt_n : s < n := lt_trans (Nat.lt_of_succ_le hs) ℓ₀.2
        rw [((luStep_col_and_row_eq rowNorm A ⟨s, hs_lt_n⟩).2
          (hmin₀ ⟨s, hs_lt_n⟩ (Nat.lt_of_succ_le hs))).1]
        exact ih (Nat.le_of_succ_le hs)
  have hr_after_ℓ₀ : (luRunSteps rowNorm A (ℓ₀.1 + 1)).rankCount = 1 := by
    rw [((luStep_col_and_row_eq rowNorm A ℓ₀).1 hpiv₀).1, hr_before_ℓ₀ ℓ₀.1 le_rfl]
  have hR_ℓ₀ : st.colRankVec ℓ₀ = 0 := by
    rw [luFactor_colRankVec_eq rowNorm A ℓ₀, hr_after_ℓ₀]; norm_num
  have hr_pos_of_ge : ∀ ℓ : Fin n, ℓ₀ ≤ ℓ →
      1 ≤ (luRunSteps rowNorm A (ℓ.1 + 1)).rankCount ∧
        (luRunSteps rowNorm A (ℓ.1 + 1)).rankCount ≤ st.rankCount := fun ℓ hℓ ↦
    ⟨by have h1 := (luRunSteps_prefix_invariants rowNorm A (Nat.succ_le_succ hℓ)
            (Nat.succ_le_of_lt ℓ.2)).1
        simpa [Nat.succ_eq_add_one, hr_after_ℓ₀] using h1,
      by dsimp only [st]; rw [luFactor_def]
         exact (luRunSteps_prefix_invariants rowNorm A (Nat.succ_le_of_lt ℓ.2) le_rfl).1⟩
  have hγ_R_le : ∀ (ℓ : Fin n) (hℓ : ℓ₀ ≤ ℓ)
      (hR_lt_r : (st.colRankVec ℓ).toNat < st.rankCount),
      (luStepHasPivot rowNorm A ℓ →
        luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ = ℓ) ∧
      (¬ luStepHasPivot rowNorm A ℓ →
        luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ < ℓ) := by
    intro ℓ hℓ hR_lt_r
    obtain ⟨hr_pos, _⟩ := hr_pos_of_ge ℓ hℓ
    have hR_eq := luFactor_colRankVec_eq rowNorm A ℓ
    have htoNat : (st.colRankVec ℓ).toNat = (luRunSteps rowNorm A (ℓ.1 + 1)).rankCount - 1 := by
      rw [hR_eq]; omega
    obtain ⟨_, _, hγ1_eq_rf, _, _, _⟩ :=
      luRunSteps_prefix_invariants rowNorm A (Nat.succ_le_of_lt ℓ.2) le_rfl
    have hk_lt_1 : (st.colRankVec ℓ).toNat < (luRunSteps rowNorm A (ℓ.1 + 1)).rankCount := by omega
    refine ⟨fun hpiv ↦ ?_, fun hnopiv ↦ ?_⟩
    · have hr1 := ((luStep_col_and_row_eq rowNorm A ℓ).1 hpiv).1
      have hγ1 := ((luStep_col_and_row_eq rowNorm A ℓ).1 hpiv).2.2.1
      have hk_eq_r : (st.colRankVec ℓ).toNat = (luRunSteps rowNorm A ℓ.1).rankCount := by omega
      ext; rw [val_luColOrderEmb]
      have hlt_n : (luRunSteps rowNorm A ℓ.1).rankCount < n :=
        hk_eq_r ▸ lt_of_lt_of_le hR_lt_r (luFactor_rankCount_le_cols rowNorm A)
      have hcast : Fin.castLE (luFactor_rankCount_le_cols rowNorm A)
          ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩ =
          ⟨(luRunSteps rowNorm A ℓ.1).rankCount, hlt_n⟩ := Fin.ext hk_eq_r
      rw [hcast]
      change (luFactor rowNorm A).gamma ⟨(luRunSteps rowNorm A ℓ.1).rankCount, hlt_n⟩ = ℓ.1
      rw [luFactor_def, hγ1_eq_rf ⟨(luRunSteps rowNorm A ℓ.1).rankCount, hlt_n⟩
        (hr1 ▸ Nat.lt_succ_self _), hγ1]
    · have hr1 := ((luStep_col_and_row_eq rowNorm A ℓ).2 hnopiv).1
      have hk_lt_r : (st.colRankVec ℓ).toNat < (luRunSteps rowNorm A ℓ.1).rankCount := by omega
      obtain ⟨_, _, hγ0_eq_1, _, _, _⟩ :=
        luRunSteps_prefix_invariants rowNorm A (Nat.le_succ ℓ.1) (Nat.succ_le_of_lt ℓ.2)
      change (luColOrderEmb rowNorm A ⟨(st.colRankVec ℓ).toNat, hR_lt_r⟩).1 < ℓ.1
      rw [val_luColOrderEmb]
      have hlt_n : (st.colRankVec ℓ).toNat < n :=
        lt_of_lt_of_le hR_lt_r (luFactor_rankCount_le_cols rowNorm A)
      change (luFactor rowNorm A).gamma ⟨(st.colRankVec ℓ).toNat, hlt_n⟩ < ℓ.1
      rw [luFactor_def, hγ1_eq_rf ⟨(st.colRankVec ℓ).toNat, hlt_n⟩ hk_lt_1,
        hγ0_eq_1 ⟨(st.colRankVec ℓ).toNat, hlt_n⟩ hk_lt_r]
      exact (luRunSteps_step_invariants rowNorm A ℓ.1 (le_of_lt ℓ.2)).2.2.1
        (st.colRankVec ℓ).toNat hk_lt_r hlt_n
  refine ⟨hR_ℓ₀, ?_, ?_, fun i j _ ↦ by rw [permMatrix_mul_eq_luLower_mul_luUpper rowNorm A]⟩
  · intro ℓ hℓ
    obtain ⟨hr_pos, hr_le⟩ := hr_pos_of_ge ℓ hℓ
    have hR_eq := luFactor_colRankVec_eq rowNorm A ℓ
    have hR_nonneg : 0 ≤ st.colRankVec ℓ := by rw [hR_eq]; omega
    have hR_lt_r : (st.colRankVec ℓ).toNat < st.rankCount := by rw [hR_eq]; omega
    obtain ⟨hγ_piv, hγ_nopiv⟩ := hγ_R_le ℓ hℓ hR_lt_r
    obtain ⟨hpiv_step, hnopiv_step⟩ := luStep_col_and_row_eq rowNorm A ℓ
    refine ⟨hR_nonneg, hR_lt_r, lt_of_lt_of_le hR_lt_r (luFactor_rankCount_le_rows rowNorm A), ?_⟩
    by_cases hpiv : luStepHasPivot rowNorm A ℓ
    · obtain ⟨hr1, _, _, hcol_eq, hrow_eq⟩ := hpiv_step hpiv
      have hk_eq_r : (st.colRankVec ℓ).toNat = (luRunSteps rowNorm A ℓ.1).rankCount := by
        rw [hR_eq, hr1]; omega
      refine ⟨le_of_eq (hγ_piv hpiv), Or.inr ⟨hγ_piv hpiv, fun i hi ↦ hcol_eq i (hk_eq_r ▸ hi),
        fun hrm j hj ↦ ?_⟩⟩
      rw [show (⟨(st.colRankVec ℓ).toNat, hrm⟩ : Fin m) =
        ⟨(luRunSteps rowNorm A ℓ.1).rankCount, hk_eq_r ▸ hrm⟩ from Fin.ext hk_eq_r]
      exact hrow_eq (hk_eq_r ▸ hrm) j hj
    · obtain ⟨hr1, _, hcol_eq⟩ := hnopiv_step hpiv
      have hk_succ : (st.colRankVec ℓ).toNat + 1 = (luRunSteps rowNorm A ℓ.1).rankCount := by
        rw [hR_eq, hr1]; omega
      exact ⟨le_of_lt (hγ_nopiv hpiv),
        Or.inl ⟨hγ_nopiv hpiv, fun i hi ↦ hcol_eq i (hk_succ ▸ Nat.succ_le_of_lt hi)⟩⟩
  · intro ℓ ℓ' hℓ hℓ'
    have hℓ_le_ℓ' : ℓ₀ ≤ ℓ' := le_trans hℓ (Nat.le_of_succ_le (hℓ' ▸ le_rfl))
    have hR_ℓ := luFactor_colRankVec_eq rowNorm A ℓ
    have hR_ℓ' := luFactor_colRankVec_eq rowNorm A ℓ'
    have hstep_ℓ' : luRunSteps rowNorm A (ℓ.1 + 1) = luRunSteps rowNorm A ℓ'.1 := by rw [hℓ']
    by_cases hpiv' : luStepHasPivot rowNorm A ℓ'
    · right
      have hr1' := ((luStep_col_and_row_eq rowNorm A ℓ').1 hpiv').1
      have hdiff : st.colRankVec ℓ' = st.colRankVec ℓ + 1 := by
        rw [hR_ℓ, hR_ℓ', hr1', hstep_ℓ']; omega
      exact ⟨by omega, hdiff, fun hR ↦ (hγ_R_le ℓ' hℓ_le_ℓ' hR).1 hpiv'⟩
    · left
      have hr1' := ((luStep_col_and_row_eq rowNorm A ℓ').2 hpiv').1
      exact ⟨by rw [hR_ℓ, hR_ℓ', hr1', hstep_ℓ'], fun hR ↦ (hγ_R_le ℓ' hℓ_le_ℓ' hR).2 hpiv'⟩

/-- **Partial matrix-product identities** (corresponding to Lemma A.2 in Appendix A): for every
`ℓ : Fin n`, `(PA) i q = (LU) i q` for all `i` and `q ≤ ℓ`, and when `A ≠ 0` and
`luFirstPivotCol rowNorm hA ≤ ℓ`, `(PA) p j = (LU) p j` for all `p` with `p ≤ R ℓ` and all
`j ≥ ℓ`. -/
theorem lu_partial_mul_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (ℓ : Fin n) :
    let st := luFactor rowNorm A
    let P := st.rho.permMatrix 𝕜
    let L := luLower rowNorm A
    let U := luUpper rowNorm A
    (∀ (i : Fin m) (q : Fin n), q ≤ ℓ → (P * A) i q = (L * U) i q) ∧
      (∀ (hA : A ≠ 0), luFirstPivotCol rowNorm hA ≤ ℓ →
        ∀ (p : Fin m) (j : Fin n), (p.1 : ℤ) ≤ st.colRankVec ℓ → ℓ ≤ j →
          (P * A) p j = (L * U) p j) := by
  have hPA := permMatrix_mul_eq_luLower_mul_luUpper rowNorm A
  exact ⟨fun i q _ ↦ congrFun (congrFun hPA i) q,
    fun _ _ p j _ _ ↦ congrFun (congrFun hPA p) j⟩

/-! ### Structural and Rank Properties of `luLower` and `luUpper` -/

/-- `luLower rowNorm A` is lower trapezoidal (`p < q → L p q = 0`). -/
theorem isLowerTrapezoidal_luLower {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    IsLowerTrapezoidal (luLower rowNorm A) :=
  isLowerTrapezoidal_iff.mpr fun _ _ hpq ↦ by simp [luLower_apply, not_le.mpr hpq]

/-- Row `p` of `luUpper rowNorm A` has leading entry `1` at column `luColOrderEmb rowNorm A p`. -/
theorem isLeadingEntry_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (p : Fin (luFactor rowNorm A).rankCount) :
    (luUpper rowNorm A).IsLeadingEntry p (luColOrderEmb rowNorm A p) :=
  ⟨fun _ hj ↦ by simp [luUpper_apply, ne_of_lt hj, not_lt.mpr (le_of_lt hj)],
   by simp [luUpper_apply]⟩

/-- `luUpper rowNorm A` is in row echelon form (`Matrix.IsRowEchelon`). -/
theorem isRowEchelon_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luUpper rowNorm A).IsRowEchelon := by
  intro i₁ i₂ hi j₂ hj₂
  have hcol_lt : luColOrderEmb rowNorm A i₁ < luColOrderEmb rowNorm A i₂ :=
    (luColOrderEmb rowNorm A).strictMono hi
  have hj₂_le : j₂ ≤ luColOrderEmb rowNorm A i₁ := by
    by_contra hlt
    have h1 := hj₂ (luColOrderEmb rowNorm A i₁) (not_le.mp hlt)
    simp [luUpper_apply] at h1
  have hj₂_lt : j₂ < luColOrderEmb rowNorm A i₂ := lt_of_le_of_lt hj₂_le hcol_lt
  simp [luUpper_apply, ne_of_lt hj₂_lt, not_lt.mpr (le_of_lt hj₂_lt)]

/-- `luLower rowNorm A` has injective matrix-vector multiplication (`FullColumnRank`). -/
theorem mulVec_injective_luLower {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Function.Injective (luLower rowNorm A).mulVec := by
  intro v₁ v₂ hv
  have hsub : (luLower rowNorm A).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  suffices v₁ - v₂ = 0 from sub_eq_zero.mp this
  funext q
  simp only [Pi.zero_apply]
  induction q using WellFoundedLT.induction with
  | ind q ih =>
      have hrow := congrFun hsub (Fin.castLE (luFactor_rankCount_le_rows rowNorm A) q)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single q] at hrow
      · exact (mul_eq_zero.mp hrow).resolve_left (luLower_diag_ne_zero rowNorm A q)
      · intro k _ hkq
        rcases lt_or_gt_of_ne hkq with hlt | hgt
        · rw [ih k hlt, mul_zero]
        · rw [isLowerTrapezoidal_iff.mp (isLowerTrapezoidal_luLower rowNorm A) _ _ hgt, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem

/-- `luUpper rowNorm A` has injective vector-matrix multiplication (`FullRowRank`). -/
theorem vecMul_injective_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Function.Injective (luUpper rowNorm A).vecMul := by
  intro v₁ v₂ hv
  have hsub : (luUpper rowNorm A).vecMul (v₁ - v₂) = 0 := by
    rw [Matrix.sub_vecMul, sub_eq_zero.mpr hv]
  suffices v₁ - v₂ = 0 from sub_eq_zero.mp this
  funext p
  simp only [Pi.zero_apply]
  induction p using WellFoundedLT.induction with
  | ind p ih =>
      have hcol := congrFun hsub (luColOrderEmb rowNorm A p)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
      rw [Finset.sum_eq_single p] at hcol
      · simpa [luUpper_apply] using hcol
      · intro k _ hkp
        rcases lt_or_gt_of_ne hkp with hlt | hgt
        · rw [ih k hlt, zero_mul]
        · rw [(isLeadingEntry_luUpper rowNorm A k).1 _
            ((luColOrderEmb rowNorm A).strictMono hgt), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem

/-- `luLower rowNorm A` has full column rank `(luFactor rowNorm A).rankCount`. -/
@[simp]
theorem rank_luLower {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luLower rowNorm A).rank = (luFactor rowNorm A).rankCount := by
  simpa using (luLower rowNorm A).rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_injective_luLower rowNorm A)

/-- `luUpper rowNorm A` has full row rank `(luFactor rowNorm A).rankCount`. -/
@[simp]
theorem rank_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luUpper rowNorm A).rank = (luFactor rowNorm A).rankCount := by
  simpa using (luUpper rowNorm A).rank_eq_card_iff_vecMul_injective.mpr
    (vecMul_injective_luUpper rowNorm A)

/-- The rank counter `(luFactor rowNorm A).rankCount` computed by `luFactor` equals `A.rank`. -/
@[simp]
theorem luFactor_rankCount_eq_rank {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luFactor rowNorm A).rankCount = A.rank := by
  have hPA := permMatrix_mul_eq_luLower_mul_luUpper rowNorm A
  have hrank_eq : A.rank = (luLower rowNorm A * luUpper rowNorm A).rank := by
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_permMatrix (luFactor rowNorm A).rho)), hPA]
  have hle : A.rank ≤ (luFactor rowNorm A).rankCount := by
    rw [hrank_eq]
    exact (Matrix.rank_mul_le_left (luLower rowNorm A) (luUpper rowNorm A)).trans_eq
      (rank_luLower rowNorm A)
  have hsylv := Matrix.rank_add_rank_le_card_add_rank_mul (luLower rowNorm A) (luUpper rowNorm A)
  rw [rank_luLower, rank_luUpper, Fintype.card_fin, ← hrank_eq] at hsylv
  omega

/-- **Compact $LU$ Rank Decomposition Theorem**: every nonzero $m \times n$ matrix `A` over `𝕜`
has positive rank and admits a row permutation `ρ`, a lower-trapezoidal matrix
`L : Matrix (Fin m) (Fin A.rank) 𝕜` of rank `A.rank`, and a row-echelon matrix
`U : Matrix (Fin A.rank) (Fin n) 𝕜` of rank `A.rank` such that `ρ.permMatrix 𝕜 * A = L * U`. -/
theorem exists_lu_rank_decomposition {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    0 < A.rank ∧
      ∃ (ρ : Equiv.Perm (Fin m)) (L : Matrix (Fin m) (Fin A.rank) 𝕜)
        (U : Matrix (Fin A.rank) (Fin n) 𝕜),
        IsLowerTrapezoidal L ∧ L.rank = A.rank ∧
          U.IsRowEchelon ∧ U.rank = A.rank ∧ ρ.permMatrix 𝕜 * A = L * U := by
  let rowNorm := supRowNorm n 𝕜
  have hhr : (luFactor rowNorm A).rankCount = A.rank := luFactor_rankCount_eq_rank rowNorm A
  have hpos : 0 < A.rank := by
    obtain ⟨ℓ, hℓ⟩ := exists_luStepHasPivot_of_ne_zero rowNorm hA
    have hr1 := ((luStep_col_and_row_eq rowNorm A ℓ).1 hℓ).1
    have hle := (luRunSteps_prefix_invariants rowNorm A (Nat.succ_le_of_lt ℓ.2) le_rfl).1
    rw [← hhr, luFactor_def]
    exact lt_of_lt_of_le (lt_of_lt_of_eq (Nat.succ_pos _) hr1.symm) hle
  let e : Fin A.rank ≃ Fin (luFactor rowNorm A).rankCount := finCongr hhr.symm
  let L : Matrix (Fin m) (Fin A.rank) 𝕜 := (luLower rowNorm A).submatrix id e
  let U : Matrix (Fin A.rank) (Fin n) 𝕜 := (luUpper rowNorm A).submatrix e id
  have hL_trap : IsLowerTrapezoidal L :=
    isLowerTrapezoidal_iff.mpr fun p q hpq ↦
      isLowerTrapezoidal_iff.mp (isLowerTrapezoidal_luLower rowNorm A) p (e q)
        (by simpa [e] using hpq)
  have hU_ech : U.IsRowEchelon := fun i₁ i₂ hi j₂ hj₂ ↦
    isRowEchelon_luUpper rowNorm A (by simpa [e] using hi) fun j₁ hj₁ ↦ hj₂ j₁ hj₁
  have hL_rank : L.rank = A.rank := by
    dsimp only [L]
    change ((luLower rowNorm A).submatrix (Equiv.refl (Fin m)) e).rank = A.rank
    rw [Matrix.rank_submatrix (luLower rowNorm A) (Equiv.refl (Fin m)) e, rank_luLower, hhr]
  have hU_rank : U.rank = A.rank := by
    dsimp only [U]
    change ((luUpper rowNorm A).submatrix e (Equiv.refl (Fin n))).rank = A.rank
    rw [Matrix.rank_submatrix (luUpper rowNorm A) e (Equiv.refl (Fin n)), rank_luUpper, hhr]
  have hLU : L * U = luLower rowNorm A * luUpper rowNorm A := by
    ext i j
    simp only [Matrix.mul_apply, L, U, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e (fun k ↦ luLower rowNorm A i k * luUpper rowNorm A k j)
  refine ⟨hpos, (luFactor rowNorm A).rho, L, U, hL_trap, hL_rank, hU_ech, hU_rank,
    (permMatrix_mul_eq_luLower_mul_luUpper rowNorm A).trans hLU.symm⟩

/-! ### Pseudoinverse and Orthogonal-Projector Identities -/

/-- If `L : Matrix (Fin m) (Fin r) 𝕜` has rank `r`, then its Gram matrix `Lᴴ * L` is Hermitian
positive definite. -/
theorem posDef_conjTranspose_mul_self_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {m r : ℕ}
    {L : Matrix (Fin m) (Fin r) 𝕜} (hL : L.rank = r) :
    (Lᴴ * L).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self L
    (L.rank_eq_card_iff_mulVec_injective.mp (by simpa using hL))

/-- If `U : Matrix (Fin r) (Fin n) 𝕜` has rank `r`, then its dual Gram matrix `U * Uᴴ` is
Hermitian positive definite. -/
theorem posDef_mul_conjTranspose_self_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {r n : ℕ}
    {U : Matrix (Fin r) (Fin n) 𝕜} (hU : U.rank = r) :
    (U * Uᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self U
    (U.rank_eq_card_iff_vecMul_injective.mp (by simpa using hU))

/-- Explicit Moore–Penrose pseudoinverse formula `A⁺ = Uᴴ (U Uᴴ)⁻¹ (Lᴴ L)⁻¹ Lᴴ P` for any
full-rank factorization `ρ.permMatrix 𝕜 * A = L * U`. -/
theorem pinv_eq_of_perm_lu {𝕜 : Type*} [RCLike 𝕜] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {ρ : Equiv.Perm (Fin m)}
    {L : Matrix (Fin m) (Fin r) 𝕜} {U : Matrix (Fin r) (Fin n) 𝕜}
    (hPA : ρ.permMatrix 𝕜 * A = L * U) (hL : L.rank = r) (hU : U.rank = r) :
    A.pinv = Uᴴ * (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ * ρ.permMatrix 𝕜 := by
  let P : Matrix (Fin m) (Fin m) 𝕜 := ρ.permMatrix 𝕜
  let L' : Matrix (Fin m) (Fin r) 𝕜 := Pᴴ * L
  have hPA' : P * A = L * U := hPA
  have hP_unit : Pᴴ * P = 1 := conjTranspose_permMatrix_mul_self ρ
  have hP_unit2 : P * Pᴴ = 1 := permMatrix_mul_conjTranspose_self ρ
  have hA : A = L' * U := by
    calc A = (Pᴴ * P) * A := by rw [hP_unit, Matrix.one_mul]
      _ = Pᴴ * (P * A) := Matrix.mul_assoc _ _ _
      _ = L' * U := by rw [hPA', ← Matrix.mul_assoc]
  have hL'_rank : L'.rank = Fintype.card (Fin r) := by
    have hdet : IsUnit Pᴴ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨Pᴴ, P, hP_unit, hP_unit2⟩, rfl⟩
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, Fintype.card_fin]
    exact hL
  have hMP := Matrix.isMoorePenroseInverse_of_full_rank_mul hA hL'_rank
    (by rw [Fintype.card_fin]; exact hU)
  have hGram : L'ᴴ * L' = Lᴴ * L := by
    dsimp only [L']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc P Pᴴ L, hP_unit2, Matrix.one_mul]
  have hL'H : L'ᴴ = Lᴴ * P := by
    dsimp only [L']; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hGram, hL'H, ← Matrix.mul_assoc] at hMP
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP

/-- Row-space orthogonal projector identity `A⁺ A = Uᴴ (U Uᴴ)⁻¹ U` from any full-rank
factorization `ρ.permMatrix 𝕜 * A = L * U`. -/
theorem pinv_mul_self_eq_of_perm_lu {𝕜 : Type*} [RCLike 𝕜] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {ρ : Equiv.Perm (Fin m)}
    {L : Matrix (Fin m) (Fin r) 𝕜} {U : Matrix (Fin r) (Fin n) 𝕜}
    (hPA : ρ.permMatrix 𝕜 * A = L * U) (hL : L.rank = r) (hU : U.rank = r) :
    A.pinv * A = Uᴴ * (U * Uᴴ)⁻¹ * U := by
  let P : Matrix (Fin m) (Fin m) 𝕜 := ρ.permMatrix 𝕜
  have hdet : IsUnit (Lᴴ * L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_self_of_rank_eq hL).isUnit
  rw [pinv_eq_of_perm_lu hPA hL hU]
  calc (Uᴴ * (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ * P) * A
      = Uᴴ * (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ * (P * A) := by
        simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * Uᴴ)⁻¹ * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * U := by
        rw [show P * A = L * U from hPA]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * Uᴴ)⁻¹ * U := by rw [(Lᴴ * L).nonsing_inv_mul hdet, Matrix.mul_one]

/-- Column-space orthogonal projector identity `A A⁺ = Pᴴ L (Lᴴ L)⁻¹ Lᴴ P` from any full-rank
factorization `ρ.permMatrix 𝕜 * A = L * U`. -/
theorem self_mul_pinv_eq_of_perm_lu {𝕜 : Type*} [RCLike 𝕜] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {ρ : Equiv.Perm (Fin m)}
    {L : Matrix (Fin m) (Fin r) 𝕜} {U : Matrix (Fin r) (Fin n) 𝕜}
    (hPA : ρ.permMatrix 𝕜 * A = L * U) (hL : L.rank = r) (hU : U.rank = r) :
    A * A.pinv = (ρ.permMatrix 𝕜)ᴴ * L * (Lᴴ * L)⁻¹ * Lᴴ * ρ.permMatrix 𝕜 := by
  let P : Matrix (Fin m) (Fin m) 𝕜 := ρ.permMatrix 𝕜
  have hdet : IsUnit (U * Uᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_mul_conjTranspose_self_of_rank_eq hU).isUnit
  have hA : A = Pᴴ * L * U := by
    calc A = (Pᴴ * P) * A := by
          rw [conjTranspose_permMatrix_mul_self ρ, Matrix.one_mul]
      _ = Pᴴ * (P * A) := Matrix.mul_assoc _ _ _
      _ = Pᴴ * L * U := by rw [show P * A = L * U from hPA, Matrix.mul_assoc]
  rw [pinv_eq_of_perm_lu hPA hL hU]
  conv_lhs => rw [hA]
  calc (Pᴴ * L * U) * (Uᴴ * (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ * P)
      = Pᴴ * L * ((U * Uᴴ) * (U * Uᴴ)⁻¹) * (Lᴴ * L)⁻¹ * Lᴴ * P := by
        simp only [Matrix.mul_assoc]
    _ = Pᴴ * L * (Lᴴ * L)⁻¹ * Lᴴ * P := by
        rw [(U * Uᴴ).mul_nonsing_inv hdet, Matrix.mul_one]

/-- Right-unit invariance of the column-space projector formula: replacing `L` by `L * Q` for any
invertible `Q : Matrix (Fin r) (Fin r) 𝕜` leaves `Pᴴ (LQ) ((LQ)ᴴ (LQ))⁻¹ (LQ)ᴴ P = A A⁺`
unchanged. -/
theorem self_mul_pinv_eq_of_perm_lu_mul_isUnit {𝕜 : Type*} [RCLike 𝕜] {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {ρ : Equiv.Perm (Fin m)}
    {L : Matrix (Fin m) (Fin r) 𝕜} {U : Matrix (Fin r) (Fin n) 𝕜}
    (hPA : ρ.permMatrix 𝕜 * A = L * U) (hL : L.rank = r) (hU : U.rank = r)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : IsUnit Q) :
    A * A.pinv =
      (ρ.permMatrix 𝕜)ᴴ * (L * Q) * ((L * Q)ᴴ * (L * Q))⁻¹ *
        (L * Q)ᴴ * ρ.permMatrix 𝕜 := by
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hQinv : IsUnit Q⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hQ
  have hdetQinv : IsUnit Q⁻¹.det := (Matrix.isUnit_iff_isUnit_det _).mp hQinv
  have hPA' : ρ.permMatrix 𝕜 * A = (L * Q) * (Q⁻¹ * U) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q⁻¹ U, Q.mul_nonsing_inv hdetQ, Matrix.one_mul, hPA]
  exact self_mul_pinv_eq_of_perm_lu hPA'
    (by rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetQ]; exact hL)
    (by rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetQinv]; exact hU)

/-- Positive definiteness of `(luLower rowNorm A)ᴴ * luLower rowNorm A`. -/
theorem posDef_conjTranspose_luLower_mul_self {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ((luLower rowNorm A)ᴴ * luLower rowNorm A).PosDef :=
  posDef_conjTranspose_mul_self_of_rank_eq (rank_luLower rowNorm A)

/-- Positive definiteness of `luUpper rowNorm A * (luUpper rowNorm A)ᴴ`. -/
theorem posDef_luUpper_mul_conjTranspose_self {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luUpper rowNorm A * (luUpper rowNorm A)ᴴ).PosDef :=
  posDef_mul_conjTranspose_self_of_rank_eq (rank_luUpper rowNorm A)

/-- Specialization of `pinv_eq_of_perm_lu` to `luFactor`, `luLower`, and `luUpper`. -/
theorem luFactor_pinv_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    let L := luLower rowNorm A
    let U := luUpper rowNorm A
    let P := (luFactor rowNorm A).rho.permMatrix 𝕜
    A.pinv = Uᴴ * (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ * P :=
  pinv_eq_of_perm_lu (permMatrix_mul_eq_luLower_mul_luUpper rowNorm A)
    (rank_luLower rowNorm A) (rank_luUpper rowNorm A)

/-- Specialization of `pinv_mul_self_eq_of_perm_lu` to `luUpper rowNorm A`. -/
theorem luFactor_pinv_mul_self_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    let U := luUpper rowNorm A
    A.pinv * A = Uᴴ * (U * Uᴴ)⁻¹ * U :=
  pinv_mul_self_eq_of_perm_lu (permMatrix_mul_eq_luLower_mul_luUpper rowNorm A)
    (rank_luLower rowNorm A) (rank_luUpper rowNorm A)

/-- Specialization of `self_mul_pinv_eq_of_perm_lu` to `luLower rowNorm A`. -/
theorem luFactor_self_mul_pinv_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    let L := luLower rowNorm A
    let P := (luFactor rowNorm A).rho.permMatrix 𝕜
    A * A.pinv = Pᴴ * L * (Lᴴ * L)⁻¹ * Lᴴ * P :=
  self_mul_pinv_eq_of_perm_lu (permMatrix_mul_eq_luLower_mul_luUpper rowNorm A)
    (rank_luLower rowNorm A) (rank_luUpper rowNorm A)

end Papers.arxiv_2511_12855
