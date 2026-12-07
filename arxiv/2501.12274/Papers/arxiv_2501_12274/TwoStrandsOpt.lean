module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.TwoStrands

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Papers.arxiv_2501_12274.HittingFormula
import Papers.arxiv_2501_12274.ProblemBridge

/-!
# Optimal Two-Strand Random Access Expectation (`k = 2`)

Formalizes Lemmas 2 and 3, the
average-expectation remark, Equation `(5)` (`main.tex:388`), Theorem 1, and the analytic
limit and numerical bound for Corollary 1 from Section 3 of Boruchovsky et al.,
"Making It to First: The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Lemmas 2 and 3: Symmetrizing `x₁ = x₂` and equalizing `aᵢ` -/

private noncomputable def dupSwapMatrix {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (G : Matrix (Fin 2) (Fin n) F) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) : Matrix (Fin 2) (Fin (n + n)) F :=
  Matrix.of fun r j ↦
    if hj : j.1 < n then G r ⟨j.1, hj⟩
    else (Equiv.swap P₁ P₂ (Projectivization.mk F (G.col ⟨j.1 - n, by omega⟩)
      (hcol ⟨j.1 - n, by omega⟩))).rep r

private lemma dupSwapMatrix_col_castAdd {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (G : Matrix (Fin 2) (Fin n) F) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) (j : Fin n) :
    (dupSwapMatrix G hcol P₁ P₂).col (Fin.castAdd n j) = G.col j := by
  ext r; simp [dupSwapMatrix, Matrix.col_apply, j.2]

private lemma dupSwapMatrix_col_natAdd {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (G : Matrix (Fin 2) (Fin n) F) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) (j : Fin n) :
    (dupSwapMatrix G hcol P₁ P₂).col (Fin.natAdd n j) =
      (Equiv.swap P₁ P₂ (Projectivization.mk F (G.col j) (hcol j))).rep := by
  ext r
  have hnot : ¬ (n + j.1 < n) := by omega
  change (if hj : (n + j.1) < n then G r ⟨n + j.1, hj⟩
    else (Equiv.swap P₁ P₂ (Projectivization.mk F (G.col ⟨(n + j.1) - n, by omega⟩)
      (hcol ⟨(n + j.1) - n, by omega⟩))).rep r) = _
  rw [dite_eq_right hnot]
  have hsub : (⟨(n + j.1) - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  rw [hsub]

private lemma dupSwapMatrix_col_ne_zero {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (G : Matrix (Fin 2) (Fin n) F) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) (j : Fin (n + n)) :
    (dupSwapMatrix G hcol P₁ P₂).col j ≠ 0 := by
  by_cases hj : j.1 < n
  · have : j = Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
    rw [this, dupSwapMatrix_col_castAdd]; exact hcol _
  · have : j = Fin.natAdd n ⟨j.1 - n, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this, dupSwapMatrix_col_natAdd]; exact Projectivization.rep_ne_zero _

private lemma dupSwapMatrix_rank {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) :
    (dupSwapMatrix G hcol P₁ P₂).rank = 2 := by
  have htop : Submodule.span F (Set.range G.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_span_cols, hG, Module.finrank_fin_fun])
  have hle : Submodule.span F (Set.range G.col) ≤
      Submodule.span F (Set.range (dupSwapMatrix G hcol P₁ P₂).col) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd n j, dupSwapMatrix_col_castAdd G hcol P₁ P₂ j⟩
  rw [htop, top_le_iff] at hle
  rw [Matrix.rank_eq_finrank_span_cols, hle, finrank_top, Module.finrank_fin_fun]

private lemma multisetOfCols_dupSwapMatrix {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (G : Matrix (Fin 2) (Fin n) F) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ P : Projectivization F (Fin 2 → F)) :
    TauCeti.multisetOfCols (dupSwapMatrix G hcol P₁ P₂) P =
      TauCeti.multisetOfCols G P + TauCeti.multisetOfCols G (Equiv.swap P₁ P₂ P) := by
  classical
  let G' := dupSwapMatrix G hcol P₁ P₂
  have hcol' := dupSwapMatrix_col_ne_zero G hcol P₁ P₂
  simp_rw [TauCeti.multisetOfCols_def, Finset.card_filter]; rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcol_eq : G'.col (Fin.castAdd n k) = G.col k := dupSwapMatrix_col_castAdd G hcol P₁ P₂ k
    split_ifs
    · rfl
    · rename_i h1 h2
      exfalso; apply h2
      rcases h1 with ⟨h, hp⟩
      exact ⟨hcol k, (by congr 1; exact hcol_eq.symm :
        Projectivization.mk F (G.col k) (hcol k) =
          Projectivization.mk F (G'.col (Fin.castAdd n k)) h).trans hp⟩
    · rename_i h1 h2
      exfalso; apply h1
      rcases h2 with ⟨h, hp⟩
      exact ⟨hcol' (Fin.castAdd n k), (by congr 1 :
        Projectivization.mk F (G'.col (Fin.castAdd n k)) (hcol' (Fin.castAdd n k)) =
          Projectivization.mk F (G.col k) h).trans hp⟩
    · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (∃ h : G'.col (Fin.natAdd n k) ≠ 0,
          Projectivization.mk F (G'.col (Fin.natAdd n k)) h = P) ↔
        (∃ h : G.col k ≠ 0, Projectivization.mk F (G.col k) h = Equiv.swap P₁ P₂ P) := by
      have hmk : ∀ h : G'.col (Fin.natAdd n k) ≠ 0,
          Projectivization.mk F (G'.col (Fin.natAdd n k)) h =
            Equiv.swap P₁ P₂ (Projectivization.mk F (G.col k) (hcol k)) := fun h ↦ by
        rw [← Projectivization.mk_rep (Equiv.swap P₁ P₂ _)]
        congr 1; exact dupSwapMatrix_col_natAdd G hcol P₁ P₂ k
      constructor
      · rintro ⟨h, hp⟩
        refine ⟨hcol k, Equiv.swap_apply_eq_iff.mp ?_⟩
        exact (hmk h).symm.trans hp
      · rintro ⟨h, hp⟩
        refine ⟨hcol' (Fin.natAdd n k), (hmk _).trans ?_⟩
        rw [show Projectivization.mk F (G.col k) (hcol k) =
            Projectivization.mk F (G.col k) h from rfl, hp, Equiv.swap_apply_self]
    split_ifs
    · rfl
    · rename_i h1 h2; exact False.elim (h2 (hiff.mp h1))
    · rename_i h1 h2; exact False.elim (h1 (hiff.mpr h2))
    · rfl

private lemma image_dupSwapMatrix_subset {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (P₁ P₂ : Projectivization F (Fin 2 → F)) :
    (Finset.univ.image fun j : Fin (n + n) ↦
      Projectivization.mk F ((dupSwapMatrix G hcol P₁ P₂).col j)
        (dupSwapMatrix_col_ne_zero G hcol P₁ P₂ j)) ⊆
      insert P₁ (insert P₂
        (Finset.univ.image fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j))) := by
  intro P hP; rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
  by_cases hj : j.1 < n
  · have hcolj : (dupSwapMatrix G hcol P₁ P₂).col j = G.col ⟨j.1, hj⟩ := by
      ext r; simp [dupSwapMatrix, Matrix.col_apply, hj]
    have hmk_eq : Projectivization.mk F ((dupSwapMatrix G hcol P₁ P₂).col j)
        (dupSwapMatrix_col_ne_zero G hcol P₁ P₂ j) =
        Projectivization.mk F (G.col ⟨j.1, hj⟩) (hcol ⟨j.1, hj⟩) := by congr 1
    rw [hmk_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩))
  · let k : Fin n := ⟨j.1 - n, by omega⟩
    have hj_eq : j = Fin.natAdd n k := Fin.ext (by dsimp [k]; omega)
    have hmk : Projectivization.mk F ((dupSwapMatrix G hcol P₁ P₂).col j)
        (dupSwapMatrix_col_ne_zero G hcol P₁ P₂ j) =
        Equiv.swap P₁ P₂ (Projectivization.mk F (G.col k) (hcol k)) := by
      rw [← Projectivization.mk_rep (Equiv.swap P₁ P₂ _)]
      have hcolj : (dupSwapMatrix G hcol P₁ P₂).col j =
          (Equiv.swap P₁ P₂ (Projectivization.mk F (G.col k) (hcol k))).rep := by
        rw [hj_eq]; exact dupSwapMatrix_col_natAdd G hcol P₁ P₂ k
      congr 1
    rw [hmk]
    by_cases h1 : Projectivization.mk F (G.col k) (hcol k) = P₁
    · rw [h1, Equiv.swap_apply_left]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · by_cases h2 : Projectivization.mk F (G.col k) (hcol k) = P₂
      · rw [h2, Equiv.swap_apply_right]; exact Finset.mem_insert_self _ _
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

private lemma convex_two_div_sub {x a b : ℝ} (hxa : 0 < x - a) (hxb : 0 < x - b) :
    a / (x - a) + b / (x - b) - 2 * ((a + b) / (2 * x - (a + b))) =
      x * (a - b) ^ 2 / ((x - a) * (x - b) * (2 * x - (a + b))) := by
  rw [show 2 * x - (a + b) = (x - a) + (x - b) by ring]
  field_simp; ring

private lemma dupSwap_term_eq_of_ne {F : Type*} [Field F] {n : ℕ}
    [DecidableEq (Projectivization F (Fin 2 → F))]
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    {P₁ P₂ P : Projectivization F (Fin 2 → F)} (h1 : P ≠ P₁) (h2 : P ≠ P₂) :
    (TauCeti.multisetOfCols (dupSwapMatrix G hcol P₁ P₂) P : ℝ) /
        (((n + n : ℕ) : ℝ) - (TauCeti.multisetOfCols (dupSwapMatrix G hcol P₁ P₂) P : ℝ)) =
      (TauCeti.multisetOfCols G P : ℝ) / ((n : ℝ) - (TauCeti.multisetOfCols G P : ℝ)) := by
  rw [multisetOfCols_dupSwapMatrix, Equiv.swap_apply_of_ne_of_ne h1 h2]
  push_cast
  have hlt : (TauCeti.multisetOfCols G P : ℝ) < n :=
    Nat.cast_lt.mpr (multisetOfCols_lt_of_rank_eq_two hG P)
  have hne : (n : ℝ) - TauCeti.multisetOfCols G P ≠ 0 := by linarith
  rw [show ((n : ℝ) + n) - (TauCeti.multisetOfCols G P + TauCeti.multisetOfCols G P) =
    2 * ((n : ℝ) - TauCeti.multisetOfCols G P) by ring]
  field_simp; ring

private lemma tauExpMatrix_lt_of_toReal {F : Type*} [Field F] {k n₁ n₂ : ℕ}
    {G₁ : Matrix (Fin k) (Fin n₁) F} {G₂ : Matrix (Fin k) (Fin n₂) F}
    (h1 : G₁.rank = k) (h2 : G₂.rank = k) (i j : Fin k)
    (hlt : (tauExpMatrix G₁ i).toReal < (tauExpMatrix G₂ j).toReal) :
    tauExpMatrix G₁ i < tauExpMatrix G₂ j :=
  (ENNReal.toReal_lt_toReal (tauExpMatrix_ne_top_of_rank_eq h1 i)
    (tauExpMatrix_ne_top_of_rank_eq h2 j)).mp hlt

private lemma sum_sub_eq_single_of_eq {α : Type*} (s : Finset α)
    (f g : α → ℝ) {a : α} (ha : a ∈ s) (heq : ∀ x ∈ s, x ≠ a → f x = g x) :
    (∑ x ∈ s, f x) - ∑ x ∈ s, g x = f a - g a := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ ha,
    Finset.sum_eq_zero (fun x hx ↦ sub_eq_zero.mpr (heq x (Finset.mem_of_mem_erase hx)
      (Finset.ne_of_mem_erase hx))), add_zero]

private lemma sum_sub_eq_pair_of_eq {α : Type*} (s : Finset α)
    (f g : α → ℝ) {a b : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (heq : ∀ x ∈ s, x ≠ a → x ≠ b → f x = g x) :
    (∑ x ∈ s, f x) - ∑ x ∈ s, g x = (f a - g a) + (f b - g b) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ ha,
    ← Finset.add_sum_erase (s.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
    Finset.sum_eq_zero (fun x hx ↦ sub_eq_zero.mpr (heq x (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx))), add_zero]

/-- Lemma 2 and the average-expectation remark (`main.tex:385`):
if `x1Count G > x2Count G`, duplicating `G` while swapping `[e₀] ↔ [e₁]` in the second half
yields a `2 × 2n` rank-2 nonzero-column matrix `G'` with `x1Count G' = x2Count G'`, strictly
smaller `TmaxMatrix`, and non-increasing average expectation. -/
theorem exists_balance_x1_x2 {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (hx : x2Count G < x1Count G) :
    ∃ G' : Matrix (Fin 2) (Fin (n + n)) F,
      G'.rank = 2 ∧ (∀ j, G'.col j ≠ 0) ∧ x1Count G' = x2Count G' ∧
        TmaxMatrix G' < TmaxMatrix G ∧
        (tauExpMatrix G' 0 + tauExpMatrix G' 1) / 2 ≤
          (tauExpMatrix G 0 + tauExpMatrix G 1) / 2 := by
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  let G' := dupSwapMatrix G hcol (projE0 F) (projE1 F)
  have hG' : G'.rank = 2 := dupSwapMatrix_rank hG hcol (projE0 F) (projE1 F)
  have hcol' := dupSwapMatrix_col_ne_zero G hcol (projE0 F) (projE1 F)
  have hx1' : x1Count G' = x1Count G + x2Count G := by
    rw [x1Count_def, multisetOfCols_dupSwapMatrix, Equiv.swap_apply_left, x1Count_def, x2Count_def]
  have hx2' : x2Count G' = x2Count G + x1Count G := by
    rw [x2Count_def, multisetOfCols_dupSwapMatrix, Equiv.swap_apply_right, x2Count_def, x1Count_def]
  have hbal : x1Count G' = x2Count G' := by rw [hx1', hx2', add_comm]
  let pts := insert (projE0 F) (insert (projE1 F)
    (Finset.univ.image fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)))
  let f : Projectivization F (Fin 2 → F) → ℝ := fun P ↦
    (TauCeti.multisetOfCols G P : ℝ) / ((n : ℝ) - TauCeti.multisetOfCols G P)
  let f' : Projectivization F (Fin 2 → F) → ℝ := fun P ↦
    (TauCeti.multisetOfCols G' P : ℝ) / (((n + n : ℕ) : ℝ) - TauCeti.multisetOfCols G' P)
  have hsubG : Finset.univ.image (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) ⊆
      pts := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hG0 := toReal_tauExpMatrix_eq_one_add_sum_subset hG hcol 0 pts hsubG
  have hG1 := toReal_tauExpMatrix_eq_one_add_sum_subset hG hcol 1 pts hsubG
  have hG'0 := toReal_tauExpMatrix_eq_one_add_sum_subset hG' hcol' 0 pts
    (image_dupSwapMatrix_subset hcol (projE0 F) (projE1 F))
  have hG'1 := toReal_tauExpMatrix_eq_one_add_sum_subset hG' hcol' 1 pts
    (image_dupSwapMatrix_subset hcol (projE0 F) (projE1 F))
  simp only [↓reduceIte, one_ne_zero] at hG0 hG1 hG'0 hG'1
  have hdiff0 : (tauExpMatrix G' 0).toReal - (tauExpMatrix G 0).toReal =
      f' (projE1 F) - f (projE1 F) := by
    rw [hG'0, hG0]
    simpa [f, f'] using sum_sub_eq_single_of_eq (pts.erase (projE0 F)) f' f
      (Finset.mem_erase.mpr ⟨projE1_ne_projE0 F, Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)⟩)
      fun P hP hP1 ↦ dupSwap_term_eq_of_ne hG hcol (Finset.ne_of_mem_erase hP) hP1
  have hdiff1 : (tauExpMatrix G' 1).toReal - (tauExpMatrix G 1).toReal =
      f' (projE0 F) - f (projE0 F) := by
    rw [hG'1, hG1]
    simpa [f, f'] using sum_sub_eq_single_of_eq (pts.erase (projE1 F)) f' f
      (Finset.mem_erase.mpr ⟨projE0_ne_projE1 F, Finset.mem_insert_self _ _⟩)
      fun P hP hP0 ↦ dupSwap_term_eq_of_ne hG hcol hP0 (Finset.ne_of_mem_erase hP)
  have he_eq : f' (projE0 F) = f' (projE1 F) := by
    simp only [f', ← x1Count_def, ← x2Count_def, hbal]
  have hf'0 : f' (projE0 F) = ((x1Count G : ℝ) + x2Count G) /
      (2 * (n : ℝ) - ((x1Count G : ℝ) + x2Count G)) := by
    simp only [f', ← x1Count_def, hx1']; push_cast; ring
  have hf0 : f (projE0 F) = (x1Count G : ℝ) / ((n : ℝ) - x1Count G) := by
    simp only [f, ← x1Count_def]
  have hf1 : f (projE1 F) = (x2Count G : ℝ) / ((n : ℝ) - x2Count G) := by
    simp only [f, ← x2Count_def]
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast lt_trans (Nat.zero_lt_of_lt hx)
      (by simpa [← x1Count_def] using multisetOfCols_lt_of_rank_eq_two hG (projE0 F))
  have hx1_lt : (x1Count G : ℝ) < n :=
    Nat.cast_lt.mpr (by simpa [← x1Count_def] using multisetOfCols_lt_of_rank_eq_two hG (projE0 F))
  have hx2_lt : (x2Count G : ℝ) < n :=
    Nat.cast_lt.mpr (by simpa [← x2Count_def] using multisetOfCols_lt_of_rank_eq_two hG (projE1 F))
  have he1'_lt : (tauExpMatrix G' 1).toReal < (tauExpMatrix G 1).toReal := by
    have hlt : f' (projE0 F) < f (projE0 F) := by
      rw [hf'0, hf0, div_lt_div_iff₀ (by linarith) (by linarith)]
      have : (x2Count G : ℝ) < x1Count G := Nat.cast_lt.mpr hx
      nlinarith
    linarith [hdiff1]
  have he01_G' : (tauExpMatrix G' 0).toReal = (tauExpMatrix G' 1).toReal := by
    rw [hG'0, hG'1]; congr 1
    change ∑ P ∈ pts.erase (projE0 F), f' P = ∑ P ∈ pts.erase (projE1 F), f' P
    rw [← Finset.add_sum_erase (pts.erase (projE0 F)) f' (Finset.mem_erase.mpr
      ⟨projE1_ne_projE0 F, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩),
      ← Finset.add_sum_erase (pts.erase (projE1 F)) f' (Finset.mem_erase.mpr
      ⟨projE0_ne_projE1 F, Finset.mem_insert_self _ _⟩), he_eq]
    congr 1; apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P; simp only [Finset.mem_erase, ne_eq]; tauto
  have hTmax_lt : TmaxMatrix G' < TmaxMatrix G := by
    have h0_lt := tauExpMatrix_lt_of_toReal hG' hG 0 1 (he01_G'.trans_lt he1'_lt)
    have h1_lt := tauExpMatrix_lt_of_toReal hG' hG 1 1 he1'_lt
    rw [TmaxMatrix_def]
    refine lt_of_lt_of_le (iSup_lt_iff.mpr ⟨max (tauExpMatrix G' 0) (tauExpMatrix G' 1),
      max_lt h0_lt h1_lt,
      fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]⟩)
      (tauExpMatrix_le_TmaxMatrix G 1)
  have havg_le : (tauExpMatrix G' 0 + tauExpMatrix G' 1) / 2 ≤
      (tauExpMatrix G 0 + tauExpMatrix G 1) / 2 := by
    have hconv := convex_two_div_sub (x := (n : ℝ)) (a := (x1Count G : ℝ)) (b := (x2Count G : ℝ))
      (by linarith) (by linarith)
    have hden : 0 < ((n : ℝ) - x1Count G) * ((n : ℝ) - x2Count G) *
        (2 * (n : ℝ) - ((x1Count G : ℝ) + x2Count G)) := by
      have : 0 < 2 * (n : ℝ) - ((x1Count G : ℝ) + x2Count G) := by linarith
      positivity
    have hsum_real : (tauExpMatrix G' 0).toReal + (tauExpMatrix G' 1).toReal ≤
        (tauExpMatrix G 0).toReal + (tauExpMatrix G 1).toReal := by
      have hnn : 0 ≤ (n : ℝ) * ((x1Count G : ℝ) - x2Count G) ^ 2 /
          (((n : ℝ) - x1Count G) * ((n : ℝ) - x2Count G) *
            (2 * (n : ℝ) - ((x1Count G : ℝ) + x2Count G))) :=
        div_nonneg (mul_nonneg hn_pos.le (sq_nonneg _)) hden.le
      linarith [hdiff0, hdiff1, he_eq, hf'0, hf0, hf1, hconv]
    have hnt1 := ENNReal.add_ne_top.mpr ⟨tauExpMatrix_ne_top_of_rank_eq hG' 0,
      tauExpMatrix_ne_top_of_rank_eq hG' 1⟩
    have hnt2 := ENNReal.add_ne_top.mpr ⟨tauExpMatrix_ne_top_of_rank_eq hG 0,
      tauExpMatrix_ne_top_of_rank_eq hG 1⟩
    have hsum_le : tauExpMatrix G' 0 + tauExpMatrix G' 1 ≤ tauExpMatrix G 0 + tauExpMatrix G 1 := by
      rw [← ENNReal.toReal_le_toReal hnt1 hnt2,
        ENNReal.toReal_add (tauExpMatrix_ne_top_of_rank_eq hG' 0)
          (tauExpMatrix_ne_top_of_rank_eq hG' 1),
        ENNReal.toReal_add (tauExpMatrix_ne_top_of_rank_eq hG 0)
          (tauExpMatrix_ne_top_of_rank_eq hG 1)]
      exact hsum_real
    exact ENNReal.div_le_div_right hsum_le 2
  exact ⟨G', hG', hcol', hbal, hTmax_lt, havg_le⟩

/-- Lemma 3 and the average-expectation remark (`main.tex:385`):
if `slopeCount G c₁ < slopeCount G c₂`, duplicating `G` while swapping
`projSlope F c₁ ↔ projSlope F c₂` yields a `2 × 2n` rank-2 nonzero-column matrix `G'` with
`slopeCount G' c₁ = slopeCount G' c₂`, strictly smaller `TmaxMatrix`, and non-increasing average
expectation. -/
theorem exists_equal_slopeCount {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    {c₁ c₂ : Fˣ} (hc : slopeCount G c₁ < slopeCount G c₂) :
    ∃ G' : Matrix (Fin 2) (Fin (n + n)) F,
      G'.rank = 2 ∧ (∀ j, G'.col j ≠ 0) ∧ slopeCount G' c₁ = slopeCount G' c₂ ∧
        TmaxMatrix G' < TmaxMatrix G ∧
        (tauExpMatrix G' 0 + tauExpMatrix G' 1) / 2 ≤
          (tauExpMatrix G 0 + tauExpMatrix G 1) / 2 := by
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  let G' := dupSwapMatrix G hcol (projSlope F c₁) (projSlope F c₂)
  have hG' : G'.rank = 2 := dupSwapMatrix_rank hG hcol (projSlope F c₁) (projSlope F c₂)
  have hcol' := dupSwapMatrix_col_ne_zero G hcol (projSlope F c₁) (projSlope F c₂)
  have hne : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact lt_irrefl _ hc
  have hsc1' : slopeCount G' c₁ = slopeCount G c₁ + slopeCount G c₂ := by
    rw [slopeCount_def, multisetOfCols_dupSwapMatrix, Equiv.swap_apply_left, slopeCount_def,
      slopeCount_def]
  have hsc2' : slopeCount G' c₂ = slopeCount G c₂ + slopeCount G c₁ := by
    rw [slopeCount_def, multisetOfCols_dupSwapMatrix, Equiv.swap_apply_right, slopeCount_def,
      slopeCount_def]
  have hbal : slopeCount G' c₁ = slopeCount G' c₂ := by rw [hsc1', hsc2', add_comm]
  let pts := insert (projSlope F c₁) (insert (projSlope F c₂)
    (Finset.univ.image fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)))
  let f : Projectivization F (Fin 2 → F) → ℝ := fun P ↦
    (TauCeti.multisetOfCols G P : ℝ) / ((n : ℝ) - TauCeti.multisetOfCols G P)
  let f' : Projectivization F (Fin 2 → F) → ℝ := fun P ↦
    (TauCeti.multisetOfCols G' P : ℝ) / (((n + n : ℕ) : ℝ) - TauCeti.multisetOfCols G' P)
  have hsubG : Finset.univ.image (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) ⊆
      pts := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hlt_i : ∀ i : Fin 2, (tauExpMatrix G' i).toReal < (tauExpMatrix G i).toReal := fun i ↦ by
    have hGi := toReal_tauExpMatrix_eq_one_add_sum_subset hG hcol i pts hsubG
    have hG'i := toReal_tauExpMatrix_eq_one_add_sum_subset hG' hcol' i pts
      (image_dupSwapMatrix_subset hcol (projSlope F c₁) (projSlope F c₂))
    have hc1_mem : projSlope F c₁ ∈ pts.erase (if i = 0 then projE0 F else projE1 F) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_self _ _⟩
      fin_cases i <;> simp
    have hc2_mem : projSlope F c₂ ∈ pts.erase (if i = 0 then projE0 F else projE1 F) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      fin_cases i <;> simp
    have hdiff : (tauExpMatrix G' i).toReal - (tauExpMatrix G i).toReal =
        (f' (projSlope F c₁) - f (projSlope F c₁)) +
          (f' (projSlope F c₂) - f (projSlope F c₂)) := by
      rw [hG'i, hGi]
      simpa [f, f'] using sum_sub_eq_pair_of_eq (pts.erase (if i = 0 then projE0 F else projE1 F))
        f' f ((projSlope_eq_projSlope_iff c₁ c₂).not.mpr hne) hc1_mem hc2_mem
        fun P _ hP1 hP2 ↦ dupSwap_term_eq_of_ne hG hcol hP1 hP2
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast lt_trans (Nat.zero_lt_of_lt hc)
        (by simpa [← slopeCount_def] using multisetOfCols_lt_of_rank_eq_two hG (projSlope F c₂))
    have hc1_lt : (slopeCount G c₁ : ℝ) < n := Nat.cast_lt.mpr
      (by simpa [← slopeCount_def] using multisetOfCols_lt_of_rank_eq_two hG (projSlope F c₁))
    have hc2_lt : (slopeCount G c₂ : ℝ) < n := Nat.cast_lt.mpr
      (by simpa [← slopeCount_def] using multisetOfCols_lt_of_rank_eq_two hG (projSlope F c₂))
    have hconv := convex_two_div_sub (x := (n : ℝ)) (a := (slopeCount G c₁ : ℝ))
      (b := (slopeCount G c₂ : ℝ)) (by linarith) (by linarith)
    have hden : 0 < ((n : ℝ) - slopeCount G c₁) * ((n : ℝ) - slopeCount G c₂) *
        (2 * (n : ℝ) - ((slopeCount G c₁ : ℝ) + slopeCount G c₂)) := by
      have : 0 < 2 * (n : ℝ) - ((slopeCount G c₁ : ℝ) + slopeCount G c₂) := by linarith
      positivity
    have hf'_eq : f' (projSlope F c₁) = ((slopeCount G c₁ : ℝ) + slopeCount G c₂) /
        (2 * (n : ℝ) - ((slopeCount G c₁ : ℝ) + slopeCount G c₂)) := by
      simp only [f', ← slopeCount_def, hsc1']; push_cast; ring
    have hf'2_eq : f' (projSlope F c₂) = f' (projSlope F c₁) := by
      simp only [f', ← slopeCount_def, hbal]
    have hf1 : f (projSlope F c₁) = (slopeCount G c₁ : ℝ) / ((n : ℝ) - slopeCount G c₁) := by
      simp only [f, ← slopeCount_def]
    have hf2 : f (projSlope F c₂) = (slopeCount G c₂ : ℝ) / ((n : ℝ) - slopeCount G c₂) := by
      simp only [f, ← slopeCount_def]
    have hsq_pos : 0 < (n : ℝ) * ((slopeCount G c₁ : ℝ) - slopeCount G c₂) ^ 2 /
        (((n : ℝ) - slopeCount G c₁) * ((n : ℝ) - slopeCount G c₂) *
          (2 * (n : ℝ) - ((slopeCount G c₁ : ℝ) + slopeCount G c₂))) := by
      have : (slopeCount G c₁ : ℝ) < slopeCount G c₂ := Nat.cast_lt.mpr hc
      exact div_pos (mul_pos hn_pos (sq_pos_of_ne_zero (by linarith))) hden
    linarith [hdiff, hf'_eq, hf'2_eq, hf1, hf2, hconv]
  have h0_lt := tauExpMatrix_lt_of_toReal hG' hG 0 0 (hlt_i 0)
  have h1_lt := tauExpMatrix_lt_of_toReal hG' hG 1 1 (hlt_i 1)
  have hTmax_lt : TmaxMatrix G' < TmaxMatrix G := by
    rw [TmaxMatrix_def]
    refine iSup_lt_iff.mpr ⟨max (tauExpMatrix G' 0) (tauExpMatrix G' 1),
      max_lt (h0_lt.trans_le (tauExpMatrix_le_TmaxMatrix G 0))
        (h1_lt.trans_le (tauExpMatrix_le_TmaxMatrix G 1)),
      fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
  exact ⟨G', hG', hcol', hbal, hTmax_lt, ENNReal.div_le_div_right (add_le_add h0_lt.le h1_lt.le) 2⟩

/-! ### Equation (5), optimal value `twoStrandOptVal`, and `TbarField_two_eq` -/

/-- Equation `(5)` (`main.tex:388`): worst-case expectation for a balanced rank-2 matrix with
`x1Count G = x2Count G` and constant slope count `slopeCount G c = a`. -/
theorem toReal_TmaxMatrix_symmetric {F : Type*} [Field F] [Fintype F] {n a : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (hx : x1Count G = x2Count G) (ha : ∀ c : Fˣ, slopeCount G c = a) :
    (TmaxMatrix G).toReal =
      1 + (x1Count G : ℝ) / ((x1Count G : ℝ) + ((Fintype.card F : ℝ) - 1) * (a : ℝ)) +
        ((Fintype.card F : ℝ) - 1) * (a : ℝ) /
          (2 * (x1Count G : ℝ) + ((Fintype.card F : ℝ) - 2) * (a : ℝ)) := by
  let _ : DecidableEq F := Classical.decEq F
  have hcard : (1 : ℕ) ≤ Fintype.card F := Fintype.card_pos
  have hn_eq : n = x1Count G + x1Count G + (Fintype.card F - 1) * a := by
    have hsum := x1Count_add_x2Count_add_sum_slopeCount hcol; rw [← hx] at hsum
    have hsc : ∑ c : Fˣ, slopeCount G c = (Fintype.card F - 1) * a := by
      simp_rw [ha]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, smul_eq_mul]
    linarith
  have hn_real : (n : ℝ) = 2 * (x1Count G : ℝ) + ((Fintype.card F : ℝ) - 1) * (a : ℝ) := by
    have : (n : ℝ) = x1Count G + x1Count G + (((Fintype.card F - 1 : ℕ) : ℝ) * a) := by
      exact_mod_cast hn_eq
    rw [Nat.cast_sub hcard, Nat.cast_one] at this; linarith
  have h01 : tauExpMatrix G 0 = tauExpMatrix G 1 := by
    rw [tauExpMatrix_zero_eq hG hcol, tauExpMatrix_one_eq hG hcol, hx]
  have hTmax : (TmaxMatrix G).toReal = (tauExpMatrix G 0).toReal := by
    apply le_antisymm
    · rw [toReal_TmaxMatrix_eq_sup hG, Finset.sup'_le_iff]
      intro i _; fin_cases i <;> [exact le_rfl; exact (congrArg ENNReal.toReal h01).symm.le]
    · exact ENNReal.toReal_mono (TmaxMatrix_ne_top_of_rank_eq hG) (tauExpMatrix_le_TmaxMatrix G 0)
  rw [hTmax, toReal_tauExpMatrix_zero_eq hG hcol, ← hx]
  have hden1 : (n : ℝ) - x1Count G = x1Count G + ((Fintype.card F : ℝ) - 1) * a := by linarith
  have hden2 : (n : ℝ) - a = 2 * (x1Count G : ℝ) + ((Fintype.card F : ℝ) - 2) * a := by linarith
  have hsum_sc : ∑ c : Fˣ, (slopeCount G c : ℝ) / ((n : ℝ) - slopeCount G c) =
      ((Fintype.card F : ℝ) - 1) * a /
        (2 * (x1Count G : ℝ) + ((Fintype.card F : ℝ) - 2) * a) := by
    simp_rw [ha]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul,
      Nat.cast_sub hcard, Nat.cast_one, mul_div_assoc', hden2]
  rw [hden1, hsum_sc]

/-- The optimal random access expectation for two information strands over `F_q` (Theorem 1,
`main.tex:394`). -/
noncomputable def twoStrandOptVal (q : ℝ) : ℝ :=
  1 + (2 * q ^ 2 - q * (Real.sqrt 2 + 1) - 2 + Real.sqrt 2) /
    (q ^ 2 * (1 + Real.sqrt 2) - q * (2 + Real.sqrt 2))

theorem twoStrandOptVal_def (q : ℝ) :
    twoStrandOptVal q =
      1 + (2 * q ^ 2 - q * (Real.sqrt 2 + 1) - 2 + Real.sqrt 2) /
        (q ^ 2 * (1 + Real.sqrt 2) - q * (2 + Real.sqrt 2)) := by rfl

private lemma twoStrandOptVal_eq_simplified {q : ℝ} (hq : 2 ≤ q) :
    twoStrandOptVal q = 1 + (2 * q + Real.sqrt 2 - 1) / ((1 + Real.sqrt 2) * q) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq0 : q ≠ 0 := by linarith
  have hden1 : q ^ 2 * (1 + Real.sqrt 2) - q * (2 + Real.sqrt 2) ≠ 0 := by
    have hfac : q ^ 2 * (1 + Real.sqrt 2) - q * (2 + Real.sqrt 2) =
        q * (1 + Real.sqrt 2) * (q - Real.sqrt 2) := by nlinarith [hsq]
    rw [hfac]; exact mul_ne_zero (mul_ne_zero hq0 (by positivity)) (by linarith)
  rw [twoStrandOptVal_def]; congr 1
  rw [div_eq_div_iff hden1 (mul_ne_zero (by positivity) hq0)]; nlinarith [hsq]

private noncomputable def twoStrandOptDen (q : ℝ) : ℝ := (2 + Real.sqrt 2) * q + Real.sqrt 2
private noncomputable def twoStrandOptP (q : ℝ) : ℝ := (q + Real.sqrt 2) / twoStrandOptDen q
private noncomputable def twoStrandOptA (q : ℝ) : ℝ := Real.sqrt 2 / twoStrandOptDen q

private lemma twoStrandOpt_props {q : ℝ} (hq : 2 ≤ q) :
    0 < twoStrandOptDen q ∧ 0 < twoStrandOptP q ∧ twoStrandOptP q < 1 ∧
      0 < twoStrandOptA q ∧ twoStrandOptA q < 1 ∧
      2 * twoStrandOptP q + (q - 1) * twoStrandOptA q = 1 ∧
      1 - twoStrandOptA q = Real.sqrt 2 * (1 - twoStrandOptP q) ∧
      1 + twoStrandOptP q / (1 - twoStrandOptP q) +
          (q - 1) * (twoStrandOptA q / (1 - twoStrandOptA q)) =
        twoStrandOptVal q := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD_pos : 0 < twoStrandOptDen q := by rw [twoStrandOptDen]; positivity
  have hp_pos : 0 < twoStrandOptP q := div_pos (by linarith) hD_pos
  have ha_pos : 0 < twoStrandOptA q := div_pos hs_pos hD_pos
  have hp_lt : twoStrandOptP q < 1 := by
    rw [twoStrandOptP, div_lt_one hD_pos, twoStrandOptDen]; nlinarith
  have ha_lt : twoStrandOptA q < 1 := by
    rw [twoStrandOptA, div_lt_one hD_pos, twoStrandOptDen]; nlinarith
  have hsum : 2 * twoStrandOptP q + (q - 1) * twoStrandOptA q = 1 := by
    rw [twoStrandOptP, twoStrandOptA, twoStrandOptDen]; field_simp [hD_pos.ne']; ring
  have hsub_rel : 1 - twoStrandOptA q = Real.sqrt 2 * (1 - twoStrandOptP q) := by
    rw [twoStrandOptP, twoStrandOptA, twoStrandOptDen]; field_simp [hD_pos.ne']; nlinarith [hsq]
  have hval : 1 + twoStrandOptP q / (1 - twoStrandOptP q) +
      (q - 1) * (twoStrandOptA q / (1 - twoStrandOptA q)) = twoStrandOptVal q := by
    rw [twoStrandOptVal_eq_simplified hq, twoStrandOptP, twoStrandOptA, twoStrandOptDen]
    have hD_ne : (2 + Real.sqrt 2) * q + Real.sqrt 2 ≠ 0 := hD_pos.ne'
    have ht1 : 1 - (q + Real.sqrt 2) / ((2 + Real.sqrt 2) * q + Real.sqrt 2) =
        ((1 + Real.sqrt 2) * q) / ((2 + Real.sqrt 2) * q + Real.sqrt 2) := by
      field_simp [hD_ne]; ring
    have ht2 : 1 - Real.sqrt 2 / ((2 + Real.sqrt 2) * q + Real.sqrt 2) =
        ((2 + Real.sqrt 2) * q) / ((2 + Real.sqrt 2) * q + Real.sqrt 2) := by
      field_simp [hD_ne]; ring
    rw [ht1, ht2]
    have h1 : (1 + Real.sqrt 2) * q ≠ 0 := by positivity
    have h2 : (2 + Real.sqrt 2) * q ≠ 0 := by positivity
    field_simp [hD_ne, h1, h2]; nlinarith [hsq]
  exact ⟨hD_pos, hp_pos, hp_lt, ha_pos, ha_lt, hsum, hsub_rel, hval⟩

private lemma tangent_ineq_div_one_sub {t tStar : ℝ} (ht : t < 1) (htStar : tStar < 1) :
    tStar / (1 - tStar) + (t - tStar) / (1 - tStar) ^ 2 ≤ t / (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have h1ts : 0 < 1 - tStar := by linarith
  have hdiff : t / (1 - t) - (tStar / (1 - tStar) + (t - tStar) / (1 - tStar) ^ 2) =
      (t - tStar) ^ 2 / ((1 - t) * (1 - tStar) ^ 2) := by field_simp [h1t.ne', h1ts.ne']; ring
  have hpos : 0 ≤ (t - tStar) ^ 2 / ((1 - t) * (1 - tStar) ^ 2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg h1t.le (sq_nonneg _))
  linarith

theorem twoStrandOptVal_le_TmaxDist (F : Type*) [Field F] [Fintype F]
    (μ : PMF (Projectivization F (Fin 2 → F))) :
    ENNReal.ofReal (twoStrandOptVal (Fintype.card F)) ≤ TmaxDist F 2 μ := by
  let _ : DecidableEq F := Classical.decEq F
  by_cases htop : TmaxDist F 2 μ = ⊤
  · rw [htop]; exact le_top
  have hfin : TmaxDist F 2 μ < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨hp1, hp2, hqc⟩ := lt_one_of_TmaxDist_lt_top hfin
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
  obtain ⟨_, _, hp_lt, _, ha_lt, hsum_opt, hrel, hval⟩ := twoStrandOpt_props hq2
  let p₁ := (μ (projE0 F)).toReal
  let p₂ := (μ (projE1 F)).toReal
  let qc : Fˣ → ℝ := fun c ↦ (μ (projSlope F c)).toReal
  let pStar := twoStrandOptP (Fintype.card F)
  let aStar := twoStrandOptA (Fintype.card F)
  have hpmf_sum : p₁ + p₂ + ∑ c : Fˣ, qc c = 1 := by
    let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
    have htsum : ∑ P : Projectivization F (Fin 2 → F), μ P = 1 := by
      rw [← tsum_eq_sum (L := SummationFilter.unconditional _)
        (fun P hP ↦ absurd (Finset.mem_univ P) hP)]; exact μ.tsum_coe
    have htoReal : ∑ P : Projectivization F (Fin 2 → F), (μ P).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun P _ ↦ μ.apply_ne_top P), htsum, ENNReal.toReal_one]
    rwa [sum_projectivization_fin_two (fun P ↦ (μ P).toReal)] at htoReal
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_rel : (1 - aStar) ^ 2 = 2 * (1 - pStar) ^ 2 := by
    change (1 - twoStrandOptA (Fintype.card F)) ^ 2 =
      2 * (1 - twoStrandOptP (Fintype.card F)) ^ 2
    rw [hrel, mul_pow, hsq]
  have h1 := tangent_ineq_div_one_sub hp1 hp_lt
  have h2 := tangent_ineq_div_one_sub hp2 hp_lt
  have h3 : ∀ c : Fˣ, aStar / (1 - aStar) + (qc c - aStar) / (1 - aStar) ^ 2 ≤ qc c / (1 - qc c) :=
    fun c ↦ tangent_ineq_div_one_sub (hqc c) ha_lt
  have hcard_u : ((Finset.univ : Finset Fˣ).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Finset.card_univ, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum3 : ((Fintype.card F : ℝ) - 1) * (aStar / (1 - aStar)) +
      ∑ c : Fˣ, (qc c - aStar) / (1 - aStar) ^ 2 ≤ ∑ c : Fˣ, qc c / (1 - qc c) := by
    have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ h3 c
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_u] at this; exact this
  have hlin : (1 / 2 : ℝ) * ((p₁ - pStar) / (1 - pStar) ^ 2) +
      (1 / 2 : ℝ) * ((p₂ - pStar) / (1 - pStar) ^ 2) +
      ∑ c : Fˣ, (qc c - aStar) / (1 - aStar) ^ 2 = 0 := by
    simp_rw [hden_rel]
    have hnum : (p₁ - pStar) + (p₂ - pStar) + ∑ c : Fˣ, (qc c - aStar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_u]
      linarith [hpmf_sum, hsum_opt]
    have hp1s : 1 - pStar ≠ 0 := by linarith
    have hdiv : (p₁ - pStar) / (2 * (1 - pStar) ^ 2) + (p₂ - pStar) / (2 * (1 - pStar) ^ 2) +
        ∑ c : Fˣ, (qc c - aStar) / (2 * (1 - pStar) ^ 2) = 0 := by
      rw [← add_div, ← Finset.sum_div, ← add_div, hnum, zero_div]
    have ha1 : (1 / 2 : ℝ) * ((p₁ - pStar) / (1 - pStar) ^ 2) =
        (p₁ - pStar) / (2 * (1 - pStar) ^ 2) := by field_simp [hp1s]
    have ha2 : (1 / 2 : ℝ) * ((p₂ - pStar) / (1 - pStar) ^ 2) =
        (p₂ - pStar) / (2 * (1 - pStar) ^ 2) := by field_simp [hp1s]
    linarith
  have hsum_ineq : pStar / (1 - pStar) + ((Fintype.card F : ℝ) - 1) * (aStar / (1 - aStar)) ≤
      (1 / 2 : ℝ) * (p₁ / (1 - p₁)) + (1 / 2 : ℝ) * (p₂ / (1 - p₂)) +
        ∑ c : Fˣ, qc c / (1 - qc c) := by linarith
  have htau0_nn : 0 ≤ 1 + p₂ / (1 - p₂) + ∑ c : Fˣ, qc c / (1 - qc c) := by
    have : 0 ≤ p₂ / (1 - p₂) := div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hp2.le)
    have : 0 ≤ ∑ c : Fˣ, qc c / (1 - qc c) :=
      Finset.sum_nonneg fun c _ ↦ div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hqc c).le)
    linarith
  have htau1_nn : 0 ≤ 1 + p₁ / (1 - p₁) + ∑ c : Fˣ, qc c / (1 - qc c) := by
    have : 0 ≤ p₁ / (1 - p₁) := div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hp1.le)
    have : 0 ≤ ∑ c : Fˣ, qc c / (1 - qc c) :=
      Finset.sum_nonneg fun c _ ↦ div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hqc c).le)
    linarith
  have havg_real : twoStrandOptVal (Fintype.card F) ≤
      ((tauExpDist μ 0).toReal + (tauExpDist μ 1).toReal) / 2 := by
    rw [tauExpDist_zero_eq_ofReal μ hp2 hqc, tauExpDist_one_eq_ofReal μ hp1 hqc,
      ENNReal.toReal_ofReal htau0_nn, ENNReal.toReal_ofReal htau1_nn]
    linarith [hval, hsum_ineq]
  have h0_le : (tauExpDist μ 0).toReal ≤ (TmaxDist F 2 μ).toReal :=
    ENNReal.toReal_mono htop (tauExpDist_le_TmaxDist μ 0)
  have h1_le : (tauExpDist μ 1).toReal ≤ (TmaxDist F 2 μ).toReal :=
    ENNReal.toReal_mono htop (tauExpDist_le_TmaxDist μ 1)
  calc ENNReal.ofReal (twoStrandOptVal (Fintype.card F))
      ≤ ENNReal.ofReal (TmaxDist F 2 μ).toReal := ENNReal.ofReal_le_ofReal (by linarith)
    _ = TmaxDist F 2 μ := ENNReal.ofReal_toReal htop

theorem twoStrandOptVal_le_TbarField (F : Type*) [Field F] [Fintype F] :
    ENNReal.ofReal (twoStrandOptVal (Fintype.card F)) ≤ TbarField F 2 := by
  rw [TbarField_def]; exact le_iInf (twoStrandOptVal_le_TmaxDist F)

/-- Optimal projective-point distribution on `PG(1, F)` attaining
`twoStrandOptVal (Fintype.card F)`. -/
noncomputable def twoStrandOptPMF (F : Type*) [Field F] [Fintype F] :
    PMF (Projectivization F (Fin 2 → F)) := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq F := Classical.decEq F
  let q : ℝ := (Fintype.card F : ℝ)
  let f : Projectivization F (Fin 2 → F) → ℝ≥0∞ := fun P ↦
    match projPointEquiv F P with
    | Sum.inl () => ENNReal.ofReal (twoStrandOptP q)
    | Sum.inr (Sum.inl ()) => ENNReal.ofReal (twoStrandOptP q)
    | Sum.inr (Sum.inr _) => ENNReal.ofReal (twoStrandOptA q)
  refine PMF.ofFintype f ?_
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]; exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
  obtain ⟨_, hp_pos, _, ha_pos, _, hsum_opt, _, _⟩ := twoStrandOpt_props hq2
  rw [sum_projectivization_fin_two f]
  simp only [f, projPointEquiv_projE0, projPointEquiv_projE1, projPointEquiv_projSlope]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith)),
    ← ENNReal.ofReal_add hp_pos.le hp_pos.le,
    ← ENNReal.ofReal_add (add_nonneg hp_pos.le hp_pos.le)
      (mul_nonneg (sub_nonneg.mpr (by linarith)) ha_pos.le)]
  have hsum_eq : twoStrandOptP q + twoStrandOptP q + (q - 1) * twoStrandOptA q = 1 := by
    linarith [hsum_opt]
  rw [hsum_eq, ENNReal.ofReal_one]

@[simp] theorem twoStrandOptPMF_apply (F : Type*) [Field F] [Fintype F]
    (P : Projectivization F (Fin 2 → F)) :
    twoStrandOptPMF F P =
      match projPointEquiv F P with
      | Sum.inl () => ENNReal.ofReal
          (((Fintype.card F : ℝ) + Real.sqrt 2) /
            ((2 + Real.sqrt 2) * (Fintype.card F : ℝ) + Real.sqrt 2))
      | Sum.inr (Sum.inl ()) => ENNReal.ofReal
          (((Fintype.card F : ℝ) + Real.sqrt 2) /
            ((2 + Real.sqrt 2) * (Fintype.card F : ℝ) + Real.sqrt 2))
      | Sum.inr (Sum.inr _) => ENNReal.ofReal
          (Real.sqrt 2 / ((2 + Real.sqrt 2) * (Fintype.card F : ℝ) + Real.sqrt 2)) := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  rw [twoStrandOptPMF, PMF.ofFintype_apply]; rfl

theorem TmaxDist_twoStrandOptPMF (F : Type*) [Field F] [Fintype F] :
    TmaxDist F 2 (twoStrandOptPMF F) = ENNReal.ofReal (twoStrandOptVal (Fintype.card F)) := by
  let _ : DecidableEq F := Classical.decEq F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]; exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
  obtain ⟨_, hp_pos, hp_lt, ha_pos, ha_lt, _, _, hval⟩ := twoStrandOpt_props hq2
  have hp0_real : (twoStrandOptPMF F (projE0 F)).toReal = twoStrandOptP q := by
    simp only [twoStrandOptPMF_apply, projPointEquiv_projE0]
    exact ENNReal.toReal_ofReal hp_pos.le
  have hp1_real : (twoStrandOptPMF F (projE1 F)).toReal = twoStrandOptP q := by
    simp only [twoStrandOptPMF_apply, projPointEquiv_projE1]
    exact ENNReal.toReal_ofReal hp_pos.le
  have hqc_real : ∀ c : Fˣ, (twoStrandOptPMF F (projSlope F c)).toReal = twoStrandOptA q :=
    fun c ↦ by
      simp only [twoStrandOptPMF_apply, projPointEquiv_projSlope]
      exact ENNReal.toReal_ofReal ha_pos.le
  have hsum_slopes : ∑ _c : Fˣ, twoStrandOptA q / (1 - twoStrandOptA q) =
      (q - 1) * (twoStrandOptA q / (1 - twoStrandOptA q)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have htau0 : tauExpDist (twoStrandOptPMF F) 0 = ENNReal.ofReal (twoStrandOptVal q) := by
    rw [tauExpDist_zero_eq_ofReal _ (hp1_real.symm ▸ hp_lt) (fun c ↦ (hqc_real c).symm ▸ ha_lt),
      hp1_real]
    simp_rw [hqc_real]; rw [hsum_slopes, hval]
  have htau1 : tauExpDist (twoStrandOptPMF F) 1 = ENNReal.ofReal (twoStrandOptVal q) := by
    rw [tauExpDist_one_eq_ofReal _ (hp0_real.symm ▸ hp_lt) (fun c ↦ (hqc_real c).symm ▸ ha_lt),
      hp0_real]
    simp_rw [hqc_real]; rw [hsum_slopes, hval]
  rw [TmaxDist_def]
  exact le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact htau0.le; exact htau1.le])
    (htau0.symm.le.trans (le_iSup (fun i ↦ tauExpDist (twoStrandOptPMF F) i) 0))

/-- Exact closed form for `TbarField F 2` over any finite field `F`
(Theorem 1). -/
theorem TbarField_two_eq (F : Type*) [Field F] [Fintype F] :
    TbarField F 2 = ENNReal.ofReal (twoStrandOptVal (Fintype.card F)) :=
  le_antisymm ((TbarField_le (twoStrandOptPMF F)).trans_eq (TmaxDist_twoStrandOptPMF F))
    (twoStrandOptVal_le_TbarField F)

/-- Exact closed form for `Tq q 2` over any prime-power alphabet size `q` (Theorem 1,
`main.tex:394`). -/
theorem Tq_two_eq {q : ℕ} (hq : IsPrimePow q) :
    Tq q 2 = ENNReal.ofReal (twoStrandOptVal q) := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F : Type := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  rw [Tq_eq_TbarField hcard (by omega), TbarField_two_eq F, hcard]

/-- Asymptotic limit of `twoStrandOptVal q` as `q → ∞` (Corollary 1, `main.tex:496`). -/
theorem tendsto_twoStrandOptVal :
    Filter.Tendsto twoStrandOptVal Filter.atTop (𝓝 (1 + 2 / (Real.sqrt 2 + 1))) := by
  have hev : ∀ᶠ q : ℝ in Filter.atTop,
      twoStrandOptVal q =
        1 + 2 / (Real.sqrt 2 + 1) + ((Real.sqrt 2 - 1) / (Real.sqrt 2 + 1)) * q⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with q hq
    rw [twoStrandOptVal_eq_simplified hq]
    have hs1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
    have hq0 : q ≠ 0 := by linarith
    field_simp [hs1, hq0]; ring
  have hlim : Filter.Tendsto
      (fun q : ℝ ↦ 1 + 2 / (Real.sqrt 2 + 1) + ((Real.sqrt 2 - 1) / (Real.sqrt 2 + 1)) * q⁻¹)
      Filter.atTop (𝓝 (1 + 2 / (Real.sqrt 2 + 1))) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul
      ((Real.sqrt 2 - 1) / (Real.sqrt 2 + 1)))
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Corollary 1 (`main.tex:496`): `TAsymp 2 = 1 + 2 / (√2 + 1)`. -/
theorem TAsymp_two_eq : TAsymp 2 = ENNReal.ofReal (1 + 2 / (Real.sqrt 2 + 1)) := by
  rw [TAsymp_def]
  have : (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}).NeBot :=
    isPrimePow_atTop_neBot
  have hlim : Filter.Tendsto (fun q : ℕ ↦ ENNReal.ofReal (twoStrandOptVal q))
      (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q})
      (𝓝 (ENNReal.ofReal (1 + 2 / (Real.sqrt 2 + 1)))) :=
    ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_twoStrandOptVal.comp tendsto_natCast_atTop_atTop)).mono_left inf_le_left
  have hev : ∀ᶠ q in Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q},
      Tq q 2 = ENNReal.ofReal (twoStrandOptVal q) := by
    rw [Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun _ hq ↦ Tq_two_eq hq
  exact (hlim.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq

/-- Numerical check (`main.tex:496`): `1 + 2 / (√2 + 1) ≈ 0.914 * 2` to within `0.001`. -/
theorem abs_twoStrandAsymp_sub_lt :
    |1 + 2 / (Real.sqrt 2 + 1) - 0.914 * 2| < 0.001 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have heq : 1 + 2 / (Real.sqrt 2 + 1) = 2 * Real.sqrt 2 - 1 := by field_simp [hs1]; nlinarith [hsq]
  have hlo : (1.4135 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4135)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 < 1.4145 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4145)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [heq, abs_lt]; constructor <;> linarith

end Papers.arxiv_2501_12274
