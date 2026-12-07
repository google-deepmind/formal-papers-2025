module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.TransferAutomatonV2
public import Papers.arxiv_2510_16153.WalkBijection
public import Papers.arxiv_2510_16153.CongruentCutReduction
public import Papers.arxiv_2510_16153.SmallGridCounts
public import Papers.arxiv_2510_16153.BenchmarkCuts

import Mathlib.Tactic.FinCases

/-!
# Canonical Symmetry-Class Bijection for the $15$-State Automaton (`arXiv:2510.16153v2`)

Proves existence and uniqueness of canonical `v2` Graham matrices (`IsCanonicalGraham4`) in every
`grahamRectSymSetoid` equivalence class, establishes the exact bijection between
`canonicalGraham4Matrices (n + 1)` and valid accepting walks `IsValidWalk15 n` of the $15$-state
automaton, deduces exact counts for `rectSymCongruentCutCount 4 n` and
`gridAutCongruentCutCount 4 n`, and checks the $4 \times 6$ benchmark cuts together with concrete
$4 \times 8$ and $4 \times 12$ prose-vs-automaton witnesses under standard Lean axioms.

## Main declarations
- `exists_rectSym_canonicalGraham4`, `canonicalGraham4_eq_of_grahamRectSymEquiv`,
  `grahamRectSymCutCount_eq_canonicalGraham4Count`,
  `rectSymCongruentCutCount_four_eq_canonicalGraham4Count`: existence, uniqueness, and exact orbit
  count for canonical `v2` $4 \times n$ Graham matrices.
- `matrixOfWalk15`, `isCanonicalGraham4_matrixOfWalk15`,
  `matrixOfWalk15_injective_on_validWalk15`, `exists_validWalk15_matrixOfWalk15_eq`,
  `canonicalGraham4Count_eq_fsm15WalkCount`, `rectSymCongruentCutCount_four_eq_fsm15WalkCount`,
  `gridAutCongruentCutCount_four_eq_fsm15WalkCount_sub`: $15$-state automaton bijection and exact
  grid-cut enumeration.
- `isCanonicalGraham4_paperExample4x6_1`, `proseTie8_1`, `proseTie8_2`, `walk12FsmSmall`:
  benchmark cut checks and prose-vs-automaton witnesses (in `Papers.arxiv_2510_16153`).

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines
  140–204) and Section "The grammar" (lines 317–360, `fsm.pdf`, `fsm-small.pdf`).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section SymmetryEquivalenceAndUniqueness

private lemma fin2_cases'' (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fin2_one_sub_eq_iff (a b : Fin 2) : 1 - a = b ↔ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma card_col_filter_one_sub_rev (c : Fin 4 → Fin 2) (v : Fin 2) :
    #(Finset.univ.filter fun i : Fin 4 ↦ 1 - c i.rev = v) =
      #(Finset.univ.filter fun i : Fin 4 ↦ c i = 1 - v) := by
  have heq : (Finset.univ.filter fun i : Fin 4 ↦ 1 - c i.rev = v) =
      (Finset.univ.filter fun i : Fin 4 ↦ c i = 1 - v).map ⟨Fin.rev, Fin.rev_injective⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ ⟨i.rev, (fin2_one_sub_eq_iff _ _).mp h, Fin.rev_rev i⟩,
      fun ⟨k, hk, he⟩ ↦ he ▸ (fin2_one_sub_eq_iff _ _).mpr (by simpa using hk)⟩
  rw [heq, Finset.card_map]

private lemma card_col_filter_flipH {n : ℕ} {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (hcs : IsComplementSymmetric M) (k : Fin n) (v : Fin 2) :
    #(Finset.univ.filter fun i : Fin 4 ↦ actMatrixIso (rectFlipHIso 4 n) M i k = v) =
      #(Finset.univ.filter fun i : Fin 4 ↦ M i k = 1 - v) := by
  have hcol : ∀ i : Fin 4, actMatrixIso (rectFlipHIso 4 n) M i k = 1 - M i.rev k := fun i ↦ by
    simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
    exact ((fin2_one_sub_eq_iff _ _).mpr (by simpa using hcs i.rev k)).symm
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ actMatrixIso (rectFlipHIso 4 n) M i k = v) =
      Finset.univ.filter fun i : Fin 4 ↦ 1 - M i.rev k = v := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hcol i]
  rw [hfilt]; exact card_col_filter_one_sub_rev (fun i ↦ M i k) v

private lemma col_eq_one_sub_rev_of_balanced {c : Fin 4 → Fin 2} (hc0 : c 0 = 1) (hc3 : c 3 = 0)
    (hbal : #(Finset.univ.filter fun i : Fin 4 ↦ c i = 1) =
      #(Finset.univ.filter fun i : Fin 4 ↦ c i = 0)) :
    ∀ i : Fin 4, 1 - c i.rev = c i := by
  have h12 : ∀ a b : Fin 2,
      #(Finset.univ.filter fun i : Fin 4 ↦ ![1, a, b, 0] i = 1) =
        #(Finset.univ.filter fun i : Fin 4 ↦ ![1, a, b, 0] i = 0) →
      ∀ i : Fin 4, 1 - ![1, a, b, 0] i.rev = ![1, a, b, 0] i := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hcvec : c = ![1, c 1, c 2, 0] := by ext i; fin_cases i <;> simp [hc0, hc3]
  intro i; have := h12 (c 1) (c 2) (by rwa [← hcvec]) i; rwa [← hcvec] at this

private lemma rectSymSet_trans_mem {n : ℕ}
    {σ₁ σ₂ : rectGridGraph 4 n ≃g rectGridGraph 4 n}
    (h₁ : σ₁ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
      Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)))
    (h₂ : σ₂ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
      Set (rectGridGraph 4 n ≃g rectGridGraph 4 n))) :
    σ₁.trans σ₂ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
      Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    simp [RelIso.ext_iff]

private lemma grahamRectSymEquiv_collapse {n : ℕ} {M₁ M₂ : grahamMatrices 4 n}
    (heq : (grahamRectSymSetoid n).r M₁ M₂) :
    M₂.1 = M₁.1 ∨ M₂.1 = complementMatrix M₁.1 ∨
      M₂.1 = actMatrixIso (rectFlipHIso 4 n) M₁.1 ∨
      M₂.1 = actMatrixIso (rectFlipVIso 4 n) M₁.1 := by
  rcases heq with ⟨σ, hσ, b, hM₂⟩
  have hcs : IsComplementSymmetric M₁.1 := (mem_grahamMatrices.mp M₁.2).1
  have hrot : actMatrixIso (rectRot180Iso 4 n) M₁.1 = complementMatrix M₁.1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [actMatrixIso_apply, rectRot180Iso_symm_apply, complementMatrix_apply]
    exact ((fin2_one_sub_eq_iff _ _).mpr (hcs i j)).symm
  have hcfH : complementMatrix (actMatrixIso (rectFlipHIso 4 n) M₁.1) =
      actMatrixIso (rectFlipVIso 4 n) M₁.1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [complementMatrix_apply, actMatrixIso_apply, rectFlipHIso_symm_apply,
      rectFlipVIso_symm_apply]
    exact (fin2_one_sub_eq_iff _ _).mpr (by simpa using hcs i j.rev)
  have hcfV : complementMatrix (actMatrixIso (rectFlipVIso 4 n) M₁.1) =
      actMatrixIso (rectFlipHIso 4 n) M₁.1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [complementMatrix_apply, actMatrixIso_apply, rectFlipVIso_symm_apply,
      rectFlipHIso_symm_apply]
    exact (fin2_one_sub_eq_iff _ _).mpr (by simpa using hcs i.rev j)
  have hcr := complementMatrix_complementMatrix M₁.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
    actMatrixIso_refl, hrot, hcfH, hcfV, hcr] at hM₂ <;> simp [hM₂]

/-- Every $4 \times n$ Graham matrix is equivalent under rectangle dihedral symmetries and
binary complement to a canonical `v2` Graham matrix (`IsCanonicalGraham4`). -/
theorem exists_rectSym_canonicalGraham4 {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2))
    (hM : IsGrahamMatrix M) :
    ∃ σ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
        Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)),
      ∃ b : Bool, IsCanonicalGraham4
        (if b then complementMatrix (actMatrixIso σ M) else actMatrixIso σ M) := by
  cases n with
  | zero =>
    exact ⟨RelIso.refl _, Set.mem_insert _ _, false, hM,
      fun j _ ↦ Fin.elim0 j, fun j _ ↦ Fin.elim0 j, fun _ j _ ↦ Fin.elim0 j⟩
  | succ m =>
    obtain ⟨σ₀, hσ₀, b₀, hstip⟩ := exists_rectSym_stipulatedGrahamMatrix M hM
    set M₁ := if b₀ then complementMatrix (actMatrixIso σ₀ M) else actMatrixIso σ₀ M
    have lift_tau : ∀ τ ∈ ({RelIso.refl _, rectFlipHIso 4 (m + 1), rectFlipVIso 4 (m + 1),
        rectRot180Iso 4 (m + 1)} : Set (rectGridGraph 4 (m + 1) ≃g rectGridGraph 4 (m + 1))),
        IsCanonicalGraham4 (actMatrixIso τ M₁) →
        ∃ σ ∈ ({RelIso.refl _, rectFlipHIso 4 (m + 1), rectFlipVIso 4 (m + 1),
            rectRot180Iso 4 (m + 1)} : Set (rectGridGraph 4 (m + 1) ≃g rectGridGraph 4 (m + 1))),
          ∃ b : Bool, IsCanonicalGraham4
            (if b then complementMatrix (actMatrixIso σ M) else actMatrixIso σ M) :=
      fun τ hτ hcan ↦ ⟨σ₀.trans τ, rectSymSet_trans_mem hσ₀ hτ, b₀, by
        rwa [← (by cases b₀ <;> simp [M₁] : actMatrixIso τ M₁ =
          if b₀ then complementMatrix (actMatrixIso (σ₀.trans τ) M)
          else actMatrixIso (σ₀.trans τ) M)]⟩
    rcases fin2_cases'' (M₁ 3 (Fin.last m)) with hbr0 | hbr1
    · have hbot : ∀ j : Fin (m + 1), M₁ 3 j = 0 :=
        grahamMatrix_bottom_row_zero_of_corners (by decide) (Nat.succ_pos m) hstip.1
          (hstip.2.1 0 (by simp)) hbr0
      have htop : ∀ j : Fin (m + 1), M₁ 0 j = 1 := fun j ↦ by
        have h := hstip.1.1 0 j
        rw [show (0 : Fin 4).rev = 3 from rfl, hbot j.rev] at h; exact h
      have htie_of : ∀ N : Matrix (Fin 4) (Fin (m + 1)) (Fin 2),
          N 0 0 = 1 → StipulationHalfBottomMiddleRowTieBreak N := fun N hN0 h03 ↦
        False.elim (by have h := (h03 0 (by simp)).1; rw [hN0] at h; cases h)
      by_cases hmaj : StipulationFirstUnbalancedColZeroMajority M₁
      · exact lift_tau (RelIso.refl _) (by simp) ⟨hstip.1, hstip.2.1, hmaj, htie_of M₁ (htop 0)⟩
      · rw [stipulationFirstUnbalancedColZeroMajority_def] at hmaj; push Not at hmaj
        obtain ⟨j₀, hj₀_bal, hj₀_lt⟩ := hmaj
        refine lift_tau (rectFlipHIso 4 (m + 1)) (by simp) ⟨hstip.1.actMatrixIso _,
          fun j _ ↦ hbot j.rev, fun k hk ↦ ?_, htie_of _ (htop _)⟩
        rw [card_col_filter_flipH hstip.1.1 k 1, card_col_filter_flipH hstip.1.1 k 0]
        change #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i k = 0) ≤
          #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i k = 1)
        rcases Nat.lt_trichotomy (k : ℕ) (j₀ : ℕ) with hlt | heq | hgt
        · exact (hj₀_bal k hlt).symm.le
        · exact (Fin.ext heq : k = j₀) ▸ hj₀_lt.le
        · exfalso; have hk0 := hk j₀ hgt
          rw [card_col_filter_flipH hstip.1.1 j₀ 1, card_col_filter_flipH hstip.1.1 j₀ 0] at hk0
          change #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i j₀ = 0) =
            #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i j₀ = 1) at hk0
          omega
    · have hcol0 : ∀ i : Fin 4, M₁ i 0 = 0 := by
        obtain ⟨w9, hw9, hmat9⟩ := exists_validWalk_matrixOfWalk_eq hstip
        have h00 : matrixOfWalk m w9 0 0 = 0 := by
          rw [congrFun (congrFun hmat9 0) 0]; have h := hstip.1.1 0 0
          rw [show (0 : Fin 4).rev = 3 from rfl,
            show (0 : Fin (m + 1)).rev = Fin.last m from rfl, hbr1] at h
          exact h
        rw [matrixOfWalk_apply_le w9 0 0 (Nat.zero_le _)] at h00
        have hw0 : w9 0 = 0 := by
          have hs := hw9.1; rw [isStartState_iff] at hs; change stateCol (w9 0) 0 = 0 at h00
          rcases hs with h | h | h
          · exact h
          all_goals rw [h] at h00; cases h00
        intro i; rw [← hmat9, matrixOfWalk_apply_le w9 i 0 (Nat.zero_le _)]
        change stateCol (w9 0) i = 0; rw [hw0]; revert i; decide
      have hmaj_of : ∀ N : Matrix (Fin 4) (Fin (m + 1)) (Fin 2),
          (∀ i : Fin 4, N i 0 = 0) → StipulationFirstUnbalancedColZeroMajority N :=
        fun N hN k hk ↦ by
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
        · exact (Fin.ext hk0 : k = 0) ▸ by simp [hN]
        · exfalso; have h0 := hk 0 hkpos; simp [hN] at h0
      by_cases htie : StipulationHalfBottomMiddleRowTieBreak M₁
      · exact lift_tau (RelIso.refl _) (by simp) ⟨hstip.1, hstip.2.1, hmaj_of M₁ hcol0, htie⟩
      · rw [stipulationHalfBottomMiddleRowTieBreak_def] at htie; push Not at htie
        obtain ⟨h03, j₀, hj₀_eq, hj₀_ne1, hj₀_ne⟩ := htie
        have hj₀_1 : M₁ 1 j₀ = 0 := (fin2_cases'' (M₁ 1 j₀)).resolve_right hj₀_ne1
        have hj₀_2 : M₁ 2 j₀ = 1 :=
          (fin2_cases'' (M₁ 2 j₀)).resolve_left fun h ↦ hj₀_ne (hj₀_1.trans h.symm)
        let M₂ := actMatrixIso (rectFlipVIso 4 (m + 1)) M₁
        refine lift_tau (rectFlipVIso 4 (m + 1)) (by simp)
          ⟨hstip.1.actMatrixIso _, fun j hj ↦ (h03 j hj).1, hmaj_of M₂ fun i ↦ hcol0 i.rev,
            fun _ k hk ↦ ?_⟩
        rcases Nat.lt_trichotomy (k : ℕ) (j₀ : ℕ) with hlt | heq | hgt
        · exact Or.inr (hj₀_eq k hlt).symm
        · exact (Fin.ext heq : k = j₀) ▸ Or.inl hj₀_2
        · exfalso; exact hj₀_ne (by simpa [M₂] using (hk j₀ hgt).symm)

/-- Within each `grahamRectSymSetoid` equivalence class of $4 \times n$ Graham matrices, there is
at most one canonical `v2` matrix (`IsCanonicalGraham4`). -/
theorem canonicalGraham4_eq_of_grahamRectSymEquiv {n : ℕ} {M₁ M₂ : grahamMatrices 4 n}
    (h₁ : IsCanonicalGraham4 M₁.1) (h₂ : IsCanonicalGraham4 M₂.1)
    (heq : (grahamRectSymSetoid n).r M₁ M₂) : M₁ = M₂ := by
  cases n with
  | zero => exact Subtype.ext (Matrix.ext fun _ j ↦ Fin.elim0 j)
  | succ m =>
    apply Subtype.ext; have hcs₁ := h₁.1.1
    have h1_30 : M₁.1 3 0 = 0 := h₁.2.1 0 (by simp)
    have h2_30 : M₂.1 3 0 = 0 := h₂.2.1 0 (by simp)
    rcases grahamRectSymEquiv_collapse heq with hEq | hComp | hFlipH | hFlipV
    · exact hEq.symm
    · exfalso; have := congrFun (congrFun hComp 3) 0
      simp only [complementMatrix_apply, h1_30, h2_30] at this; cases this
    · rcases fin2_cases'' (M₁.1 3 (Fin.last m)) with hbr0 | hbr1
      · have hbot : ∀ j : Fin (m + 1), M₁.1 3 j = 0 :=
          grahamMatrix_bottom_row_zero_of_corners (by decide) (Nat.succ_pos m) h₁.1 h1_30 hbr0
        have htop : ∀ j : Fin (m + 1), M₁.1 0 j = 1 := fun j ↦ by
          have h := hcs₁ 0 j; rw [show (0 : Fin 4).rev = 3 from rfl, hbot j.rev] at h; exact h
        have hM₂_col : ∀ k : Fin (m + 1), ∀ v : Fin 2,
            #(Finset.univ.filter fun i : Fin 4 ↦ M₂.1 i k = v) =
              #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i k = 1 - v) := fun k v ↦ by
          rw [hFlipH]; exact card_col_filter_flipH hcs₁ k v
        by_cases hall : ∀ k : Fin (m + 1),
            #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i k = 1) =
              #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i k = 0)
        · refine Matrix.ext fun i j ↦ ?_; rw [congrFun (congrFun hFlipH i) j]
          simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
          have h1 : M₁.1 i j.rev = 1 - M₁.1 i.rev j :=
            ((fin2_one_sub_eq_iff _ _).mpr (by simpa using hcs₁ i.rev j)).symm
          exact (h1.trans (col_eq_one_sub_rev_of_balanced (htop j) (hbot j) (hall j) i)).symm
        · exfalso; push Not at hall
          let S := Finset.univ.filter fun k : Fin (m + 1) ↦
            #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i k = 1) ≠
              #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i k = 0)
          have hS : S.Nonempty := let ⟨k, hk⟩ :=
            hall; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          let j₀ := S.min' hS
          have hj₀_ne := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          have hj₀_bal1 : ∀ j' : Fin (m + 1), (j' : ℕ) < (j₀ : ℕ) →
              #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i j' = 1) =
                #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i j' = 0) := fun j' hj' ↦ by
            by_contra hne
            exact absurd (Fin.le_def.mp (Finset.min'_le S j'
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (Nat.not_le_of_gt hj')
          have hm1 := h₁.2.2.1 j₀ hj₀_bal1
          have hm2 := h₂.2.2.1 j₀ fun j' hj' ↦ by
            rw [hM₂_col j' 1, hM₂_col j' 0]; exact (hj₀_bal1 j' hj').symm
          rw [hM₂_col j₀ 1, hM₂_col j₀ 0] at hm2
          change #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i j₀ = 0) ≤
            #(Finset.univ.filter fun i : Fin 4 ↦ M₁.1 i j₀ = 1) at hm2
          exact hj₀_ne (le_antisymm hm1 hm2)
      · exfalso; have := congrFun (congrFun hFlipH 3) 0
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply, Fin.rev_zero, h2_30, hbr1] at this
        cases this
    · have h03_1 : ∀ j : Fin (m + 1), 2 * (j : ℕ) < m + 1 → M₁.1 0 j = 0 ∧ M₁.1 3 j = 0 :=
        fun j hj ↦ ⟨by simpa [actMatrixIso_apply, h₂.2.1 j hj] using
          (congrFun (congrFun hFlipV 3) j).symm, h₁.2.1 j hj⟩
      have h03_2 : ∀ j : Fin (m + 1), 2 * (j : ℕ) < m + 1 → M₂.1 0 j = 0 ∧ M₂.1 3 j = 0 :=
        fun j hj ↦ ⟨by
          have h := congrFun (congrFun hFlipV 0) j
          simpa [actMatrixIso_apply, (h03_1 j hj).2] using h, h₂.2.1 j hj⟩
      have hrows03 : ∀ j : Fin (m + 1), M₁.1 0 j = M₂.1 0 j ∧ M₁.1 3 j = M₂.1 3 j := fun j ↦ by
        rcases (by have := j.isLt; simp only [Fin.val_rev]; omega :
            2 * (j : ℕ) < m + 1 ∨ 2 * (j.rev : ℕ) < m + 1) with hj | hjr
        · exact ⟨(h03_1 j hj).1.trans (h03_2 j hj).1.symm,
            (h03_1 j hj).2.trans (h03_2 j hj).2.symm⟩
        · exact ⟨(by simpa [(h03_1 j.rev hjr).2] using hcs₁ 0 j : M₁.1 0 j = 1).trans
              (by simpa [(h03_2 j.rev hjr).2] using h₂.1.1 0 j : M₂.1 0 j = 1).symm,
            (by simpa [(h03_1 j.rev hjr).1] using hcs₁ 3 j : M₁.1 3 j = 1).trans
              (by simpa [(h03_2 j.rev hjr).1] using h₂.1.1 3 j : M₂.1 3 j = 1).symm⟩
      by_cases hall : ∀ k : Fin (m + 1), M₁.1 1 k = M₁.1 2 k
      · refine Matrix.ext fun i j ↦ ?_; fin_cases i
        · exact (hrows03 j).1
        · have h := congrFun (congrFun hFlipV 1) j
          simp only [actMatrixIso_apply, rectFlipVIso_symm_apply,
            show (1 : Fin 4).rev = 2 from rfl] at h; exact (hall j).trans h.symm
        · have h := congrFun (congrFun hFlipV 2) j
          simp only [actMatrixIso_apply, rectFlipVIso_symm_apply,
            show (2 : Fin 4).rev = 1 from rfl] at h; exact (hall j).symm.trans h.symm
        · exact (hrows03 j).2
      · exfalso; push Not at hall
        let S := Finset.univ.filter fun k : Fin (m + 1) ↦ M₁.1 1 k ≠ M₁.1 2 k
        have hS : S.Nonempty := let ⟨k, hk⟩ :=
          hall; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        let j₀ := S.min' hS
        have hj₀_ne := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hj₀_eq1 : ∀ j' : Fin (m + 1), (j' : ℕ) < (j₀ : ℕ) → M₁.1 1 j' = M₁.1 2 j' :=
          fun j' hj' ↦ by_contra fun hne ↦
            absurd (Fin.le_def.mp (Finset.min'_le S j'
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (Nat.not_le_of_gt hj')
        have hfv : ∀ j' : Fin (m + 1), M₂.1 1 j' = M₁.1 2 j' ∧ M₂.1 2 j' = M₁.1 1 j' := fun j' ↦
          ⟨by simpa [actMatrixIso_apply, show (1 : Fin 4).rev = 2 from rfl] using
              congrFun (congrFun hFlipV 1) j',
           by simpa [actMatrixIso_apply, show (2 : Fin 4).rev = 1 from rfl] using
              congrFun (congrFun hFlipV 2) j'⟩
        have hm1 : M₁.1 1 j₀ = 1 := (h₁.2.2.2 h03_1 j₀ hj₀_eq1).resolve_right hj₀_ne
        have hm2 := h₂.2.2.2 h03_2 j₀ fun j' hj' ↦ by
          rw [(hfv j').1, (hfv j').2]; exact (hj₀_eq1 j' hj').symm
        rw [(hfv j₀).1, (hfv j₀).2, hm1,
          (fin2_cases'' (M₁.1 2 j₀)).resolve_right (hm1 ▸ hj₀_ne.symm)] at hm2
        rcases hm2 with h | h <;> cases h

private def toGrahamMatrix {n : ℕ}
    (M : { M : Matrix (Fin 4) (Fin n) (Fin 2) // IsCanonicalGraham4 M }) : grahamMatrices 4 n :=
  ⟨M.1, mem_grahamMatrices.mpr M.2.1⟩

private lemma toGrahamMatrix_inj {n : ℕ}
    {M₁ M₂ : { M : Matrix (Fin 4) (Fin n) (Fin 2) // IsCanonicalGraham4 M }}
    (h : Quotient.mk (grahamRectSymSetoid n) (toGrahamMatrix M₁) =
      Quotient.mk (grahamRectSymSetoid n) (toGrahamMatrix M₂)) : M₁ = M₂ := by
  have heq : (grahamRectSymSetoid n).r (toGrahamMatrix M₁) (toGrahamMatrix M₂) :=
    Quotient.exact h
  have hm := canonicalGraham4_eq_of_grahamRectSymEquiv M₁.2 M₂.2 heq
  exact Subtype.ext (congrArg (fun x : grahamMatrices 4 n ↦ x.1) hm)

/-- The number of $4 \times n$ Graham cuts modulo rectangle dihedral symmetries equals
`canonicalGraham4Count n`. -/
theorem grahamRectSymCutCount_eq_canonicalGraham4Count (n : ℕ) :
    grahamRectSymCutCount n = canonicalGraham4Count n := by
  rw [grahamRectSymCutCount_def, canonicalGraham4Count_def,
    show canonicalGraham4Matrices n = Finset.univ.filter IsCanonicalGraham4 from rfl,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun M : { M : Matrix (Fin 4) (Fin n) (Fin 2) // IsCanonicalGraham4 M } ↦
      Quotient.mk (grahamRectSymSetoid n) (toGrahamMatrix M))
    ⟨fun _ _ h ↦ toGrahamMatrix_inj h, fun q ↦ by
      obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨σ, hσ, b, hcan⟩ := exists_rectSym_canonicalGraham4 M (mem_grahamMatrices.mp hM)
      let M' : { M : Matrix (Fin 4) (Fin n) (Fin 2) // IsCanonicalGraham4 M } := ⟨_, hcan⟩
      refine ⟨M', (Quotient.sound (⟨σ, hσ, b, rfl⟩ :
        GrahamRectSymEquiv ⟨M, hM⟩ (toGrahamMatrix M'))).symm⟩⟩)).symm

/-- For every $n$, the number of congruent connected $4 \times n$ grid cuts modulo rectangle
dihedral symmetries equals `canonicalGraham4Count n`. -/
theorem rectSymCongruentCutCount_four_eq_canonicalGraham4Count (n : ℕ) :
    rectSymCongruentCutCount 4 n = canonicalGraham4Count n := by
  rw [rectSymCongruentCutCount_four_eq_grahamRectSymCutCount,
    grahamRectSymCutCount_eq_canonicalGraham4Count]

end SymmetryEquivalenceAndUniqueness

section Automaton15Bijection

/-- Reconstruct a $4 \times (n + 1)$ $\{0, 1\}$-matrix from a left-half state sequence
`w : Fin (n / 2 + 1) → Fin 15` of the $15$-state automaton via `proj9`. -/
@[expose] def matrixOfWalk15 (n : ℕ) (w : Fin (n / 2 + 1) → Fin 15) :
    Matrix (Fin 4) (Fin (n + 1)) (Fin 2) :=
  matrixOfWalk n (proj9 ∘ w)

/-- Definitional unfolding of `matrixOfWalk15`. -/
lemma matrixOfWalk15_def (n : ℕ) (w : Fin (n / 2 + 1) → Fin 15) :
    matrixOfWalk15 n w = matrixOfWalk n (proj9 ∘ w) := rfl

/-- Compatibility of `matrixOfWalk15` with `matrixOfWalk` via `proj9`. -/
lemma matrixOfWalk15_eq_matrixOfWalk (n : ℕ) (w : Fin (n / 2 + 1) → Fin 15) :
    matrixOfWalk15 n w = matrixOfWalk n (proj9 ∘ w) := rfl

/-- Left-half entry evaluation for `matrixOfWalk15` ($j \le n / 2$). -/
@[simp, grind =] lemma matrixOfWalk15_apply_le {n : ℕ} (w : Fin (n / 2 + 1) → Fin 15)
    (i : Fin 4) (j : Fin (n + 1)) (hj : (j : ℕ) ≤ n / 2) :
    matrixOfWalk15 n w i j = stateCol15 (w ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩) i := by
  rw [matrixOfWalk15_def, matrixOfWalk_apply_le _ i j hj, Function.comp_apply, stateCol_proj9]

/-- Right-half entry evaluation for `matrixOfWalk15` ($n / 2 < j$). -/
@[simp, grind =] lemma matrixOfWalk15_apply_gt {n : ℕ} (w : Fin (n / 2 + 1) → Fin 15)
    (i : Fin 4) (j : Fin (n + 1)) (hj : n / 2 < (j : ℕ)) :
    matrixOfWalk15 n w i j = 1 - stateCol15 (w ⟨n - (j : ℕ), by omega⟩) i.rev := by
  rw [matrixOfWalk15_def, matrixOfWalk_apply_gt _ i j hj, Function.comp_apply, stateCol_proj9]

private lemma start15_colZeroMaj (s : Fin 15) (hs : isStartState15 s) :
    #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 0) := by revert s hs; decide

private lemma start15_eq_seven_of_bal (s : Fin 15) (hs : isStartState15 s)
    (hbal : #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 1) =
      #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 0)) : s = 7 := by
        revert s hs hbal; decide

private lemma step_seven_eq_seven_of_bal (s : Fin 15) (htr : transferMatrix15Nat 7 s = 1)
    (hbal : #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 1) =
      #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 0)) : s = 7 := by
        revert s htr hbal; decide

private lemma step_seven_colZeroMaj (s : Fin 15) (htr : transferMatrix15Nat 7 s = 1) :
    #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ stateCol15 s i = 0) := by revert s htr; decide

private lemma stateCol15_top_even (s : Fin 15) (hlt : (s : ℕ) < 10)
    (hacc : isEvenAcceptState15 s) : stateCol15 s 0 = 1 := by revert s hlt hacc; decide

private lemma stateCol15_top_green (s : Fin 15) (hlt : (s : ℕ) < 10)
    (hacc : isGreenState15 s) : stateCol15 s 0 = 1 := by revert s hlt hacc; decide

private lemma stateCol15_top_zero_ge_ten (s : Fin 15) (hge : 10 ≤ (s : ℕ)) :
    stateCol15 s 0 = 0 := by revert s hge; decide

private lemma start15_eq_eleven_of_ge_ten (s : Fin 15) (hs : isStartState15 s)
    (hge : 10 ≤ (s : ℕ)) : s = 11 := by revert s hs hge; decide

private lemma step15_10_11_next (a b : Fin 15) (ha : a = 10 ∨ a = 11)
    (htr : transferMatrix15Nat a b = 1) : b = 10 ∨ b = 11 ∨ b = 12 := by
  revert htr; rcases ha with rfl | rfl <;> fin_cases b <;> decide

private lemma stateCol15_tie_10_11_12 (a b : Fin 15) (ha : a = 10 ∨ a = 11)
    (htr : transferMatrix15Nat a b = 1) : stateCol15 b 1 = 1 ∨ stateCol15 b 1 = stateCol15 b 2 := by
  revert htr; rcases ha with rfl | rfl <;> fin_cases b <;> decide

private lemma walk15_stay_left {k : ℕ} {w : Fin (k + 1) → Fin 15} (htr : IsTransferWalk15 w)
    (h0 : (w 0 : ℕ) < 10) : ∀ t : Fin (k + 1), (w t : ℕ) < 10 := by
  have h : ∀ i (hi : i < k + 1), (w ⟨i, hi⟩ : ℕ) < 10 := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun _ ↦ transferMatrix15Nat_block_left (ih _) (htr ⟨i, by omega⟩)
  exact fun t ↦ h t.1 t.2

private lemma walk15_stay_right {k : ℕ} {w : Fin (k + 1) → Fin 15} (htr : IsTransferWalk15 w)
    (h0 : 10 ≤ (w 0 : ℕ)) : ∀ t : Fin (k + 1), 10 ≤ (w t : ℕ) := by
  have h : ∀ i (hi : i < k + 1), 10 ≤ (w ⟨i, hi⟩ : ℕ) := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun _ ↦ transferMatrix15Nat_block_right (ih _) (htr ⟨i, by omega⟩)
  exact fun t ↦ h t.1 t.2

private lemma validWalk15_lt_ten_iff {n : ℕ} {w : Fin (n / 2 + 1) → Fin 15}
    (hw : IsValidWalk15 n w) :
    (w 0 : ℕ) < 10 ↔ ∃ t : Fin (n / 2 + 1), stateCol15 (w t) 0 = 1 := by
  constructor
  · intro hlt; refine ⟨Fin.last (n / 2), ?_⟩
    have hlt_last := walk15_stay_left hw.2.1 hlt (Fin.last (n / 2))
    have hacc := hw.2.2
    by_cases hev : Even (n + 1)
    · simp only [hev, ↓reduceIte] at hacc; exact stateCol15_top_even _ hlt_last hacc
    · simp only [hev, ↓reduceIte] at hacc; exact stateCol15_top_green _ hlt_last hacc
  · rintro ⟨t, ht⟩; by_contra hge
    have h0 := stateCol15_top_zero_ge_ten (w t) (walk15_stay_right hw.2.1 (Nat.le_of_not_lt hge) t)
    rw [ht] at h0; cases h0

/-- Every valid accepting walk of the $15$-state automaton reconstructs a canonical `v2` Graham
matrix `IsCanonicalGraham4 (matrixOfWalk15 n w)`. -/
theorem isCanonicalGraham4_matrixOfWalk15 {n : ℕ} {w : Fin (n / 2 + 1) → Fin 15}
    (hw : IsValidWalk15 n w) : IsCanonicalGraham4 (matrixOfWalk15 n w) := by
  have hstip := isStipulatedGrahamMatrix_matrixOfWalk hw.toValidWalk
  have hcs := hstip.1.1; simp only [← matrixOfWalk15_eq_matrixOfWalk] at hcs
  refine ⟨hstip.1, hstip.2.1, ?_, ?_⟩
  · intro j hbal
    by_cases hj : (j : ℕ) ≤ n / 2
    · have hfilt : ∀ v : Fin 2, (Finset.univ.filter fun i : Fin 4 ↦ matrixOfWalk15 n w i j = v) =
          Finset.univ.filter fun i : Fin 4 ↦
            stateCol15 (w ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩) i = v := fun v ↦ by
        ext i; simp [matrixOfWalk15_apply_le w i j hj]
      rw [hfilt 1, hfilt 0]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hj⟩ : Fin (n / 2 + 1)) = 0 from Fin.ext hj0]
        exact start15_colZeroMaj _ hw.1
      · have h7 : ∀ t (ht : t < (j : ℕ)), w ⟨t, by omega⟩ = 7 := fun t ↦ by
          induction t with
          | zero =>
            intro ht; have h0 := hbal ⟨0, by omega⟩ ht
            have h0f : ∀ v : Fin 2,
                (Finset.univ.filter fun i : Fin 4 ↦ matrixOfWalk15 n w i ⟨0, by omega⟩ = v) =
                  Finset.univ.filter fun i : Fin 4 ↦ stateCol15 (w 0) i = v := fun v ↦ by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                matrixOfWalk15_apply_le w i ⟨0, by omega⟩ (Nat.zero_le _)]
              exact iff_of_eq (congrArg (fun x ↦ stateCol15 (w x) i = v) (Fin.ext rfl))
            rw [h0f 1, h0f 0] at h0; exact start15_eq_seven_of_bal _ hw.1 h0
          | succ t ih =>
            intro ht; have hprev := ih (by omega); have hstep := hw.2.1 ⟨t, by omega⟩
            rw [show (⟨t, by omega⟩ : Fin (n / 2)).castSucc = ⟨t, by omega⟩ from rfl, hprev]
              at hstep
            have hb := hbal ⟨t + 1, by omega⟩ ht
            have hbf : ∀ v : Fin 2,
                (Finset.univ.filter fun i : Fin 4 ↦ matrixOfWalk15 n w i ⟨t + 1, by omega⟩ = v) =
                  Finset.univ.filter fun i : Fin 4 ↦
                    stateCol15 (w ⟨t + 1, by omega⟩) i = v := fun v ↦ by
              ext i; simp [matrixOfWalk15_apply_le w i ⟨t + 1, by omega⟩ (by simp; omega)]
            rw [hbf 1, hbf 0] at hb; exact step_seven_eq_seven_of_bal _ hstep hb
        have hprev := h7 ((j : ℕ) - 1) (Nat.sub_lt hjpos Nat.zero_lt_one)
        have hstep := hw.2.1 ⟨(j : ℕ) - 1, by omega⟩
        rw [show (⟨(j : ℕ) - 1, by omega⟩ : Fin (n / 2)).castSucc =
            ⟨(j : ℕ) - 1, by omega⟩ from rfl, hprev] at hstep
        rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hj⟩ : Fin (n / 2 + 1)) =
            (⟨(j : ℕ) - 1, by omega⟩ : Fin (n / 2)).succ from Fin.ext (by dsimp; omega)]
        exact step_seven_colZeroMaj _ hstep
    · have hjr : (j.rev : ℕ) < (j : ℕ) := by simp only [Fin.val_rev]; have := j.isLt; omega
      have hfilt : ∀ v : Fin 2,
          (Finset.univ.filter fun i : Fin 4 ↦ matrixOfWalk15 n w i j = v) =
            Finset.univ.filter fun i : Fin 4 ↦ 1 - matrixOfWalk15 n w i.rev j.rev = v :=
        fun v ↦ by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hcs i j]
      rw [hfilt 1, hfilt 0, card_col_filter_one_sub_rev (fun i ↦ matrixOfWalk15 n w i j.rev) 1,
        card_col_filter_one_sub_rev (fun i ↦ matrixOfWalk15 n w i j.rev) 0]
      exact (hbal j.rev hjr).symm.le
  · intro h03 j heq
    have hge10 : 10 ≤ (w 0 : ℕ) := by
      by_contra hlt; obtain ⟨t, ht⟩ := (validWalk15_lt_ten_iff hw).mp (Nat.lt_of_not_ge hlt)
      have h0 := (h03 ⟨(t : ℕ), by have := t.isLt; omega⟩ (by have := t.isLt; dsimp; omega)).1
      rw [matrixOfWalk15_apply_le w 0 ⟨(t : ℕ), by have := t.isLt; omega⟩
        (Nat.lt_succ_iff.mp t.isLt)] at h0
      rw [show (⟨(t : ℕ), Nat.lt_succ_of_le (Nat.lt_succ_iff.mp t.isLt)⟩ : Fin _) = t from
        Fin.ext rfl, ht] at h0
      cases h0
    have hw0 := start15_eq_eleven_of_ge_ten _ hw.1 hge10
    by_cases hj : (j : ℕ) ≤ n / 2
    · rw [matrixOfWalk15_apply_le w 1 j hj, matrixOfWalk15_apply_le w 2 j hj]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hj⟩ : Fin (n / 2 + 1)) = 0 from Fin.ext hj0, hw0]
        decide
      · have h1011 : ∀ t (ht : t < (j : ℕ)), w ⟨t, by omega⟩ = 10 ∨ w ⟨t, by omega⟩ = 11 :=
          fun t ↦ by
          induction t with
          | zero => intro _; right; exact hw0
          | succ t ih =>
            intro ht; have hprev := ih (by omega); have hstep := hw.2.1 ⟨t, by omega⟩
            rw [show (⟨t, by omega⟩ : Fin (n / 2)).castSucc = ⟨t, by omega⟩ from rfl] at hstep
            have heq_t := heq ⟨t + 1, by omega⟩ ht
            rw [matrixOfWalk15_apply_le w 1 ⟨t + 1, by omega⟩ (by simp; omega),
              matrixOfWalk15_apply_le w 2 ⟨t + 1, by omega⟩ (by simp; omega),
              show (⟨(⟨t + 1, by omega⟩ : Fin (n + 1)).1, by dsimp; omega⟩ : Fin (n / 2 + 1)) =
                (⟨t, by omega⟩ : Fin (n / 2)).succ from Fin.ext rfl] at heq_t
            rcases step15_10_11_next _ _ hprev hstep with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exfalso; rw [h] at heq_t; cases heq_t
        have hprev := h1011 ((j : ℕ) - 1) (Nat.sub_lt hjpos Nat.zero_lt_one)
        have hstep := hw.2.1 ⟨(j : ℕ) - 1, by omega⟩
        rw [show (⟨(j : ℕ) - 1, by omega⟩ : Fin (n / 2)).castSucc =
            ⟨(j : ℕ) - 1, by omega⟩ from rfl] at hstep
        rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hj⟩ : Fin (n / 2 + 1)) =
            (⟨(j : ℕ) - 1, by omega⟩ : Fin (n / 2)).succ from Fin.ext (by dsimp; omega)]
        exact stateCol15_tie_10_11_12 _ _ hprev hstep
    · have hjr : (j.rev : ℕ) < (j : ℕ) := by simp only [Fin.val_rev]; have := j.isLt; omega
      right; have h1 := hcs 1 j; have h2 := hcs 2 j
      have h1r : (1 : Fin 4).rev = 2 := rfl; have h2r : (2 : Fin 4).rev = 1 := rfl
      rw [h1r] at h1; rw [h2r] at h2; rw [h1, h2, heq j.rev hjr]

private lemma isStartState15_injOn_block (s₁ s₂ : Fin 15) (h₁ : isStartState15 s₁)
    (h₂ : isStartState15 s₂) (hblk : (s₁ : ℕ) < 10 ↔ (s₂ : ℕ) < 10)
    (hp : proj9 s₁ = proj9 s₂) : s₁ = s₂ := by revert s₁ s₂ h₁ h₂ hblk hp; decide

private lemma proj9_eq_iff_block (a b : Fin 15) (hblk : (a : ℕ) < 10 ↔ (b : ℕ) < 10)
    (hp : proj9 a = proj9 b) :
    a = b ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨ (a = 10 ∧ b = 13) ∨ (a = 13 ∧ b = 10) := by
  revert a b hblk hp; decide

private lemma step15_ne_six_seven (s : Fin 15) :
    ¬ (transferMatrix15Nat s 6 = 1 ∧ transferMatrix15Nat s 7 = 1) := by revert s; decide

private lemma step15_ne_ten_thirteen (s : Fin 15) :
    ¬ (transferMatrix15Nat s 10 = 1 ∧ transferMatrix15Nat s 13 = 1) := by revert s; decide

private lemma transferMatrix15Nat_det_proj9 {s s₁ s₂ : Fin 15}
    (h₁ : transferMatrix15Nat s s₁ = 1) (h₂ : transferMatrix15Nat s s₂ = 1)
    (hp : proj9 s₁ = proj9 s₂) : s₁ = s₂ := by
  have hblk : (s₁ : ℕ) < 10 ↔ (s₂ : ℕ) < 10 := by
    rcases Nat.lt_or_ge (s : ℕ) 10 with hs | hs
    · exact iff_of_true (transferMatrix15Nat_block_left hs h₁)
        (transferMatrix15Nat_block_left hs h₂)
    · exact iff_of_false (Nat.not_lt.mpr (transferMatrix15Nat_block_right hs h₁))
        (Nat.not_lt.mpr (transferMatrix15Nat_block_right hs h₂))
  rcases proj9_eq_iff_block s₁ s₂ hblk hp with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (step15_ne_six_seven s ⟨h₁, h₂⟩)
  · exact False.elim (step15_ne_six_seven s ⟨h₂, h₁⟩)
  · exact False.elim (step15_ne_ten_thirteen s ⟨h₁, h₂⟩)
  · exact False.elim (step15_ne_ten_thirteen s ⟨h₂, h₁⟩)

/-- `matrixOfWalk15 n` is injective on valid accepting walks `IsValidWalk15 n`. -/
theorem matrixOfWalk15_injective_on_validWalk15 {n : ℕ} {w₁ w₂ : Fin (n / 2 + 1) → Fin 15}
    (hw₁ : IsValidWalk15 n w₁) (hw₂ : IsValidWalk15 n w₂)
    (hmat : matrixOfWalk15 n w₁ = matrixOfWalk15 n w₂) : w₁ = w₂ := by
  have hproj : proj9 ∘ w₁ = proj9 ∘ w₂ :=
    matrixOfWalk_injective_on_validWalk hw₁.toValidWalk hw₂.toValidWalk hmat
  have hblk : (w₁ 0 : ℕ) < 10 ↔ (w₂ 0 : ℕ) < 10 := by
    rw [validWalk15_lt_ten_iff hw₁, validWalk15_lt_ten_iff hw₂]
    exact exists_congr fun t ↦ by
      rw [← stateCol_proj9, ← stateCol_proj9,
        show proj9 (w₁ t) = proj9 (w₂ t) from congrFun hproj t]
  have hpt : ∀ k (hk : k < n / 2 + 1), w₁ ⟨k, hk⟩ = w₂ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact isStartState15_injOn_block _ _ hw₁.1 hw₂.1 hblk (congrFun hproj 0)
    | succ k ih =>
      intro hk; have h2 := hw₂.2.1 ⟨k, by omega⟩
      have hstep : (⟨k, by omega⟩ : Fin (n / 2)).castSucc = ⟨k, by omega⟩ := rfl
      rw [hstep, ← ih (by omega)] at h2
      exact transferMatrix15Nat_det_proj9 (hw₁.2.1 ⟨k, by omega⟩) h2
        (congrFun hproj ⟨k + 1, hk⟩)
  funext t; exact hpt t.1 t.2

private def stateLeft (s : Fin 9) (b : Bool) : Fin 15 :=
  ![0, 1, 2, 3, 4, 5, if b then 7 else 6, 8, 9] s

private lemma proj9_stateLeft (s : Fin 9) (b : Bool) : proj9 (stateLeft s b) = s := by
  revert s; cases b <;> decide

private lemma stateLeft_step_ok (s₁ s₂ : Fin 9) (b : Bool) (htr : transferMatrixNat s₁ s₂ = 1)
    (hb : b = true → s₁ = 6 ∧ s₂ ≠ 5) :
    transferMatrix15Nat (stateLeft s₁ b) (stateLeft s₂ (b && decide (s₂ = 6))) = 1 := by
  cases b
  · revert htr; fin_cases s₁ <;> fin_cases s₂ <;> decide
  · obtain ⟨rfl, h5⟩ := hb rfl; revert htr h5; fin_cases s₂ <;> decide

private lemma stateLeft_accept_even (s : Fin 9) (b : Bool) (hge : ¬ (s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3))
    (hacc : isEvenAcceptState s) : isEvenAcceptState15 (stateLeft s b) := by
  cases b <;> revert hge hacc <;> fin_cases s <;> decide

private lemma stateLeft_accept_green (s : Fin 9) (b : Bool) (hacc : isGreenState s) :
    isGreenState15 (stateLeft s b) := by cases b <;> revert hacc <;> fin_cases s <;> decide

private lemma step9_stay_ge4 (a b : Fin 9) (ha : ¬ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3))
    (htr : transferMatrixNat a b = 1) : ¬ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) := by
  revert ha htr; fin_cases a <;> fin_cases b <;> decide

private def stateRight (s : Fin 9) (b : Bool) : Fin 15 :=
  ![11, 12, 14, if b then 13 else 10, 0, 0, 0, 0, 0] s

private lemma proj9_stateRight (s : Fin 9) (b : Bool) (hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) :
    proj9 (stateRight s b) = s := by cases b <;> revert hs <;> fin_cases s <;> decide

private lemma stateRight_step_ok (s₁ s₂ : Fin 9) (b : Bool)
    (hs₁ : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3) (hs₂ : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 ∨ s₂ = 3)
    (htr : transferMatrixNat s₁ s₂ = 1) (h0 : s₁ = 0 → b = false)
    (h2 : s₂ = 2 → (b || decide (s₁ = 1)) = true) (h2' : s₁ = 2 → b = true) :
    transferMatrix15Nat (stateRight s₁ b) (stateRight s₂ (b || decide (s₁ = 1))) = 1 := by
  revert htr h0 h2 h2'
  rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl <;>
    cases b <;> decide

private lemma step9_prev_zero (a : Fin 9) (htr : transferMatrixNat a 0 = 1) : a = 0 := by
  revert htr; fin_cases a <;> decide

/-- Every canonical `v2` $4 \times (n + 1)$ Graham matrix is reconstructed by some valid
accepting walk in the $15$-state automaton. -/
theorem exists_validWalk15_matrixOfWalk15_eq {n : ℕ} {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hM : IsCanonicalGraham4 M) :
    ∃ w : Fin (n / 2 + 1) → Fin 15, IsValidWalk15 n w ∧ matrixOfWalk15 n w = M := by
  obtain ⟨w9, hw9, hmat9⟩ := exists_validWalk_matrixOfWalk_eq hM.toStipulated
  have hmat15 : ∀ w : Fin (n / 2 + 1) → Fin 15, (∀ t, proj9 (w t) = w9 t) →
      matrixOfWalk15 n w = M := fun w hw ↦ by
    rw [matrixOfWalk15_def, show proj9 ∘ w = w9 from funext hw, hmat9]
  by_cases hblock : ∃ t : Fin (n / 2 + 1), ¬ (w9 t = 0 ∨ w9 t = 1 ∨ w9 t = 2 ∨ w9 t = 3)
  · let w : Fin (n / 2 + 1) → Fin 15 := fun t ↦ stateLeft (w9 t) (decide (∀ t' ≤ t, w9 t' = 6))
    refine ⟨w, ⟨?_, ?_, ?_⟩, hmat15 w fun t ↦ proj9_stateLeft (w9 t) _⟩
    · have hs := hw9.1; rw [isStartState_iff] at hs
      rcases hs with h | h | h <;> simp [w, h, stateLeft]
    · intro t
      have hsucc : decide (∀ t' ≤ t.succ, w9 t' = 6) =
          (decide (∀ t' ≤ t.castSucc, w9 t' = 6) && decide (w9 t.succ = 6)) := by
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun h ↦ ⟨fun t' ht' ↦ h t' (le_trans ht' (Fin.castSucc_le_succ t)), h _ le_rfl⟩,
          fun ⟨h1, h2⟩ t' ht' ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le (Fin.le_def.mp ht') with heq | hlt
        · exact (Fin.ext heq : t' = t.succ) ▸ h2
        · exact h1 t' (Fin.le_def.mpr (by
            simp only [Fin.val_castSucc]; rw [Fin.val_succ] at hlt; omega))
      dsimp only [w]; rw [hsucc]
      refine stateLeft_step_ok (w9 t.castSucc) (w9 t.succ) _ (hw9.2.1 t) fun hb ↦ ?_
      have hall := of_decide_eq_true hb
      refine ⟨hall t.castSucc le_rfl, fun h5 ↦ ?_⟩
      have hbal : ∀ j' : Fin (n + 1), (j' : ℕ) < (t.succ : ℕ) →
          #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 1) =
            #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 0) := fun j' hj' ↦ by
        have hj'le : (j' : ℕ) ≤ n / 2 := by
          have := t.isLt; rw [Fin.val_succ] at hj'; omega
        have hfilt : ∀ v : Fin 2, (Finset.univ.filter fun i : Fin 4 ↦ M i j' = v) =
            Finset.univ.filter fun i : Fin 4 ↦ stateCol 6 i = v := fun v ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← congrFun (congrFun hmat9 i) j', matrixOfWalk_apply_le w9 i j' hj'le,
            hall ⟨(j' : ℕ), Nat.lt_succ_of_le hj'le⟩ (Fin.le_def.mpr (by
              rw [Fin.val_castSucc]; rw [Fin.val_succ] at hj'; dsimp; omega))]
        rw [hfilt 1, hfilt 0]; decide
      have hmaj := hM.2.2.1 ⟨(t.succ : ℕ), by have := t.isLt; omega⟩ hbal
      have hfilt5 : ∀ v : Fin 2,
          (Finset.univ.filter fun i : Fin 4 ↦ M i ⟨(t.succ : ℕ), by have := t.isLt; omega⟩ = v) =
            Finset.univ.filter fun i : Fin 4 ↦ stateCol 5 i = v := fun v ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← congrFun (congrFun hmat9 i) ⟨(t.succ : ℕ), by have := t.isLt; omega⟩,
          matrixOfWalk_apply_le w9 i _ (by have := t.isLt; dsimp; omega),
          show (⟨(t.succ : ℕ), Nat.lt_succ_of_le (by have := t.isLt; dsimp; omega)⟩ :
            Fin (n / 2 + 1)) = t.succ from Fin.ext rfl, h5]
      rw [hfilt5 1, hfilt5 0] at hmaj; revert hmaj; decide
    · have hge : ∀ k (hk : k < n / 2 + 1) (t₁ : Fin (n / 2 + 1)), (t₁ : ℕ) ≤ k →
          ¬ (w9 t₁ = 0 ∨ w9 t₁ = 1 ∨ w9 t₁ = 2 ∨ w9 t₁ = 3) →
          ¬ (w9 ⟨k, hk⟩ = 0 ∨ w9 ⟨k, hk⟩ = 1 ∨ w9 ⟨k, hk⟩ = 2 ∨ w9 ⟨k, hk⟩ = 3) := fun k ↦ by
        induction k with
        | zero =>
          intro hk t₁ ht₁ hnot
          exact (Fin.ext (by dsimp; omega) : (⟨0, hk⟩ : Fin _) = t₁) ▸ hnot
        | succ k ih =>
          intro hk t₁ ht₁ hnot
          rcases Nat.eq_or_lt_of_le ht₁ with heq | hlt
          · exact (Fin.ext heq.symm : (⟨k + 1, hk⟩ : Fin _) = t₁) ▸ hnot
          · exact step9_stay_ge4 _ _ (ih (by omega) t₁ (by omega) hnot) (hw9.2.1 ⟨k, by omega⟩)
      obtain ⟨t₀, ht₀⟩ := hblock
      have hlast_not := hge (n / 2) (Nat.lt_succ_of_le le_rfl) t₀ (Nat.lt_succ_iff.mp t₀.isLt) ht₀
      have hacc := hw9.2.2; dsimp only [w]
      by_cases hev : Even (n + 1)
      · simp only [hev, ↓reduceIte] at hacc ⊢; exact stateLeft_accept_even _ _ hlast_not hacc
      · simp only [hev, ↓reduceIte] at hacc ⊢; exact stateLeft_accept_green _ _ hacc
  · push Not at hblock
    have hev : Even (n + 1) := by
      by_contra hodd; have hacc := hw9.2.2; simp only [hodd, ↓reduceIte] at hacc
      rcases hblock (Fin.last (n / 2)) with h | h | h | h <;> rw [h] at hacc <;>
        exact absurd hacc (by decide)
    have h03 : ∀ j : Fin (n + 1), 2 * (j : ℕ) < n + 1 → M 0 j = 0 ∧ M 3 j = 0 := fun j hj ↦ by
      refine ⟨?_, hM.2.1 j hj⟩
      rw [← congrFun (congrFun hmat9 0) j, matrixOfWalk_apply_le w9 0 j (by omega)]
      rcases hblock ⟨(j : ℕ), Nat.lt_succ_of_le (by omega)⟩ with h | h | h | h <;> rw [h] <;> decide
    have hno2_before1 : ∀ t : Fin (n / 2 + 1), w9 t = 2 →
        ∃ t' : Fin (n / 2 + 1), t' < t ∧ w9 t' = 1 := fun t ht2 ↦ by
      by_contra hno1; push Not at hno1
      let S := Finset.univ.filter fun u : Fin (n / 2 + 1) ↦ w9 u = 2
      have hS : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩⟩
      let t₀ := S.min' hS
      have ht₀2 : w9 t₀ = 2 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have ht₀_le : t₀ ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩)
      have heq_before : ∀ j' : Fin (n + 1), (j' : ℕ) < (t₀ : ℕ) → M 1 j' = M 2 j' := fun j' hj' ↦ by
        have hj'le : (j' : ℕ) ≤ n / 2 := by have := t₀.isLt; omega
        let u : Fin (n / 2 + 1) := ⟨(j' : ℕ), Nat.lt_succ_of_le hj'le⟩
        have hu_lt_t₀ : u < t₀ := Fin.mk_lt_mk.mpr hj'
        have hu1 : w9 u ≠ 1 := hno1 u (lt_of_lt_of_le hu_lt_t₀ ht₀_le)
        have hu2 : w9 u ≠ 2 := fun h ↦ absurd (Finset.min'_le S u
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (Fin.not_le.mpr hu_lt_t₀)
        rw [← congrFun (congrFun hmat9 1) j', ← congrFun (congrFun hmat9 2) j',
          matrixOfWalk_apply_le w9 1 j' hj'le, matrixOfWalk_apply_le w9 2 j' hj'le]
        rcases hblock u with h | h | h | h <;> rw [h] at hu1 hu2 ⊢ <;>
          first | contradiction | decide
      have htie := hM.2.2.2 h03 ⟨(t₀ : ℕ), by have := t₀.isLt; omega⟩ heq_before
      rw [← congrFun (congrFun hmat9 1) _, ← congrFun (congrFun hmat9 2) _,
        matrixOfWalk_apply_le w9 1 _ (Nat.lt_succ_iff.mp t₀.isLt),
        matrixOfWalk_apply_le w9 2 _ (Nat.lt_succ_iff.mp t₀.isLt),
        show (⟨(t₀ : ℕ), Nat.lt_succ_of_le (Nat.lt_succ_iff.mp t₀.isLt)⟩ :
          Fin (n / 2 + 1)) = t₀ from Fin.ext rfl, ht₀2] at htie
      revert htie; decide
    have hzero_back : ∀ k (hk : k < n / 2 + 1), w9 ⟨k, hk⟩ = 0 →
        ∀ j (hj : j ≤ k), w9 ⟨j, by omega⟩ = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro hk h0 j hj
        exact (Fin.ext (by dsimp; omega) : (⟨j, by omega⟩ : Fin _) = ⟨0, hk⟩) ▸ h0
      | succ k ih =>
        intro hk hk1 j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact hk1
        · have hstep := hw9.2.1 ⟨k, by omega⟩
          rw [show (⟨k, by omega⟩ : Fin (n / 2)).succ = ⟨k + 1, hk⟩ from rfl, hk1] at hstep
          exact ih (by omega) (step9_prev_zero _ hstep) j (by omega)
    let w : Fin (n / 2 + 1) → Fin 15 := fun t ↦ stateRight (w9 t) (decide (∃ t' < t, w9 t' = 1))
    refine ⟨w, ⟨?_, ?_, ?_⟩, hmat15 w fun t ↦ proj9_stateRight (w9 t) _ (hblock t)⟩
    · have hs := hw9.1; rcases hblock 0 with h | h | h | h <;> rw [h] at hs
      · simp [w, h, stateRight]
      all_goals exact absurd hs (by decide)
    · intro t
      have hsucc : decide (∃ t' < t.succ, w9 t' = 1) =
          (decide (∃ t' < t.castSucc, w9 t' = 1) || decide (w9 t.castSucc = 1)) := by
        apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨fun ⟨t', ht', heq1⟩ ↦ ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (Fin.lt_def.mp ht')) with heq | hlt
          · exact Or.inr ((Fin.ext heq : t' = t.castSucc) ▸ heq1)
          · exact Or.inl ⟨t', Fin.lt_def.mpr hlt, heq1⟩
        · rintro (⟨t', ht', heq1⟩ | heq1)
          · exact ⟨t', lt_trans ht' (Fin.castSucc_lt_succ (i := t)), heq1⟩
          · exact ⟨t.castSucc, Fin.castSucc_lt_succ (i := t), heq1⟩
      dsimp only [w]; rw [hsucc]
      refine stateRight_step_ok (w9 t.castSucc) (w9 t.succ) _ (hblock _) (hblock _) (hw9.2.1 t)
        (fun h0 ↦ decide_eq_false fun ⟨t', ht', h1⟩ ↦ by
          have := hzero_back t.castSucc.1 t.castSucc.2 h0 t'.1 (le_of_lt ht')
          rw [this] at h1; cases h1)
        (fun h2 ↦ hsucc ▸ decide_eq_true (hno2_before1 t.succ h2))
        (fun h2' ↦ decide_eq_true (hno2_before1 t.castSucc h2'))
    · have hacc := hw9.2.2; simp only [hev, ↓reduceIte] at hacc ⊢
      have hne3 : w9 (Fin.last (n / 2)) ≠ 3 := (isEvenAcceptState_iff_ne_three _).mp hacc
      dsimp only [w]
      rcases hblock (Fin.last (n / 2)) with h | h | h | h
      · simp [h, stateRight]
      · simp [h, stateRight]
      · simp [h, stateRight]
      · exact False.elim (hne3 h)

/-- For every $n \in \mathbb{N}$, the number of canonical `v2` $4 \times n$ Graham matrices equals
the walk count `fsm15WalkCount n` of the $15$-state transfer automaton. -/
theorem canonicalGraham4Count_eq_fsm15WalkCount (n : ℕ) :
    canonicalGraham4Count n = fsm15WalkCount n := by
  cases n with
  | zero =>
    rw [fsm15WalkCount_zero, canonicalGraham4Count_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro M hM
    rcases (mem_canonicalGraham4Matrices.mp hM).1.2.1.nonempty with ⟨⟨u, _⟩⟩
    exact Fin.elim0 u.2
  | succ n =>
    rw [canonicalGraham4Count_def, fsm15WalkCount_succ_eq_card_validWalks, Eq.comm]
    refine Finset.card_bij (fun (w : Fin (n / 2 + 1) → Fin 15) _ ↦ matrixOfWalk15 n w)
      (fun w hw ↦ mem_canonicalGraham4Matrices.mpr
        (isCanonicalGraham4_matrixOfWalk15 (Finset.mem_filter.mp hw).2))
      (fun w₁ hw₁ w₂ hw₂ ↦ matrixOfWalk15_injective_on_validWalk15
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)
      (fun M hM ↦ let ⟨w, hw, hmat⟩ :=
        exists_validWalk15_matrixOfWalk15_eq (mem_canonicalGraham4Matrices.mp hM);
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hmat⟩)

/-- For every $n \in \mathbb{N}$, the number of congruent connected $4 \times n$ grid cuts modulo
the $4$-element rectangle dihedral group equals `fsm15WalkCount n`. -/
theorem rectSymCongruentCutCount_four_eq_fsm15WalkCount (n : ℕ) :
    rectSymCongruentCutCount 4 n = fsm15WalkCount n := by
  rw [rectSymCongruentCutCount_four_eq_canonicalGraham4Count,
    canonicalGraham4Count_eq_fsm15WalkCount]

/-- For every $n \in \mathbb{N}$, the number of congruent connected $4 \times n$ grid cuts modulo
the full graph automorphism group of the $4 \times n$ grid equals `fsm15WalkCount n`, except at
$n = 4$ where diagonal grid reflection merges orbits so the count is `fsm15WalkCount 4 - 6`. -/
theorem gridAutCongruentCutCount_four_eq_fsm15WalkCount_sub (n : ℕ) :
    gridAutCongruentCutCount 4 n =
      if n = 4 then fsm15WalkCount 4 - 6 else fsm15WalkCount n := by
  by_cases hn : n = 4
  · subst hn
    have h4 : fsm15WalkCount 4 = 12 := by
      rw [← rectSymCongruentCutCount_four_eq_fsm15WalkCount 4,
        rectSymCongruentCutCount_four_eq_grahamRectSymCutCount, grahamRectSymCutCount_four]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      gridAutCongruentCutCount_four_eq_grahamGridAutCutCount, grahamGridAutCutCount_four, h4]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)),
      gridAutCongruentCutCount_four_eq_rectSymCongruentCutCount_of_ne_four hn,
      rectSymCongruentCutCount_four_eq_fsm15WalkCount]

end Automaton15Bijection

section BenchmarkAndProseWitnesses

private lemma stipCol_of_col0_strict {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (h0 : #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, hn⟩ = 1) <
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, hn⟩ = 0)) :
    StipulationFirstUnbalancedColZeroMajority M := fun j hbal ↦ by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · exact (Fin.ext hj0 : j = ⟨0, hn⟩) ▸ h0.le
  · exact False.elim (h0.ne (hbal ⟨0, hn⟩ hjpos))

private lemma stipCol_of_col1_strict {n : ℕ} (hn : 1 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (h0 : #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, by omega⟩ = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, by omega⟩ = 0))
    (h1 : #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨1, hn⟩ = 1) <
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨1, hn⟩ = 0)) :
    StipulationFirstUnbalancedColZeroMajority M := fun j hbal ↦ by
  rcases Nat.lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hjgt
  · exact (Fin.ext (by dsimp; omega) : j = ⟨0, by omega⟩) ▸ h0
  · exact (Fin.ext hj1 : j = ⟨1, hn⟩) ▸ h1.le
  · exact False.elim (h1.ne (hbal ⟨1, hn⟩ hjgt))

private lemma not_stipCol_of_col1 {n : ℕ} (hn : 1 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (h0 : #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, by omega⟩ = 1) =
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, by omega⟩ = 0))
    (h1 : #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨1, hn⟩ = 0) <
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨1, hn⟩ = 1)) :
    ¬ StipulationFirstUnbalancedColZeroMajority M := fun h ↦ by
  have := h ⟨1, hn⟩ fun j' hj' ↦
    (Fin.ext (by dsimp at hj' ⊢; omega) : j' = ⟨0, by omega⟩) ▸ h0
  omega

private lemma stipTie_of_topLeft_one {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)} (h00 : M 0 ⟨0, hn⟩ = 1) :
    StipulationHalfBottomMiddleRowTieBreak M := fun h03 ↦
  False.elim (by have h := (h03 ⟨0, hn⟩ (by dsimp; omega)).1; rw [h00] at h; cases h)

private lemma stipTie_of_col1_one {n : ℕ} (hn : 1 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (h0 : M 1 ⟨0, by omega⟩ = M 2 ⟨0, by omega⟩)
    (h1_1 : M 1 ⟨1, hn⟩ = 1) (h1_2 : M 2 ⟨1, hn⟩ = 0) :
    StipulationHalfBottomMiddleRowTieBreak M := fun _ j heq ↦ by
  rcases Nat.lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hjgt
  · exact Or.inr ((Fin.ext (by dsimp; omega) : j = ⟨0, by omega⟩) ▸ h0)
  · exact Or.inl ((Fin.ext hj1 : j = ⟨1, hn⟩) ▸ h1_1)
  · exact False.elim (by
      have := heq ⟨1, hn⟩ hjgt; rw [h1_1, h1_2] at this; cases this)

private lemma stipTie_of_col2_one {n : ℕ} (hn : 2 < n)
    {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (h0 : M 1 ⟨0, by omega⟩ = M 2 ⟨0, by omega⟩)
    (h1 : M 1 ⟨1, by omega⟩ = M 2 ⟨1, by omega⟩)
    (h2_1 : M 1 ⟨2, hn⟩ = 1) (h2_2 : M 2 ⟨2, hn⟩ = 0) :
    StipulationHalfBottomMiddleRowTieBreak M := fun _ j heq ↦ by
  rcases Nat.lt_trichotomy (j : ℕ) 2 with hjlt | hj2 | hjgt
  · rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
    · exact Or.inr ((Fin.ext (by dsimp; omega) : j = ⟨0, by omega⟩) ▸ h0)
    · exact Or.inr ((Fin.ext (by dsimp; omega) : j = ⟨1, by omega⟩) ▸ h1)
  · exact Or.inl ((Fin.ext hj2 : j = ⟨2, hn⟩) ▸ h2_1)
  · exact False.elim (by
      have := heq ⟨2, hn⟩ hjgt; rw [h2_1, h2_2] at this; cases this)

/-- Displayed $4 \times 6$ benchmark cut #1 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_1 : IsCanonicalGraham4 paperExample4x6Cut1 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_1.1, isStipulatedGrahamMatrix_paperExample4x6_1.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #2 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_2 : IsCanonicalGraham4 paperExample4x6Cut2 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_2.1, isStipulatedGrahamMatrix_paperExample4x6_2.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

private lemma isCanonicalGraham4_flipH_4x6 {M : Matrix (Fin 4) (Fin 6) (Fin 2)}
    (hM : IsGrahamMatrix M) (hbot : ∀ j : Fin 6, M 3 j.rev = 0)
    (h0 : #(Finset.univ.filter fun i : Fin 4 ↦ M i (0 : Fin 6).rev = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ M i (0 : Fin 6).rev = 0))
    (h1 : #(Finset.univ.filter fun i : Fin 4 ↦ M i (1 : Fin 6).rev = 1) <
      #(Finset.univ.filter fun i : Fin 4 ↦ M i (1 : Fin 6).rev = 0))
    (htop : M 0 (0 : Fin 6).rev = 1) :
    IsCanonicalGraham4 (actMatrixIso (rectFlipHIso 4 6) M) := by
  have heq0 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
  have heq1 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
  refine ⟨hM.actMatrixIso _, ?_, stipCol_of_col1_strict (by omega) ?_ ?_,
    stipTie_of_topLeft_one (by omega) ?_⟩
  · intro j _; simpa only [actMatrixIso_apply, rectFlipHIso_symm_apply] using hbot j
  · simpa only [actMatrixIso_apply, rectFlipHIso_symm_apply, heq0] using h0
  · simpa only [actMatrixIso_apply, rectFlipHIso_symm_apply, heq1] using h1
  · simpa only [actMatrixIso_apply, rectFlipHIso_symm_apply, heq0] using htop

/-- Displayed $4 \times 6$ benchmark cut #3 fails `IsCanonicalGraham4` because its first unbalanced
column (column $1$) has $1$-majority. -/
theorem not_isCanonicalGraham4_paperExample4x6_3 : ¬ IsCanonicalGraham4 paperExample4x6Cut3 :=
  fun h ↦ not_stipCol_of_col1 (by omega) (by decide) (by decide) h.2.2.1

/-- Horizontally reflecting `paperExample4x6Cut3` gives a canonical `v2` Graham matrix. -/
theorem isCanonicalGraham4_flipH_paperExample4x6_3 :
    IsCanonicalGraham4 (actMatrixIso (rectFlipHIso 4 6) paperExample4x6Cut3) :=
  isCanonicalGraham4_flipH_4x6 isStipulatedGrahamMatrix_paperExample4x6_3.1
    (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ benchmark cut #4 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_4 : IsCanonicalGraham4 paperExample4x6Cut4 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_4.1, isStipulatedGrahamMatrix_paperExample4x6_4.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #5 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_5 : IsCanonicalGraham4 paperExample4x6Cut5 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_5.1, isStipulatedGrahamMatrix_paperExample4x6_5.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #6 fails `IsCanonicalGraham4` because its first unbalanced
column (column $1$) has $1$-majority. -/
theorem not_isCanonicalGraham4_paperExample4x6_6 : ¬ IsCanonicalGraham4 paperExample4x6Cut6 :=
  fun h ↦ not_stipCol_of_col1 (by omega) (by decide) (by decide) h.2.2.1

/-- Horizontally reflecting `paperExample4x6Cut6` gives a canonical `v2` Graham matrix. -/
theorem isCanonicalGraham4_flipH_paperExample4x6_6 :
    IsCanonicalGraham4 (actMatrixIso (rectFlipHIso 4 6) paperExample4x6Cut6) :=
  isCanonicalGraham4_flipH_4x6 isStipulatedGrahamMatrix_paperExample4x6_6.1
    (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ benchmark cut #7 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_7 : IsCanonicalGraham4 paperExample4x6Cut7 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_7.1, isStipulatedGrahamMatrix_paperExample4x6_7.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #8 fails `IsCanonicalGraham4` because its first unbalanced
column (column $1$) has $1$-majority. -/
theorem not_isCanonicalGraham4_paperExample4x6_8 : ¬ IsCanonicalGraham4 paperExample4x6Cut8 :=
  fun h ↦ not_stipCol_of_col1 (by omega) (by decide) (by decide) h.2.2.1

/-- Horizontally reflecting `paperExample4x6Cut8` gives a canonical `v2` Graham matrix. -/
theorem isCanonicalGraham4_flipH_paperExample4x6_8 :
    IsCanonicalGraham4 (actMatrixIso (rectFlipHIso 4 6) paperExample4x6Cut8) :=
  isCanonicalGraham4_flipH_4x6 isStipulatedGrahamMatrix_paperExample4x6_8.1
    (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ benchmark cut #9 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_9 : IsCanonicalGraham4 paperExample4x6Cut9 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_9.1, isStipulatedGrahamMatrix_paperExample4x6_9.2.1,
    stipCol_of_col0_strict (by omega) (by decide), stipTie_of_topLeft_one (by omega) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #10 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_10 : IsCanonicalGraham4 paperExample4x6Cut10 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_10.1, isStipulatedGrahamMatrix_paperExample4x6_10.2.1,
    stipCol_of_col0_strict (by omega) (by decide),
    fun _ j _ ↦ Or.inr (by fin_cases j <;> decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #11 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_11 : IsCanonicalGraham4 paperExample4x6Cut11 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_11.1, isStipulatedGrahamMatrix_paperExample4x6_11.2.1,
    stipCol_of_col0_strict (by omega) (by decide),
    stipTie_of_col2_one (by omega) (by decide) (by decide) (by decide) (by decide)⟩

/-- Displayed $4 \times 6$ benchmark cut #12 satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_paperExample4x6_12 : IsCanonicalGraham4 paperExample4x6Cut12 :=
  ⟨isStipulatedGrahamMatrix_paperExample4x6_12.1, isStipulatedGrahamMatrix_paperExample4x6_12.2.1,
    stipCol_of_col0_strict (by omega) (by decide),
    stipTie_of_col1_one (by omega) (by decide) (by decide) (by decide)⟩

/-- `paperExample4x6Cut12` has balanced rows $0$ and $3$, while row $1$ has strictly more $1$'s
than $0$'s (violating a top-down literal reading of the prose row-majority rule), yet it is
canonical (`IsCanonicalGraham4`) and corresponds to the valid accepting walk `![11, 12, 12]`. -/
theorem paperExample4x6_12_violates_prose_row_maj :
    #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 0 j = 0) =
      #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 0 j = 1) ∧
    #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 3 j = 0) =
      #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 3 j = 1) ∧
    #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 1 j = 0) <
      #(Finset.univ.filter fun j : Fin 6 ↦ paperExample4x6Cut12 1 j = 1) ∧
    IsCanonicalGraham4 paperExample4x6Cut12 ∧
    IsValidWalk15 5 ![11, 12, 12] ∧
    matrixOfWalk15 5 ![11, 12, 12] = paperExample4x6Cut12 := by
  refine ⟨by decide, by decide, by decide, isCanonicalGraham4_paperExample4x6_12, ?_, ?_⟩
  · refine ⟨by simp, fun t ↦ by fin_cases t <;> decide, ?_⟩
    have hev : Even (5 + 1) := ⟨3, rfl⟩; simp [hev]
  · ext i j
    fin_cases j <;>
      (first
        | rw [matrixOfWalk15_apply_le _ _ _ (by decide)]
        | rw [matrixOfWalk15_apply_gt _ _ _ (by decide)]) <;>
      fin_cases i <;> decide

/-- First $4 \times 8$ literal-prose tie witness (reconstructed from the valid $15$-state walk
`![11, 12, 13, 14]`), with rows `00001111`, `01100011`, `00111001`, and `00001111`. -/
@[expose] def proseTie8_1 : Matrix (Fin 4) (Fin 8) (Fin 2) :=
  Matrix.of ![
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 0, 1, 1],
    ![0, 0, 1, 1, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1]
  ]

/-- Definitional unfolding of `proseTie8_1`. -/
lemma proseTie8_1_def :
    proseTie8_1 = Matrix.of ![
      ![0, 0, 0, 0, 1, 1, 1, 1],
      ![0, 1, 1, 0, 0, 0, 1, 1],
      ![0, 0, 1, 1, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 1, 1, 1]
    ] := rfl

/-- Entrywise evaluation of `proseTie8_1`. -/
@[simp, grind =] lemma proseTie8_1_apply (i : Fin 4) (j : Fin 8) :
    proseTie8_1 i j = ![
      ![0, 0, 0, 0, 1, 1, 1, 1],
      ![0, 1, 1, 0, 0, 0, 1, 1],
      ![0, 0, 1, 1, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 1, 1, 1]
    ] i j := rfl

/-- Second $4 \times 8$ literal-prose tie witness, obtained by vertical reflection of
`proseTie8_1`. -/
@[expose] def proseTie8_2 : Matrix (Fin 4) (Fin 8) (Fin 2) :=
  actMatrixIso (rectFlipVIso 4 8) proseTie8_1

/-- Definitional unfolding of `proseTie8_2`. -/
lemma proseTie8_2_def : proseTie8_2 = actMatrixIso (rectFlipVIso 4 8) proseTie8_1 := rfl

/-- Entrywise evaluation of `proseTie8_2`. -/
@[simp, grind =] lemma proseTie8_2_apply (i : Fin 4) (j : Fin 8) :
    proseTie8_2 i j = proseTie8_1 i.rev j := by
  simp [proseTie8_2]

private lemma proseTie8_2_eq_of :
    proseTie8_2 = Matrix.of ![
      ![0, 0, 0, 0, 1, 1, 1, 1],
      ![0, 0, 1, 1, 1, 0, 0, 1],
      ![0, 1, 1, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 1, 1, 1, 1]
    ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `![11, 12, 13, 14]` is a valid accepting walk of width $8$ in the $15$-state automaton. -/
theorem isValidWalk15_proseTie8_1 : IsValidWalk15 7 ![11, 12, 13, 14] := by
  refine ⟨by simp, fun t ↦ by fin_cases t <;> decide, ?_⟩
  have hev : Even (7 + 1) := ⟨4, rfl⟩; simp [hev]

/-- `proseTie8_1` equals the matrix reconstructed from walk `![11, 12, 13, 14]`. -/
theorem proseTie8_1_eq_matrixOfWalk15 : proseTie8_1 = matrixOfWalk15 7 ![11, 12, 13, 14] := by
  ext i j
  fin_cases j <;>
    (first
      | rw [matrixOfWalk15_apply_le _ _ _ (by decide)]
      | rw [matrixOfWalk15_apply_gt _ _ _ (by decide)]) <;>
    fin_cases i <;> decide

/-- `proseTie8_1` and `proseTie8_2` are distinct $4 \times 8$ matrices. -/
theorem proseTie8_1_ne_proseTie8_2 : proseTie8_1 ≠ proseTie8_2 := fun h ↦ by
  have h11 := congrFun (congrFun h 1) 1
  simp at h11

/-- `proseTie8_1` is canonical (`IsCanonicalGraham4`). -/
theorem isCanonicalGraham4_proseTie8_1 : IsCanonicalGraham4 proseTie8_1 := by
  rw [proseTie8_1_eq_matrixOfWalk15]
  exact isCanonicalGraham4_matrixOfWalk15 isValidWalk15_proseTie8_1

/-- `proseTie8_1` is a Graham matrix. -/
theorem isGrahamMatrix_proseTie8_1 : IsGrahamMatrix proseTie8_1 :=
  isCanonicalGraham4_proseTie8_1.1

/-- `proseTie8_2` is a Graham matrix. -/
theorem isGrahamMatrix_proseTie8_2 : IsGrahamMatrix proseTie8_2 :=
  isGrahamMatrix_proseTie8_1.actMatrixIso (rectFlipVIso 4 8)

/-- `proseTie8_1` satisfies `StipulationBottomLeftHalfZero`. -/
theorem stipulationBottomLeftHalfZero_proseTie8_1 :
    StipulationBottomLeftHalfZero proseTie8_1 :=
  isCanonicalGraham4_proseTie8_1.2.1

/-- `proseTie8_2` satisfies `StipulationBottomLeftHalfZero`. -/
theorem stipulationBottomLeftHalfZero_proseTie8_2 :
    StipulationBottomLeftHalfZero proseTie8_2 := by
  rw [proseTie8_2_eq_of]; decide

/-- `proseTie8_1` satisfies `StipulationFirstUnbalancedColZeroMajority`. -/
theorem stipulationFirstUnbalancedColZeroMajority_proseTie8_1 :
    StipulationFirstUnbalancedColZeroMajority proseTie8_1 :=
  isCanonicalGraham4_proseTie8_1.2.2.1

/-- `proseTie8_2` satisfies `StipulationFirstUnbalancedColZeroMajority`. -/
theorem stipulationFirstUnbalancedColZeroMajority_proseTie8_2 :
    StipulationFirstUnbalancedColZeroMajority proseTie8_2 :=
  stipCol_of_col0_strict (by omega) (by rw [proseTie8_2_eq_of]; decide)

/-- Every row of `proseTie8_1` has equal counts of $0$'s and $1$'s. -/
theorem proseTie8_1_row_balanced :
    ∀ i : Fin 4,
      #(Finset.univ.filter fun j : Fin 8 ↦ proseTie8_1 i j = 0) =
        #(Finset.univ.filter fun j : Fin 8 ↦ proseTie8_1 i j = 1) := by
  decide

/-- Every row of `proseTie8_2` has equal counts of $0$'s and $1$'s. -/
theorem proseTie8_2_row_balanced :
    ∀ i : Fin 4,
      #(Finset.univ.filter fun j : Fin 8 ↦ proseTie8_2 i j = 0) =
        #(Finset.univ.filter fun j : Fin 8 ↦ proseTie8_2 i j = 1) := by
  rw [proseTie8_2_eq_of]; decide

/-- `proseTie8_2` fails `IsCanonicalGraham4`, separating the literal prose stipulations (which
both `proseTie8_1` and `proseTie8_2` satisfy) from the canonical $15$-state automaton condition. -/
theorem not_isCanonicalGraham4_proseTie8_2 : ¬ IsCanonicalGraham4 proseTie8_2 := fun h ↦ by
  have h03 : ∀ j : Fin 8, 2 * (j : ℕ) < 8 → proseTie8_2 0 j = 0 ∧ proseTie8_2 3 j = 0 := by
    rw [proseTie8_2_eq_of]; decide
  have htie := h.2.2.2 h03 1 fun j' hj' ↦ by
    have : j' = 0 := Fin.ext (by dsimp at hj'; omega)
    subst this; simp
  simp at htie

/-- Valid accepting $4 \times 12$ walk in the `fsm-small.pdf` component exercising every state
$\{10, 11, 12, 13, 14\}$. -/
@[expose] def walk12FsmSmall : Fin 6 → Fin 15 := ![11, 10, 12, 13, 14, 14]

/-- Definitional unfolding of `walk12FsmSmall`. -/
lemma walk12FsmSmall_def : walk12FsmSmall = ![11, 10, 12, 13, 14, 14] := rfl

/-- Evaluation of `walk12FsmSmall`. -/
@[simp, grind =] lemma walk12FsmSmall_apply (t : Fin 6) :
    walk12FsmSmall t = ![11, 10, 12, 13, 14, 14] t := rfl

/-- `walk12FsmSmall` is a valid accepting walk of width $12$ in the $15$-state automaton. -/
theorem isValidWalk15_walk12FsmSmall : IsValidWalk15 11 walk12FsmSmall := by
  refine ⟨by simp, fun t ↦ by fin_cases t <;> decide, ?_⟩
  have hev : Even (11 + 1) := ⟨6, rfl⟩; simp [hev]

/-- The $4 \times 12$ matrix reconstructed from `walk12FsmSmall` satisfies `IsCanonicalGraham4`. -/
theorem isCanonicalGraham4_matrixOfWalk15_walk12FsmSmall :
    IsCanonicalGraham4 (matrixOfWalk15 11 walk12FsmSmall) :=
  isCanonicalGraham4_matrixOfWalk15 isValidWalk15_walk12FsmSmall

/-- `walk12FsmSmall` visits every state in the `fsm-small.pdf` component
$\{10, 11, 12, 13, 14\}$. -/
theorem walk12FsmSmall_hits_all_fsmSmall_states :
    ∀ s : Fin 15, 10 ≤ (s : ℕ) → ∃ t : Fin 6, walk12FsmSmall t = s := by
  decide

end BenchmarkAndProseWitnesses

end Papers.arxiv_2510_16153
