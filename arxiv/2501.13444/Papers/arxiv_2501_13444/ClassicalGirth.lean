module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Komoto, Kenta Kasai, "Explicit
   Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and
   Girth 12", arXiv:2501.13444 (v2), https://arxiv.org/abs/2501.13444v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13444.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Girth-12 Classical QC-LDPC Matrices and Tanner-Graph Cycle Characterization

This module formalizes the permutation-composition characterization of cycles in QC-LDPC Tanner
graphs, structural length divisibility for column-weight-2 permutation-block matrices, the sharp
signed power-of-two difference arithmetic for the Komoto–Kasai shift families, and the girth-12
proofs for the classical `(2, m, P)` and `(2, 2m, P)` constructions from Daiki Komoto and Kenta
Kasai, *Explicit Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column
Weight 2 and Girth 12* (`arXiv:2501.13444v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13444.exists_realizesSimpleTannerCycle_of_isCycle`,
  `Papers.arxiv_2501_13444.exists_isCycle_of_realizesSimpleTannerCycle`,
  `Papers.arxiv_2501_13444.exists_isCycle_length_eq_two_mul_iff`,
  `Papers.arxiv_2501_13444.myung_yang_park_closedWalk_iff`,
  `Papers.arxiv_2501_13444.not_isCycle_of_blockWalkPerm_eq_self`,
  `Papers.arxiv_2501_13444.no_cycle_two_mul_of_forall_blockWalkPerm_ne`:
  equivalence between simple cycles of length `2 * n` in `(qcMatrix R F_arr).tannerGraph` and
  closed non-backtracking block routes realized by fixed points of `blockWalkPerm`, closed-walk
  equivalence, and failure of simplicity from distinct `(j_i, l_i)` alone.
* `Papers.arxiv_2501_13444.length_dvd_four_of_isCycle_fin_two`,
  `Papers.arxiv_2501_13444.twelve_le_egirth_of_no_four_eight_cycle`,
  `Papers.arxiv_2501_13444.girth_eq_twelve_of_no_four_eight_of_exists_twelve`:
  divisibility of cycle lengths by `4` in column-weight-2 permutation-block Tanner graphs and
  girth-12 criteria.
* `Papers.arxiv_2501_13444.cpmStepShift`, `Papers.arxiv_2501_13444.cpmWalkShift`,
  `Papers.arxiv_2501_13444.cpmWalkShift_length_two`,
  `Papers.arxiv_2501_13444.cpmWalkShift_length_four`:
  shift reduction for `blockWalkPerm` on circulant permutation matrix arrays.
* `Papers.arxiv_2501_13444.halfDiff`, `Papers.arxiv_2501_13444.halfDiff_add_eq_iff`,
  `Papers.arxiv_2501_13444.fullDiff`, `Papers.arxiv_2501_13444.fullDiff_bounds`,
  `Papers.arxiv_2501_13444.fullDiff_add_eq_iff`:
  signed power-of-two difference bounds and pair-sum injectivity on `Fin m` and `Fin m ⊕ Fin m`.
* `Papers.arxiv_2501_13444.no_four_cycle_classicalHalfMatrix`,
  `Papers.arxiv_2501_13444.no_eight_cycle_classicalHalfMatrix`,
  `Papers.arxiv_2501_13444.classicalHalfMatrix_girth_eq_twelve`,
  `Papers.arxiv_2501_13444.classicalFullMatrix_girth_eq_twelve`,
  `Papers.arxiv_2501_13444.classicalFullMatrix_even_girth_eq_twelve`:
  absence of 4-cycles and 8-cycles and exact girth `12` for `classicalHalfMatrix` and
  `classicalFullMatrix` (`L ≥ 6` even).

## Source correspondence

* `appendix.tex:24-33`:
  `exists_realizesSimpleTannerCycle_of_isCycle`, `exists_isCycle_of_realizesSimpleTannerCycle`,
  `exists_isCycle_length_eq_two_mul_iff`, `myung_yang_park_closedWalk_iff`,
  `not_isCycle_of_blockWalkPerm_eq_self`, `no_cycle_two_mul_of_forall_blockWalkPerm_ne`.
* `appendix.tex:72-106`:
  `no_four_cycle_classicalHalfMatrix`.
* `appendix.tex:108-134`:
  `no_eight_cycle_classicalHalfMatrix`.
* `appendix.tex:61-64, 67-70`:
  `classicalHalfMatrix_egirth_eq_twelve`, `classicalHalfMatrix_girth_eq_twelve`.
* `IEEE-conference-template-062824.tex:752-756` and `appendix.tex:136-141`:
  `classicalFullMatrix_egirth_eq_twelve`, `classicalFullMatrix_girth_eq_twelve`,
  `classicalFullMatrix_even_girth_eq_twelve`.
-/

public section

namespace Papers.arxiv_2501_13444

open Finset Matrix SimpleGraph

/-! ### 1. Tanner Graph Cycles and Block Sequences -/

section CycleRepresentation

variable {P : ℕ} {ρ κ R : Type*}

private def zipTraces {α β : Type*} : List α → List β → List (α ⊕ β)
  | a :: as, b :: bs => .inl a :: .inr b :: zipTraces as bs
  | _, _ => []

private theorem mem_zipTraces_inl {α β : Type*} {a : α} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (Sum.inl a ∈ zipTraces xs ys ↔ a ∈ xs)
  | [], [], _ => by simp [zipTraces]
  | _ :: _, _ :: _, h => by simp [zipTraces, mem_zipTraces_inl (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem mem_zipTraces_inr {α β : Type*} {b : β} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (Sum.inr b ∈ zipTraces xs ys ↔ b ∈ ys)
  | [], [], _ => by simp [zipTraces]
  | _ :: _, _ :: _, h => by simp [zipTraces, mem_zipTraces_inr (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem nodup_zipTraces {α β : Type*} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      ((zipTraces xs ys).Nodup ↔ xs.Nodup ∧ ys.Nodup)
  | [], [], _ => by simp [zipTraces]
  | _ :: _, _ :: _, h => by
    have h' := by simpa using h
    simp only [zipTraces, List.nodup_cons, List.mem_cons, reduceCtorEq, false_or,
      mem_zipTraces_inl h', mem_zipTraces_inr h', nodup_zipTraces h']
    tauto
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem blockWalkTrace_getElem (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (x₀ : ZMod P)
    (steps : List (BlockStep ρ κ)) (i : ℕ) (hi : i < steps.length) :
    ∃ x : ZMod P,
      (blockWalkTrace F_arr x₀ steps)[i]'(by simp [hi]) = (steps[i].colIn, x) ∧
      (blockWalkCheckTrace F_arr x₀ steps)[i]'(by simp [hi]) =
        (steps[i].row, F_arr steps[i].row steps[i].colIn x) ∧
      (∀ hi1 : i + 1 < steps.length,
        (blockWalkTrace F_arr x₀ steps)[i + 1]'(by simp [hi1]) =
          (steps[i + 1].colIn, steps[i].toPerm F_arr x) ∧
        (blockWalkCheckTrace F_arr x₀ steps)[i + 1]'(by simp [hi1]) =
          (steps[i + 1].row,
            F_arr steps[i + 1].row steps[i + 1].colIn (steps[i].toPerm F_arr x))) ∧
      (i + 1 = steps.length → steps[i].toPerm F_arr x = blockWalkPerm F_arr steps x₀) := by
  induction steps generalizing x₀ i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      refine ⟨x₀, by simp, by simp, ?_, fun hlen ↦ ?_⟩
      · intro hi1; cases rest with | nil => simp at hi1 | cons _ _ => simp
      · cases rest with | nil => simp | cons _ _ => simp at hlen
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := ih (s.toPerm F_arr x₀) k hi
      refine ⟨x, by simpa using hx1, by simpa using hx2, ?_, ?_⟩
      · intro hi1; simpa using hx3 (by simpa using hi1)
      · intro hlen; simpa using hx4 (by simpa using hlen)

private theorem isValidBlockCycle_of_chain_nodup (F_arr : ρ → κ → Equiv.Perm (ZMod P))
    (steps : List (BlockStep ρ κ)) (x₀ : ZMod P) (hlen : 2 ≤ steps.length)
    (hchain : ∀ i (hi : i + 1 < steps.length),
      (steps[i]'((Nat.lt_succ_self i).trans hi)).colOut = (steps[i + 1]'hi).colIn)
    (hlast : ∀ hne : steps ≠ [], (steps.getLast hne).colOut = (steps.head hne).colIn)
    (hperm : blockWalkPerm F_arr steps x₀ = x₀)
    (htrace : (blockWalkTrace F_arr x₀ steps).Nodup)
    (hctrace : (blockWalkCheckTrace F_arr x₀ steps).Nodup) :
    IsValidBlockCycle steps := by
  rw [isValidBlockCycle_iff]
  have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0 : 0 < steps.length := by omega
  have htr0 : (blockWalkTrace F_arr x₀ steps)[0]'(by simp [h0]) =
      ((steps[0]'h0).colIn, x₀) := by cases steps with | nil => contradiction | cons _ _ => simp
  have hctr0 : (blockWalkCheckTrace F_arr x₀ steps)[0]'(by simp [h0]) =
      ((steps[0]'h0).row, F_arr (steps[0]'h0).row (steps[0]'h0).colIn x₀) := by
    cases steps with | nil => contradiction | cons _ _ => simp
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro s hs hcol
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨x, hx_tr, _, hx_next, hx_end⟩ := blockWalkTrace_getElem F_arr x₀ steps i hi
    have hperm_eq : steps[i].toPerm F_arr x = x := by simp [BlockStep.toPerm_apply, hcol]
    by_cases hi1 : i + 1 < steps.length
    · have htr1 := (hx_next hi1).1
      rw [← hchain i hi1, ← hcol, hperm_eq, ← hx_tr] at htr1
      have hidx : (⟨i + 1, by simp [hi1]⟩ : Fin (blockWalkTrace F_arr x₀ steps).length) =
          ⟨i, by simp [hi]⟩ := (List.nodup_iff_injective_getElem.mp htrace) htr1
      simp only [Fin.mk.injEq] at hidx; omega
    · have hx_eq : x = x₀ := by have := hx_end (by omega); rwa [hperm_eq, hperm] at this
      have hlast_col : steps[i].colOut = (steps[0]'h0).colIn := by
        have hgl := hlast hne
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hgl
        have hi_last : i = steps.length - 1 := by omega
        subst hi_last; exact hgl
      have h_eq : (blockWalkTrace F_arr x₀ steps)[i]'(by simp [hi]) =
          (blockWalkTrace F_arr x₀ steps)[0]'(by simp [h0]) := by
        rw [hx_tr, htr0, hx_eq, hcol, hlast_col]
      have hidx : (⟨i, by simp [hi]⟩ : Fin (blockWalkTrace F_arr x₀ steps).length) =
          ⟨0, by simp [h0]⟩ := (List.nodup_iff_injective_getElem.mp htrace) h_eq
      simp only [Fin.mk.injEq] at hidx; omega
  · intro i hi
    refine ⟨hchain i hi, fun hrow ↦ ?_⟩
    obtain ⟨x, _, hc_tr, hc_next, _⟩ := blockWalkTrace_getElem F_arr x₀ steps i
      ((Nat.lt_succ_self i).trans hi)
    have h_eq_row : F_arr steps[i + 1].row steps[i + 1].colIn (steps[i].toPerm F_arr x) =
        F_arr steps[i].row steps[i].colIn x := by
      rw [← hrow, ← hchain i hi, BlockStep.toPerm_apply, Equiv.apply_symm_apply]
    have hci1 : (blockWalkCheckTrace F_arr x₀ steps)[i + 1]'(by simp [hi]) =
        (blockWalkCheckTrace F_arr x₀ steps)[i]'(by simp [(Nat.lt_succ_self i).trans hi]) := by
      rw [(hc_next hi).2, h_eq_row, ← hrow, ← hc_tr]
    have hidx : (⟨i + 1, by simp [hi]⟩ : Fin (blockWalkCheckTrace F_arr x₀ steps).length) =
        ⟨i, by simp [(Nat.lt_succ_self i).trans hi]⟩ :=
      (List.nodup_iff_injective_getElem.mp hctrace) hci1
    simp only [Fin.mk.injEq] at hidx; omega
  · intro hne'
    refine ⟨hlast hne', fun hrow ↦ ?_⟩
    let ilast := steps.length - 1
    have hilast : ilast < steps.length := by omega
    obtain ⟨x, _, hclast, _, hx_end⟩ := blockWalkTrace_getElem F_arr x₀ steps ilast hilast
    have hx_perm : steps[ilast].toPerm F_arr x = x₀ := by rw [hx_end (by omega), hperm]
    have hrow' : steps[ilast].row = (steps[0]'h0).row := by
      rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hrow
    have hcol' : steps[ilast].colOut = (steps[0]'h0).colIn := by
      have := hlast hne'; rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at this
    have hy : F_arr steps[ilast].row steps[ilast].colIn x =
        F_arr (steps[0]'h0).row (steps[0]'h0).colIn x₀ := by
      rw [← hx_perm, BlockStep.toPerm_apply, hrow', hcol', Equiv.apply_symm_apply]
    have hclast_eq : (blockWalkCheckTrace F_arr x₀ steps)[ilast]'(by simp [hilast]) =
        (blockWalkCheckTrace F_arr x₀ steps)[0]'(by simp [h0]) := by
      rw [hclast, hctr0]; exact Prod.ext hrow' hy
    have hidx : (⟨ilast, by simp [hilast]⟩ : Fin (blockWalkCheckTrace F_arr x₀ steps).length) =
        ⟨0, by simp [h0]⟩ := (List.nodup_iff_injective_getElem.mp hctrace) hclast_eq
    simp only [Fin.mk.injEq, ilast] at hidx; omega

private theorem dropLast_cons_cons_of_ne_nil {α : Type*} (a b : α) {L : List α} (hL : L ≠ []) :
    (a :: b :: L).dropLast = a :: b :: L.dropLast := by
  cases L with | nil => contradiction | cons _ _ => simp

private theorem extract_steps_of_walk_inl [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    ∀ n : ℕ, ∀ (v₁ v₂ : κ × ZMod P) (w : (qcMatrix R F_arr).tannerGraph.Walk (.inl v₁) (.inl v₂)),
      w.length = n →
      ∃ steps : List (BlockStep ρ κ),
        2 * steps.length = w.length ∧ v₂.2 = blockWalkPerm F_arr steps v₁.2 ∧
        ((steps = [] ∧ v₁ = v₂) ∨
          ∃ hne : steps ≠ [], (steps.head hne).colIn = v₁.1 ∧
            (steps.getLast hne).colOut = v₂.1) ∧
        (∀ i (hi : i + 1 < steps.length),
          (steps[i]'((Nat.lt_succ_self i).trans hi)).colOut = (steps[i + 1]'hi).colIn) ∧
        w.support.dropLast =
          zipTraces (blockWalkTrace F_arr v₁.2 steps) (blockWalkCheckTrace F_arr v₁.2 steps) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v₁ v₂ w hlen
    cases w with
    | nil => exact ⟨[], by simp, by simp, Or.inl ⟨rfl, rfl⟩, fun _ hi ↦ by simp at hi,
        by simp [zipTraces]⟩
    | @cons _ u_mid _ h₁ w₁ =>
      cases u_mid with
      | inl v_mid => exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ v₁ v_mid).mp h₁)
      | inr c_mid =>
        cases w₁ with
        | @cons _ u_next _ h₂ w₂ =>
          cases u_next with
          | inr c_next => exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ c_mid c_next).mp h₂)
          | inl v_next =>
            have hc1 : c_mid.2 = F_arr c_mid.1 v₁.1 v₁.2 :=
              (qcMatrix_tannerGraph_adj_inl_inr F_arr v₁ c_mid).mp h₁
            have hc2 : c_mid.2 = F_arr c_mid.1 v_next.1 v_next.2 :=
              (qcMatrix_tannerGraph_adj_inr_inl F_arr c_mid v_next).mp h₂
            let s : BlockStep ρ κ := ⟨v₁.1, c_mid.1, v_next.1⟩
            have hv_next : v_next.2 = s.toPerm F_arr v₁.2 := by
              rw [BlockStep.toPerm_apply]
              apply (F_arr c_mid.1 v_next.1).injective
              rw [Equiv.apply_symm_apply, ← hc2, hc1]
            have hlt : w₂.length < n := by rw [← hlen]; simp [Walk.length_cons]
            obtain ⟨rest, hlen_r, hperm_r, hhead_r, hchain_r, hsupp_r⟩ :=
              ih w₂.length hlt v_next v₂ w₂ rfl
            refine ⟨s :: rest, ?_, ?_, Or.inr ⟨List.cons_ne_nil _ _, rfl, ?_⟩, ?_, ?_⟩
            · simp only [List.length_cons, Walk.length_cons] at hlen_r ⊢; omega
            · simpa [blockWalkPerm_cons, ← hv_next] using hperm_r
            · rcases hhead_r with ⟨rfl, rfl⟩ | ⟨hne_r, _, hlast_r⟩
              · simp [s]
              · simpa [List.getLast_cons hne_r] using hlast_r
            · intro i hi
              cases i with
              | zero =>
                rcases hhead_r with ⟨rfl, _⟩ | ⟨hne_r, hhead_col, _⟩
                · simp at hi
                · cases rest with
                  | nil => contradiction
                  | cons _ _ => simpa [s] using hhead_col.symm
              | succ k => exact hchain_r k (by simpa using hi)
            · have hsupp_w : (Walk.cons h₁ (Walk.cons h₂ w₂)).support.dropLast =
                  .inl v₁ :: .inr c_mid :: w₂.support.dropLast := by
                rw [Walk.support_cons, Walk.support_cons]
                exact dropLast_cons_cons_of_ne_nil (.inl v₁) (.inr c_mid) w₂.support_ne_nil
              have hc_pair : c_mid = (s.row, F_arr s.row s.colIn v₁.2) := Prod.ext rfl hc1
              have hv_pair : v₁ = (s.colIn, v₁.2) := Prod.ext rfl rfl
              rw [hsupp_w, blockWalkTrace_cons, blockWalkCheckTrace_cons, zipTraces,
                ← hv_pair, ← hc_pair, ← hv_next, hsupp_r]

private def IsBlockChain : κ → κ → List (BlockStep ρ κ) → Prop
  | l₁, l₂, [] => l₁ = l₂
  | l₁, l₂, s :: rest => s.colIn = l₁ ∧ IsBlockChain s.colOut l₂ rest

private theorem isBlockChain_of_chain :
    ∀ (steps : List (BlockStep ρ κ)) (l₁ l₂ : κ),
      (∀ i (hi : i + 1 < steps.length),
        (steps[i]'((Nat.lt_succ_self i).trans hi)).colOut = (steps[i + 1]'hi).colIn) →
      (hne : steps ≠ []) → (steps.head hne).colIn = l₁ → (steps.getLast hne).colOut = l₂ →
      IsBlockChain l₁ l₂ steps
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [_], _, _, _, _, hhead, hlast => ⟨by simpa using hhead, by simpa [IsBlockChain] using hlast⟩
  | s₁ :: s₂ :: rest, _, l₂, hchain, _, hhead, hlast =>
    ⟨by simpa using hhead, isBlockChain_of_chain (s₂ :: rest) s₁.colOut l₂
      (fun i hi ↦ hchain (i + 1) (by simpa using hi)) (List.cons_ne_nil _ _)
      (by simpa using (hchain 0 (by simp)).symm) (by simpa using hlast)⟩

private def walkOfChain {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    ∀ (steps : List (BlockStep ρ κ)) (l₁ l₂ : κ) (x₀ : ZMod P),
      IsBlockChain l₁ l₂ steps →
      (qcMatrix R F_arr).tannerGraph.Walk (.inl (l₁, x₀))
        (.inl (l₂, blockWalkPerm F_arr steps x₀))
  | [], l₁, l₂, x₀, h =>
    (Walk.nil : (qcMatrix R F_arr).tannerGraph.Walk (.inl (l₁, x₀)) (.inl (l₁, x₀))).copy rfl
      (by simp [show l₁ = l₂ from h])
  | s :: rest, l₁, l₂, x₀, ⟨hs, hrest⟩ =>
    have h1 : (qcMatrix R F_arr).tannerGraph.Adj
        (.inl (l₁, x₀)) (.inr (s.row, F_arr s.row s.colIn x₀)) :=
      (qcMatrix_tannerGraph_adj_inl_inr F_arr _ _).mpr (by rw [hs])
    have h2 : (qcMatrix R F_arr).tannerGraph.Adj
        (.inr (s.row, F_arr s.row s.colIn x₀)) (.inl (s.colOut, s.toPerm F_arr x₀)) :=
      (qcMatrix_tannerGraph_adj_inr_inl F_arr _ _).mpr (by simp [BlockStep.toPerm_apply])
    (Walk.cons h1 (Walk.cons h2
      (walkOfChain F_arr rest s.colOut l₂ (s.toPerm F_arr x₀) hrest))).copy rfl (by simp)

private theorem walkOfChain_length {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    ∀ (steps : List (BlockStep ρ κ)) (l₁ l₂ : κ) (x₀ : ZMod P)
      (hc : IsBlockChain l₁ l₂ steps),
      (walkOfChain (R := R) F_arr steps l₁ l₂ x₀ hc).length = 2 * steps.length
  | [], _, _, _, _ => by simp [walkOfChain]
  | s :: rest, l₁, l₂, x₀, ⟨hs, hrest⟩ => by
    have ih := walkOfChain_length (R := R) F_arr rest s.colOut l₂ (s.toPerm F_arr x₀) hrest
    simp only [walkOfChain, Walk.length_copy, Walk.length_cons, ih, List.length_cons]
    omega

private theorem walkOfChain_support_dropLast {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) :
    ∀ (steps : List (BlockStep ρ κ)) (l₁ l₂ : κ) (x₀ : ZMod P)
      (hc : IsBlockChain l₁ l₂ steps),
      (walkOfChain (R := R) F_arr steps l₁ l₂ x₀ hc).support.dropLast =
        zipTraces (blockWalkTrace F_arr x₀ steps) (blockWalkCheckTrace F_arr x₀ steps)
  | [], _, _, _, _ => by simp [walkOfChain, zipTraces]
  | s :: rest, l₁, l₂, x₀, ⟨hs, hrest⟩ => by
    have ih :=
      walkOfChain_support_dropLast (R := R) F_arr rest s.colOut l₂ (s.toPerm F_arr x₀) hrest
    simp only [walkOfChain, Walk.support_copy, Walk.support_cons]
    rw [dropLast_cons_cons_of_ne_nil _ _ (Walk.support_ne_nil _), ih]
    simp [zipTraces, hs]

/-- Every simple cycle `w` in `(qcMatrix R F_arr).tannerGraph` has even length `2 * n` (`2 ≤ n`)
and yields a block step sequence `steps` of length `n` together with a starting coordinate
`x₀ : ZMod P` realizing `w`. -/
theorem exists_realizesSimpleTannerCycle_of_isCycle [Zero R] [One R] [NeZero (1 : R)]
    {F_arr : ρ → κ → Equiv.Perm (ZMod P)} {u : (κ × ZMod P) ⊕ (ρ × ZMod P)}
    {w : (qcMatrix R F_arr).tannerGraph.Walk u u} (hw : w.IsCycle) :
    ∃ (steps : List (BlockStep ρ κ)) (x₀ : ZMod P),
      2 * steps.length = w.length ∧ RealizesSimpleTannerCycle F_arr steps x₀ := by
  classical
  have hcyc : ∀ {v₀ : κ × ZMod P} (w₀ : (qcMatrix R F_arr).tannerGraph.Walk (.inl v₀) (.inl v₀)),
      w₀.IsCycle → ∃ (steps : List (BlockStep ρ κ)) (x₀ : ZMod P),
        2 * steps.length = w₀.length ∧ RealizesSimpleTannerCycle F_arr steps x₀ := by
    intro v₀ w₀ hw₀
    obtain ⟨steps, hlen, hperm, hhead, hchain, hsupp⟩ :=
      extract_steps_of_walk_inl F_arr w₀.length v₀ v₀ w₀ rfl
    have h2 : 2 ≤ steps.length := by have := hw₀.three_le_length; omega
    have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_col : (steps.getLast hne).colOut = (steps.head hne).colIn := by
      rcases hhead with ⟨rfl, _⟩ | ⟨_, h1, h2'⟩
      · simp at h2
      · rw [h1, h2']
    have hnodup_supp := hw₀.nodup_dropLast_support
    rw [hsupp, nodup_zipTraces (by simp)] at hnodup_supp
    have hvalid := isValidBlockCycle_of_chain_nodup F_arr steps v₀.2 h2 hchain
      (fun _ ↦ hlast_col) hperm.symm hnodup_supp.1 hnodup_supp.2
    refine ⟨steps, v₀.2, hlen, ?_⟩
    rw [realizesSimpleTannerCycle_iff]
    exact ⟨hvalid, hperm.symm, hnodup_supp.1, hnodup_supp.2⟩
  cases u with
  | inl _ => exact hcyc w hw
  | inr c₀ =>
    cases w with
    | nil => exact absurd hw SimpleGraph.Walk.not_isCycle_nil
    | @cons _ u₁ _ h₁ w₁ =>
      cases u₁ with
      | inr c₁ => exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ c₀ c₁).mp h₁)
      | inl v₀ =>
        have hmem : Sum.inl v₀ ∈ (Walk.cons h₁ w₁).support := by simp
        obtain ⟨steps, x₀, hlen_r, hreal⟩ := hcyc _ ((Walk.isCycle_rotate hmem).mpr hw)
        exact ⟨steps, x₀, by simpa [Walk.length_rotate] using hlen_r, hreal⟩

/-- Conversely, every realization `RealizesSimpleTannerCycle F_arr steps x₀` constructs a simple
cycle of length `2 * steps.length` in `(qcMatrix R F_arr).tannerGraph`. -/
theorem exists_isCycle_of_realizesSimpleTannerCycle {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {F_arr : ρ → κ → Equiv.Perm (ZMod P)} {steps : List (BlockStep ρ κ)} {x₀ : ZMod P}
    (hreal : RealizesSimpleTannerCycle F_arr steps x₀) :
    ∃ (u : (κ × ZMod P) ⊕ (ρ × ZMod P)) (w : (qcMatrix R F_arr).tannerGraph.Walk u u),
      w.IsCycle ∧ w.length = 2 * steps.length := by
  rw [realizesSimpleTannerCycle_iff] at hreal
  rcases hreal with ⟨hvalid, hperm, htrace, hctrace⟩
  rw [isValidBlockCycle_iff] at hvalid
  rcases hvalid with ⟨hlen, _, hchain, hlast⟩
  have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
  let l₀ : κ := (steps.head hne).colIn
  have hc : IsBlockChain l₀ l₀ steps :=
    isBlockChain_of_chain steps l₀ l₀ (fun i hi ↦ (hchain i hi).1) hne rfl (hlast hne).1
  let w0 := walkOfChain (R := R) F_arr steps l₀ l₀ x₀ hc
  let w : (qcMatrix R F_arr).tannerGraph.Walk (.inl (l₀, x₀)) (.inl (l₀, x₀)) :=
    w0.copy rfl (by simp [hperm])
  have hw_len : w.length = 2 * steps.length := by simp [w, w0, walkOfChain_length]
  have hw_supp : w.support.dropLast =
      zipTraces (blockWalkTrace F_arr x₀ steps) (blockWalkCheckTrace F_arr x₀ steps) := by
    simpa [w, w0] using walkOfChain_support_dropLast (R := R) F_arr steps l₀ l₀ x₀ hc
  have hnodup_drop : w.dropLast.support.Nodup := by
    rw [Walk.support_dropLast (Walk.not_nil_iff_lt_length.mpr (by omega)), hw_supp,
      nodup_zipTraces (by simp)]
    exact ⟨htrace, hctrace⟩
  exact ⟨.inl (l₀, x₀), w,
    Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨Walk.IsPath.mk' hnodup_drop, by omega⟩,
    hw_len⟩

/-- Existence of a simple cycle of length `2 * n` in `(qcMatrix R F_arr).tannerGraph` is
equivalent to existence of a block sequence of length `n` and lift coordinate `x₀ : ZMod P`
satisfying `RealizesSimpleTannerCycle F_arr steps x₀`. -/
theorem exists_isCycle_length_eq_two_mul_iff [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (n : ℕ) :
    (∃ (u : (κ × ZMod P) ⊕ (ρ × ZMod P)) (w : (qcMatrix R F_arr).tannerGraph.Walk u u),
        w.IsCycle ∧ w.length = 2 * n) ↔
      ∃ (steps : List (BlockStep ρ κ)) (x₀ : ZMod P),
        steps.length = n ∧ RealizesSimpleTannerCycle F_arr steps x₀ := by
  constructor
  · rintro ⟨u, w, hw, hlen⟩
    obtain ⟨steps, x₀, hlen', hreal⟩ := exists_realizesSimpleTannerCycle_of_isCycle hw
    exact ⟨steps, x₀, by omega, hreal⟩
  · rintro ⟨steps, x₀, rfl, hreal⟩
    exact exists_isCycle_of_realizesSimpleTannerCycle hreal

private theorem zip_filterInl {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) :
    (zipTraces xs ys).filterMap Sum.getLeft? = xs := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := by simpa using h
      simp only [zipTraces, List.filterMap_cons, Sum.getLeft?_inl, Sum.getLeft?_inr]
      exact congrArg (a :: ·) (ih hlen)

private theorem zip_filterInr {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) :
    (zipTraces xs ys).filterMap Sum.getRight? = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := by simpa using h
      simp only [zipTraces, List.filterMap_cons, Sum.getRight?_inl, Sum.getRight?_inr]
      exact congrArg (b :: ·) (ih hlen)

private theorem blockWalkPerm_eq_of_trace_eq (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (l₀ : κ) :
    ∀ (s₁ s₂ : List (BlockStep ρ κ)) (x : ZMod P),
      (∀ i (hi : i + 1 < s₁.length),
        (s₁[i]'((Nat.lt_succ_self i).trans hi)).colOut = (s₁[i + 1]'hi).colIn) →
      (∀ hne₁ : s₁ ≠ [], (s₁.getLast hne₁).colOut = l₀) →
      (∀ i (hi : i + 1 < s₂.length),
        (s₂[i]'((Nat.lt_succ_self i).trans hi)).colOut = (s₂[i + 1]'hi).colIn) →
      (∀ hne₂ : s₂ ≠ [], (s₂.getLast hne₂).colOut = l₀) →
      blockWalkTrace F_arr x s₁ = blockWalkTrace F_arr x s₂ →
      blockWalkCheckTrace F_arr x s₁ = blockWalkCheckTrace F_arr x s₂ →
      blockWalkPerm F_arr s₁ x = blockWalkPerm F_arr s₂ x
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, ht, _ | _ :: _, [], _, _, _, _, _, ht, _ => by simp at ht
  | a :: as, b :: bs, x, hc1, hl1, hc2, hl2, ht, hc => by
    simp only [blockWalkTrace_cons, List.cons.injEq, Prod.mk.injEq] at ht
    simp only [blockWalkCheckTrace_cons, List.cons.injEq, Prod.mk.injEq] at hc
    have ha_out : a.colOut = b.colOut := by
      cases as with
      | nil => cases bs with
        | nil => exact (hl1 (by simp)).trans (hl2 (by simp)).symm
        | cons _ _ => simp at ht
      | cons _ _ => cases bs with
        | nil => simp at ht
        | cons _ _ =>
          have ht2 := ht.2
          simp only [blockWalkTrace_cons, List.cons.injEq, Prod.mk.injEq] at ht2
          exact (hc1 0 (by simp)).trans (ht2.1.1.trans (hc2 0 (by simp)).symm)
    have hp : a.toPerm F_arr x = b.toPerm F_arr x := by
      rw [BlockStep.toPerm_apply, BlockStep.toPerm_apply, ha_out]; congr 1
      · rw [hc.1.1]
      · exact hc.1.2
    have ih := blockWalkPerm_eq_of_trace_eq F_arr l₀ as bs (a.toPerm F_arr x)
      (fun i hi ↦ hc1 (i + 1) (by simpa using hi))
      (fun h ↦ by simpa [h] using hl1 (by simp))
      (fun i hi ↦ hc2 (i + 1) (by simpa using hi))
      (fun h ↦ by simpa [h] using hl2 (by simp))
      (by simpa [hp] using ht.2) (by simpa [hp] using hc.2)
    simpa [blockWalkPerm_cons, hp] using ih

/-- Unguarded Myung–Yang–Park closed-walk equivalence for a valid block cycle `steps`. -/
theorem myung_yang_park_closedWalk_iff [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (steps : List (BlockStep ρ κ))
    (hvalid : IsValidBlockCycle steps) :
    (∃ x₀ : ZMod P, blockWalkPerm F_arr steps x₀ = x₀) ↔
      ∃ (x₀ : ZMod P) (w : (qcMatrix R F_arr).tannerGraph.Walk
          (.inl ((steps.head (List.ne_nil_of_length_pos (by
            rw [isValidBlockCycle_iff] at hvalid; omega))).colIn, x₀))
          (.inl ((steps.head (List.ne_nil_of_length_pos (by
            rw [isValidBlockCycle_iff] at hvalid; omega))).colIn, x₀))),
        w.length = 2 * steps.length ∧
          w.support.dropLast.filterMap Sum.getLeft? = blockWalkTrace F_arr x₀ steps ∧
          w.support.dropLast.filterMap Sum.getRight? = blockWalkCheckTrace F_arr x₀ steps := by
  rw [isValidBlockCycle_iff] at hvalid
  rcases hvalid with ⟨hlen, _, hchain, hlast⟩
  have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
  let l₀ : κ := (steps.head hne).colIn
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hc : IsBlockChain l₀ l₀ steps :=
      isBlockChain_of_chain steps l₀ l₀ (fun i hi ↦ (hchain i hi).1) hne rfl (hlast hne).1
    let w : (qcMatrix R F_arr).tannerGraph.Walk (.inl (l₀, x₀)) (.inl (l₀, x₀)) :=
      (walkOfChain (R := R) F_arr steps l₀ l₀ x₀ hc).copy rfl (by simp [hx₀])
    have hsupp := walkOfChain_support_dropLast (R := R) F_arr steps l₀ l₀ x₀ hc
    have hlen_eq : (blockWalkTrace F_arr x₀ steps).length =
        (blockWalkCheckTrace F_arr x₀ steps).length := by simp
    refine ⟨x₀, w, by simp [w, walkOfChain_length], ?_, ?_⟩
    · rw [Walk.support_copy, hsupp]; exact zip_filterInl hlen_eq
    · rw [Walk.support_copy, hsupp]; exact zip_filterInr hlen_eq
  · rintro ⟨x₀, w, _, htr, hctr⟩
    obtain ⟨steps', _, hperm', hhead', hchain', hsupp'⟩ :=
      extract_steps_of_walk_inl F_arr w.length (l₀, x₀) (l₀, x₀) w rfl
    dsimp only at hsupp'
    have hlen' : (blockWalkTrace F_arr x₀ steps').length =
        (blockWalkCheckTrace F_arr x₀ steps').length := by simp
    have htr' : blockWalkTrace F_arr x₀ steps' = blockWalkTrace F_arr x₀ steps := by
      have h1 := congrArg (List.filterMap Sum.getLeft?) hsupp'
      rw [htr, zip_filterInl hlen'] at h1
      exact h1.symm
    have hctr' : blockWalkCheckTrace F_arr x₀ steps' = blockWalkCheckTrace F_arr x₀ steps := by
      have h2 := congrArg (List.filterMap Sum.getRight?) hsupp'
      rw [hctr, zip_filterInr hlen'] at h2
      exact h2.symm
    have hlast' : ∀ hne' : steps' ≠ [], (steps'.getLast hne').colOut = l₀ := fun hne' ↦ by
      rcases hhead' with ⟨rfl, _⟩ | ⟨_, _, h⟩
      · exact absurd rfl hne'
      · exact h
    exact ⟨x₀, (blockWalkPerm_eq_of_trace_eq F_arr l₀ steps' steps x₀ hchain' hlast'
      (fun i hi ↦ (hchain i hi).1) (fun _ ↦ (hlast hne).1) htr' hctr').symm.trans hperm'.symm⟩

/-- Counterexample showing distinct block transitions and `blockWalkPerm F_arr steps x₀ = x₀` do
not guarantee `w.IsCycle` / `RealizesSimpleTannerCycle` without lift `Nodup`. -/
theorem not_isCycle_of_blockWalkPerm_eq_self :
    let F_arr : Fin 4 → Fin 4 → Equiv.Perm (ZMod 1) := fun _ _ ↦ Equiv.refl (ZMod 1)
    let steps : List (BlockStep (Fin 4) (Fin 4)) :=
      [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 1⟩, ⟨1, 3, 0⟩]
    IsValidBlockCycle steps ∧
      steps.map (fun s ↦ (s.colIn, s.row)) = [(0, 0), (1, 1), (2, 2), (1, 3)] ∧
      blockWalkPerm F_arr steps 0 = 0 ∧ ¬ RealizesSimpleTannerCycle F_arr steps 0 ∧
      ∃ w : (qcMatrix (ZMod 2) F_arr).tannerGraph.Walk (.inl (0, 0)) (.inl (0, 0)),
        w.length = 8 ∧ w.IsTrail ∧ ¬ w.IsCycle := by
  let F_arr : Fin 4 → Fin 4 → Equiv.Perm (ZMod 1) := fun _ _ ↦ Equiv.refl (ZMod 1)
  let steps : List (BlockStep (Fin 4) (Fin 4)) :=
    [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 1⟩, ⟨1, 3, 0⟩]
  have hvalid : IsValidBlockCycle steps := by
    rw [isValidBlockCycle_iff]
    refine ⟨by simp [steps], fun s hs ↦ by
      rcases (by simpa [steps] using hs : _ ∨ _ ∨ _ ∨ _) with rfl | rfl | rfl | rfl <;> decide,
      ?_, by simp [steps]⟩
    intro i hi
    match i with
    | 0 | 1 | 2 => simp [steps]
    | _ + 3 => simp [steps] at hi; omega
  refine ⟨hvalid, rfl,
    by simp [blockWalkPerm_cons, blockWalkPerm_nil, BlockStep.toPerm_apply],
    fun hreal ↦ ?_, ?_⟩
  · have hnd := (realizesSimpleTannerCycle_iff F_arr steps 0).mp hreal |>.2.2.1
    dsimp only [steps, F_arr] at hnd
    simp [blockWalkTrace_cons, BlockStep.toPerm_apply] at hnd
  · have hadj : ∀ l r : Fin 4,
        (qcMatrix (ZMod 2) F_arr).tannerGraph.Adj (.inl (l, 0)) (.inr (r, 0)) :=
      fun l r ↦ (qcMatrix_tannerGraph_adj_inl_inr F_arr (l, 0) (r, 0)).mpr rfl
    let w : (qcMatrix (ZMod 2) F_arr).tannerGraph.Walk (.inl (0, 0)) (.inl (0, 0)) :=
      Walk.cons (hadj 0 0) (Walk.cons (hadj 1 0).symm (Walk.cons (hadj 1 1)
        (Walk.cons (hadj 2 1).symm (Walk.cons (hadj 2 2) (Walk.cons (hadj 1 2).symm
          (Walk.cons (hadj 1 3) (Walk.cons (hadj 0 3).symm Walk.nil)))))))
    exact ⟨w, rfl, ⟨by simp only [w, Walk.edges_cons, Walk.edges_nil]; decide⟩,
      fun hc ↦ by have hnd := hc.nodup_dropLast_support; simp [w] at hnd⟩

/-- If no valid block cycle `steps` of length `n` has a fixed point for `blockWalkPerm F_arr
steps`, then `(qcMatrix R F_arr).tannerGraph` contains no simple cycle of length `2 * n`. -/
theorem no_cycle_two_mul_of_forall_blockWalkPerm_ne [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : ρ → κ → Equiv.Perm (ZMod P)) (n : ℕ)
    (hno : ∀ steps : List (BlockStep ρ κ), IsValidBlockCycle steps → steps.length = n →
      ∀ x₀ : ZMod P, blockWalkPerm F_arr steps x₀ ≠ x₀)
    {u : (κ × ZMod P) ⊕ (ρ × ZMod P)} {w : (qcMatrix R F_arr).tannerGraph.Walk u u}
    (hw : w.IsCycle) : w.length ≠ 2 * n := by
  intro hlen
  obtain ⟨steps, x₀, hlen', hreal⟩ := exists_realizesSimpleTannerCycle_of_isCycle hw
  rw [realizesSimpleTannerCycle_iff] at hreal; exact hno steps hreal.1 (by omega) x₀ hreal.2.1

end CycleRepresentation

/-! ### 2. Structural Constraints on Column-Weight-2 Block Cycles and CPM Shifts -/

section FinTwoAndCPM

variable {P : ℕ} {κ R : Type*}

private theorem fin_two_alternating_row (steps : List (BlockStep (Fin 2) κ))
    (hvalid : IsValidBlockCycle steps) :
    Even steps.length ∧
      ∀ (r₀ : Fin 2) (h0 : 0 < steps.length), (steps[0]'h0).row = r₀ →
        ∀ i (hi : i < steps.length), (steps[i]'hi).row = if Even i then r₀ else 1 - r₀ := by
  rw [isValidBlockCycle_iff] at hvalid; rcases hvalid with ⟨hlen, _, hchain, hlast⟩
  have h0 : 0 < steps.length := by omega
  have hne : steps ≠ [] := List.ne_nil_of_length_pos h0
  have halt : ∀ (r₀ : Fin 2), (steps[0]'h0).row = r₀ →
      ∀ i (hi : i < steps.length), (steps[i]'hi).row = if Even i then r₀ else 1 - r₀ := by
    intro r₀ hr0 i; induction i with
    | zero => intro _; simpa using hr0
    | succ k ih =>
      intro hk; have hne_row := (hchain k hk).2; have hih := ih (by omega)
      have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      rcases Fin.exists_fin_two.mp ⟨r₀, rfl⟩ with rfl | rfl <;>
        by_cases hk_even : Even k <;>
        rcases Fin.exists_fin_two.mp ⟨(steps[k + 1]'hk).row, rfl⟩ with hnext | hnext <;> simp_all
  refine ⟨?_, fun r₀ _ hr₀ i hi ↦ halt r₀ hr₀ i hi⟩
  have hlast_ne := (hlast hne).2
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hlast_ne
  rw [halt (steps[0]'h0).row rfl (steps.length - 1) (by omega)] at hlast_ne
  by_cases hev : Even (steps.length - 1)
  · simp [hev] at hlast_ne
  · rw [← Nat.sub_add_cancel (by omega : 1 ≤ steps.length)]
    exact (Nat.not_even_iff_odd.mp hev).add_odd odd_one

/-- Every simple cycle in the Tanner graph of a column-weight-2 QC-LDPC matrix (`ρ = Fin 2`) has
length divisible by `4`. In particular, no simple cycles of length `6` or `10` can exist. -/
theorem length_dvd_four_of_isCycle_fin_two [Zero R] [One R] [NeZero (1 : R)]
    {F_arr : Fin 2 → κ → Equiv.Perm (ZMod P)} {u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (qcMatrix R F_arr).tannerGraph.Walk u u} (hw : w.IsCycle) : 4 ∣ w.length := by
  obtain ⟨steps, _, hlen, hreal⟩ := exists_realizesSimpleTannerCycle_of_isCycle hw
  rw [realizesSimpleTannerCycle_iff] at hreal
  rcases (fin_two_alternating_row steps hreal.1).1 with ⟨k, hk⟩; exact ⟨k, by omega⟩

/-- Every simple cycle in `(qcMatrix R F_arr).tannerGraph` (`ρ = Fin 2`) has length at least `4`.
-/
theorem four_le_length_of_isCycle_fin_two [Zero R] [One R] [NeZero (1 : R)]
    {F_arr : Fin 2 → κ → Equiv.Perm (ZMod P)} {u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (qcMatrix R F_arr).tannerGraph.Walk u u} (hw : w.IsCycle) : 4 ≤ w.length :=
  Nat.le_of_dvd (by have := hw.three_le_length; omega) (length_dvd_four_of_isCycle_fin_two hw)

/-- If `(qcMatrix R F_arr).tannerGraph` (`ρ = Fin 2`) contains no simple cycles of length `4` or
`8`, then its extended girth is at least `12`. -/
theorem twelve_le_egirth_of_no_four_eight_cycle [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : Fin 2 → κ → Equiv.Perm (ZMod P))
    (hno4 : ∀ (u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (qcMatrix R F_arr).tannerGraph.Walk u u), w.IsCycle → w.length ≠ 4)
    (hno8 : ∀ (u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (qcMatrix R F_arr).tannerGraph.Walk u u), w.IsCycle → w.length ≠ 8) :
    (12 : ℕ∞) ≤ (qcMatrix R F_arr).tannerGraph.egirth := by
  rw [SimpleGraph.le_egirth]; intro u w hw
  rcases length_dvd_four_of_isCycle_fin_two hw with ⟨k, hk⟩
  have hpos : 0 < w.length := by have := hw.three_le_length; omega
  have h4 := hno4 u w hw; have h8 := hno8 u w hw
  exact_mod_cast (by omega : 12 ≤ w.length)

/-- If `(qcMatrix R F_arr).tannerGraph` (`ρ = Fin 2`) has no simple cycles of length `4` or
`8` and admits a simple cycle of length `12`, then both its extended girth and girth equal `12`.
-/
theorem girth_eq_twelve_of_no_four_eight_of_exists_twelve [Zero R] [One R] [NeZero (1 : R)]
    (F_arr : Fin 2 → κ → Equiv.Perm (ZMod P))
    (hno4 : ∀ (u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (qcMatrix R F_arr).tannerGraph.Walk u u), w.IsCycle → w.length ≠ 4)
    (hno8 : ∀ (u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (qcMatrix R F_arr).tannerGraph.Walk u u), w.IsCycle → w.length ≠ 8)
    (hex12 : ∃ (u : (κ × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (qcMatrix R F_arr).tannerGraph.Walk u u), w.IsCycle ∧ w.length = 12) :
    (qcMatrix R F_arr).tannerGraph.egirth = 12 ∧ (qcMatrix R F_arr).tannerGraph.girth = 12 := by
  rcases hex12 with ⟨u, w, hw, hlen⟩
  have heg : (qcMatrix R F_arr).tannerGraph.egirth = 12 :=
    le_antisymm (by simpa [hlen] using hw.egirth_le_length)
      (twelve_le_egirth_of_no_four_eight_cycle F_arr hno4 hno8)
  exact ⟨heg, by simp [SimpleGraph.girth, heg]⟩

/-- Single-step shift `b s.row s.colIn - b s.row s.colOut` on `ZMod P` for a CPM shift array
`b : ρ → κ → ZMod P`. -/
def cpmStepShift {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) (s : BlockStep ρ κ) : ZMod P :=
  b s.row s.colIn - b s.row s.colOut

theorem cpmStepShift_def {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) (s : BlockStep ρ κ) :
    cpmStepShift b s = b s.row s.colIn - b s.row s.colOut := by rfl

@[simp, grind =]
theorem cpmStepShift_apply {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) (s : BlockStep ρ κ) :
    cpmStepShift b s = b s.row s.colIn - b s.row s.colOut := by rfl

/-- Total shift accumulated along a block sequence `steps` for a CPM shift array `b`. -/
def cpmWalkShift {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) (steps : List (BlockStep ρ κ)) :
    ZMod P :=
  (steps.map (cpmStepShift b)).sum

theorem cpmWalkShift_def {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P)
    (steps : List (BlockStep ρ κ)) : cpmWalkShift b steps = (steps.map (cpmStepShift b)).sum := by
  rfl

@[simp, grind =]
theorem cpmWalkShift_nil {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) :
    cpmWalkShift b ([] : List (BlockStep ρ κ)) = 0 := by simp [cpmWalkShift]

@[simp, grind =]
theorem cpmWalkShift_cons {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P) (s : BlockStep ρ κ)
    (rest : List (BlockStep ρ κ)) :
    cpmWalkShift b (s :: rest) = cpmStepShift b s + cpmWalkShift b rest := by simp [cpmWalkShift]

/-- For a CPM array `F_arr j l = cpmPerm (b j l)`, `blockWalkPerm F_arr steps` equals the single
circulant shift `cpmPerm (cpmWalkShift b steps)`. -/
theorem blockWalkPerm_cpmPerm {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P)
    (steps : List (BlockStep ρ κ)) :
    blockWalkPerm (fun j l ↦ cpmPerm (b j l)) steps = cpmPerm (cpmWalkShift b steps) := by
  induction steps with
  | nil => ext x; simp
  | cons s rest ih =>
    ext x; simp only [blockWalkPerm_cons, Equiv.trans_apply, BlockStep.toPerm_apply, cpmPerm_symm,
      cpmPerm_apply, ih, cpmWalkShift_cons, cpmStepShift_apply]; ring

/-- A block sequence in a CPM array has a fixed point iff its accumulated shift is `0` in
`ZMod P`. -/
theorem blockWalkPerm_cpmPerm_eq_self_iff {ρ κ : Type*} {P : ℕ} (b : ρ → κ → ZMod P)
    (steps : List (BlockStep ρ κ)) (x₀ : ZMod P) :
    blockWalkPerm (fun j l ↦ cpmPerm (b j l)) steps x₀ = x₀ ↔ cpmWalkShift b steps = 0 := by
  rw [blockWalkPerm_cpmPerm, cpmPerm_apply]
  exact ⟨fun h ↦ by simpa using congrArg (· - x₀) h, fun h ↦ by simp [h]⟩

/-- Shift-difference reduction for a valid 2-step block cycle (`4`-cycle) in a `2 × κ` CPM array.
-/
theorem cpmWalkShift_length_two {P : ℕ} {κ : Type*} (b : Fin 2 → κ → ZMod P)
    {steps : List (BlockStep (Fin 2) κ)} (hvalid : IsValidBlockCycle steps)
    (hlen : steps.length = 2) :
    ∃ a c : κ, a ≠ c ∧
      (cpmWalkShift b steps = (b 0 a - b 1 a) - (b 0 c - b 1 c) ∨
        cpmWalkShift b steps = -((b 0 a - b 1 a) - (b 0 c - b 1 c))) := by
  rcases steps with _ | ⟨s₀, _ | ⟨s₁, _ | _⟩⟩ <;> simp at hlen
  rw [isValidBlockCycle_iff] at hvalid; rcases hvalid with ⟨_, hcol, hchain, hlast⟩
  have hs1_in : s₁.colIn = s₀.colOut := (hchain 0 (by simp)).1.symm
  have hs1_out : s₁.colOut = s₀.colIn := by simpa using (hlast (by simp)).1
  have hr_ne : s₀.row ≠ s₁.row := (hchain 0 (by simp)).2
  refine ⟨s₀.colIn, s₀.colOut, hcol s₀ (by simp), ?_⟩
  rcases Fin.exists_fin_two.mp ⟨s₀.row, rfl⟩ with hr0 | hr0 <;>
    rcases Fin.exists_fin_two.mp ⟨s₁.row, rfl⟩ with hr1 | hr1
  · exact absurd (hr0.trans hr1.symm) hr_ne
  · left; simp [cpmWalkShift, hr0, hr1, hs1_in, hs1_out]; ring
  · right; simp [cpmWalkShift, hr0, hr1, hs1_in, hs1_out]; ring
  · exact absurd (hr0.trans hr1.symm) hr_ne

/-- Shift-difference reduction for a valid 4-step block cycle (`8`-cycle) in a `2 × κ` CPM array.
-/
theorem cpmWalkShift_length_four {P : ℕ} {κ : Type*} (b : Fin 2 → κ → ZMod P)
    {steps : List (BlockStep (Fin 2) κ)} (hvalid : IsValidBlockCycle steps)
    (hlen : steps.length = 4) :
    ∃ l₀ l₁ l₂ l₃ : κ, l₀ ≠ l₁ ∧ l₁ ≠ l₂ ∧ l₂ ≠ l₃ ∧ l₃ ≠ l₀ ∧
      (cpmWalkShift b steps =
          ((b 0 l₀ - b 1 l₀) + (b 0 l₂ - b 1 l₂)) - ((b 0 l₁ - b 1 l₁) + (b 0 l₃ - b 1 l₃)) ∨
        cpmWalkShift b steps = -(((b 0 l₀ - b 1 l₀) + (b 0 l₂ - b 1 l₂)) -
          ((b 0 l₁ - b 1 l₁) + (b 0 l₃ - b 1 l₃)))) := by
  rcases steps with _ | ⟨s₀, _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | _⟩⟩⟩⟩ <;> simp at hlen
  rw [isValidBlockCycle_iff] at hvalid; rcases hvalid with ⟨_, hcol, hchain, hlast⟩
  have hl1 : s₁.colIn = s₀.colOut := (hchain 0 (by simp)).1.symm
  have hl2 : s₂.colIn = s₁.colOut := (hchain 1 (by simp)).1.symm
  have hl3 : s₃.colIn = s₂.colOut := (hchain 2 (by simp)).1.symm
  have hl0 : s₃.colOut = s₀.colIn := by simpa using (hlast (by simp)).1
  refine ⟨s₀.colIn, s₁.colIn, s₂.colIn, s₃.colIn, by rw [hl1]; exact hcol s₀ (by simp),
    by rw [hl2]; exact hcol s₁ (by simp), by rw [hl3]; exact hcol s₂ (by simp),
    by rw [← hl0]; exact hcol s₃ (by simp), ?_⟩
  rcases Fin.exists_fin_two.mp ⟨s₀.row, rfl⟩ with hr0 | hr0 <;>
    rcases Fin.exists_fin_two.mp ⟨s₁.row, rfl⟩ with hr1 | hr1 <;>
    rcases Fin.exists_fin_two.mp ⟨s₂.row, rfl⟩ with hr2 | hr2 <;>
    rcases Fin.exists_fin_two.mp ⟨s₃.row, rfl⟩ with hr3 | hr3
  all_goals
    try exact absurd (hr0.trans hr1.symm) (hchain 0 (by simp)).2
    try exact absurd (hr1.trans hr2.symm) (hchain 1 (by simp)).2
    try exact absurd (hr2.trans hr3.symm) (hchain 2 (by simp)).2
  · left; simp [cpmWalkShift, hr0, hr1, hr2, hr3, ← hl1, ← hl2, ← hl3, hl0]; ring
  · right; simp [cpmWalkShift, hr0, hr1, hr2, hr3, ← hl1, ← hl2, ← hl3, hl0]; ring

end FinTwoAndCPM

/-! ### 3. Signed Power-of-Two Difference Arithmetic (`halfDiff` and `fullDiff`) -/

section PowerOfTwoDiff

/-- Signed row-shift difference `2^l - 2^((l - 1) mod m)` in `ℤ` for column `l : Fin m`. -/
def halfDiff (m : ℕ) (l : Fin m) : ℤ := (2 ^ l.1 : ℤ) - (2 ^ (cyclicPred l).1 : ℤ)

theorem halfDiff_def (m : ℕ) (l : Fin m) :
    halfDiff m l = (2 ^ l.1 : ℤ) - (2 ^ (cyclicPred l).1 : ℤ) := by rfl

@[simp]
theorem halfDiff_zero {m : ℕ} (hm : 0 < m) : halfDiff m ⟨0, hm⟩ = 1 - (2 ^ (m - 1) : ℤ) := by
  simp [halfDiff]

private theorem halfDiff_of_val_zero {m : ℕ} {l : Fin m} (hl : l.1 = 0) :
    halfDiff m l = 1 - (2 ^ (m - 1) : ℤ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 l
  simp [halfDiff, hl]

theorem halfDiff_of_pos {m : ℕ} {l : Fin m} (hl : 0 < l.1) :
    halfDiff m l = (2 ^ (l.1 - 1) : ℤ) := by
  have hl0 : l.1 ≠ 0 := Nat.ne_of_gt hl
  rw [halfDiff_def, val_cyclicPred, ite_eq_right_iff.mpr fun h ↦ absurd h hl0]
  have heq : (2 ^ l.1 : ℤ) = 2 * (2 ^ (l.1 - 1) : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  rw [heq]; ring

private theorem classicalHalfShift_sub_eq_halfDiff (m P : ℕ) (l : Fin m) :
    classicalHalfShift m P 0 l - classicalHalfShift m P 1 l = ((halfDiff m l : ℤ) : ZMod P) := by
  simp only [classicalHalfShift_zero, classicalHalfShift_one, halfDiff_def]; push_cast; rfl

private theorem classicalRightShift_sub_eq (m P : ℕ) (l : Fin m) :
    classicalRightShift m P 0 l - classicalRightShift m P 1 l =
      (((2 ^ m : ℤ) * halfDiff m l : ℤ) : ZMod P) := by
  simp only [classicalRightShift_zero, classicalRightShift_one, halfDiff_def]
  push_cast [pow_add]; ring

private theorem two_pow_pred_eq {m : ℕ} (hm : 2 ≤ m) : (2 ^ (m - 1) : ℤ) = 2 * 2 ^ (m - 2) := by
  conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']

private theorem two_pow_eq {m : ℕ} (hm : 2 ≤ m) : (2 ^ m : ℤ) = 4 * 2 ^ (m - 2) := by
  conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
  norm_num; ring

private theorem two_pow_add_one_eq {m : ℕ} (hm : 2 ≤ m) : (2 ^ (m + 1) : ℤ) = 8 * 2 ^ (m - 2) := by
  conv_lhs => rw [show m + 1 = (m - 2) + 3 by omega, pow_add]
  norm_num; ring

/-- Exact range bounds `1 - 2^(m - 1) ≤ halfDiff m l ≤ 2^(m - 2)` for all `m ≥ 2` and `l : Fin m`.
-/
theorem halfDiff_bounds {m : ℕ} (hm : 2 ≤ m) (l : Fin m) :
    1 - (2 ^ (m - 1) : ℤ) ≤ halfDiff m l ∧ halfDiff m l ≤ (2 ^ (m - 2) : ℤ) := by
  by_cases hl : l.1 = 0
  · rw [halfDiff_of_val_zero hl]
    have hpow1 : (1 : ℤ) ≤ 2 ^ (m - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    have hpow2 : (0 : ℤ) ≤ 2 ^ (m - 2) := by positivity
    omega
  · rw [halfDiff_of_pos (Nat.pos_of_ne_zero hl)]
    have hpow_le : (2 ^ (l.1 - 1) : ℤ) ≤ 2 ^ (m - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : l.1 - 1 ≤ m - 2)
    have hpow1 : (1 : ℤ) ≤ 2 ^ (l.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    have hpowm : (1 : ℤ) ≤ 2 ^ (m - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    omega

private theorem halfDiff_sign_dichotomy {m : ℕ} (hm : 3 ≤ m) (l : Fin m) :
    halfDiff m l ≤ -3 ∨ 1 ≤ halfDiff m l := by
  by_cases hl : l.1 = 0
  · left; rw [halfDiff_of_val_zero hl]
    have h4 : (4 : ℤ) ≤ 2 ^ (m - 1) := by
      exact_mod_cast show 2 ^ 2 ≤ 2 ^ (m - 1) from Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · right; rw [halfDiff_of_pos (Nat.pos_of_ne_zero hl)]
    exact_mod_cast Nat.one_le_pow _ 2 (by omega)

private theorem halfDiff_add_ne_zero {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    halfDiff m a + halfDiff m b ≠ 0 := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (m - 2) := by
    exact_mod_cast show 2 ^ 1 ≤ 2 ^ (m - 2) from Nat.pow_le_pow_right (by omega) (by omega)
  have hm1_eq := two_pow_pred_eq (by omega : 2 ≤ m)
  by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
  · rw [halfDiff_of_val_zero ha, halfDiff_of_val_zero hb]; omega
  · rw [halfDiff_of_val_zero ha, halfDiff_of_pos (Nat.pos_of_ne_zero hb)]
    have hpow : (2 ^ (b.1 - 1) : ℤ) ≤ 2 ^ (m - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : b.1 - 1 ≤ m - 2)
    omega
  · rw [halfDiff_of_val_zero hb, halfDiff_of_pos (Nat.pos_of_ne_zero ha)]
    have hpow : (2 ^ (a.1 - 1) : ℤ) ≤ 2 ^ (m - 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : a.1 - 1 ≤ m - 2)
    omega
  · rw [halfDiff_of_pos (Nat.pos_of_ne_zero ha), halfDiff_of_pos (Nat.pos_of_ne_zero hb)]
    have hpa : (1 : ℤ) ≤ 2 ^ (a.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    have hpb : (1 : ℤ) ≤ 2 ^ (b.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    omega

private theorem pow_two_add_pow_two_eq_iff (u v w z : ℕ) :
    2 ^ u + 2 ^ v = 2 ^ w + 2 ^ z ↔ (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  have hle : ∀ x y s t : ℕ, x ≤ y → s ≤ t → 2 ^ x + 2 ^ y = 2 ^ s + 2 ^ t → x = s ∧ y = t := by
    intro x y s t hxy hst heq
    have hyt : y = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hxy
        have h2 : 2 ^ (y + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hlt
        have h3 : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
        have h4 : 2 ^ (y + 1) = 2 ^ y + 2 ^ y := by rw [pow_succ']; ring
        omega
      · have h1 : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hst
        have h2 : 2 ^ (t + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hgt
        have h3 : 0 < 2 ^ x := Nat.pos_of_ne_zero (by positivity)
        have h4 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ']; ring
        omega
    subst hyt
    have hpow : 2 ^ x = 2 ^ s := by omega
    exact ⟨Nat.pow_right_injective (by omega) hpow, rfl⟩
  rcases le_total u v with huv | hvu <;> rcases le_total w z with hwz | hzw
  · exact Or.inl (hle u v w z huv hwz h)
  · have := hle u v z w huv hzw (by omega); exact Or.inr ⟨this.1, this.2⟩
  · have := hle v u w z hvu hwz (by omega); exact Or.inr ⟨this.2, this.1⟩
  · have := hle v u z w hvu hzw (by omega); exact Or.inl ⟨this.2, this.1⟩

/-- Uniqueness of two-term sums of `halfDiff m` for `m ≥ 3`. -/
theorem halfDiff_add_eq_iff {m : ℕ} (hm : 3 ≤ m) (a b c e : Fin m) :
    halfDiff m a + halfDiff m b = halfDiff m c + halfDiff m e ↔
      (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  have hm2 : (2 : ℤ) ≤ 2 ^ (m - 2) := by
    exact_mod_cast show 2 ^ 1 ≤ 2 ^ (m - 2) from Nat.pow_le_pow_right (by omega) (by omega)
  have hm1_eq := two_pow_pred_eq (by omega : 2 ≤ m)
  have hm_eq := two_pow_eq (by omega : 2 ≤ m)
  have hcls : ∀ x y : Fin m,
      (x.1 = 0 ∧ y.1 = 0 ∧ halfDiff m x + halfDiff m y = 2 - (2 ^ m : ℤ)) ∨
      ((x.1 = 0 ∧ 0 < y.1 ∨ 0 < x.1 ∧ y.1 = 0) ∧
        2 - (2 ^ m : ℤ) < halfDiff m x + halfDiff m y ∧ halfDiff m x + halfDiff m y ≤ -1) ∨
      (0 < x.1 ∧ 0 < y.1 ∧ 2 ≤ halfDiff m x + halfDiff m y) := by
    intro x y
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · exact Or.inl ⟨hx, hy, by rw [halfDiff_of_val_zero hx, halfDiff_of_val_zero hy]; omega⟩
    · have h1 : (1 : ℤ) ≤ 2 ^ (y.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
      have h2 : (2 ^ (y.1 - 1) : ℤ) ≤ 2 ^ (m - 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : y.1 - 1 ≤ m - 2)
      rw [halfDiff_of_val_zero hx, halfDiff_of_pos (Nat.pos_of_ne_zero hy)]
      exact Or.inr (Or.inl ⟨Or.inl ⟨hx, Nat.pos_of_ne_zero hy⟩, by omega, by omega⟩)
    · have h1 : (1 : ℤ) ≤ 2 ^ (x.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
      have h2 : (2 ^ (x.1 - 1) : ℤ) ≤ 2 ^ (m - 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : x.1 - 1 ≤ m - 2)
      rw [halfDiff_of_val_zero hy, halfDiff_of_pos (Nat.pos_of_ne_zero hx)]
      exact Or.inr (Or.inl ⟨Or.inr ⟨Nat.pos_of_ne_zero hx, hy⟩, by omega, by omega⟩)
    · have h1 : (1 : ℤ) ≤ 2 ^ (x.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
      have h2 : (1 : ℤ) ≤ 2 ^ (y.1 - 1) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
      rw [halfDiff_of_pos (Nat.pos_of_ne_zero hx), halfDiff_of_pos (Nat.pos_of_ne_zero hy)]
      exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy, by omega⟩)
  have h_one : ∀ u v : Fin m, 0 < u.1 → 0 < v.1 →
      (1 - (2 ^ (m - 1) : ℤ)) + halfDiff m u = (1 - (2 ^ (m - 1) : ℤ)) + halfDiff m v →
      u = v := by
    intro u v hu hv heq
    rw [halfDiff_of_pos hu, halfDiff_of_pos hv] at heq
    have hpow : (2 ^ (u.1 - 1) : ℤ) = 2 ^ (v.1 - 1) := by omega
    have hpow' : (2 : ℕ) ^ (u.1 - 1) = 2 ^ (v.1 - 1) := by exact_mod_cast hpow
    have hinj := Nat.pow_right_injective (a := 2) (by omega) hpow'
    exact Fin.ext (by omega)
  rcases hcls a b with ⟨ha0, hb0, hab⟩ | ⟨hab_tag, hab_lo, hab_hi⟩ | ⟨ha, hb, hab⟩ <;>
    rcases hcls c e with ⟨hc0, he0, hce⟩ | ⟨hce_tag, hce_lo, hce_hi⟩ | ⟨hc, he, hce⟩
  all_goals try omega
  · rcases hab_tag with ⟨ha0', hbpos⟩ | ⟨hapos, hb0'⟩ <;>
      rcases hce_tag with ⟨hc0', hepos⟩ | ⟨hcpos, he0'⟩
    · rw [halfDiff_of_val_zero ha0', halfDiff_of_val_zero hc0'] at h
      exact Or.inl ⟨Fin.ext (by omega), h_one b e hbpos hepos h⟩
    · rw [halfDiff_of_val_zero ha0', halfDiff_of_val_zero he0', add_comm (halfDiff m c)] at h
      exact Or.inr ⟨Fin.ext (by omega), h_one b c hbpos hcpos h⟩
    · rw [halfDiff_of_val_zero hb0', halfDiff_of_val_zero hc0', add_comm (halfDiff m a)] at h
      exact Or.inr ⟨h_one a e hapos hepos h, Fin.ext (by omega)⟩
    · rw [halfDiff_of_val_zero hb0', halfDiff_of_val_zero he0', add_comm (halfDiff m a),
        add_comm (halfDiff m c)] at h
      exact Or.inl ⟨h_one a c hapos hcpos h, Fin.ext (by omega)⟩
  · rw [halfDiff_of_pos ha, halfDiff_of_pos hb, halfDiff_of_pos hc, halfDiff_of_pos he] at h
    have hnatZ : (2 ^ (a.1 - 1) : ℤ) + 2 ^ (b.1 - 1) = 2 ^ (c.1 - 1) + 2 ^ (e.1 - 1) := by omega
    have hnat : 2 ^ (a.1 - 1) + 2 ^ (b.1 - 1) = 2 ^ (c.1 - 1) + 2 ^ (e.1 - 1) := by
      exact_mod_cast hnatZ
    rw [pow_two_add_pow_two_eq_iff] at hnat
    rcases hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Injectivity of `halfDiff m` for `m ≥ 3`. -/
theorem halfDiff_eq_iff {m : ℕ} (hm : 3 ≤ m) (a c : Fin m) :
    halfDiff m a = halfDiff m c ↔ a = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases (halfDiff_add_eq_iff hm a a c c).mp (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

/-- Signed row-shift difference for the two-section `(2, 2m, P)` construction on `Fin m ⊕ Fin m`.
-/
def fullDiff (m : ℕ) : Fin m ⊕ Fin m → ℤ
  | .inl l => halfDiff m l
  | .inr l => (2 ^ m : ℤ) * halfDiff m l

theorem fullDiff_def (m : ℕ) (c : Fin m ⊕ Fin m) :
    fullDiff m c = Sum.elim (halfDiff m) (fun l ↦ (2 ^ m : ℤ) * halfDiff m l) c := by
  cases c <;> rfl

@[simp, grind =]
theorem fullDiff_inl (m : ℕ) (l : Fin m) : fullDiff m (.inl l) = halfDiff m l := by rfl

@[simp, grind =]
theorem fullDiff_inr (m : ℕ) (l : Fin m) :
    fullDiff m (.inr l) = (2 ^ m : ℤ) * halfDiff m l := by
  rfl

private theorem classicalFullArray_shift_sub_eq_fullDiff (m P : ℕ) (c : Fin m ⊕ Fin m) :
    ((match c with
        | .inl l => classicalHalfShift m P 0 l - classicalHalfShift m P 1 l
        | .inr l => classicalRightShift m P 0 l - classicalRightShift m P 1 l) : ZMod P) =
      ((fullDiff m c : ℤ) : ZMod P) := by
  cases c with
  | inl l => simpa using classicalHalfShift_sub_eq_halfDiff m P l
  | inr l => simpa using classicalRightShift_sub_eq m P l

/-- Exact range bounds `2^m - 2^(2m - 1) ≤ fullDiff m c ≤ 2^(2m - 2)` for all `m ≥ 2` and
`c : Fin m ⊕ Fin m`. -/
theorem fullDiff_bounds {m : ℕ} (hm : 2 ≤ m) (c : Fin m ⊕ Fin m) :
    (2 ^ m : ℤ) - (2 ^ (2 * m - 1) : ℤ) ≤ fullDiff m c ∧
      fullDiff m c ≤ (2 ^ (2 * m - 2) : ℤ) := by
  have hm2 : (1 : ℤ) ≤ 2 ^ (m - 2) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
  have hm1_eq := two_pow_pred_eq hm
  have hm_eq := two_pow_eq hm
  have h2m1 : (2 ^ (2 * m - 1) : ℤ) = (2 ^ m : ℤ) * (2 ^ (m - 1) : ℤ) := by
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  have h2m2 : (2 ^ (2 * m - 2) : ℤ) = (2 ^ m : ℤ) * (2 ^ (m - 2) : ℤ) := by
    rw [← pow_add, show m + (m - 2) = 2 * m - 2 by omega]
  cases c with
  | inl l =>
    obtain ⟨hlo, hhi⟩ := halfDiff_bounds hm l
    have hnonpos : (1 : ℤ) - 2 ^ (m - 1) ≤ 0 := by omega
    rw [fullDiff_inl, h2m1, h2m2]
    exact ⟨by nlinarith, by nlinarith⟩
  | inr l =>
    obtain ⟨hlo, hhi⟩ := halfDiff_bounds hm l
    rw [fullDiff_inr, h2m1, h2m2]
    have hD : (0 : ℤ) ≤ 2 ^ m := by positivity
    exact ⟨by nlinarith, by nlinarith⟩

/-- Uniqueness of two-term sums of `fullDiff m` for `m ≥ 3`. -/
theorem fullDiff_add_eq_iff {m : ℕ} (hm : 3 ≤ m) (a b c e : Fin m ⊕ Fin m) :
    fullDiff m a + fullDiff m b = fullDiff m c + fullDiff m e ↔
      (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  have hm2 : (2 : ℤ) ≤ 2 ^ (m - 2) := by
    exact_mod_cast show 2 ^ 1 ≤ 2 ^ (m - 2) from Nat.pow_le_pow_right (by omega) (by omega)
  have hm1_eq := two_pow_pred_eq (by omega : 2 ≤ m)
  have hm_eq := two_pow_eq (by omega : 2 ≤ m)
  have hDpos : (0 : ℤ) < 2 ^ m := by positivity
  have hm_ge2 : 2 ≤ m := by omega
  have hinl_inr : ∀ x y z w : Fin m,
      halfDiff m x + halfDiff m y = (2 ^ m : ℤ) * halfDiff m z + (2 ^ m : ℤ) * halfDiff m w →
      False := fun x y z w heq ↦ by
    have hx := halfDiff_bounds hm_ge2 x; have hy := halfDiff_bounds hm_ge2 y
    have hmul : (2 ^ m : ℤ) * (halfDiff m z + halfDiff m w) = halfDiff m x + halfDiff m y := by
      linarith
    have hq_zero : halfDiff m z + halfDiff m w = 0 := by nlinarith
    exact halfDiff_add_ne_zero hm x y (by rw [← hmul, hq_zero]; ring)
  have hinl2_mix : ∀ x y z w : Fin m,
      halfDiff m x + halfDiff m y = halfDiff m z + (2 ^ m : ℤ) * halfDiff m w → False :=
    fun x y z w heq ↦ by
    have hx := halfDiff_bounds hm_ge2 x; have hy := halfDiff_bounds hm_ge2 y
    have hz := halfDiff_bounds hm_ge2 z
    have hmul : (2 ^ m : ℤ) * halfDiff m w = halfDiff m x + halfDiff m y - halfDiff m z := by
      linarith
    have hw_lt : halfDiff m w < 1 := by nlinarith
    have hw_gt : -2 < halfDiff m w := by nlinarith
    rcases halfDiff_sign_dichotomy hm w with hw_neg | hw_pos <;> omega
  have hinr2_mix : ∀ x y z w : Fin m,
      (2 ^ m : ℤ) * halfDiff m x + (2 ^ m : ℤ) * halfDiff m y =
        halfDiff m z + (2 ^ m : ℤ) * halfDiff m w → False := fun x y z w heq ↦ by
    have hz := halfDiff_bounds hm_ge2 z
    have hmul : (2 ^ m : ℤ) * (halfDiff m x + halfDiff m y - halfDiff m w) = halfDiff m z := by
      linarith
    have hq_zero : halfDiff m x + halfDiff m y - halfDiff m w = 0 := by nlinarith
    have hz_zero : halfDiff m z = 0 := by rw [← hmul, hq_zero]; ring
    rcases halfDiff_sign_dichotomy hm z with hz_neg | hz_pos <;> omega
  have hmix_mix : ∀ x y z w : Fin m,
      halfDiff m x + (2 ^ m : ℤ) * halfDiff m y =
        halfDiff m z + (2 ^ m : ℤ) * halfDiff m w → x = z ∧ y = w := fun x y z w heq ↦ by
    have hx := halfDiff_bounds hm_ge2 x; have hz := halfDiff_bounds hm_ge2 z
    have hmul : (2 ^ m : ℤ) * (halfDiff m w - halfDiff m y) = halfDiff m x - halfDiff m z := by
      linarith
    have hq_zero : halfDiff m w - halfDiff m y = 0 := by nlinarith
    have hxz : halfDiff m x = halfDiff m z := by
      have : halfDiff m x - halfDiff m z = 0 := by rw [← hmul, hq_zero]; ring
      omega
    exact ⟨(halfDiff_eq_iff hm x z).mp hxz, (halfDiff_eq_iff hm y w).mp (by omega)⟩
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases e with e | e
  all_goals simp only [fullDiff_inl, fullDiff_inr] at h
  · rcases (halfDiff_add_eq_iff hm a b c e).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hinl2_mix a b c e h)
  · exact False.elim (hinl2_mix a b e c (by linear_combination h))
  · exact False.elim (hinl_inr a b c e h)
  · exact False.elim (hinl2_mix c e a b h.symm)
  · obtain ⟨rfl, rfl⟩ := hmix_mix a b c e h; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hmix_mix a b e c (by linear_combination h); exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (hinr2_mix c e a b h.symm)
  · exact False.elim (hinl2_mix c e b a (by linear_combination -h))
  · obtain ⟨rfl, rfl⟩ := hmix_mix b a c e (by linear_combination h); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hmix_mix b a e c (by linear_combination h); exact Or.inl ⟨rfl, rfl⟩
  · exact False.elim (hinr2_mix c e b a (by linear_combination -h))
  · exact False.elim (hinl_inr c e a b h.symm)
  · exact False.elim (hinr2_mix a b c e h)
  · exact False.elim (hinr2_mix a b e c (by linear_combination h))
  · have h' : halfDiff m a + halfDiff m b = halfDiff m c + halfDiff m e := by nlinarith
    rcases (halfDiff_add_eq_iff hm a b c e).mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Injectivity of `fullDiff m` for `m ≥ 3`. -/
theorem fullDiff_eq_iff {m : ℕ} (hm : 3 ≤ m) (a c : Fin m ⊕ Fin m) :
    fullDiff m a = fullDiff m c ↔ a = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases (fullDiff_add_eq_iff hm a a c c).mp (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

end PowerOfTwoDiff

/-! ### 4. Girth 12 of Classical `(2, m, P)` and `(2, 2m, P)` QC-LDPC Matrices -/

section ClassicalGirthProofs

private theorem int_cast_zmod_ne_zero_of_abs_lt {P : ℕ} {z : ℤ}
    (hz : z ≠ 0) (hlt : |z| < (P : ℤ)) : ((z : ℤ) : ZMod P) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz (Int.eq_zero_of_abs_lt_dvd h0 hlt)

private theorem nat_cast_zmod_ne_zero_of_pos_lt {P k : ℕ} (hk0 : 0 < k) (hkP : k < P) :
    ((k : ℕ) : ZMod P) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.not_dvd_of_pos_of_lt hk0 hkP h0

private theorem abs_halfDiff_sub_lt {m : ℕ} (hm : 2 ≤ m) (a c : Fin m) :
    |halfDiff m a - halfDiff m c| < (2 ^ m : ℤ) := by
  have ha := halfDiff_bounds hm a; have hc := halfDiff_bounds hm c
  have := two_pow_pred_eq hm; have := two_pow_eq hm
  have : (0 : ℤ) < 2 ^ (m - 2) := by positivity
  rw [abs_lt]; omega

private theorem abs_halfDiff_two_diff_lt {m : ℕ} (hm : 2 ≤ m) (l₀ l₁ l₂ l₃ : Fin m) :
    |(halfDiff m l₀ + halfDiff m l₂) - (halfDiff m l₁ + halfDiff m l₃)| <
      (2 ^ (m + 1) : ℤ) := by
  have h0 := halfDiff_bounds hm l₀; have h1 := halfDiff_bounds hm l₁
  have h2 := halfDiff_bounds hm l₂; have h3 := halfDiff_bounds hm l₃
  have := two_pow_pred_eq hm; have := two_pow_add_one_eq hm
  have : (0 : ℤ) < 2 ^ (m - 2) := by positivity
  rw [abs_lt]; omega

private theorem abs_fullDiff_sub_lt {m : ℕ} (hm : 2 ≤ m) (a c : Fin m ⊕ Fin m) :
    |fullDiff m a - fullDiff m c| < (2 ^ (2 * m) : ℤ) := by
  have ha := fullDiff_bounds hm a; have hc := fullDiff_bounds hm c
  have := two_pow_pred_eq (m := 2 * m) (by omega)
  have := two_pow_eq (m := 2 * m) (by omega)
  have : (0 : ℤ) < 2 ^ m := by positivity
  rw [abs_lt]; omega

private theorem abs_fullDiff_two_diff_lt {m : ℕ} (hm : 2 ≤ m) (l₀ l₁ l₂ l₃ : Fin m ⊕ Fin m) :
    |(fullDiff m l₀ + fullDiff m l₂) - (fullDiff m l₁ + fullDiff m l₃)| <
      (2 ^ (2 * m + 1) : ℤ) := by
  have h0 := fullDiff_bounds hm l₀; have h1 := fullDiff_bounds hm l₁
  have h2 := fullDiff_bounds hm l₂; have h3 := fullDiff_bounds hm l₃
  have := two_pow_pred_eq (m := 2 * m) (by omega)
  have := two_pow_add_one_eq (m := 2 * m) (by omega)
  have : (0 : ℤ) < 2 ^ m := by positivity
  rw [abs_lt]; omega

private theorem classicalHalfArray_eq_cpmPerm (m P : ℕ) :
    classicalHalfArray m P = fun j l ↦ cpmPerm (classicalHalfShift m P j l) := by
  funext j l; exact classicalHalfArray_def m P j l

private def fullShift (m P : ℕ) : Fin 2 → Fin m ⊕ Fin m → ZMod P
  | j, .inl l => classicalHalfShift m P j l
  | j, .inr l => classicalRightShift m P j l

private theorem classicalFullArray_eq_cpmPerm (m P : ℕ) :
    classicalFullArray m P = fun j c ↦ cpmPerm (fullShift m P j c) := by
  funext j c; cases c with
  | inl l => simpa [fullShift] using classicalHalfArray_def m P j l
  | inr l => simpa [fullShift] using classicalRightArray_def m P j l

private theorem fullShift_sub_eq_fullDiff (m P : ℕ) (c : Fin m ⊕ Fin m) :
    fullShift m P 0 c - fullShift m P 1 c = ((fullDiff m c : ℤ) : ZMod P) := by
  cases c with
  | inl l => simpa [fullShift] using classicalHalfShift_sub_eq_halfDiff m P l
  | inr l => simpa [fullShift] using classicalRightShift_sub_eq m P l

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ m`, `(classicalHalfMatrix m P).tannerGraph`
contains no simple cycle of length `4`. -/
theorem no_four_cycle_classicalHalfMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ m ≤ P)
    {u : (Fin m × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (classicalHalfMatrix m P).tannerGraph.Walk u u} (hw : w.IsCycle) :
    w.length ≠ 4 := by
  revert w hw; rw [classicalHalfMatrix_def]; intro w hw
  refine no_cycle_two_mul_of_forall_blockWalkPerm_ne (classicalHalfArray m P) 2
    (fun steps hvalid hlen x₀ ↦ ?_) hw
  rw [classicalHalfArray_eq_cpmPerm, ne_eq, blockWalkPerm_cpmPerm_eq_self_iff]
  obtain ⟨a, c, hac, hdiff⟩ := cpmWalkShift_length_two (classicalHalfShift m P) hvalid hlen
  have hlt : |halfDiff m a - halfDiff m c| < (P : ℤ) :=
    lt_of_lt_of_le (abs_halfDiff_sub_lt (by omega) a c) (by exact_mod_cast hP)
  have hne : halfDiff m a - halfDiff m c ≠ 0 := fun h0 ↦
    hac ((halfDiff_eq_iff hm a c).mp (sub_eq_zero.mp h0))
  have hz : ((halfDiff m a - halfDiff m c : ℤ) : ZMod P) ≠ 0 :=
    int_cast_zmod_ne_zero_of_abs_lt hne hlt
  rw [classicalHalfShift_sub_eq_halfDiff, classicalHalfShift_sub_eq_halfDiff] at hdiff
  rcases hdiff with hpos | hneg
  · rw [hpos]; simpa [Int.cast_sub] using hz
  · rw [hneg]; exact neg_ne_zero.mpr (by simpa [Int.cast_sub] using hz)

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (m + 1)`, `(classicalHalfMatrix m P).tannerGraph`
contains no simple cycle of length `8`. -/
theorem no_eight_cycle_classicalHalfMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (m + 1) ≤ P)
    {u : (Fin m × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (classicalHalfMatrix m P).tannerGraph.Walk u u} (hw : w.IsCycle) :
    w.length ≠ 8 := by
  revert w hw; rw [classicalHalfMatrix_def]; intro w hw
  refine no_cycle_two_mul_of_forall_blockWalkPerm_ne (classicalHalfArray m P) 4
    (fun steps hvalid hlen x₀ ↦ ?_) hw
  rw [classicalHalfArray_eq_cpmPerm, ne_eq, blockWalkPerm_cpmPerm_eq_self_iff]
  obtain ⟨l₀, l₁, l₂, l₃, h01, _, _, h30, hdiff⟩ :=
    cpmWalkShift_length_four (classicalHalfShift m P) hvalid hlen
  let diffZ : ℤ := (halfDiff m l₀ + halfDiff m l₂) - (halfDiff m l₁ + halfDiff m l₃)
  have hlt : |diffZ| < (P : ℤ) :=
    lt_of_lt_of_le (abs_halfDiff_two_diff_lt (by omega) l₀ l₁ l₂ l₃) (by exact_mod_cast hP)
  have hne : diffZ ≠ 0 := fun h0 ↦ by
    rcases (halfDiff_add_eq_iff hm l₀ l₂ l₁ l₃).mp (sub_eq_zero.mp h0) with
      ⟨h01', _⟩ | ⟨h03', _⟩
    · exact h01 h01'
    · exact h30 h03'.symm
  have hz : ((diffZ : ℤ) : ZMod P) ≠ 0 := int_cast_zmod_ne_zero_of_abs_lt hne hlt
  simp only [classicalHalfShift_sub_eq_halfDiff] at hdiff
  rcases hdiff with hpos | hneg
  · rw [hpos]; simpa [diffZ, Int.cast_sub, Int.cast_add] using hz
  · rw [hneg]; exact neg_ne_zero.mpr (by simpa [diffZ, Int.cast_sub, Int.cast_add] using hz)

private def fossorierTwelveSteps (m : ℕ) (hm : 3 ≤ m) : List (BlockStep (Fin 2) (Fin m)) :=
  let c₀ : Fin m := ⟨0, by omega⟩
  let c₁ : Fin m := ⟨1, by omega⟩
  let c₂ : Fin m := ⟨2, by omega⟩
  [ ⟨c₀, 0, c₁⟩, ⟨c₁, 1, c₂⟩, ⟨c₂, 0, c₀⟩, ⟨c₀, 1, c₁⟩, ⟨c₁, 0, c₂⟩, ⟨c₂, 1, c₀⟩ ]

private theorem realizes_fossorierTwelveSteps {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ m ≤ P) :
    RealizesSimpleTannerCycle (classicalHalfArray m P) (fossorierTwelveSteps m hm) 0 := by
  let c₀ : Fin m := ⟨0, by omega⟩; let c₁ : Fin m := ⟨1, by omega⟩
  let c₂ : Fin m := ⟨2, by omega⟩
  have h01 : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
  have h12 : c₁ ≠ c₂ := by simp [c₁, c₂, Fin.ext_iff]
  have h20 : c₂ ≠ c₀ := by simp [c₂, c₀, Fin.ext_iff]
  have hpow4 : 4 ≤ 2 ^ (m - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ m - 1)
  have h2m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hz1 : (1 : ZMod P) ≠ 0 := by
    simpa using nat_cast_zmod_ne_zero_of_pos_lt (P := P) (k := 1) (by omega) (by omega)
  have hzm1 : (2 : ZMod P) ^ (m - 1) ≠ 0 := by
    simpa using nat_cast_zmod_ne_zero_of_pos_lt (k := 2 ^ (m - 1)) (by positivity) (by omega)
  have hzm1_1 : (2 : ZMod P) ^ (m - 1) + 1 ≠ 0 := by
    simpa using nat_cast_zmod_ne_zero_of_pos_lt (k := 2 ^ (m - 1) + 1) (by positivity) (by omega)
  rw [realizesSimpleTannerCycle_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isValidBlockCycle_iff]
    refine ⟨by simp [fossorierTwelveSteps], ?_, ?_, by simp [fossorierTwelveSteps]⟩
    · intro s hs
      simp only [fossorierTwelveSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h01 | exact h12 | exact h20
    · intro i hi
      simp only [fossorierTwelveSteps, List.length_cons, List.length_nil] at hi
      have hi' : i < 5 := by omega
      interval_cases i <;> simp [fossorierTwelveSteps]
  · rw [classicalHalfArray_eq_cpmPerm, blockWalkPerm_cpmPerm_eq_self_iff]
    simp only [fossorierTwelveSteps, cpmWalkShift_cons, cpmWalkShift_nil, cpmStepShift_apply,
      classicalHalfShift_zero, classicalHalfShift_one, val_cyclicPred]
    simp; ring
  · have htr : blockWalkTrace (classicalHalfArray m P) 0 (fossorierTwelveSteps m hm) =
        [ (c₀, (0 : ZMod P)), (c₁, (-1 : ZMod P)), (c₂, (-2 : ZMod P)), (c₀, (1 : ZMod P)),
          (c₁, (2 : ZMod P) ^ (m - 1)), (c₂, (2 : ZMod P) ^ (m - 1) - 2) ] := by
      simp only [fossorierTwelveSteps, blockWalkTrace_cons, blockWalkTrace_nil,
        BlockStep.toPerm_apply, classicalHalfArray_eq_cpmPerm, cpmPerm_symm, cpmPerm_apply,
        classicalHalfShift_zero, classicalHalfShift_one, val_cyclicPred, List.cons.injEq,
        Prod.mk.injEq, c₀, c₁, c₂]
      norm_num; ring
    rw [htr]
    have hx14 : (-1 : ZMod P) ≠ (2 : ZMod P) ^ (m - 1) := fun h ↦ by
      apply hzm1_1; linear_combination -h
    have hx25 : (-2 : ZMod P) ≠ (2 : ZMod P) ^ (m - 1) - 2 := fun h ↦ by
      apply hzm1; linear_combination -h
    simp [h01, h12, h20, h01.symm, h12.symm, h20.symm, hz1.symm, hx14, hx25]
  · have hctr : blockWalkCheckTrace (classicalHalfArray m P) 0 (fossorierTwelveSteps m hm) =
        [ ((0 : Fin 2), (1 : ZMod P)), ((1 : Fin 2), (0 : ZMod P)),
          ((0 : Fin 2), (2 : ZMod P)), ((1 : Fin 2), (2 : ZMod P) ^ (m - 1) + 1),
          ((0 : Fin 2), (2 : ZMod P) ^ (m - 1) + 2), ((1 : Fin 2), (2 : ZMod P) ^ (m - 1)) ] := by
      simp only [fossorierTwelveSteps, blockWalkCheckTrace_cons, blockWalkCheckTrace_nil,
        BlockStep.toPerm_apply, classicalHalfArray_eq_cpmPerm, cpmPerm_symm, cpmPerm_apply,
        classicalHalfShift_zero, classicalHalfShift_one, val_cyclicPred, List.cons.injEq,
        Prod.mk.injEq]
      norm_num; exact ⟨by ring, by ring⟩
    rw [hctr]
    have hy02 : (1 : ZMod P) ≠ 2 := fun h ↦ by apply hz1; linear_combination -h
    have hy04 : (1 : ZMod P) ≠ (2 : ZMod P) ^ (m - 1) + 2 := fun h ↦ by
      apply hzm1_1; linear_combination -h
    have hy13 : (0 : ZMod P) ≠ (2 : ZMod P) ^ (m - 1) + 1 := fun h ↦ by
      apply hzm1_1; linear_combination -h
    simp [hy02, hy04, hy13, hzm1, hzm1.symm, hz1]

/-- For `m ≥ 3` and `P ≥ 2 ^ m`, `(classicalHalfMatrix m P).tannerGraph` admits an explicit
simple cycle of length `12`. -/
theorem exists_twelve_cycle_classicalHalfMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ m ≤ P) :
    ∃ (u : (Fin m × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (classicalHalfMatrix m P).tannerGraph.Walk u u), w.IsCycle ∧ w.length = 12 := by
  rw [classicalHalfMatrix_def]
  obtain ⟨u, w, hw, hlen⟩ := exists_isCycle_of_realizesSimpleTannerCycle (R := ZMod 2)
    (realizes_fossorierTwelveSteps (P := P) hm hP)
  exact ⟨u, w, hw, by simpa [fossorierTwelveSteps] using hlen⟩

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (m + 1)`, `(classicalHalfMatrix m P).tannerGraph`
has extended girth `12`. -/
theorem classicalHalfMatrix_egirth_eq_twelve {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (m + 1) ≤ P) :
    (classicalHalfMatrix m P).tannerGraph.egirth = 12 := by
  have hP' : 2 ^ m ≤ P := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hP
  have h12 := exists_twelve_cycle_classicalHalfMatrix hm hP'
  have hno4 : ∀ u (w : (qcMatrix (ZMod 2) (classicalHalfArray m P)).tannerGraph.Walk u u),
      w.IsCycle → w.length ≠ 4 := fun u w hw ↦ by
    revert w hw; rw [← classicalHalfMatrix_def]
    exact fun w hw ↦ no_four_cycle_classicalHalfMatrix hm hP' hw
  have hno8 : ∀ u (w : (qcMatrix (ZMod 2) (classicalHalfArray m P)).tannerGraph.Walk u u),
      w.IsCycle → w.length ≠ 8 := fun u w hw ↦ by
    revert w hw; rw [← classicalHalfMatrix_def]
    exact fun w hw ↦ no_eight_cycle_classicalHalfMatrix hm hP hw
  rw [classicalHalfMatrix_def] at h12 ⊢
  exact (girth_eq_twelve_of_no_four_eight_of_exists_twelve (R := ZMod 2) (classicalHalfArray m P)
    hno4 hno8 h12).1

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (m + 1)`, `(classicalHalfMatrix m P).tannerGraph`
has girth `12`. -/
theorem classicalHalfMatrix_girth_eq_twelve {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (m + 1) ≤ P) :
    (classicalHalfMatrix m P).tannerGraph.girth = 12 := by
  simp [SimpleGraph.girth, classicalHalfMatrix_egirth_eq_twelve hm hP]

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m)`, `(classicalFullMatrix m P).tannerGraph`
contains no simple cycle of length `4`. -/
theorem no_four_cycle_classicalFullMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m) ≤ P)
    {u : ((Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (classicalFullMatrix m P).tannerGraph.Walk u u} (hw : w.IsCycle) :
    w.length ≠ 4 := by
  revert w hw; rw [classicalFullMatrix_def]; intro w hw
  refine no_cycle_two_mul_of_forall_blockWalkPerm_ne (classicalFullArray m P) 2
    (fun steps hvalid hlen x₀ ↦ ?_) hw
  rw [classicalFullArray_eq_cpmPerm, ne_eq, blockWalkPerm_cpmPerm_eq_self_iff]
  obtain ⟨a, c, hac, hdiff⟩ := cpmWalkShift_length_two (fullShift m P) hvalid hlen
  have hlt : |fullDiff m a - fullDiff m c| < (P : ℤ) :=
    lt_of_lt_of_le (abs_fullDiff_sub_lt (by omega) a c) (by exact_mod_cast hP)
  have hne : fullDiff m a - fullDiff m c ≠ 0 :=
    fun h0 ↦ hac ((fullDiff_eq_iff hm a c).mp (sub_eq_zero.mp h0))
  have hz : ((fullDiff m a - fullDiff m c : ℤ) : ZMod P) ≠ 0 :=
    int_cast_zmod_ne_zero_of_abs_lt hne hlt
  rw [fullShift_sub_eq_fullDiff, fullShift_sub_eq_fullDiff] at hdiff
  rcases hdiff with hpos | hneg
  · rw [hpos]; simpa [Int.cast_sub] using hz
  · rw [hneg]; exact neg_ne_zero.mpr (by simpa [Int.cast_sub] using hz)

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`,
`(classicalFullMatrix m P).tannerGraph` contains no simple cycle of length `8`. -/
theorem no_eight_cycle_classicalFullMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m + 1) ≤ P)
    {u : ((Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin 2 × ZMod P)}
    {w : (classicalFullMatrix m P).tannerGraph.Walk u u} (hw : w.IsCycle) :
    w.length ≠ 8 := by
  revert w hw; rw [classicalFullMatrix_def]; intro w hw
  refine no_cycle_two_mul_of_forall_blockWalkPerm_ne (classicalFullArray m P) 4
    (fun steps hvalid hlen x₀ ↦ ?_) hw
  rw [classicalFullArray_eq_cpmPerm, ne_eq, blockWalkPerm_cpmPerm_eq_self_iff]
  obtain ⟨l₀, l₁, l₂, l₃, h01, _, _, h30, hdiff⟩ :=
    cpmWalkShift_length_four (fullShift m P) hvalid hlen
  let diffZ : ℤ := (fullDiff m l₀ + fullDiff m l₂) - (fullDiff m l₁ + fullDiff m l₃)
  have hlt : |diffZ| < (P : ℤ) :=
    lt_of_lt_of_le (abs_fullDiff_two_diff_lt (by omega) l₀ l₁ l₂ l₃) (by exact_mod_cast hP)
  have hne : diffZ ≠ 0 := fun h0 ↦ by
    rcases (fullDiff_add_eq_iff hm l₀ l₂ l₁ l₃).mp (sub_eq_zero.mp h0) with ⟨h01', _⟩ | ⟨h03', _⟩
    · exact h01 h01'
    · exact h30 h03'.symm
  have hz : ((diffZ : ℤ) : ZMod P) ≠ 0 := int_cast_zmod_ne_zero_of_abs_lt hne hlt
  simp only [fullShift_sub_eq_fullDiff] at hdiff
  rcases hdiff with hpos | hneg
  · rw [hpos]; simpa [diffZ, Int.cast_sub, Int.cast_add] using hz
  · rw [hneg]; exact neg_ne_zero.mpr (by simpa [diffZ, Int.cast_sub, Int.cast_add] using hz)

private def embedBlockSteps {ρ κ₁ κ₂ : Type*} (f : κ₁ → κ₂) :
    List (BlockStep ρ κ₁) → List (BlockStep ρ κ₂) :=
  List.map fun s ↦ ⟨f s.colIn, s.row, f s.colOut⟩

private theorem isValidBlockCycle_embedBlockSteps {ρ κ₁ κ₂ : Type*} {f : κ₁ → κ₂}
    (hf : Function.Injective f) {steps : List (BlockStep ρ κ₁)}
    (hvalid : IsValidBlockCycle steps) :
    IsValidBlockCycle (embedBlockSteps f steps) := by
  rw [isValidBlockCycle_iff] at hvalid ⊢; rcases hvalid with ⟨hlen, hcol, hchain, hlast⟩
  refine ⟨by simpa [embedBlockSteps] using hlen, ?_, ?_, ?_⟩
  · intro s hs; simp only [embedBlockSteps, List.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩; exact fun h ↦ hcol s₀ hs₀ (hf h)
  · intro i hi; simp only [embedBlockSteps, List.length_map, List.getElem_map] at hi ⊢
    exact ⟨congrArg f (hchain i hi).1, (hchain i hi).2⟩
  · intro hne; have hne₀ : steps ≠ [] := fun h ↦ hne (by simp [embedBlockSteps, h])
    simp only [embedBlockSteps, List.getLast_map, List.head_map]
    exact ⟨congrArg f (hlast hne₀).1, (hlast hne₀).2⟩

private theorem realizes_embedBlockSteps_inl {m P : ℕ}
    {steps : List (BlockStep (Fin 2) (Fin m))} {x₀ : ZMod P}
    (hreal : RealizesSimpleTannerCycle (classicalHalfArray m P) steps x₀) :
    RealizesSimpleTannerCycle (classicalFullArray m P) (embedBlockSteps Sum.inl steps) x₀ := by
  rw [realizesSimpleTannerCycle_iff] at hreal ⊢; rcases hreal with ⟨hvalid, hperm, htr, hctr⟩
  have haux : ∀ (xs : List (BlockStep (Fin 2) (Fin m))) (x : ZMod P),
      blockWalkPerm (classicalFullArray m P) (embedBlockSteps Sum.inl xs) x =
        blockWalkPerm (classicalHalfArray m P) xs x ∧
      blockWalkTrace (classicalFullArray m P) x (embedBlockSteps Sum.inl xs) =
        (blockWalkTrace (classicalHalfArray m P) x xs).map (Prod.map Sum.inl id) ∧
      blockWalkCheckTrace (classicalFullArray m P) x (embedBlockSteps Sum.inl xs) =
        blockWalkCheckTrace (classicalHalfArray m P) x xs := by
    intro xs x; induction xs generalizing x with
    | nil => simp [embedBlockSteps]
    | cons s rest ih =>
      have hs_perm : (⟨Sum.inl s.colIn, s.row, Sum.inl s.colOut⟩ :
          BlockStep (Fin 2) (Fin m ⊕ Fin m)).toPerm (classicalFullArray m P) x =
          s.toPerm (classicalHalfArray m P) x := by simp [BlockStep.toPerm_apply]
      obtain ⟨ih1, ih2, ih3⟩ := ih (s.toPerm (classicalHalfArray m P) x)
      refine ⟨by simpa [embedBlockSteps, hs_perm] using ih1, ?_, ?_⟩
      · simp only [embedBlockSteps, List.map_cons, blockWalkTrace_cons, Prod.map_apply, id_eq,
          hs_perm]; exact congrArg _ ih2
      · simp only [embedBlockSteps, List.map_cons, blockWalkCheckTrace_cons,
          classicalFullArray_inl, hs_perm]; exact congrArg _ ih3
  obtain ⟨hp, ht, hct⟩ := haux steps x₀
  refine ⟨isValidBlockCycle_embedBlockSteps Sum.inl_injective hvalid, hp.trans hperm, ?_,
    hct ▸ hctr⟩
  rw [ht]; exact htr.map (Function.Injective.prodMap Sum.inl_injective Function.injective_id)

/-- For `m ≥ 3` and `P ≥ 2 ^ m`, `(classicalFullMatrix m P).tannerGraph` admits an explicit
simple cycle of length `12`. -/
theorem exists_twelve_cycle_classicalFullMatrix {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ m ≤ P) :
    ∃ (u : ((Fin m ⊕ Fin m) × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (classicalFullMatrix m P).tannerGraph.Walk u u), w.IsCycle ∧ w.length = 12 := by
  rw [classicalFullMatrix_def]
  obtain ⟨u, w, hw, hlen⟩ := exists_isCycle_of_realizesSimpleTannerCycle (R := ZMod 2)
    (realizes_embedBlockSteps_inl (realizes_fossorierTwelveSteps (P := P) hm hP))
  exact ⟨u, w, hw, by simpa [embedBlockSteps, fossorierTwelveSteps] using hlen⟩

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`,
`(classicalFullMatrix m P).tannerGraph` has extended girth `12`. -/
theorem classicalFullMatrix_egirth_eq_twelve {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m + 1) ≤ P) :
    (classicalFullMatrix m P).tannerGraph.egirth = 12 := by
  have hPm : 2 ^ m ≤ P := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hP
  have hP2m : 2 ^ (2 * m) ≤ P := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hP
  have h12 := exists_twelve_cycle_classicalFullMatrix hm hPm
  have hno4 : ∀ u (w : (qcMatrix (ZMod 2) (classicalFullArray m P)).tannerGraph.Walk u u),
      w.IsCycle → w.length ≠ 4 := fun u w hw ↦ by
    revert w hw; rw [← classicalFullMatrix_def]
    exact fun w hw ↦ no_four_cycle_classicalFullMatrix hm hP2m hw
  have hno8 : ∀ u (w : (qcMatrix (ZMod 2) (classicalFullArray m P)).tannerGraph.Walk u u),
      w.IsCycle → w.length ≠ 8 := fun u w hw ↦ by
    revert w hw; rw [← classicalFullMatrix_def]
    exact fun w hw ↦ no_eight_cycle_classicalFullMatrix hm hP hw
  rw [classicalFullMatrix_def] at h12 ⊢
  exact (girth_eq_twelve_of_no_four_eight_of_exists_twelve (R := ZMod 2) (classicalFullArray m P)
    hno4 hno8 h12).1

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`,
`(classicalFullMatrix m P).tannerGraph` has girth `12`. -/
theorem classicalFullMatrix_girth_eq_twelve {m P : ℕ} (hm : 3 ≤ m) (hP : 2 ^ (2 * m + 1) ≤ P) :
    (classicalFullMatrix m P).tannerGraph.girth = 12 := by
  simp [SimpleGraph.girth, classicalFullMatrix_egirth_eq_twelve hm hP]

/-- Wrapper for even row weight `L ≥ 6` and `P ≥ 2 ^ (L + 1)`:
`(classicalFullMatrix (L / 2) P).tannerGraph` has extended girth `12` and girth `12`. -/
theorem classicalFullMatrix_even_girth_eq_twelve {L P : ℕ} (hEven : Even L) (hL : 6 ≤ L)
    (hP : 2 ^ (L + 1) ≤ P) :
    (classicalFullMatrix (L / 2) P).tannerGraph.egirth = 12 ∧
      (classicalFullMatrix (L / 2) P).tannerGraph.girth = 12 := by
  have hm : 3 ≤ L / 2 := by omega
  have h2m : 2 * (L / 2) + 1 = L + 1 := by rcases hEven with ⟨k, rfl⟩; omega
  rw [← h2m] at hP
  exact ⟨classicalFullMatrix_egirth_eq_twelve hm hP, classicalFullMatrix_girth_eq_twelve hm hP⟩

end ClassicalGirthProofs

end Papers.arxiv_2501_13444
