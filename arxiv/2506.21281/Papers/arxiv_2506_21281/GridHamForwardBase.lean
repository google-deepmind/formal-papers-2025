module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GridHamWellFormed
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Cycle Splicing with Slot Elimination, Route Rails, and Side-Index Helpers

This module provides the shared building blocks for forward and backward soundness of `toUnitGrid`:
- `cyclic_splice_two_elim`: splicing two cycles across phantom tree slots `{a, b}` and `{c, d}`
  while eliminating both phantom edges from the merged cycle;
- `routeRailPath` / `attachRailEnds`: concatenating unit-step lane paths through interior route
  macrocells and inter-cell seams (`attachRailEnds_ok`);
- `subRot`, `clauseCoreMode`, `varCoreMode`: finite core-mode selectors;
- `edge_varSide_ok`, `edge_clauseSide_ok`, `existsUnique_edge_of_actSide`: bijective
  correspondence between active cardinal sides and incident compiled edge indices.

## Main definitions

* `Papers.arxiv_2506_21281.isUndirPair`: symmetric unordered-pair predicate on `ℤ × ℤ`.
* `Papers.arxiv_2506_21281.routeRailPath`, `Papers.arxiv_2506_21281.attachRailEnds`:
  multi-cell route lane paths.
* `Papers.arxiv_2506_21281.clauseCoreMode`,
  `Papers.arxiv_2506_21281.varCoreMode`: forward core-mode selectors.

## Main results

* `Papers.arxiv_2506_21281.cyclic_splice_two_elim`: slot-eliminating cycle splice theorem.
* `Papers.arxiv_2506_21281.attachRailEnds_ok`: validity and exact membership of route rails.
* `Papers.arxiv_2506_21281.edge_varSide_ok`, `Papers.arxiv_2506_21281.edge_clauseSide_ok`,
  `Papers.arxiv_2506_21281.existsUnique_edge_of_actSide`: incident-edge lookup lemmas.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Slot-Eliminating Cycle Splicing -/

/-- Unordered-pair equality predicate `{u, v} = {x, y}` on `ℤ × ℤ`. -/
@[expose] def isUndirPair (x y u v : ℤ × ℤ) : Prop :=
  (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Equivalence characterization of `isUndirPair`. -/
theorem isUndirPair_iff (x y u v : ℤ × ℤ) :
    isUndirPair x y u v ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := Iff.rfl

private theorem list_getElem_eq_of_eq' {α : Type*} {A B : List α} (h : A = B) (k : ℕ)
    (hk : k < A.length) : A[k]'hk = B[k]'(h ▸ hk) := by
  subst h; rfl

private theorem list_getElem_congr' {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private theorem open_elim_edge {adjOut : ℤ × ℤ → ℤ × ℤ → Prop}
    {P : List (ℤ × ℤ)} {x y : ℤ × ℤ} (hnd : P.Nodup) (h3 : 3 ≤ P.length)
    (hhd : P.head? = some y) (hlast : P.getLast? = some x)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < P.length),
      adjOut (P[i]'(by omega)) (P[i + 1]'hi) ∨
        isUndirPair x y (P[i]'(by omega)) (P[i + 1]'hi)) :
    ∀ (i : ℕ) (hi : i + 1 < P.length), adjOut (P[i]'(by omega)) (P[i + 1]'hi) := by
  have hne : P ≠ [] := by intro h; rw [h] at h3; simp at h3
  have hP0 : P[0]'(by omega) = y := by
    rw [List.head?_eq_some_head hne, List.head_eq_getElem hne] at hhd
    exact Option.some.inj hhd
  have hPL : P[P.length - 1]'(by omega) = x := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hlast
    exact Option.some.inj hlast
  intro i hi
  rcases hstep i hi with h | (⟨hx, hy⟩ | ⟨hy, hx⟩)
  · exact h
  · exfalso
    have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, by omega⟩) (hy.trans hP0.symm))
    dsimp only at hidx; omega
  · exfalso
    have hi0 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨0, by omega⟩) (hy.trans hP0.symm))
    have hiL := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨P.length - 1, by omega⟩) (hx.trans hPL.symm))
    dsimp only at hi0 hiL; omega

/-- Helper lemma: append two `adj`-valid chains across a matching seam. -/
theorem chain_append_adj_pub {adj : ℤ × ℤ → ℤ × ℤ → Prop} (A B : List (ℤ × ℤ))
    (hA : ∀ (i : ℕ) (hi : i + 1 < A.length), adj (A[i]'(by omega)) (A[i + 1]'hi))
    (hB : ∀ (i : ℕ) (hi : i + 1 < B.length), adj (B[i]'(by omega)) (B[i + 1]'hi))
    (hseam : ∀ x y, A.getLast? = some x → B.head? = some y → adj x y) :
    ∀ (i : ℕ) (hi : i + 1 < (A ++ B).length),
      adj ((A ++ B)[i]'(by omega)) ((A ++ B)[i + 1]'hi) := by
  intro i hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hAne : A ≠ [] := by intro h; rw [h] at h2; simp at h2
      have hBne : B ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have h0 : i + 1 - A.length = 0 := by omega
      simp only [h0]
      refine hseam _ _ ?_ ?_
      · rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem hAne]
        congr 1; congr 1; omega
      · rw [List.head?_eq_some_head hBne, List.head_eq_getElem hBne]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hs : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [hs]
      exact hB (i - A.length) (by simp at hi; omega)

/-- Reverse of an `adj`-valid chain is `adj`-valid when `adj` is symmetric. -/
theorem chain_reverse_adj {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hsym : ∀ u v, adj u v → adj v u) {A : List (ℤ × ℤ)}
    (hA : ∀ (i : ℕ) (hi : i + 1 < A.length), adj (A[i]'(by omega)) (A[i + 1]'hi)) :
    ∀ (i : ℕ) (hi : i + 1 < A.reverse.length),
      adj (A.reverse[i]'(by omega)) (A.reverse[i + 1]'hi) := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hst := hsym _ _ (hA (A.length - 1 - (i + 1)) (by omega))
  have heq : A[A.length - 1 - i]'(by omega) = A[A.length - 1 - (i + 1) + 1]'(by omega) :=
    list_getElem_congr' _ _ (by omega)
  rwa [heq]

private theorem decomp_endpoints' {R : List (ℤ × ℤ)} {x y : ℤ × ℤ} (hlen : 2 ≤ R.length)
    (hhd : R.head? = some x) (hlast : R.getLast? = some y) :
    R = [x] ++ R.tail.dropLast ++ [y] := by
  cases R with
  | nil => simp at hlen
  | cons r0 rs =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rs with
    | nil => simp at hlen
    | cons r1 rs' =>
      have hrs_ne : r1 :: rs' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hrs_ne] at hlast
      have hrlast : (r1 :: rs').getLast hrs_ne = y := Option.some.inj hlast
      rw [List.tail_cons, List.singleton_append, List.cons_append]
      have hdl := List.dropLast_append_getLast hrs_ne
      rw [hrlast] at hdl
      exact congrArg (r0 :: ·) hdl.symm

private theorem chain_interior_steps' {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    {R : List (ℤ × ℤ)} {x y : ℤ × ℤ}
    (hlen : 2 ≤ R.length) (hhd : R.head? = some x) (hlast : R.getLast? = some y)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < R.length), adj (R[i]'(by omega)) (R[i + 1]'hi)) :
    let I := R.tail.dropLast
    (∀ (i : ℕ) (hi : i + 1 < I.length), adj (I[i]'(by omega)) (I[i + 1]'hi)) ∧
    (I = [] → adj x y) ∧
    (∀ z, I.head? = some z → adj x z) ∧
    (∀ z, I.getLast? = some z → adj z y) := by
  intro I
  have hReq : R = x :: (I ++ [y]) := by
    have h0 := decomp_endpoints' hlen hhd hlast
    rwa [List.singleton_append, List.cons_append] at h0
  have hRlen : R.length = I.length + 2 := by rw [hReq]; simp
  have hget : ∀ (k : ℕ) (hk : k < R.length),
      R[k]'hk = (x :: (I ++ [y]))[k]'(hReq ▸ hk) := fun k hk => list_getElem_eq_of_eq' hReq k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hst := hstep (i + 1) (by omega)
    rw [hget (i + 1) (by omega), hget (i + 2) (by omega)] at hst
    simpa only [List.getElem_cons_succ, List.getElem_append_left (show i < I.length by omega),
      List.getElem_append_left hi] using hst
  · intro hInil
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [hInil, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hz0 : I[0]'hpos = z := by
      rw [List.head?_eq_some_head hIne, List.head_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.getElem_append_left hpos, hz0] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hzL : I[I.length - 1]'(by omega) = z := by
      rw [List.getLast?_eq_some_getLast hIne, List.getLast_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep I.length (by omega)
    rw [hget I.length (by omega), hget (I.length + 1) (by omega)] at hst
    have hg1 : (x :: (I ++ [y]))[I.length]'(by simp) = z := by
      have h1 : I.length = (I.length - 1) + 1 := by omega
      rw [list_getElem_congr' (j := (I.length - 1) + 1) (by simp) (by simp) h1,
        List.getElem_cons_succ, List.getElem_append_left (by omega), hzL]
    have hg2 : (x :: (I ++ [y]))[I.length + 1]'(by simp) = y := by
      rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    rwa [hg1, hg2] at hst

private theorem hasCycleEdge_of_mem_pathEdges_append' {A B C : List (ℤ × ℤ)}
    (hnd : (A ++ B ++ C).Nodup) (h3 : 3 ≤ (A ++ B ++ C).length)
    {u v : ℤ × ℤ} (h : (u, v) ∈ pathEdges B) :
    hasCycleEdge (A ++ B ++ C) u v := by
  have hidx : ∀ (l : List (ℤ × ℤ)), (u, v) ∈ pathEdges l →
      ∃ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) = u ∧ l[i + 1]'hi = v := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x t ih =>
      cases t with
      | nil => simp at hl
      | cons y t' =>
        simp only [pathEdges_cons_cons, List.mem_cons, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩ | hrest
        · exact ⟨0, by simp, rfl, rfl⟩
        · rcases ih hrest with ⟨j, hj, h1, h2⟩
          exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, h1, h2⟩
  rcases hidx B h with ⟨i, hi, hu, hv⟩
  have hi_tot : A.length + i < (A ++ B ++ C).length := by simp; omega
  have hget1 : (A ++ B ++ C)[A.length + i]'hi_tot = u := by
    have hlt1 : A.length + i < (A ++ B).length := by simp; omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
    simpa only [Nat.add_sub_cancel_left] using hu
  have hget2 : (A ++ B ++ C)[(A.length + i + 1) % (A ++ B ++ C).length]'(Nat.mod_lt _ (by omega)) =
      v := by
    have hlt : A.length + i + 1 < (A ++ B ++ C).length := by simp; omega
    have hlt2 : A.length + i + 1 < (A ++ B).length := by simp; omega
    simp only [Nat.mod_eq_of_lt hlt]
    rw [List.getElem_append_left hlt2, List.getElem_append_right (by omega)]
    simpa only [show A.length + i + 1 - A.length = i + 1 by omega] using hv
  rw [← hget1]
  exact (hasCycleEdge_iff_pred_or_succ hnd h3 hi_tot v).mpr (Or.inr hget2.symm)

/-- Slot-eliminating cycle splice: splicing `C1` (which may use the phantom slot `{a, b}`) and
`C2` (which may use the phantom slot `{c, d}`) across disjoint `adjOut`-valid rails `R1 : a → c`
and `R2 : b → d` produces a merged cycle `M` whose every step lies strictly in `adjOut`, while
preserving all other cycle edges of `C1` and `C2`. -/
theorem cyclic_splice_two_elim {adjOut : ℤ × ℤ → ℤ × ℤ → Prop}
    (hsym : ∀ u v, adjOut u v → adjOut v u)
    {C1 C2 R1 R2 : List (ℤ × ℤ)} {a b c d : ℤ × ℤ}
    (h1nd : C1.Nodup) (h13 : 3 ≤ C1.length)
    (h1step : ∀ (i : ℕ) (hi : i < C1.length),
      adjOut (C1[i]'hi) (C1[(i + 1) % C1.length]'(Nat.mod_lt _ (by omega))) ∨
        isUndirPair a b (C1[i]'hi) (C1[(i + 1) % C1.length]'(Nat.mod_lt _ (by omega))))
    (h2nd : C2.Nodup) (h23 : 3 ≤ C2.length)
    (h2step : ∀ (i : ℕ) (hi : i < C2.length),
      adjOut (C2[i]'hi) (C2[(i + 1) % C2.length]'(Nat.mod_lt _ (by omega))) ∨
        isUndirPair c d (C2[i]'hi) (C2[(i + 1) % C2.length]'(Nat.mod_lt _ (by omega))))
    (h12_disj : ∀ x ∈ C1, x ∉ C2)
    (hab : hasCycleEdge C1 a b) (hcd : hasCycleEdge C2 c d)
    (hR1_nd : R1.Nodup) (hR1_hd : R1.head? = some a) (hR1_last : R1.getLast? = some c)
    (hR1_step : ∀ (i : ℕ) (hi : i + 1 < R1.length), adjOut (R1[i]'(by omega)) (R1[i + 1]'hi))
    (hR2_nd : R2.Nodup) (hR2_hd : R2.head? = some b) (hR2_last : R2.getLast? = some d)
    (hR2_step : ∀ (i : ℕ) (hi : i + 1 < R2.length), adjOut (R2[i]'(by omega)) (R2[i + 1]'hi))
    (hR1_len : 2 ≤ R1.length) (hR2_len : 2 ≤ R2.length)
    (hR1_disj1 : ∀ x ∈ R1.tail.dropLast, x ∉ C1)
    (hR1_disj2 : ∀ x ∈ R1.tail.dropLast, x ∉ C2)
    (hR2_disj1 : ∀ x ∈ R2.tail.dropLast, x ∉ C1)
    (hR2_disj2 : ∀ x ∈ R2.tail.dropLast, x ∉ C2)
    (hR12_disj : ∀ x ∈ R1.tail.dropLast, x ∉ R2.tail.dropLast) :
    ∃ M : List (ℤ × ℤ), M.Nodup ∧ 3 ≤ M.length ∧
      (∀ x, x ∈ M ↔ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ R1.tail.dropLast ∨ x ∈ R2.tail.dropLast) ∧
      (∀ (i : ℕ) (hi : i < M.length),
        adjOut (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ u v, hasCycleEdge C1 u v → ¬ isUndirPair a b u v → hasCycleEdge M u v) ∧
      (∀ u v, hasCycleEdge C2 u v → ¬ isUndirPair c d u v → hasCycleEdge M u v) := by
  have hsym1 : ∀ u v, (adjOut u v ∨ isUndirPair a b u v) → (adjOut v u ∨ isUndirPair a b v u) := by
    rintro u v (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact Or.inl (hsym u v h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hsym2 : ∀ u v, (adjOut u v ∨ isUndirPair c d u v) → (adjOut v u ∨ isUndirPair c d v u) := by
    rintro u v (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact Or.inl (hsym u v h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨P1, hP1nd, hP1len, hP1mem, hP1hd, hP1last, hP1step_raw, hP1pres⟩ :=
    cyclic_open_at_edge hsym1 h1nd h13 h1step hab
  obtain ⟨P2, hP2nd, hP2len, hP2mem, hP2hd, hP2last, hP2step_raw, hP2pres⟩ :=
    cyclic_open_at_edge hsym2 h2nd h23 h2step (hasCycleEdge_symm hcd)
  have hP1step : ∀ (i : ℕ) (hi : i + 1 < P1.length),
      adjOut (P1[i]'(by omega)) (P1[i + 1]'hi) :=
    open_elim_edge hP1nd (by omega) hP1hd hP1last hP1step_raw
  have hP2step : ∀ (i : ℕ) (hi : i + 1 < P2.length),
      adjOut (P2[i]'(by omega)) (P2[i + 1]'hi) :=
    open_elim_edge hP2nd (by omega) hP2hd hP2last (fun i hi => by
      rcases hP2step_raw i hi with h | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩))
  let I1 := R1.tail.dropLast
  let I2 := R2.tail.dropLast.reverse
  have hR1_eq := decomp_endpoints' hR1_len hR1_hd hR1_last
  have hR2_eq := decomp_endpoints' hR2_len hR2_hd hR2_last
  have hI1_nd : I1.Nodup := by
    have := hR1_nd; rw [hR1_eq, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
  have hI2_nd : I2.Nodup := by
    have := hR2_nd; rw [hR2_eq, List.nodup_append, List.nodup_append] at this
    exact List.nodup_reverse.mpr this.1.2.1
  let M := P1 ++ I1 ++ P2 ++ I2
  have hM_mem : ∀ x, x ∈ M ↔ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ R1.tail.dropLast ∨ x ∈ R2.tail.dropLast := by
    intro x; simp only [M, I1, I2, List.mem_append, hP1mem, hP2mem, List.mem_reverse]; tauto
  have hM_nd : M.Nodup := by
    simp only [M, List.nodup_append]
    refine ⟨⟨⟨hP1nd, hI1_nd, fun x hx y hy hEq => hR1_disj1 y hy ((hP1mem y).mp (hEq ▸ hx))⟩,
      hP2nd, fun x hx y hy hEq => ?_⟩, hI2_nd, fun x hx y hy hEq => ?_⟩
    · subst hEq
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact h12_disj x ((hP1mem x).mp hx1) ((hP2mem x).mp hy)
      · exact hR1_disj2 x hx2 ((hP2mem x).mp hy)
    · subst hEq
      rw [List.mem_reverse] at hy
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact hR2_disj1 x hy ((hP1mem x).mp hx1)
        · exact hR12_disj x hx2 hy
      · exact hR2_disj2 x hy ((hP2mem x).mp hx3)
  have hM3 : 3 ≤ M.length := by simp only [M, List.length_append]; omega
  obtain ⟨hI1_step, hI1_nil, hI1_hd, hI1_last⟩ :=
    chain_interior_steps' hR1_len hR1_hd hR1_last hR1_step
  obtain ⟨hI2_raw_step, hI2_nil, hI2_hd, hI2_last⟩ :=
    chain_interior_steps' hR2_len hR2_hd hR2_last hR2_step
  have hI2_step : ∀ (i : ℕ) (hi : i + 1 < I2.length),
      adjOut (I2[i]'(by omega)) (I2[i + 1]'hi) := chain_reverse_adj hsym hI2_raw_step
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp at hP1len; omega
  have hP2ne : P2 ≠ [] := by intro h; rw [h] at hP2len; simp at hP2len; omega
  have hP1I1_step : ∀ (i : ℕ) (hi : i + 1 < (P1 ++ I1).length),
      adjOut ((P1 ++ I1)[i]'(by omega)) ((P1 ++ I1)[i + 1]'hi) := by
    apply chain_append_adj_pub P1 I1 hP1step hI1_step
    intro x y hx hy
    rw [hP1last] at hx; obtain rfl := Option.some.inj hx; exact hI1_hd y hy
  have hP1I1P2_step : ∀ (i : ℕ) (hi : i + 1 < (P1 ++ I1 ++ P2).length),
      adjOut ((P1 ++ I1 ++ P2)[i]'(by omega)) ((P1 ++ I1 ++ P2)[i + 1]'hi) := by
    apply chain_append_adj_pub (P1 ++ I1) P2 hP1I1_step hP2step
    intro x y hx hy
    rw [hP2hd] at hy; obtain rfl := Option.some.inj hy
    cases hI1 : I1 with
    | nil =>
      rw [hI1, List.append_nil, hP1last] at hx; obtain rfl := Option.some.inj hx
      exact hI1_nil hI1
    | cons z zs =>
      rw [List.getLast?_append_of_ne_nil _ (by rw [hI1]; exact List.cons_ne_nil _ _)] at hx
      exact hI1_last x hx
  have hM_chain : ∀ (i : ℕ) (hi : i + 1 < M.length),
      adjOut (M[i]'(by omega)) (M[i + 1]'hi) := by
    apply chain_append_adj_pub (P1 ++ I1 ++ P2) I2 hP1I1P2_step hI2_step
    intro x y hx hy
    rw [List.getLast?_append_of_ne_nil _ hP2ne, hP2last] at hx
    obtain rfl := Option.some.inj hx
    rw [show I2 = R2.tail.dropLast.reverse from rfl, List.head?_reverse] at hy
    exact hsym _ _ (hI2_last y hy)
  have hM_wrap : ∀ (i : ℕ) (hi : i < M.length),
      adjOut (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases hlt : i + 1 < M.length
    · simpa only [Nat.mod_eq_of_lt hlt] using hM_chain i hlt
    · have hi_eq : i + 1 = M.length := by omega
      have hm0 : (i + 1) % M.length = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [hm0]
      have hMne : M ≠ [] := by intro h; rw [h] at hM3; simp at hM3
      have hM0 : M[0]'(by omega) = b := by
        have h1 : M.head? = some (M[0]'(by omega)) := by
          rw [List.head?_eq_some_head hMne, List.head_eq_getElem hMne]
        have h2 : M.head? = some b := by
          simp only [M, List.append_assoc]
          rw [List.head?_append_of_ne_nil _ hP1ne, hP1hd]
        exact Option.some.inj (h1.symm.trans h2)
      rw [hM0]
      cases hI2 : R2.tail.dropLast with
      | nil =>
        have hMi : M[i]'hi = d := by
          have h1 : M.getLast? = some (M[i]'hi) := by
            rw [List.getLast?_eq_some_getLast hMne, List.getLast_eq_getElem hMne]
            congr 1; congr 1; omega
          have h2 : M.getLast? = some d := by
            simp only [M, I2, hI2, List.reverse_nil, List.append_nil]
            rw [List.getLast?_append_of_ne_nil _ hP2ne, hP2last]
          exact Option.some.inj (h1.symm.trans h2)
        rw [hMi]; exact hsym _ _ (hI2_nil hI2)
      | cons z zs =>
        have hI2ne : I2 ≠ [] := by simp [I2, hI2]
        have hMi : M[i]'hi = z := by
          have h1 : M.getLast? = some (M[i]'hi) := by
            rw [List.getLast?_eq_some_getLast hMne, List.getLast_eq_getElem hMne]
            congr 1; congr 1; omega
          have h2 : M.getLast? = some z := by
            simp only [M]
            rw [List.getLast?_append_of_ne_nil _ hI2ne]
            simp [I2, hI2]
          exact Option.some.inj (h1.symm.trans h2)
        rw [hMi]; exact hsym _ _ (hI2_hd z (by simp [hI2]))
  refine ⟨M, hM_nd, hM3, hM_mem, hM_wrap, ?_, ?_⟩
  · intro u v huv hne
    have hMeq : [] ++ P1 ++ (I1 ++ P2 ++ I2) = M := by simp [M, List.append_assoc]
    rcases hP1pres u v huv hne with h | h
    · exact hMeq ▸ hasCycleEdge_of_mem_pathEdges_append' (A := []) (B := P1)
        (C := I1 ++ P2 ++ I2) (hMeq.symm ▸ hM_nd) (by rw [hMeq]; exact hM3) h
    · exact hasCycleEdge_symm (hMeq ▸ hasCycleEdge_of_mem_pathEdges_append' (A := []) (B := P1)
        (C := I1 ++ P2 ++ I2) (hMeq.symm ▸ hM_nd) (by rw [hMeq]; exact hM3) h)
  · intro u v huv hne
    have hne' : ¬ ((u = d ∧ v = c) ∨ (u = c ∧ v = d)) := fun h => hne h.symm
    rcases hP2pres u v huv hne' with h | h
    · exact hasCycleEdge_of_mem_pathEdges_append' (A := P1 ++ I1) (B := P2) (C := I2) hM_nd hM3 h
    · exact hasCycleEdge_symm
        (hasCycleEdge_of_mem_pathEdges_append' (A := P1 ++ I1) (B := P2) (C := I2) hM_nd hM3 h)

/-! ### Section 2: Multi-Cell Route Rail Paths -/

/-- Concatenated interior route-lane vertices along all interior macrocells of `rt` on lane `y`. -/
@[expose] def routeRailPath (rt : List (ℤ × ℤ)) (y : ℤ) : List (ℤ × ℤ) :=
  ((rt.zip rt.tail).zip rt.tail.tail).flatMap fun ((prev, curr), next) =>
    (routeLanePts (unitStepDir curr prev) (unitStepDir curr next) y).map (shiftCell curr)

/-- Membership characterization for `routeRailPath`. -/
theorem mem_routeRailPath_iff {rt : List (ℤ × ℤ)} {y : ℤ} {x : ℤ × ℤ} :
    x ∈ routeRailPath rt y ↔
      ∃ t ∈ (rt.zip rt.tail).zip rt.tail.tail,
        ∃ p ∈ routeLanePts (unitStepDir t.1.2 t.1.1) (unitStepDir t.1.2 t.2) y,
          shiftCell t.1.2 p = x := by
  simp [routeRailPath]

/-- Full route rail path on lane `y`, prepending the Variable-end border port on `rt[0]` and
appending the Clause-end border port on `rt[rt.length - 1]`. -/
@[expose] def attachRailEnds (rt : List (ℤ × ℤ)) (y : ℤ) : List (ℤ × ℤ) :=
  let a := rt.getD 0 (0, 0)
  let b := rt.getD 1 (0, 0)
  let c := rt.getD (rt.length - 2) (0, 0)
  let d := rt.getD (rt.length - 1) (0, 0)
  shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
    routeRailPath rt y ++ [shiftCell d (rotCell (unitStepDir c d) (0, y))]

private theorem mem_pathEdges_of_getElem' (l : List (ℤ × ℤ)) (i : ℕ)
    (hi : i + 1 < l.length) : (l[i]'(by omega), l[i + 1]'hi) ∈ pathEdges l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih j (by simpa using hi))

private theorem routeRailPath_mem_cells {rt : List (ℤ × ℤ)} {inTree : Bool} {y : ℤ}
    (hrt_nd : rt.Nodup) (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2)
    (hy : y ∈ routeLanes inTree) {x : ℤ × ℤ} (hx : x ∈ routeRailPath rt y) :
    ∃ c ∈ rt.tail.dropLast, ∃ p, inCell p = true ∧ x = shiftCell c p := by
  simp only [routeRailPath, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨t, ht, p, hp, rfl⟩
  obtain ⟨k, hk, rfl, hmi, hne⟩ := route_triple_info hrt_nd hrt_unit ht
  have hrok := routeTile_ok _ _ inTree hne
  have hpv : p ∈ routeTileVerts _ _ inTree := List.mem_flatMap.mpr ⟨y, hy, hp⟩
  exact ⟨rt[k + 1]'(by omega), hmi, p, hrok.2.1 p hpv, rfl⟩

/-- Complete structural invariants of `attachRailEnds rt y` for any simple unit-step route `rt`
and lane `y ∈ routeLanes inTree`. -/
theorem attachRailEnds_ok (inTree : Bool) (y : ℤ) (hy : y ∈ routeLanes inTree)
    (rt : List (ℤ × ℤ)) (hrt_nd : rt.Nodup) (hlen : 2 ≤ rt.length)
    (hrt_unit : ∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) :
    let R := attachRailEnds rt y
    let a := rt.getD 0 (0, 0)
    let b := rt.getD 1 (0, 0)
    let c := rt.getD (rt.length - 2) (0, 0)
    let d := rt.getD (rt.length - 1) (0, 0)
    R.Nodup ∧ 2 ≤ R.length ∧
    R.head? = some (shiftCell a (rotCell (unitStepDir a b) (23, y))) ∧
    R.getLast? = some (shiftCell d (rotCell (unitStepDir c d) (0, y))) ∧
    R.tail.dropLast = routeRailPath rt y ∧
    (∀ (i : ℕ) (hi : i + 1 < R.length),
      (R[i]'(by omega), R[i + 1]'hi) ∈ emitRouteEdges inTree rt ++ emitRouteSeams inTree rt) := by
  have hyb : 0 ≤ y ∧ y ≤ 23 := by
    cases inTree <;> simp at hy <;> omega
  have hin23 : ∀ s : Fin 4, inCell (rotCell s (23, y)) = true := fun s => by
    rw [inCell_rotCell, inCell_eq_true_iff]; omega
  have hin0 : ∀ s : Fin 4, inCell (rotCell s (0, y)) = true := fun s => by
    rw [inCell_rotCell, inCell_eq_true_iff]; omega
  cases rt with
  | nil => simp at hlen
  | cons a rest0 =>
    cases rest0 with
    | nil => simp at hlen
    | cons b rest =>
      induction rest generalizing a b with
      | nil =>
        have hne_ab : a ≠ b := fun h => (List.nodup_cons.mp hrt_nd).1 (by simp [h])
        have hadj_ab : intGridGraph.Adj a b := hrt_unit (a, b) (by simp [List.consecutivePairs])
        have hb_add : b = ptAdd a (dirVec (unitStepDir a b)) := ptAdd_unitStepDir hadj_ab
        have hReq : attachRailEnds [a, b] y =
            [shiftCell a (rotCell (unitStepDir a b) (23, y)),
             shiftCell b (rotCell (unitStepDir a b) (0, y))] := by
          simp [attachRailEnds, routeRailPath]
        have hnd2 : (attachRailEnds [a, b] y).Nodup := by
          rw [hReq, List.nodup_cons]
          refine ⟨fun hm => ?_, List.nodup_singleton _⟩
          simp only [List.mem_singleton] at hm
          exact hne_ab (shiftCell_inj (hin23 _) (hin0 _) hm).1
        refine ⟨hnd2, by rw [hReq]; simp, by rw [hReq]; rfl, by rw [hReq]; rfl,
          by rw [hReq]; rfl, fun i hi => ?_⟩
        rw [hReq] at hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        have hstep_eq : ((attachRailEnds [a, b] y)[0]'(by rw [hReq]; simp),
            (attachRailEnds [a, b] y)[1]'(by rw [hReq]; simp)) =
            (shiftCell a (rotCell (unitStepDir a b) (23, y)),
             shiftCell (ptAdd a (dirVec (unitStepDir a b)))
               (rotCell (unitStepDir a b) (0, y))) := by
          rw [← hb_add]; simp only [hReq]; rfl
        rw [hstep_eq]
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(a, b), by simp, ?_⟩
        exact List.mem_map.mpr ⟨y, hy, rfl⟩
      | cons c rest' ih =>
        have hnd_tail : (b :: c :: rest').Nodup := (List.nodup_cons.mp hrt_nd).2
        have ha_not : a ∉ b :: c :: rest' := (List.nodup_cons.mp hrt_nd).1
        have hunit_tail : ∀ seg ∈ (b :: c :: rest').consecutivePairs,
            intGridGraph.Adj seg.1 seg.2 := fun seg hseg =>
          hrt_unit seg (List.mem_cons_of_mem _ hseg)
        have hih := ih b c hnd_tail (by simp) hunit_tail
        dsimp only at hih
        have hadj_ab : intGridGraph.Adj a b := hrt_unit (a, b) (by simp [List.consecutivePairs])
        have hadj_bc : intGridGraph.Adj b c :=
          hrt_unit (b, c) (List.mem_cons_of_mem _ (by simp))
        have hb_add : b = ptAdd a (dirVec (unitStepDir a b)) := ptAdd_unitStepDir hadj_ab
        have hne_ac : a ≠ c := fun h => ha_not (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hne_dir : unitStepDir b a ≠ unitStepDir b c := fun hdir =>
          hne_ac (eq_of_unitStepDir_eq (intGridGraph.symm.symm _ _ hadj_ab) hadj_bc hdir)
        have hrok := routeTile_ok (unitStepDir b a) (unitStepDir b c) inTree hne_dir
        have hlane := hrok.2.2.2.2.2 y hy
        set headSeg := (routeLanePts (unitStepDir b a) (unitStepDir b c) y).map (shiftCell b)
        let tailFull := attachRailEnds (b :: c :: rest') y
        have hget0 : (a :: b :: c :: rest').getD 0 (0, 0) = a := rfl
        have hget1 : (a :: b :: c :: rest').getD 1 (0, 0) = b := rfl
        have hgetL1 : (a :: b :: c :: rest').getD ((a :: b :: c :: rest').length - 1) (0, 0) =
            (b :: c :: rest').getD ((b :: c :: rest').length - 1) (0, 0) := by
          simp only [List.length_cons, Nat.add_sub_cancel]; rfl
        have hgetL2 : (a :: b :: c :: rest').getD ((a :: b :: c :: rest').length - 2) (0, 0) =
            (b :: c :: rest').getD ((b :: c :: rest').length - 2) (0, 0) := by
          simp only [List.length_cons]
          change (a :: b :: c :: rest').getD (rest'.length + 1) (0, 0) =
            (b :: c :: rest').getD rest'.length (0, 0)
          rfl
        have hrail_cons : routeRailPath (a :: b :: c :: rest') y =
            headSeg ++ routeRailPath (b :: c :: rest') y := by
          simp [routeRailPath, headSeg]
        have hhead_hd : headSeg.head? = some (shiftCell b (rotCell (unitStepDir a b) (0, y))) := by
          rw [List.head?_map, hlane.2.2.1, Option.map_some,
            unitStepDir_symm (intGridGraph.symm.symm _ _ hadj_ab)]
        have hhead_last : headSeg.getLast? =
            some (shiftCell b (rotCell (unitStepDir b c) (23, y))) := by
          rw [List.getLast?_map, hlane.2.2.2, Option.map_some]
        have hhead_nd : headSeg.Nodup := nodup_map_shiftCell b hlane.1
        have hhead_ne : headSeg ≠ [] := by intro h; rw [h] at hhead_hd; simp at hhead_hd
        have hReq : attachRailEnds (a :: b :: c :: rest') y =
            shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
              (headSeg ++ tailFull.tail) := by
          simp only [attachRailEnds, tailFull, hget0, hget1, hgetL1, hgetL2, hrail_cons]
          simp only [List.tail_cons, List.cons_append, List.append_assoc]
        have htail_tail_nd : tailFull.tail.Nodup := hih.1.sublist (List.tail_sublist _)
        have htail_eq : tailFull =
            shiftCell b (rotCell (unitStepDir b c) (23, y)) :: tailFull.tail := by
          have htf_hd := hih.2.2.1
          change tailFull.head? = some (shiftCell b (rotCell (unitStepDir b c) (23, y))) at htf_hd
          cases htf : tailFull with
          | nil => rw [htf] at htf_hd; simp at htf_hd
          | cons z zs =>
            rw [htf] at htf_hd; simp only [List.head?_cons, Option.some.injEq] at htf_hd
            rw [htf_hd]; rfl
        have htail_tail_cells : ∀ x ∈ tailFull.tail,
            ∃ w ∈ c :: rest', ∃ p, inCell p = true ∧ x = shiftCell w p := by
          intro x hx
          have htf_tail : tailFull.tail = routeRailPath (b :: c :: rest') y ++
              [shiftCell ((b :: c :: rest').getD ((b :: c :: rest').length - 1) (0, 0))
                (rotCell (unitStepDir ((b :: c :: rest').getD ((b :: c :: rest').length - 2) (0, 0))
                  ((b :: c :: rest').getD ((b :: c :: rest').length - 1) (0, 0))) (0, y))] := rfl
          rw [htf_tail, List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | rfl
          · obtain ⟨w, hw, p, hp, rfl⟩ := routeRailPath_mem_cells hnd_tail hunit_tail hy hm
            exact ⟨w, List.mem_of_mem_dropLast hw, p, hp, rfl⟩
          · refine ⟨_, ?_, _, hin0 _, rfl⟩
            rw [List.getD_eq_getElem _ _ (by simp)]
            have h1 : (b :: c :: rest').length - 1 = (c :: rest').length - 1 + 1 := by simp
            rw [list_getElem_congr' (j := (c :: rest').length - 1 + 1) (by simp) (by simp) h1]
            exact List.getElem_mem (by simp)
        have hhead_inCell : ∀ x ∈ headSeg, ∃ p, inCell p = true ∧ x = shiftCell b p := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact ⟨p, hrok.2.1 p (List.mem_flatMap.mpr ⟨y, hy, hp⟩), rfl⟩
        have hht_disj : ∀ x ∈ headSeg, x ∉ tailFull.tail := by
          intro x hx1 hx2
          obtain ⟨p1, hp1, rfl⟩ := hhead_inCell x hx1
          obtain ⟨w, hw, p2, hp2, hEq⟩ := htail_tail_cells _ hx2
          have hbw : b = w := (shiftCell_inj hp1 hp2 hEq).1
          exact (List.nodup_cons.mp hnd_tail).1 (hbw ▸ hw)
        have ha_not_ht : shiftCell a (rotCell (unitStepDir a b) (23, y)) ∉
            headSeg ++ tailFull.tail := by
          rw [List.mem_append]
          rintro (hm | hm)
          · obtain ⟨p1, hp1, hEq⟩ := hhead_inCell _ hm
            have hab_eq := (shiftCell_inj (hin23 _) hp1 hEq).1
            exact ha_not (hab_eq ▸ List.mem_cons_self)
          · obtain ⟨w, hw, p2, hp2, hEq⟩ := htail_tail_cells _ hm
            have haw_eq := (shiftCell_inj (hin23 _) hp2 hEq).1
            exact ha_not (haw_eq ▸ List.mem_cons_of_mem _ hw)
        have hnd : (attachRailEnds (a :: b :: c :: rest') y).Nodup := by
          rw [hReq, List.nodup_cons]
          exact ⟨ha_not_ht, List.nodup_append.mpr ⟨hhead_nd, htail_tail_nd,
            fun x hx y' hy' hEq => hht_disj x hx (hEq ▸ hy')⟩⟩
        have hhead_step : ∀ (i : ℕ) (hi : i + 1 < headSeg.length),
            (headSeg[i]'(by omega), headSeg[i + 1]'hi) ∈
              emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          intro i hi
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨((a, b), c), by simp, ?_⟩
          simp only [headSeg, List.length_map] at hi
          simp only [headSeg, List.getElem_map]
          exact List.mem_map.mpr ⟨(_, _), List.mem_flatMap.mpr
            ⟨y, hy, mem_pathEdges_of_getElem' _ i hi⟩, rfl⟩
        have hsub_es : ∀ e ∈ emitRouteEdges inTree (b :: c :: rest') ++
              emitRouteSeams inTree (b :: c :: rest'),
            e ∈ emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact List.mem_append_left _ (by
              simp only [emitRouteEdges_eq_flatMap, List.mem_flatMap] at h1 ⊢
              rcases h1 with ⟨t, ht, hte⟩
              exact ⟨t, List.mem_cons_of_mem _ ht, hte⟩)
          · exact List.mem_append_right _ (by
              simp only [emitRouteSeams_eq_flatMap, List.mem_flatMap] at h2 ⊢
              rcases h2 with ⟨p, hp, hpe⟩
              exact ⟨p, List.mem_cons_of_mem _ hp, hpe⟩)
        have hlen_tf : 2 ≤ tailFull.length := hih.2.1
        have htail_tail_step : ∀ (i : ℕ) (hi : i + 1 < tailFull.tail.length),
            (tailFull.tail[i]'(by omega), tailFull.tail[i + 1]'hi) ∈
              emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          intro i hi
          have hhi' : i + 1 + 1 < (attachRailEnds (b :: c :: rest') y).length := by
            have := hi; rw [List.length_tail] at this; dsimp only [tailFull] at this; omega
          have hst := hih.2.2.2.2.2 (i + 1) hhi'
          rw [List.getElem_tail, List.getElem_tail]
          exact hsub_es _ hst
        have hhead_tail_step : ∀ (i : ℕ) (hi : i + 1 < (headSeg ++ tailFull.tail).length),
            ((headSeg ++ tailFull.tail)[i]'(by omega), (headSeg ++ tailFull.tail)[i + 1]'hi) ∈
              emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          apply chain_append_adj_pub
            (adj := fun u v => (u, v) ∈ emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest'))
            headSeg tailFull.tail hhead_step htail_tail_step
          intro x z hx hz
          rw [hhead_last] at hx; obtain rfl := Option.some.inj hx
          have hne_tt : tailFull.tail ≠ [] := by intro h; rw [h] at hz; simp at hz
          have hz0 : tailFull[1]'(by omega) = z := by
            rw [List.head?_eq_some_head hne_tt, List.head_eq_getElem hne_tt,
              List.getElem_tail] at hz
            exact Option.some.inj hz
          have hx0 : tailFull[0]'(by omega) =
              shiftCell b (rotCell (unitStepDir b c) (23, y)) := by
            have := congrArg (fun l => l.head?) htail_eq
            have hne_tf : tailFull ≠ [] := by intro h; rw [h] at htail_eq; simp at htail_eq
            rw [List.head?_eq_some_head hne_tf, List.head_eq_getElem hne_tf] at this
            exact Option.some.inj this
          have hst0 := hih.2.2.2.2.2 0 (by exact Nat.lt_of_lt_of_le (by decide) hih.2.1)
          change (tailFull[0]'(by omega), tailFull[1]'(by omega)) ∈ _ at hst0
          rw [hx0, hz0] at hst0
          exact hsub_es _ hst0
        have hfull_step' : ∀ (i : ℕ)
            (hi : i + 1 < (shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
              (headSeg ++ tailFull.tail)).length),
            ((shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
                (headSeg ++ tailFull.tail))[i]'(by omega),
             (shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
                (headSeg ++ tailFull.tail))[i + 1]'hi) ∈
              emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          have hsing : [shiftCell a (rotCell (unitStepDir a b) (23, y))] ++
              (headSeg ++ tailFull.tail) =
              shiftCell a (rotCell (unitStepDir a b) (23, y)) ::
                (headSeg ++ tailFull.tail) := rfl
          intro i hi
          rw [list_getElem_eq_of_eq' hsing.symm i (by omega),
            list_getElem_eq_of_eq' hsing.symm (i + 1) hi]
          refine chain_append_adj_pub
            (adj := fun u v => (u, v) ∈ emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest'))
            _ _ (fun i hi => by simp at hi) hhead_tail_step (fun x z hx hz => ?_) i
            (hsing.symm ▸ hi)
          simp only [List.getLast?_singleton, Option.some.injEq] at hx; subst hx
          rw [List.head?_append_of_ne_nil _ hhead_ne, hhead_hd] at hz
          obtain rfl := Option.some.inj hz
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨(a, b), by simp, ?_⟩
          have hsm : (shiftCell a (rotCell (unitStepDir a b) (23, y)),
              shiftCell (ptAdd a (dirVec (unitStepDir a b)))
                (rotCell (unitStepDir a b) (0, y))) ∈ seamEdges a (unitStepDir a b) inTree :=
            List.mem_map.mpr ⟨y, hy, rfl⟩
          rwa [← hb_add] at hsm
        have hfull_step : ∀ (i : ℕ) (hi : i + 1 < (attachRailEnds (a :: b :: c :: rest') y).length),
            ((attachRailEnds (a :: b :: c :: rest') y)[i]'(by omega),
             (attachRailEnds (a :: b :: c :: rest') y)[i + 1]'hi) ∈
              emitRouteEdges inTree (a :: b :: c :: rest') ++
              emitRouteSeams inTree (a :: b :: c :: rest') := by
          intro i hi
          rw [list_getElem_eq_of_eq' hReq i (by omega),
            list_getElem_eq_of_eq' hReq (i + 1) hi]
          exact hfull_step' i (hReq ▸ hi)
        have hlen2 : 2 ≤ (attachRailEnds (a :: b :: c :: rest') y).length := by
          rw [hReq]; simp only [List.length_cons, List.length_append]
          have : 1 ≤ headSeg.length := List.length_pos_of_ne_nil hhead_ne
          omega
        have hlast_eq : (attachRailEnds (a :: b :: c :: rest') y).getLast? =
            some (shiftCell ((a :: b :: c :: rest').getD ((a :: b :: c :: rest').length - 1) (0, 0))
              (rotCell (unitStepDir
                ((a :: b :: c :: rest').getD ((a :: b :: c :: rest').length - 2) (0, 0))
                ((a :: b :: c :: rest').getD ((a :: b :: c :: rest').length - 1) (0, 0)))
                (0, y))) := by
          unfold attachRailEnds; dsimp only
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        refine ⟨hnd, hlen2, by rw [hReq]; rfl, hlast_eq, ?_, hfull_step⟩
        simp [attachRailEnds]

/-! ### Section 3: Rotation Inverse, Core Mode Selectors, and Incident-Edge Lookup -/

/-- `addRot r (subRot s r) = s`. -/
theorem addRot_subRot (r s : Fin 4) : addRot r (subRot s r) = s := by
  fin_cases r <;> fin_cases s <;> decide

/-- `subRot (addRot r cs) r = cs`. -/
theorem subRot_addRot (r cs : Fin 4) : subRot (addRot r cs) r = cs := by
  fin_cases r <;> fin_cases cs <;> decide

/-- Forward core-mode selector for clause tiles, routing the inner core detour through canonical
side `cs ∈ k.canonSides`. -/
@[expose] def clauseCoreMode (k : CoreKind) (cs : Fin 4) : Fin 3 :=
  match k with
  | .c2Opp => if cs == 0 then 0 else 1
  | _ => ⟨cs.1 % 3, Nat.mod_lt _ (by decide)⟩

/-- For every clause `CoreKind` and canonical side `cs ∈ k.canonSides`, `clauseCoreMode k cs`
selects the unique singleton detour on side `cs`. -/
theorem clauseCoreMode_ok (k : CoreKind) (cs : Fin 4)
    (hk : k.isVar = false) (hcs : cs ∈ k.canonSides) :
    (coreModeDetours k (clauseCoreMode k cs)).map Prod.fst = [cs] := by
  cases k <;> fin_cases cs <;>
    simp_all [clauseCoreMode]

/-- Forward core-mode selector for mixed variable tiles, routing the inner core detour through the
active canonical side(s) whose literal polarity disagrees with `val`. -/
@[expose] def varCoreMode (k : CoreKind) (r : Fin 4) (pol : Fin 4 → Bool) (val : Bool) : Fin 3 :=
  let minSide : Fin 4 := match k with
    | .vppm1 => 1
    | .vppm2 => 2
    | _ => 0
  if val != pol (addRot r minSide) then 0 else 1

/-- Specification of `varCoreMode`: on every mixed variable `CoreKind`, the canonical sides used
by `coreModeDetours k (varCoreMode k r pol val)` are exactly the canonical sides where
`val ≠ pol (addRot r cs)`. -/
theorem varCoreMode_mem_iff (k : CoreKind) (r : Fin 4) (pol : Fin 4 → Bool) (val : Bool)
    (hk : k.isVar = true) (hne : k ≠ .pureVar)
    (hvpmAdj : k = .vpmAdj → pol (addRot r 0) ≠ pol (addRot r 1))
    (hvpmOpp : k = .vpmOpp → pol (addRot r 0) ≠ pol (addRot r 2))
    (hvppm0 : k = .vppm0 →
      pol (addRot r 0) ≠ pol (addRot r 1) ∧ pol (addRot r 1) = pol (addRot r 2))
    (hvppm1 : k = .vppm1 →
      pol (addRot r 1) ≠ pol (addRot r 0) ∧ pol (addRot r 0) = pol (addRot r 2))
    (hvppm2 : k = .vppm2 →
      pol (addRot r 2) ≠ pol (addRot r 0) ∧ pol (addRot r 0) = pol (addRot r 1))
    (cs : Fin 4) :
    cs ∈ (coreModeDetours k (varCoreMode k r pol val)).map Prod.fst ↔
      cs ∈ k.canonSides ∧ val ≠ pol (addRot r cs) := by
  cases k with
  | pureVar => exact absurd rfl hne
  | c1 | c2Adj | c2Opp | c3 => simp at hk
  | vpmAdj =>
    have h01 := hvpmAdj rfl
    generalize hp0 : pol (addRot r 0) = b0 at h01 ⊢
    generalize hp1 : pol (addRot r 1) = b1 at h01 ⊢
    cases val <;> cases b0 <;> cases b1 <;> fin_cases cs <;>
      simp_all [varCoreMode]
  | vpmOpp =>
    have h02 := hvpmOpp rfl
    generalize hp0 : pol (addRot r 0) = b0 at h02 ⊢
    generalize hp2 : pol (addRot r 2) = b2 at h02 ⊢
    cases val <;> cases b0 <;> cases b2 <;> fin_cases cs <;>
      simp_all [varCoreMode]
  | vppm0 =>
    obtain ⟨h01, h12⟩ := hvppm0 rfl
    generalize hp0 : pol (addRot r 0) = b0 at h01 ⊢
    generalize hp1 : pol (addRot r 1) = b1 at h01 h12 ⊢
    generalize hp2 : pol (addRot r 2) = b2 at h12 ⊢
    cases val <;> cases b0 <;> cases b1 <;> cases b2 <;> fin_cases cs <;>
      simp_all [varCoreMode]
  | vppm1 =>
    obtain ⟨h10, h02⟩ := hvppm1 rfl
    generalize hp0 : pol (addRot r 0) = b0 at h10 h02 ⊢
    generalize hp1 : pol (addRot r 1) = b1 at h10 ⊢
    generalize hp2 : pol (addRot r 2) = b2 at h02 ⊢
    cases val <;> cases b0 <;> cases b1 <;> cases b2 <;> fin_cases cs <;>
      simp_all [varCoreMode]
  | vppm2 =>
    obtain ⟨h20, h01⟩ := hvppm2 rfl
    generalize hp0 : pol (addRot r 0) = b0 at h20 h01 ⊢
    generalize hp1 : pol (addRot r 1) = b1 at h01 ⊢
    generalize hp2 : pol (addRot r 2) = b2 at h20 ⊢
    cases val <;> cases b0 <;> cases b1 <;> cases b2 <;> fin_cases cs <;>
      simp_all [varCoreMode]

/-- Every active cardinal side `s` of vertex `v` corresponds to a unique compiled edge index `i`. -/
theorem existsUnique_edge_of_actSide (φ : CNF ℕ) {v : ℕ} {s : Fin 4}
    (hact : vertexActSide (compiledEdges φ)
      (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s = true) :
    ∃! i : ℕ, ∃ hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length,
      edgeAtSide (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
  rcases List.any_eq_true.mp hact with ⟨e, he, hside⟩
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
  have hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
    rwa [compiledEdges_length] at hi'
  exact ⟨i, ⟨hi, hside⟩, fun j ⟨hj, hsidej⟩ =>
    compiled_exit_sides_distinct φ hj hi hsidej hside⟩

/-- Variable-end cardinal side specification for compiled edge `i`. -/
theorem edge_varSide_ok (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt) :
    let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    let numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
    let sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
    decide (ed.1.1 < numVars) = true ∧
    edgeAtSide true ed.1.1 sU ed = true ∧
    vertexActSide (compiledEdges φ) true ed.1.1 sU = true ∧
    vertexTreeSide (compiledEdges φ) true ed.1.1 sU = ed.2.2.1 ∧
    vertexPolSide (compiledEdges φ) true ed.1.1 sU = ed.2.1 := by
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [hrt] at hpr
  set numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  set ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
  set sU := unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0))
  have hdec : decide (ed.1.1 < numVars) = true := decide_eq_true hpr.2.1
  have hside : edgeAtSide true ed.1.1 sU ed = true := by
    rcases hed_split : ed with ⟨⟨u, c⟩, ⟨pol, inT, r⟩⟩
    have hr : r = rt := by
      have h0 := congrArg (fun x => x.2.2.2) hed_split; dsimp only at h0; exact h0.symm.trans hrt
    rw [hr]
    rw [edgeAtSide_true_iff]
    exact ⟨⟨rfl, hpr.2.2.2.2.2.2.2.1⟩, rfl⟩
  have hact : vertexActSide (compiledEdges φ) true ed.1.1 sU = true :=
    List.any_eq_true.mpr ⟨ed, List.getElem_mem _, hside⟩
  have htr : vertexTreeSide (compiledEdges φ) true ed.1.1 sU = ed.2.2.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [vertexTreeSide_eq_true_iff]
    constructor
    · rintro ⟨e', he', hs', ht'⟩
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem he'
      have hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
        rwa [compiledEdges_length] at hj'
      have hir : ∀ (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
          (h1 h2 : n < l.length), l[n]'h1 = l[n]'h2 := fun _ _ _ _ => rfl
      have hs1 : edgeAtSide (decide (ed.1.1 < numVars)) ed.1.1 sU
          ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec, hir (compiledEdges φ) j _ hj']; exact hs'
      have hs2 : edgeAtSide (decide (ed.1.1 < numVars)) ed.1.1 sU
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec]; exact hside
      have hji : j = i := compiled_exit_sides_distinct φ hj hi hs1 hs2
      subst hji
      rw [hir (compiledEdges φ) j hj' _] at ht'; exact ht'
    · intro ht; exact ⟨ed, List.getElem_mem _, hside, ht⟩
  have hpol : vertexPolSide (compiledEdges φ) true ed.1.1 sU = ed.2.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [vertexPolSide_eq_true_iff]
    constructor
    · rintro ⟨e', he', hs', hp'⟩
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem he'
      have hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
        rwa [compiledEdges_length] at hj'
      have hir : ∀ (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
          (h1 h2 : n < l.length), l[n]'h1 = l[n]'h2 := fun _ _ _ _ => rfl
      have hs1 : edgeAtSide (decide (ed.1.1 < numVars)) ed.1.1 sU
          ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec, hir (compiledEdges φ) j _ hj']; exact hs'
      have hs2 : edgeAtSide (decide (ed.1.1 < numVars)) ed.1.1 sU
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec]; exact hside
      have hji : j = i := compiled_exit_sides_distinct φ hj hi hs1 hs2
      subst hji
      rw [hir (compiledEdges φ) j hj' _] at hp'; exact hp'
    · intro hp; exact ⟨ed, List.getElem_mem _, hside, hp⟩
  exact ⟨hdec, hside, hact, htr, hpol⟩

/-- Clause-end cardinal side specification for compiled edge `i`. -/
theorem edge_clauseSide_ok (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    {rt : List (ℤ × ℤ)}
    (hrt : ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2 = rt) :
    let ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    let numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
    let sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
    decide (ed.1.2 < numVars) = false ∧
    edgeAtSide false ed.1.2 sC ed = true ∧
    vertexActSide (compiledEdges φ) false ed.1.2 sC = true ∧
    vertexTreeSide (compiledEdges φ) false ed.1.2 sC = ed.2.2.1 := by
  have hpr := compiledRoute_props φ i hi; dsimp only at hpr
  rw [hrt] at hpr
  set numVars := (toConnectedPlanarThreeSAT φ).formula.distinctVars.length
  set ed := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
  set sC := unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0))
  have hdec : decide (ed.1.2 < numVars) = false := decide_eq_false (by have := hpr.2.2.1; omega)
  have hside : edgeAtSide false ed.1.2 sC ed = true := by
    rcases hed_split : ed with ⟨⟨u, c⟩, ⟨pol, inT, r⟩⟩
    have hr : r = rt := by
      have h0 := congrArg (fun x => x.2.2.2) hed_split; dsimp only at h0; exact h0.symm.trans hrt
    rw [hr]
    rw [edgeAtSide_false_iff]
    exact ⟨⟨rfl, hpr.2.2.2.2.2.2.2.1⟩, rfl⟩
  have hact : vertexActSide (compiledEdges φ) false ed.1.2 sC = true :=
    List.any_eq_true.mpr ⟨ed, List.getElem_mem _, hside⟩
  have htr : vertexTreeSide (compiledEdges φ) false ed.1.2 sC = ed.2.2.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [vertexTreeSide_eq_true_iff]
    constructor
    · rintro ⟨e', he', hs', ht'⟩
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem he'
      have hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
        rwa [compiledEdges_length] at hj'
      have hir : ∀ (l : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (n : ℕ)
          (h1 h2 : n < l.length), l[n]'h1 = l[n]'h2 := fun _ _ _ _ => rfl
      have hs1 : edgeAtSide (decide (ed.1.2 < numVars)) ed.1.2 sC
          ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec, hir (compiledEdges φ) j _ hj']; exact hs'
      have hs2 : edgeAtSide (decide (ed.1.2 < numVars)) ed.1.2 sC
          ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
        rw [hdec]; exact hside
      have hji : j = i := compiled_exit_sides_distinct φ hj hi hs1 hs2
      subst hji
      rw [hir (compiledEdges φ) j hj' _] at ht'; exact ht'
    · intro ht; exact ⟨ed, List.getElem_mem _, hside, ht⟩
  exact ⟨hdec, hside, hact, htr⟩

end Papers.arxiv_2506_21281
