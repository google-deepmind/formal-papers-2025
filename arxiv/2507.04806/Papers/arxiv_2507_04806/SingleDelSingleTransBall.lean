module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.SingleDelSingleTransCounts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Size and Lower Bounds for $1$-Deletion-$1$-Transposition Balls

This module formalizes the second half of Subsection III.B (Lemmas III.4 and III.5,
Equations (9), (11)–(12), Theorem III.2, and Example III.1) of Zuo Ye and Gennian Ge,
"On the Maximum Size of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`),
under standard Lean axioms.

## Main declarations

- **Pairwise and triple intersections (Lemma III.4, `\label{lem_twoseq}`, Equation (11),
  `\label{eq_part2}`; Lemma III.5, `\label{lem_threeseq}`, Equation (12), `\label{eq_part3}`)**:
  `delRun_eq_pair_swap_iff`, `delRun_eq_double_pair_swap_iff`, `delRun_eq_triple_rot_iff`,
  `card_transBall_one_delRun_inter_eq`, `sum_card_transBall_one_delRun_inter`,
  `inter_three_transBall_delRun_nonempty_iff`, `card_inter_three_transBall_delRun_eq_one`,
  `sum_card_inter_three_transBall_delRun`.
- **Exact size formula and lower bounds (Theorem III.2, `\label{thm_DTballsize}`, Equation (9),
  `\label{eq_DTballsize}`) and Example III.1**:
  `card_delTransBall_one_one_eq_int`, `card_delTransBall_one_one_add_eq`,
  `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero`,
  `card_delTransBall_one_one_ge_of_rOnePrime_eq_zero_fin_two`,
  `card_delTransBall_one_one_ge_of_rOnePrime_eq_one`,
  `card_delTransBall_one_one_ge_of_two_le_rOnePrime`,
  `card_delTransBall_one_one_ge_of_three_le_runCount`, `example_delTransBall_one_one`.

## Formalization notes

- In Lemma III.4(iii) (`\label{lem_twoseq}`, line 369) and Theorem III.2 (`\label{thm_DTballsize}`,
  lines 431 and 437), the paper omits the $q > 2$ case $j = i + 3$ with $l_{i+1} = l_{i+2} = 1$
  and $a_i = a_{i+3}$ (`delRun_eq_triple_rot_iff`), which contributes $r_3^{\mathrm{in}}$ to the
  pairwise intersection sum and gives
  $|\mathcal{B}_{1,1}(\mathbf{x})| = r^2 - 4 r_1' - r_1'' - r_1^{\mathrm{side}} -
  r_1^{\mathrm{pair}} - r_2^{\mathrm{in}} - r_3^{\mathrm{in}}$ (`card_delTransBall_one_one_eq_int`),
  with sharp $r_1' = 0$ lower bound $\max\{(r - 1)^2 + 1, 1\}$
  (`thm_DTballsize_counterexample_0120`).
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 4: Pairwise intersections of run-deletion balls (Lemma III.4 and Equation (11)) -/

private lemma run_head_tail_spec {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < runCount x) :
    ∃ c : α, ((runs x)[i]'(runCount_def x ▸ hi))[0]? = some c ∧
      (runs x)[i]'(runCount_def x ▸ hi) =
        List.replicate ((runs x)[i]'(runCount_def x ▸ hi)).length c ∧
      (runs x)[i]'(runCount_def x ▸ hi) = [c] ++ ((runs x)[i]'(runCount_def x ▸ hi)).tail := by
  have hi' : i < (runs x).length := runCount_def x ▸ hi
  rcases run_eq_replicate x hi with ⟨c, hc, hr⟩
  have hl := one_le_run_length x hi
  refine ⟨c, hc, hr, ?_⟩
  cases h : ((runs x)[i]'hi').length with
  | zero => omega
  | succ m => rw [hr, h, List.replicate_succ]; rfl

private lemma adj_run_head_ne {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k + 1 < runCount x) {c₁ c₂ : α}
    (h1 : ((runs x)[k]'(Nat.lt_of_succ_lt (runCount_def x ▸ hk)))[0]? = some c₁)
    (h2 : ((runs x)[k + 1]'(runCount_def x ▸ hk))[0]? = some c₂) : c₁ ≠ c₂ := fun hEq ↦
  run_head_ne_next x hk (by rw [List.head?_eq_getElem?, List.head?_eq_getElem?, h1, h2, hEq])

private lemma cons_replicate_tail_eq_tail_append {α : Type*} (L : ℕ) (c : α) (hL : 1 ≤ L) :
    c :: (List.replicate L c).tail = (List.replicate L c).tail ++ [c] := by
  cases L with
  | zero => omega
  | succ m => rw [List.replicate_succ, List.tail_cons, ← List.replicate_succ, List.replicate_succ']

private lemma take_add_one_of_lt {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

private lemma run_head_cons_tail_eq {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < runCount x) {c : α}
    (hr : (runs x)[i]'(runCount_def x ▸ hi) =
      List.replicate ((runs x)[i]'(runCount_def x ▸ hi)).length c) :
    c :: ((runs x)[i]'(runCount_def x ▸ hi)).tail =
      ((runs x)[i]'(runCount_def x ▸ hi)).tail ++ [c] := by
  have hpos : 1 ≤ ((runs x)[i]'(runCount_def x ▸ hi)).length := one_le_run_length x hi
  rw [hr]; exact cons_replicate_tail_eq_tail_append _ c hpos

private lemma delRun_pair_split_two {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi2 : i + 2 < runCount x) :
    ∃ p s : List α, ∃ c₀ c₁ c₂ : α,
      ((runs x)[i]'(by rw [runCount_def] at hi2; omega))[0]? = some c₀ ∧
      ((runs x)[i + 2]'(runCount_def x ▸ hi2))[0]? = some c₂ ∧
      c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧
      delRun x i =
        p ++ (List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi2; omega)).length c₁ ++
          [c₂]) ++ s ∧
      delRun x (i + 2) =
        p ++ ([c₀] ++
          List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi2; omega)).length c₁) ++
          s := by
  have hi2' : i + 2 < (runs x).length := runCount_def x ▸ hi2
  rcases run_head_tail_spec x (by rw [runCount_def]; omega : i < runCount x) with
    ⟨c₀, hc0, hr0, hhd0⟩
  rcases run_head_tail_spec x (by rw [runCount_def]; omega : i + 1 < runCount x) with
    ⟨c₁, hc1, hr1, _⟩
  rcases run_head_tail_spec x hi2 with ⟨c₂, hc2, _, hhd2⟩
  have hrot0 := run_head_cons_tail_eq x (by rw [runCount_def]; omega) hr0
  have htake2 : (runs x).take (i + 2) =
      (runs x).take i ++ [(runs x)[i]'(by omega), (runs x)[i + 1]'(by omega)] := by
    rw [take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega), List.append_assoc]; rfl
  have hdrop1 : (runs x).drop (i + 1) =
      ((runs x)[i + 1]'(by omega)) :: ((runs x)[i + 2]'hi2') :: (runs x).drop (i + 3) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi2']
  refine ⟨((runs x).take i).flatten ++ ((runs x)[i]'(by omega)).tail,
    ((runs x)[i + 2]'hi2').tail ++ ((runs x).drop (i + 3)).flatten,
    c₀, c₁, c₂, hc0, hc2, adj_run_head_ne x (by rw [runCount_def]; omega) hc0 hc1,
    adj_run_head_ne x hi2 hc1 hc2, ?_, ?_⟩
  · conv_lhs =>
      rw [delRun_eq_flatten_split x (by rw [runCount_def]; omega), hdrop1,
        List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_cons,
        hr1, hhd2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · conv_lhs =>
      rw [delRun_eq_flatten_split x hi2, htake2,
        List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, hr1, hhd0, show i + 2 + 1 = i + 3 by omega]
      simp only [List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.cons_append, hrot0]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma run_head_tail_three_spec {α : Type*} [DecidableEq α] (x : List α) (i : ℕ)
    (hi2 : i + 2 < runCount x) :
    ∃ c₀ c₁ c₂ : α,
      ((runs x)[i]'(by rw [runCount_def] at hi2; omega))[0]? = some c₀ ∧
      ((runs x)[i + 1]'(by rw [runCount_def] at hi2; omega))[0]? = some c₁ ∧
      ((runs x)[i + 2]'(runCount_def x ▸ hi2))[0]? = some c₂ ∧
      (runs x)[i]'(by rw [runCount_def] at hi2; omega) =
        List.replicate ((runs x)[i]'(by rw [runCount_def] at hi2; omega)).length c₀ ∧
      (runs x)[i + 1]'(by rw [runCount_def] at hi2; omega) =
        List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi2; omega)).length c₁ ∧
      (runs x)[i + 2]'(runCount_def x ▸ hi2) =
        List.replicate ((runs x)[i + 2]'(runCount_def x ▸ hi2)).length c₂ ∧
      (runs x)[i]'(by rw [runCount_def] at hi2; omega) =
        [c₀] ++ ((runs x)[i]'(by rw [runCount_def] at hi2; omega)).tail ∧
      (runs x)[i + 2]'(runCount_def x ▸ hi2) =
        [c₂] ++ ((runs x)[i + 2]'(runCount_def x ▸ hi2)).tail := by
  rcases run_head_tail_spec x (by omega : i < runCount x) with ⟨c₀, hc0, hr0, hhd0⟩
  rcases run_head_tail_spec x (by omega : i + 1 < runCount x) with ⟨c₁, hc1, hr1, _⟩
  rcases run_head_tail_spec x hi2 with ⟨c₂, hc2, hr2, hhd2⟩
  exact ⟨c₀, c₁, c₂, hc0, hc1, hc2, hr0, hr1, hr2, hhd0, hhd2⟩

private lemma delRun_pair_split_three {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi3 : i + 3 < runCount x) :
    ∃ p s : List α, ∃ c₀ c₁ c₂ c₃ : α,
      ((runs x)[i]'(by rw [runCount_def] at hi3; omega))[0]? = some c₀ ∧
      ((runs x)[i + 3]'(runCount_def x ▸ hi3))[0]? = some c₃ ∧
      c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧
      delRun x i =
        p ++ (List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi3; omega)).length c₁ ++
          List.replicate ((runs x)[i + 2]'(by rw [runCount_def] at hi3; omega)).length c₂ ++
          [c₃]) ++ s ∧
      delRun x (i + 3) =
        p ++ ([c₀] ++
          List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi3; omega)).length c₁ ++
          List.replicate ((runs x)[i + 2]'(by rw [runCount_def] at hi3; omega)).length c₂) ++
          s := by
  have hi3' : i + 3 < (runs x).length := runCount_def x ▸ hi3
  rcases run_head_tail_three_spec x i (by omega) with
    ⟨c₀, c₁, c₂, hc0, hc1, hc2, hr0, hr1, hr2, hhd0, _⟩
  rcases run_head_tail_spec x hi3 with ⟨c₃, hc3, _, hhd3⟩
  have hrot0 := run_head_cons_tail_eq x (by rw [runCount_def]; omega) hr0
  have htake3 : (runs x).take (i + 3) = (runs x).take i ++
      [(runs x)[i]'(by omega), (runs x)[i + 1]'(by omega), (runs x)[i + 2]'(by omega)] := by
    rw [take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega),
      take_add_one_of_lt _ (by omega), List.append_assoc, List.append_assoc]; rfl
  have hdrop1 : (runs x).drop (i + 1) = ((runs x)[i + 1]'(by omega)) ::
      ((runs x)[i + 2]'(by omega)) :: ((runs x)[i + 3]'hi3') :: (runs x).drop (i + 4) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons hi3']
  refine ⟨((runs x).take i).flatten ++ ((runs x)[i]'(by omega)).tail,
    ((runs x)[i + 3]'hi3').tail ++ ((runs x).drop (i + 4)).flatten,
    c₀, c₁, c₂, c₃, hc0, hc3, adj_run_head_ne x (by rw [runCount_def]; omega) hc0 hc1,
    adj_run_head_ne x (by rw [runCount_def]; omega) hc1 hc2, adj_run_head_ne x hi3 hc2 hc3, ?_, ?_⟩
  · conv_lhs =>
      rw [delRun_eq_flatten_split x (by rw [runCount_def]; omega), hdrop1,
        List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, hr1, hr2, hhd3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · conv_lhs =>
      rw [delRun_eq_flatten_split x hi3, htake3,
        List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, hr1, hr2, hhd0, show i + 3 + 1 = i + 4 by omega]
      simp only [List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.cons_append, hrot0]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma delRun_pair_split_four {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi4 : i + 4 < runCount x) :
    ∃ p s : List α, ∃ c₀ c₁ c₂ c₃ c₄ : α,
      ((runs x)[i]'(by rw [runCount_def] at hi4; omega))[0]? = some c₀ ∧
      ((runs x)[i + 2]'(by rw [runCount_def] at hi4; omega))[0]? = some c₂ ∧
      ((runs x)[i + 4]'(runCount_def x ▸ hi4))[0]? = some c₄ ∧
      c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₃ ≠ c₄ ∧
      delRun x i =
        p ++ (List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi4; omega)).length c₁ ++
          List.replicate ((runs x)[i + 2]'(by rw [runCount_def] at hi4; omega)).length c₂ ++
          List.replicate ((runs x)[i + 3]'(by rw [runCount_def] at hi4; omega)).length c₃ ++
          [c₄]) ++ s ∧
      delRun x (i + 4) =
        p ++ ([c₀] ++
          List.replicate ((runs x)[i + 1]'(by rw [runCount_def] at hi4; omega)).length c₁ ++
          List.replicate ((runs x)[i + 2]'(by rw [runCount_def] at hi4; omega)).length c₂ ++
          List.replicate ((runs x)[i + 3]'(by rw [runCount_def] at hi4; omega)).length c₃) ++
          s := by
  have hi4' : i + 4 < (runs x).length := runCount_def x ▸ hi4
  rcases run_head_tail_three_spec x i (by omega) with
    ⟨c₀, c₁, c₂, hc0, hc1, hc2, hr0, hr1, hr2, hhd0, _⟩
  rcases run_head_tail_spec x (by rw [runCount_def]; omega : i + 3 < runCount x) with
    ⟨c₃, hc3, hr3, _⟩
  rcases run_head_tail_spec x hi4 with ⟨c₄, hc4, _, hhd4⟩
  have hrot0 := run_head_cons_tail_eq x (by rw [runCount_def]; omega) hr0
  have htake4 : (runs x).take (i + 4) = (runs x).take i ++
      [(runs x)[i]'(by omega), (runs x)[i + 1]'(by omega),
       (runs x)[i + 2]'(by omega), (runs x)[i + 3]'(by omega)] := by
    rw [take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega),
      take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega),
      List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  have hdrop1 : (runs x).drop (i + 1) = ((runs x)[i + 1]'(by omega)) ::
      ((runs x)[i + 2]'(by omega)) :: ((runs x)[i + 3]'(by omega)) ::
      ((runs x)[i + 4]'hi4') :: (runs x).drop (i + 5) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi4']
  refine ⟨((runs x).take i).flatten ++ ((runs x)[i]'(by omega)).tail,
    ((runs x)[i + 4]'hi4').tail ++ ((runs x).drop (i + 5)).flatten,
    c₀, c₁, c₂, c₃, c₄, hc0, hc2, hc4, adj_run_head_ne x (by rw [runCount_def]; omega) hc0 hc1,
    adj_run_head_ne x (by rw [runCount_def]; omega) hc1 hc2,
    adj_run_head_ne x (by rw [runCount_def]; omega) hc2 hc3, adj_run_head_ne x hi4 hc3 hc4, ?_, ?_⟩
  · conv_lhs =>
      rw [delRun_eq_flatten_split x (by rw [runCount_def]; omega), hdrop1,
        List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, hr1, hr2, hr3, hhd4]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · conv_lhs =>
      rw [delRun_eq_flatten_split x hi4, htake4,
        List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, List.flatten_cons, hr1, hr2, hr3, hhd0,
        show i + 4 + 1 = i + 5 by omega]
      simp only [List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.cons_append, hrot0]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma getElem_append_mid {α : Type*} (p M₁ M₂ s : List α) {k : ℕ} (hk : k < M₁.length)
    (hlen : M₁.length = M₂.length) :
    (p ++ M₁ ++ s)[p.length + k]'(by simp; omega) = M₁[k]'hk ∧
      (p ++ M₂ ++ s)[p.length + k]'(by simp; omega) = M₂[k]'(by omega) := by
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  exact ⟨List.getElem_append_left hk, List.getElem_append_left (by omega)⟩

private lemma getElem_replicate_append_zero {α : Type*} {L : ℕ} (hL : 1 ≤ L) (c : α)
    (R : List α) :
    (List.replicate L c ++ R)[0]'(by simp; omega) = c := by
  rw [List.getElem_append_left (by simp; omega)]
  cases L with | zero => omega | succ _ => rfl

private lemma getElem_replicate_append_length {α : Type*} (L : ℕ) (c : α) (R : List α)
    {k : ℕ} (hk : k < R.length) :
    (List.replicate L c ++ R)[L + k]'(by simp; omega) = R[k]'hk := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left]

private lemma cancel_prefix_of_take_eq {α : Type*} {u p M N : List α}
    (hu : u.length = p.length) (h : u ++ M = p ++ N) : u = p ∧ M = N := by
  have hup : u = p := by
    have ht := congrArg (List.take p.length) h
    rw [← hu, List.take_left, hu, List.take_left] at ht; exact ht
  subst hup; exact ⟨rfl, List.append_cancel_left h⟩

private lemma two_diffs_of_split_two {α : Type*} {w₁ w₂ p s : List α} {L₁ : ℕ} {c₀ c₁ c₂ : α}
    (hl1 : 1 ≤ L₁) (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂)
    (hw1 : w₁ = p ++ (List.replicate L₁ c₁ ++ [c₂]) ++ s)
    (hw2 : w₂ = p ++ ([c₀] ++ List.replicate L₁ c₁) ++ s) :
    w₁[p.length]'(by rw [hw1]; simp) ≠ w₂[p.length]'(by rw [hw2]; simp) ∧
    w₁[p.length + L₁]'(by rw [hw1]; simp) ≠
      w₂[p.length + L₁]'(by rw [hw2]; simp) := by
  subst hw1 hw2
  let M₁ := List.replicate L₁ c₁ ++ [c₂]; let M₂ := [c₀] ++ List.replicate L₁ c₁
  have hMlen : M₁.length = M₂.length := by simp [M₁, M₂]
  refine ⟨?_, ?_⟩
  · have hm := getElem_append_mid p M₁ M₂ s (k := 0) (by simp [M₁]) hMlen
    simp only [Nat.add_zero] at hm; rw [hm.1, hm.2]
    dsimp only [M₁, M₂]; rw [getElem_replicate_append_zero hl1]; exact h01.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁) (by simp [M₁]) hMlen
    rw [hm.1, hm.2]; dsimp only [M₁, M₂]
    have h1 : (List.replicate L₁ c₁ ++ [c₂])[L₁]'(by simp) =
        (List.replicate L₁ c₁ ++ [c₂])[L₁ + 0]'(by simp) := rfl
    rw [h1, getElem_replicate_append_length L₁ c₁ [c₂] (by simp)]
    have h2 : ([c₀] ++ List.replicate L₁ c₁)[L₁]'(by simp) =
        (List.replicate 1 c₀ ++ List.replicate L₁ c₁)[1 + (L₁ - 1)]'(by simp; omega) := by
      congr 1; omega
    rw [h2, getElem_replicate_append_length 1 c₀ (List.replicate L₁ c₁) (by simp; omega),
      List.getElem_replicate]
    exact h12.symm

private lemma three_diffs_of_split_three {α : Type*} {w₁ w₂ p s : List α} {L₁ L₂ : ℕ}
    {c₀ c₁ c₂ c₃ : α} (hl1 : 1 ≤ L₁) (hl2 : 1 ≤ L₂) (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h23 : c₂ ≠ c₃)
    (hw1 : w₁ = p ++ (List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ [c₃]) ++ s)
    (hw2 : w₂ = p ++ ([c₀] ++ List.replicate L₁ c₁ ++ List.replicate L₂ c₂) ++ s) :
    w₁[p.length]'(by rw [hw1]; simp) ≠ w₂[p.length]'(by rw [hw2]; simp) ∧
    w₁[p.length + L₁]'(by rw [hw1]; simp) ≠
      w₂[p.length + L₁]'(by rw [hw2]; simp) ∧
    w₁[p.length + L₁ + L₂]'(by rw [hw1]; simp; omega) ≠
      w₂[p.length + L₁ + L₂]'(by rw [hw2]; simp; omega) := by
  subst hw1 hw2
  let M₁ := List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ [c₃]
  let M₂ := [c₀] ++ List.replicate L₁ c₁ ++ List.replicate L₂ c₂
  have hMlen : M₁.length = M₂.length := by simp [M₁, M₂]; omega
  have hM1_eq : M₁ = List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ [c₃]) := by simp [M₁]
  have hM2_eq : M₂ = [c₀] ++ (List.replicate L₁ c₁ ++ List.replicate L₂ c₂) := by simp [M₂]
  refine ⟨?_, ?_, ?_⟩
  · have hm := getElem_append_mid p M₁ M₂ s (k := 0) (by simp [M₁]) hMlen
    simp only [Nat.add_zero] at hm; rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    rw [getElem_replicate_append_zero hl1]; exact h01.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁) (by simp [M₁]) hMlen
    rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    have h1 :
        (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ [c₃]))[L₁]'(by simp) =
        (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ [c₃]))[L₁ + 0]'(by simp) := rfl
    rw [h1, getElem_replicate_append_length L₁ c₁ _ (by simp),
      getElem_replicate_append_zero hl2]
    have hM2_1 :
        ([c₀] ++ (List.replicate L₁ c₁ ++ List.replicate L₂ c₂))[L₁]'(by simp) =
        (List.replicate 1 c₀ ++
          (List.replicate L₁ c₁ ++ List.replicate L₂ c₂))[1 + (L₁ - 1)]'(by simp; omega) := by
      congr 1; omega
    rw [hM2_1, getElem_replicate_append_length 1 c₀ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact h12.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁ + L₂) (by simp [M₁]) hMlen
    simp only [← Nat.add_assoc] at hm; rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    rw [getElem_replicate_append_length L₁ c₁ _ (by simp)]
    have h2 : (List.replicate L₂ c₂ ++ [c₃])[L₂]'(by simp) =
        (List.replicate L₂ c₂ ++ [c₃])[L₂ + 0]'(by simp) := rfl
    rw [h2, getElem_replicate_append_length L₂ c₂ [c₃] (by simp)]
    have hM2_idx :
        ([c₀] ++ (List.replicate L₁ c₁ ++ List.replicate L₂ c₂))[L₁ + L₂]'(by simp) =
        (List.replicate 1 c₀ ++
          (List.replicate L₁ c₁ ++ List.replicate L₂ c₂))[1 + (L₁ + (L₂ - 1))]'(
          by simp; omega) := by
      congr 1; omega
    rw [hM2_idx, getElem_replicate_append_length 1 c₀ _ (by simp; omega),
      getElem_replicate_append_length L₁ c₁ _ (by simp; omega), List.getElem_replicate]
    exact h23.symm

private lemma four_diffs_of_split_four {α : Type*} {w₁ w₂ p s : List α} {L₁ L₂ L₃ : ℕ}
    {c₀ c₁ c₂ c₃ c₄ : α} (hl1 : 1 ≤ L₁) (hl2 : 1 ≤ L₂) (hl3 : 1 ≤ L₃)
    (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h23 : c₂ ≠ c₃) (h34 : c₃ ≠ c₄)
    (hw1 : w₁ = p ++ (List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++
      List.replicate L₃ c₃ ++ [c₄]) ++ s)
    (hw2 : w₂ = p ++ ([c₀] ++ List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++
      List.replicate L₃ c₃) ++ s) :
    w₁[p.length]'(by rw [hw1]; simp) ≠ w₂[p.length]'(by rw [hw2]; simp) ∧
    w₁[p.length + L₁]'(by rw [hw1]; simp) ≠
      w₂[p.length + L₁]'(by rw [hw2]; simp) ∧
    w₁[p.length + L₁ + L₂]'(by rw [hw1]; simp; omega) ≠
      w₂[p.length + L₁ + L₂]'(by rw [hw2]; simp; omega) ∧
    w₁[p.length + L₁ + L₂ + L₃]'(by rw [hw1]; simp; omega) ≠
      w₂[p.length + L₁ + L₂ + L₃]'(by rw [hw2]; simp; omega) := by
  subst hw1 hw2
  let M₁ := List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ List.replicate L₃ c₃ ++ [c₄]
  let M₂ := [c₀] ++ List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ List.replicate L₃ c₃
  have hMlen : M₁.length = M₂.length := by simp [M₁, M₂]; omega
  have hM1_eq : M₁ = List.replicate L₁ c₁ ++
      (List.replicate L₂ c₂ ++ (List.replicate L₃ c₃ ++ [c₄])) := by simp [M₁]
  have hM2_eq : M₂ = [c₀] ++
      (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)) := by simp [M₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := getElem_append_mid p M₁ M₂ s (k := 0) (by simp [M₁]) hMlen
    simp only [Nat.add_zero] at hm; rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    rw [getElem_replicate_append_zero hl1]; exact h01.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁) (by simp [M₁]) hMlen
    rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    have hL1_0 :
        (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ (List.replicate L₃ c₃ ++ [c₄])))[L₁]'(
          by simp) =
        (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ (List.replicate L₃ c₃ ++ [c₄])))[L₁ + 0]'(
          by simp) := rfl
    rw [hL1_0, getElem_replicate_append_length L₁ c₁ _ (by simp),
      getElem_replicate_append_zero hl2]
    have hM2_1 :
        ([c₀] ++ (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[L₁]'(
          by simp) =
        (List.replicate 1 c₀ ++
          (List.replicate L₁ c₁ ++ (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[1 + (L₁ - 1)]'(
          by simp; omega) := by congr 1; omega
    rw [hM2_1, getElem_replicate_append_length 1 c₀ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact h12.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁ + L₂) (by simp [M₁]) hMlen
    simp only [← Nat.add_assoc] at hm; rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    rw [getElem_replicate_append_length L₁ c₁ _ (by simp)]
    have hL2_0 :
        (List.replicate L₂ c₂ ++ (List.replicate L₃ c₃ ++ [c₄]))[L₂]'(by simp) =
        (List.replicate L₂ c₂ ++ (List.replicate L₃ c₃ ++ [c₄]))[L₂ + 0]'(by simp) := rfl
    rw [hL2_0, getElem_replicate_append_length L₂ c₂ _ (by simp),
      getElem_replicate_append_zero hl3]
    have hM2_2 :
        ([c₀] ++ (List.replicate L₁ c₁ ++
          (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[L₁ + L₂]'(by simp) =
        (List.replicate 1 c₀ ++ (List.replicate L₁ c₁ ++
          (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[1 + (L₁ + (L₂ - 1))]'(
          by simp; omega) := by congr 1; omega
    rw [hM2_2, getElem_replicate_append_length 1 c₀ _ (by simp; omega),
      getElem_replicate_append_length L₁ c₁ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact h23.symm
  · have hm := getElem_append_mid p M₁ M₂ s (k := L₁ + (L₂ + L₃)) (by simp [M₁]) hMlen
    have hidx_goal : p.length + L₁ + L₂ + L₃ = p.length + (L₁ + (L₂ + L₃)) := by omega
    simp only [hidx_goal]; rw [hm.1, hm.2]; simp only [hM1_eq, hM2_eq]
    rw [getElem_replicate_append_length L₁ c₁ _ (by simp),
      getElem_replicate_append_length L₂ c₂ _ (by simp)]
    have h3 : (List.replicate L₃ c₃ ++ [c₄])[L₃]'(by simp) =
        (List.replicate L₃ c₃ ++ [c₄])[L₃ + 0]'(by simp) := rfl
    rw [h3, getElem_replicate_append_length L₃ c₃ [c₄] (by simp)]
    have hM2_3 :
        ([c₀] ++ (List.replicate L₁ c₁ ++
          (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[L₁ + (L₂ + L₃)]'(by simp) =
        (List.replicate 1 c₀ ++ (List.replicate L₁ c₁ ++
          (List.replicate L₂ c₂ ++ List.replicate L₃ c₃)))[1 + (L₁ + (L₂ + (L₃ - 1)))]'(
          by simp; omega) := by congr 1; omega
    rw [hM2_3, getElem_replicate_append_length 1 c₀ _ (by simp; omega),
      getElem_replicate_append_length L₁ c₁ _ (by simp; omega),
      getElem_replicate_append_length L₂ c₂ _ (by simp; omega), List.getElem_replicate]
    exact h34.symm

private lemma getElem_pair_swap_eq {α : Type*} (u v : List α) (a a' : α)
    {k : ℕ} (hk : k < (u ++ a :: a' :: v).length) (hk1 : k ≠ u.length) (hk2 : k ≠ u.length + 1) :
    (u ++ a :: a' :: v)[k]'hk = (u ++ a' :: a :: v)[k]'(by simpa using hk) := by
  by_cases hlt : k < u.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hidx : k - u.length = (k - (u.length + 2)) + 2 := by omega
    simp [hidx]

private lemma getElem_double_pair_swap_eq {α : Type*} (u v w : List α) (a a' b b' : α)
    {k : ℕ} (hk : k < (u ++ a :: a' :: v ++ b :: b' :: w).length)
    (hk1 : k ≠ u.length) (hk2 : k ≠ u.length + 1)
    (hk3 : k ≠ u.length + 2 + v.length) (hk4 : k ≠ u.length + 3 + v.length) :
    (u ++ a :: a' :: v ++ b :: b' :: w)[k]'hk =
      (u ++ a' :: a :: v ++ b' :: b :: w)[k]'(by simpa using hk) := by
  have hassoc1 : u ++ a :: a' :: v ++ b :: b' :: w = u ++ ((a :: a' :: v) ++ (b :: b' :: w)) := by
    simp only [List.append_assoc]
  have hassoc2 : u ++ a' :: a :: v ++ b' :: b :: w = u ++ ((a' :: a :: v) ++ (b' :: b :: w)) := by
    simp only [List.append_assoc]
  have hk' : k < (u ++ ((a :: a' :: v) ++ (b :: b' :: w))).length := by simpa [hassoc1] using hk
  simp only [hassoc1, hassoc2]
  by_cases hlt1 : k < u.length
  · rw [List.getElem_append_left hlt1, List.getElem_append_left hlt1]
  · have hle1 : u.length ≤ k := by omega
    rw [List.getElem_append_right hle1, List.getElem_append_right hle1]
    have hidx : k - u.length = (k - (u.length + 2)) + 2 := by omega
    by_cases hlt2 : k - u.length < (a :: a' :: v).length
    · rw [List.getElem_append_left hlt2,
        List.getElem_append_left (by simp only [List.length_cons] at hlt2 ⊢; omega)]
      simp [hidx]
    · simp only [List.length_cons] at hlt2
      have hle2 : (a :: a' :: v).length ≤ k - u.length := by simp only [List.length_cons]; omega
      have hle2' : (a' :: a :: v).length ≤ k - u.length := by simp only [List.length_cons]; omega
      rw [List.getElem_append_right hle2, List.getElem_append_right hle2']
      simp only [List.length_cons]
      have hidx2 : k - u.length - (v.length + 1 + 1) =
          (k - (u.length + 4 + v.length)) + 2 := by omega
      simp [hidx2]

private lemma getElem_triple_rot_eq {α : Type*} (u v : List α) (a a' a'' : α)
    {k : ℕ} (hk : k < (u ++ a :: a' :: a'' :: v).length)
    (hk1 : k ≠ u.length) (hk2 : k ≠ u.length + 1) (hk3 : k ≠ u.length + 2) :
    (u ++ a :: a' :: a'' :: v)[k]'hk = (u ++ a' :: a'' :: a :: v)[k]'(by simpa using hk) := by
  by_cases hlt : k < u.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hidx : k - u.length = (k - (u.length + 3)) + 3 := by omega
    simp [hidx]

private lemma wordHammingDist_le_three_of_triple_rot {α : Type*} [DecidableEq α]
    {w₁ w₂ u v : List α} {a a' a'' : α}
    (hp : ({w₁, w₂} : Set (List α)) = {u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v}) :
    wordHammingDist w₁ w₂ ≤ 3 := by
  have h1 : w₁ ∈ ({u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} : Set _) := hp ▸ by simp
  have h2 : w₂ ∈ ({u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} : Set _) := hp ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · simp [wordHammingDist_self]
  · rw [wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
      wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_cons_cons,
      wordHammingDist_self, add_zero]
    split_ifs <;> omega
  · rw [wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
      wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_cons_cons,
      wordHammingDist_self, add_zero]
    split_ifs <;> omega
  · simp [wordHammingDist_self]

/-- Lemma III.4(i) (`\label{lem_twoseq}`): for $0 \le i < j < r(\mathbf{x})$, $\mathbf{x}^{(i)}$
and $\mathbf{x}^{(j)}$ satisfy Equation (4) if and only if $j = i + 2$, $l_{i+1} = 1$, and
$a_i = a_{i+2}$. -/
theorem delRun_eq_pair_swap_iff {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hij : i < j) (hj : j < runCount x) :
    (∃ u v : List α, ∃ a a' : α, a ≠ a' ∧
      delRun x i = u ++ a :: a' :: v ∧ delRun x j = u ++ a' :: a :: v) ↔
      ∃ _ : j = i + 2, ((runs x)[i + 1]'(by have := runCount_def x; omega)).length = 1 ∧
        ((runs x)[i]'(by have := runCount_def x; omega))[0]? =
          ((runs x)[i + 2]'(by have := runCount_def x; omega))[0]? := by
  have hj_rc := hj
  rw [runCount_def] at hj
  constructor
  · rintro ⟨u, v, a, a', ha, hxi, hxj⟩
    have hdist : wordHammingDist (delRun x i) (delRun x j) = 2 := by
      rw [hxi, hxj, wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
        wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self]
      simp [ha, ha.symm]
    rw [wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hij) hj_rc] at hdist
    have hj_eq : j = i + 2 := by omega
    subst hj_eq
    rcases delRun_pair_split_two x hj_rc with ⟨p, s, c₀, c₁, c₂, hc0, hc2, h01, h12, hsp1, hsp2⟩
    let L₁ := ((runs x)[i + 1]'(by omega)).length
    have hL1_pos : 1 ≤ L₁ := one_le_run_length x (by rw [runCount_def]; omega)
    rcases two_diffs_of_split_two hL1_pos
      h01 h12 hsp1 hsp2 with ⟨hdiff0, hdiff1⟩
    have hlen_eq : (delRun x i).length = (delRun x (i + 2)).length := by
      have h1 := length_delRun x (show i < runCount x by rw [runCount_def]; omega)
      have h2 := length_delRun x hj_rc; omega
    have hmem : ∀ k : ℕ, (hk : k < (delRun x i).length) →
        (delRun x i)[k]'hk ≠ (delRun x (i + 2))[k]'(by omega) →
        k = u.length ∨ k = u.length + 1 := fun k hk hne ↦ by
      by_contra hnot; apply hne; simp only [hxi, hxj]
      exact getElem_pair_swap_eq u v a a' (by rw [← hxi]; exact hk) (by omega) (by omega)
    have hm0 := hmem p.length (by rw [hsp1]; simp) hdiff0
    have hm1 := hmem (p.length + L₁) (by rw [hsp1]; simp [L₁]) hdiff1
    have hL1_eq : L₁ = 1 := by omega
    have hu_eq : u.length = p.length := by omega
    rcases cancel_prefix_of_take_eq hu_eq (by simpa [List.append_assoc] using hxi.symm.trans hsp1 :
      u ++ (a :: a' :: v) = p ++ ((List.replicate L₁ c₁ ++ [c₂]) ++ s)) with ⟨rfl, hcan1⟩
    have hcan2 := List.append_cancel_left (by simpa [L₁, hL1_eq] using hxj.symm.trans hsp2 :
      u ++ a' :: a :: v = u ++ c₀ :: c₁ :: s)
    simp only [L₁, hL1_eq, List.replicate_one, List.singleton_append,
      List.cons.injEq] at hcan1 hcan2
    rcases hcan1 with ⟨rfl, rfl, _⟩; rcases hcan2 with ⟨rfl, _, _⟩
    exact ⟨rfl, hL1_eq, by rw [hc0, hc2]⟩
  · rintro ⟨rfl, hl1, ha02⟩
    rcases delRun_pair_split_two x hj_rc with ⟨p, s, c₀, c₁, c₂, hc0, hc2, h01, _, hsp1, hsp2⟩
    have hc02 : c₀ = c₂ := Option.some.inj (hc0.symm.trans (ha02.trans hc2)); subst hc02
    exact ⟨p, s, c₁, c₀, h01.symm, by simpa [hl1] using hsp1, by simpa [hl1] using hsp2⟩

/-- Lemma III.4(ii) (`\label{lem_twoseq}`): for $0 \le i < j < r(\mathbf{x})$, $\mathbf{x}^{(i)}$
and $\mathbf{x}^{(j)}$ satisfy Equation (5) if and only if $j = i + 4$, $l_{i+1} = l_{i+3} = 1$,
and $a_i = a_{i+2} = a_{i+4}$. -/
theorem delRun_eq_double_pair_swap_iff {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hij : i < j) (hj : j < runCount x) :
    (∃ u v w : List α, ∃ a a' b b' : α, a ≠ a' ∧ b ≠ b' ∧
      delRun x i = u ++ a :: a' :: v ++ b :: b' :: w ∧
      delRun x j = u ++ a' :: a :: v ++ b' :: b :: w) ↔
      ∃ _ : j = i + 4, ((runs x)[i + 1]'(by have := runCount_def x; omega)).length = 1 ∧
        ((runs x)[i + 3]'(by have := runCount_def x; omega)).length = 1 ∧
        ((runs x)[i]'(by have := runCount_def x; omega))[0]? =
          ((runs x)[i + 2]'(by have := runCount_def x; omega))[0]? ∧
        ((runs x)[i + 2]'(by have := runCount_def x; omega))[0]? =
          ((runs x)[i + 4]'(by have := runCount_def x; omega))[0]? := by
  have hj_rc := hj
  rw [runCount_def] at hj
  constructor
  · rintro ⟨u, v, w, a, a', b, b', ha, hb, hxi, hxj⟩
    have hdist : wordHammingDist (delRun x i) (delRun x j) = 4 := by
      have h1 : u ++ a :: a' :: v ++ b :: b' :: w =
          (u ++ a :: a' :: v) ++ (b :: b' :: w) := by simp
      have h2 : u ++ a' :: a :: v ++ b' :: b :: w =
          (u ++ a' :: a :: v) ++ (b' :: b :: w) := by simp
      rw [hxi, hxj, h1, h2, wordHammingDist_append_add (by simp),
        wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
        wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self,
        wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self]
      simp [ha, ha.symm, hb, hb.symm]
    rw [wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hij) hj_rc] at hdist
    have hj_eq : j = i + 4 := by omega
    subst hj_eq
    rcases delRun_pair_split_four x hj_rc with
      ⟨p, s, c₀, c₁, c₂, c₃, c₄, hc0, hc2, hc4, h01, h12, h23, h34, hsp1, hsp2⟩
    let L₁ := ((runs x)[i + 1]'(by omega)).length
    let L₂ := ((runs x)[i + 2]'(by omega)).length
    let L₃ := ((runs x)[i + 3]'(by omega)).length
    have hL1_pos : 1 ≤ L₁ := one_le_run_length x (by rw [runCount_def]; omega)
    have hL2_pos : 1 ≤ L₂ := one_le_run_length x (by rw [runCount_def]; omega)
    have hL3_pos : 1 ≤ L₃ := one_le_run_length x (by rw [runCount_def]; omega)
    rcases four_diffs_of_split_four hL1_pos hL2_pos hL3_pos
      h01 h12 h23 h34 hsp1 hsp2 with ⟨hdiff0, hdiff1, hdiff2, hdiff3⟩
    have hlen_eq : (delRun x i).length = (delRun x (i + 4)).length := by
      have h1 := length_delRun x (show i < runCount x by rw [runCount_def]; omega)
      have h2 := length_delRun x hj_rc; omega
    have hmem4 : ∀ k : ℕ, (hk : k < (delRun x i).length) →
        (delRun x i)[k]'hk ≠ (delRun x (i + 4))[k]'(by omega) →
        k = u.length ∨ k = u.length + 1 ∨
          k = u.length + 2 + v.length ∨ k = u.length + 3 + v.length := fun k hk hne ↦ by
      by_contra hnot; apply hne; simp only [hxi, hxj]
      exact getElem_double_pair_swap_eq u v w a a' b b' (by rw [← hxi]; exact hk)
        (by omega) (by omega) (by omega) (by omega)
    have hm0 := hmem4 p.length (by rw [hsp1]; simp) hdiff0
    have hm1 := hmem4 (p.length + L₁) (by rw [hsp1]; simp [L₁]) hdiff1
    have hm2 := hmem4 (p.length + L₁ + L₂) (by rw [hsp1]; simp [L₁, L₂]; omega) hdiff2
    have hm3 := hmem4 (p.length + L₁ + L₂ + L₃) (by rw [hsp1]; simp [L₁, L₂, L₃]; omega) hdiff3
    have hL1_eq : L₁ = 1 := by omega
    have hL3_eq : L₃ = 1 := by omega
    have hu_eq : u.length = p.length := by omega
    have hv_eq : v.length = L₂ - 1 := by omega
    rcases cancel_prefix_of_take_eq hu_eq
      (by simpa [List.append_assoc] using hxi.symm.trans hsp1 :
        u ++ (a :: a' :: v ++ b :: b' :: w) = p ++ ((List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++
          List.replicate L₃ c₃ ++ [c₄]) ++ s)) with ⟨rfl, hright1⟩
    have hrep2 : List.replicate L₂ c₂ = c₂ :: List.replicate (L₂ - 1) c₂ := by
      cases h : L₂ with | zero => omega | succ _ => simp [List.replicate_succ]
    have hcons_rep2 : ∀ m : ℕ, c₂ :: List.replicate m c₂ = List.replicate m c₂ ++ [c₂] := fun m ↦ by
      rw [← List.replicate_succ, List.replicate_succ']
    have hcan1 : a :: a' :: (v ++ b :: b' :: w) =
        c₁ :: c₂ :: (List.replicate (L₂ - 1) c₂ ++ c₃ :: c₄ :: s) := by
      simpa [L₁, L₂, L₃, hL1_eq, hL3_eq, hrep2, List.append_assoc] using hright1
    have hcan2 : a' :: a :: (v ++ b' :: b :: w) =
        c₀ :: c₁ :: (List.replicate (L₂ - 1) c₂ ++ c₂ :: c₃ :: s) := by
      simpa [L₁, L₂, L₃, hL1_eq, hL3_eq, hrep2, hcons_rep2, List.append_assoc] using
        hxj.symm.trans hsp2
    simp only [List.cons.injEq] at hcan1 hcan2
    rcases hcan1 with ⟨rfl, rfl, hrest1⟩; rcases hcan2 with ⟨rfl, _, hrest2⟩
    have hv_eq' : v.length = (List.replicate (L₂ - 1) a').length := by simp [hv_eq]
    rcases cancel_prefix_of_take_eq hv_eq' hrest1 with ⟨_, htail1⟩
    rcases cancel_prefix_of_take_eq hv_eq' hrest2 with ⟨_, htail2⟩
    simp only [List.cons.injEq] at htail1 htail2
    rcases htail1 with ⟨rfl, rfl, _⟩; rcases htail2 with ⟨rfl, _, _⟩
    exact ⟨rfl, hL1_eq, hL3_eq, by rw [hc0, hc2], by rw [hc2, hc4]⟩
  · rintro ⟨rfl, hl1, hl3, ha02, ha24⟩
    rcases delRun_pair_split_four x hj_rc with
      ⟨p, s, c₀, c₁, c₂, c₃, c₄, hc0, hc2, hc4, h01, _, h23, _, hsp1, hsp2⟩
    have hc02 : c₀ = c₂ := Option.some.inj (hc0.symm.trans (ha02.trans hc2))
    have hc24 : c₂ = c₄ := Option.some.inj (hc2.symm.trans (ha24.trans hc4))
    subst hc02 hc24
    have hl2 : 1 ≤ ((runs x)[i + 2]'(by omega)).length :=
      one_le_run_length x (by rw [runCount_def]; omega)
    have hrep2 : List.replicate ((runs x)[i + 2]'(by omega)).length c₀ =
        c₀ :: List.replicate (((runs x)[i + 2]'(by omega)).length - 1) c₀ := by
      cases h : ((runs x)[i + 2]'(by omega)).length with
      | zero => omega
      | succ _ => simp [List.replicate_succ]
    have hcons_rep : ∀ m : ℕ, c₀ :: List.replicate m c₀ = List.replicate m c₀ ++ [c₀] := fun m ↦ by
      rw [← List.replicate_succ, List.replicate_succ']
    refine ⟨p, List.replicate (((runs x)[i + 2]'(by omega)).length - 1) c₀, s, c₁, c₀, c₃, c₀,
      h01.symm, h23.symm, ?_, ?_⟩
    · simpa [hl1, hl3, hrep2, List.append_assoc] using hsp1
    · simpa [hl1, hl3, hrep2, hcons_rep, List.append_assoc] using hsp2

/-- Lemma III.4(iii) (`\label{lem_twoseq}`, corrected for $q > 2$):
for $0 \le i < j < r(\mathbf{x})$, $\mathbf{x}^{(i)}$ and $\mathbf{x}^{(j)}$ satisfy Equation (6)
if and only if either ($j = i + 2$, $l_{i+1} = 2$, $a_i = a_{i+2}$) or ($j = i + 3$,
$l_{i+1} = l_{i+2} = 1$, $a_i = a_{i+3}$). -/
theorem delRun_eq_triple_rot_iff {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hij : i < j) (hj : j < runCount x) :
    (∃ u v : List α, ∃ a a' a'' : α, a ≠ a' ∧ a ≠ a'' ∧
      ({delRun x i, delRun x j} : Set (List α)) =
        {u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v}) ↔
      (∃ _ : j = i + 2, ((runs x)[i + 1]'(by have := runCount_def x; omega)).length = 2 ∧
        ((runs x)[i]'(by have := runCount_def x; omega))[0]? =
          ((runs x)[i + 2]'(by have := runCount_def x; omega))[0]?) ∨
      (∃ _ : j = i + 3, ((runs x)[i + 1]'(by have := runCount_def x; omega)).length = 1 ∧
        ((runs x)[i + 2]'(by have := runCount_def x; omega)).length = 1 ∧
        ((runs x)[i]'(by have := runCount_def x; omega))[0]? =
          ((runs x)[i + 3]'(by have := runCount_def x; omega))[0]?) := by
  have hj_rc := hj
  rw [runCount_def] at hj
  constructor
  · rintro ⟨u, v, a, a', a'', ha1, ha2, hpair⟩
    have hne : delRun x i ≠ delRun x j := fun hEq ↦
      Nat.ne_of_lt hij (delRun_injective x (hij.trans hj_rc) hj_rc hEq)
    have hcases : (delRun x i = u ++ a :: a' :: a'' :: v ∧ delRun x j = u ++ a' :: a'' :: a :: v) ∨
        (delRun x i = u ++ a' :: a'' :: a :: v ∧ delRun x j = u ++ a :: a' :: a'' :: v) := by
      have hi_in : delRun x i ∈ ({u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} : Set _) :=
        hpair ▸ by simp
      have hj_in : delRun x j ∈ ({u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} : Set _) :=
        hpair ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_in hj_in
      rcases hi_in with h1 | h1 <;> rcases hj_in with h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact False.elim (hne (h1.trans h2.symm))
    have hdist : wordHammingDist (delRun x i) (delRun x j) = if a' = a'' then 2 else 3 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
          wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_cons_cons,
          wordHammingDist_self]
        by_cases hm : a' = a'' <;> simp [hm, ha1, ha2, ha2.symm]
      · rw [wordHammingDist_comm, h1, h2, wordHammingDist_append_add rfl, wordHammingDist_self,
          zero_add, wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_cons_cons,
          wordHammingDist_self]
        by_cases hm : a' = a'' <;> simp [hm, ha1, ha2, ha2.symm]
    rw [wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hij) hj_rc] at hdist
    have hj_cases : j = i + 2 ∨ j = i + 3 := by split_ifs at hdist <;> omega
    rcases hj_cases with hj2 | hj3
    · left
      subst hj2
      have ha_mid : a' = a'' := by by_contra hne_mid; simp [hne_mid] at hdist
      subst ha_mid
      rcases delRun_pair_split_two x hj_rc with ⟨p, s, c₀, c₁, c₂, hc0, hc2, h01, h12, hsp1, hsp2⟩
      let L₁ := ((runs x)[i + 1]'(by omega)).length
      have hL1_pos : 1 ≤ L₁ := one_le_run_length x (by rw [runCount_def]; omega)
      rcases two_diffs_of_split_two hL1_pos
        h01 h12 hsp1 hsp2 with ⟨hdiff0, hdiff1⟩
      have hlen_eq : (delRun x i).length = (delRun x (i + 2)).length := by
        have h1 := length_delRun x (show i < runCount x by rw [runCount_def]; omega)
        have h2 := length_delRun x hj_rc; omega
      have hmem2 : ∀ k : ℕ, (hk : k < (delRun x i).length) →
          (delRun x i)[k]'hk ≠ (delRun x (i + 2))[k]'(by omega) →
          k = u.length ∨ k = u.length + 2 := fun k hk hne' ↦ by
        by_contra hnot; apply hne'
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2]
          by_cases hk1 : k = u.length + 1
          · subst hk1; simp [List.getElem_append_right]
          · exact getElem_triple_rot_eq u v a a' a' (by rw [← h1]; exact hk)
              (by omega) hk1 (by omega)
        · simp only [h1, h2]
          by_cases hk1 : k = u.length + 1
          · subst hk1; simp [List.getElem_append_right]
          · exact (getElem_triple_rot_eq u v a a' a' (by rw [← h2]; exact hlen_eq ▸ hk)
              (by omega) hk1 (by omega)).symm
      have hm0 := hmem2 p.length (by rw [hsp1]; simp) hdiff0
      have hm1 := hmem2 (p.length + L₁) (by rw [hsp1]; simp [L₁]) hdiff1
      have hL1_eq : L₁ = 2 := by omega
      have hu_eq : u.length = p.length := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : u ++ (a :: a' :: a' :: v) = p ++ ((List.replicate L₁ c₁ ++ [c₂]) ++ s) := by
          simpa [List.append_assoc] using h1.symm.trans hsp1
        rcases cancel_prefix_of_take_eq hu_eq h1' with ⟨rfl, hcan1⟩
        have hcan2 : a' :: a' :: a :: v = c₀ :: c₁ :: c₁ :: s := by
          simpa [L₁, hL1_eq] using h2.symm.trans hsp2
        simp only [L₁, hL1_eq, List.replicate_succ, List.replicate_zero, List.cons_append,
          List.nil_append, List.cons.injEq] at hcan1 hcan2
        rcases hcan1 with ⟨rfl, rfl, rfl, _⟩; rcases hcan2 with ⟨rfl, _, _, _⟩
        exact ⟨rfl, hL1_eq, by rw [hc0, hc2]⟩
      · have h1' : u ++ (a' :: a' :: a :: v) = p ++ ((List.replicate L₁ c₁ ++ [c₂]) ++ s) := by
          simpa [List.append_assoc] using h1.symm.trans hsp1
        rcases cancel_prefix_of_take_eq hu_eq h1' with ⟨rfl, hcan1⟩
        have hcan2 : a :: a' :: a' :: v = c₀ :: c₁ :: c₁ :: s := by
          simpa [L₁, hL1_eq] using h2.symm.trans hsp2
        simp only [L₁, hL1_eq, List.replicate_succ, List.replicate_zero, List.cons_append,
          List.nil_append, List.cons.injEq] at hcan1 hcan2
        rcases hcan1 with ⟨rfl, _, rfl, _⟩; rcases hcan2 with ⟨rfl, _, _, _⟩
        exact ⟨rfl, hL1_eq, by rw [hc0, hc2]⟩
    · right
      subst hj3
      rcases delRun_pair_split_three x hj_rc with
        ⟨p, s, c₀, c₁, c₂, c₃, hc0, hc3, h01, h12, h23, hsp1, hsp2⟩
      let L₁ := ((runs x)[i + 1]'(by omega)).length
      let L₂ := ((runs x)[i + 2]'(by omega)).length
      have hL1_pos : 1 ≤ L₁ := one_le_run_length x (by rw [runCount_def]; omega)
      have hL2_pos : 1 ≤ L₂ := one_le_run_length x (by rw [runCount_def]; omega)
      rcases three_diffs_of_split_three hL1_pos hL2_pos
        h01 h12 h23 hsp1 hsp2 with ⟨hdiff0, hdiff1, hdiff2⟩
      have hlen_eq : (delRun x i).length = (delRun x (i + 3)).length := by
        have h1 := length_delRun x (show i < runCount x by rw [runCount_def]; omega)
        have h2 := length_delRun x hj_rc; omega
      have hmem3 : ∀ k : ℕ, (hk : k < (delRun x i).length) →
          (delRun x i)[k]'hk ≠ (delRun x (i + 3))[k]'(by omega) →
          k = u.length ∨ k = u.length + 1 ∨ k = u.length + 2 := fun k hk hne' ↦ by
        by_contra hnot; apply hne'
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2]
          exact getElem_triple_rot_eq u v a a' a'' (by rw [← h1]; exact hk)
            (by omega) (by omega) (by omega)
        · simp only [h1, h2]
          exact (getElem_triple_rot_eq u v a a' a'' (by rw [← h2]; exact hlen_eq ▸ hk)
            (by omega) (by omega) (by omega)).symm
      have hm0 := hmem3 p.length (by rw [hsp1]; simp) hdiff0
      have hm1 := hmem3 (p.length + L₁) (by rw [hsp1]; simp [L₁]) hdiff1
      have hm2 := hmem3 (p.length + L₁ + L₂) (by rw [hsp1]; simp [L₁, L₂]; omega) hdiff2
      have hL1_eq : L₁ = 1 := by omega
      have hL2_eq : L₂ = 1 := by omega
      have hu_eq : u.length = p.length := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : u ++ (a :: a' :: a'' :: v) =
            p ++ ((List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ [c₃]) ++ s) := by
          simpa [List.append_assoc] using h1.symm.trans hsp1
        rcases cancel_prefix_of_take_eq hu_eq h1' with ⟨rfl, hright1⟩
        have hcan1 : a :: a' :: a'' :: v = c₁ :: c₂ :: c₃ :: s := by
          simpa [L₁, L₂, hL1_eq, hL2_eq, List.append_assoc] using hright1
        have hcan2 : a' :: a'' :: a :: v = c₀ :: c₁ :: c₂ :: s := by
          simpa [L₁, L₂, hL1_eq, hL2_eq, List.append_assoc] using h2.symm.trans hsp2
        simp only [List.cons.injEq] at hcan1 hcan2
        rcases hcan1 with ⟨rfl, rfl, _, _⟩; rcases hcan2 with ⟨_, _, h_eq, _⟩
        exact False.elim (ha1 h_eq)
      · have h1' : u ++ (a' :: a'' :: a :: v) =
            p ++ ((List.replicate L₁ c₁ ++ List.replicate L₂ c₂ ++ [c₃]) ++ s) := by
          simpa [List.append_assoc] using h1.symm.trans hsp1
        rcases cancel_prefix_of_take_eq hu_eq h1' with ⟨rfl, hright1⟩
        have hcan1 : a' :: a'' :: a :: v = c₁ :: c₂ :: c₃ :: s := by
          simpa [L₁, L₂, hL1_eq, hL2_eq, List.append_assoc] using hright1
        have hcan2 : a :: a' :: a'' :: v = c₀ :: c₁ :: c₂ :: s := by
          simpa [L₁, L₂, hL1_eq, hL2_eq, List.append_assoc] using h2.symm.trans hsp2
        simp only [List.cons.injEq] at hcan1 hcan2
        rcases hcan1 with ⟨rfl, rfl, h_a_c3, _⟩; rcases hcan2 with ⟨rfl, _, _, _⟩
        exact ⟨rfl, hL1_eq, hL2_eq, by rw [hc0, hc3, h_a_c3]⟩
  · rintro (⟨rfl, hl1, ha02⟩ | ⟨rfl, hl1, hl2, ha03⟩)
    · rcases delRun_pair_split_two x hj_rc with ⟨p, s, c₀, c₁, c₂, hc0, hc2, h01, _, hsp1, hsp2⟩
      have hc02 : c₀ = c₂ := Option.some.inj (hc0.symm.trans (ha02.trans hc2)); subst hc02
      refine ⟨p, s, c₀, c₁, c₁, h01, h01, ?_⟩
      have h1 : delRun x i = p ++ c₁ :: c₁ :: c₀ :: s := by simpa [hl1] using hsp1
      have h2 : delRun x (i + 2) = p ++ c₀ :: c₁ :: c₁ :: s := by simpa [hl1] using hsp2
      rw [h1, h2]; exact Set.pair_comm _ _
    · rcases delRun_pair_split_three x hj_rc with
        ⟨p, s, c₀, c₁, c₂, c₃, hc0, hc3, h01, _, h23, hsp1, hsp2⟩
      have hc03 : c₀ = c₃ := Option.some.inj (hc0.symm.trans (ha03.trans hc3)); subst hc03
      refine ⟨p, s, c₀, c₁, c₂, h01, h23.symm, ?_⟩
      have h1 : delRun x i = p ++ c₁ :: c₂ :: c₀ :: s := by
        simpa [hl1, hl2, List.append_assoc] using hsp1
      have h2 : delRun x (i + 3) = p ++ c₀ :: c₁ :: c₂ :: s := by
        simpa [hl1, hl2, List.append_assoc] using hsp2
      rw [h1, h2]; exact Set.pair_comm _ _

/-- Exact size of pairwise intersections $|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)}) \cap
\mathcal{T}_{\le 1}(\mathbf{x}^{(j)})|$ for $0 \le i < j < r(\mathbf{x})$. -/
theorem card_transBall_one_delRun_inter_eq {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hij : i < j) (hj : j < runCount x) :
    #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) =
      (if j = i + 2 ∧ i + 1 ∈ runIdxOnePrime x then 2 else 0) +
        (if j = i + 4 ∧ i ∈ runIdxOnePair x then 2 else 0) +
        (if j = i + 2 ∧ i ∈ runIdxTwoIn x then 1 else 0) +
        (if j = i + 3 ∧ i ∈ runIdxThreeIn x then 1 else 0) := by
  have hne : delRun x i ≠ delRun x j := fun hEq ↦
    Nat.ne_of_lt hij (delRun_injective x (hij.trans hj) hj hEq)
  have hp1 : (j = i + 2 ∧ i + 1 ∈ runIdxOnePrime x) ↔
      ∃ u v : List α, ∃ a a' : α, a ≠ a' ∧
        delRun x i = u ++ a :: a' :: v ∧ delRun x j = u ++ a' :: a :: v := by
    rw [delRun_eq_pair_swap_iff x hij hj, mem_runIdxOnePrime]
    exact ⟨fun ⟨hj_eq, _, _, hl1, ha02⟩ ↦ ⟨hj_eq, hl1, ha02⟩,
      fun ⟨hj_eq, hl1, ha02⟩ ↦ ⟨hj_eq, by omega, by omega, hl1, ha02⟩⟩
  have hp2 : (j = i + 4 ∧ i ∈ runIdxOnePair x) ↔
      ∃ u v w : List α, ∃ a a' b b' : α, a ≠ a' ∧ b ≠ b' ∧
        delRun x i = u ++ a :: a' :: v ++ b :: b' :: w ∧
        delRun x j = u ++ a' :: a :: v ++ b' :: b :: w := by
    rw [delRun_eq_double_pair_swap_iff x hij hj, mem_runIdxOnePair]
    exact ⟨fun ⟨hj_eq, _, hl1, hl3, ha02, ha24⟩ ↦ ⟨hj_eq, hl1, hl3, ha02, ha24⟩,
      fun ⟨hj_eq, hl1, hl3, ha02, ha24⟩ ↦ ⟨hj_eq, by omega, hl1, hl3, ha02, ha24⟩⟩
  have hp3 : ((j = i + 2 ∧ i ∈ runIdxTwoIn x) ∨ (j = i + 3 ∧ i ∈ runIdxThreeIn x)) ↔
      ∃ u v : List α, ∃ a a' a'' : α, a ≠ a' ∧ a ≠ a'' ∧
        ({delRun x i, delRun x j} : Set (List α)) =
          {u ++ a :: a' :: a'' :: v, u ++ a' :: a'' :: a :: v} := by
    rw [delRun_eq_triple_rot_iff x hij hj, mem_runIdxTwoIn, mem_runIdxThreeIn]
    constructor
    · rintro (⟨hj_eq, _, hl1, ha02⟩ | ⟨hj_eq, _, hl1, hl2, ha03⟩)
      · exact Or.inl ⟨hj_eq, hl1, ha02⟩
      · exact Or.inr ⟨hj_eq, hl1, hl2, ha03⟩
    · rintro (⟨hj_eq, hl1, ha02⟩ | ⟨hj_eq, hl1, hl2, ha03⟩)
      · exact Or.inl ⟨hj_eq, by omega, hl1, ha02⟩
      · exact Or.inr ⟨hj_eq, by omega, hl1, hl2, ha03⟩
  have hle2 := card_transBall_one_inter_le_two (x := delRun x i) (y := delRun x j) hne
  by_cases c1 : j = i + 2 ∧ i + 1 ∈ runIdxOnePrime x
  · have h2 := (card_transBall_one_inter_eq_two_iff hne).mpr (Or.inl (hp1.mp c1))
    rcases c1 with ⟨rfl, hp⟩
    have nc3 : i ∉ runIdxTwoIn x := fun hi2 ↦ by
      have h1 := (mem_runIdxOnePrime.mp hp).2.2.1
      have h2' := (mem_runIdxTwoIn.mp hi2).2.1; omega
    simp [hp, nc3, h2]
  · by_cases c2 : j = i + 4 ∧ i ∈ runIdxOnePair x
    · have h2 := (card_transBall_one_inter_eq_two_iff hne).mpr (Or.inr (hp2.mp c2))
      rcases c2 with ⟨rfl, hp⟩; simp [hp, h2]
    · by_cases c3 : j = i + 2 ∧ i ∈ runIdxTwoIn x
      · have h1 := (card_transBall_one_inter_eq_one_iff hne).mpr (hp3.mp (Or.inl c3))
        rcases c3 with ⟨rfl, hp⟩
        have nc1 : i + 1 ∉ runIdxOnePrime x := fun hp' ↦ by
          have h1' := (mem_runIdxOnePrime.mp hp').2.2.1
          have h2' := (mem_runIdxTwoIn.mp hp).2.1; omega
        simp [hp, nc1, h1]
      · by_cases c4 : j = i + 3 ∧ i ∈ runIdxThreeIn x
        · have h1 := (card_transBall_one_inter_eq_one_iff hne).mpr (hp3.mp (Or.inr c4))
          rcases c4 with ⟨rfl, hp⟩; simp [hp, h1]
        · have hne2 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) ≠ 2 := fun h2 ↦ by
            rcases (card_transBall_one_inter_eq_two_iff hne).mp h2 with h | h
            · exact c1 (hp1.mpr h)
            · exact c2 (hp2.mpr h)
          have hne1 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) ≠ 1 := fun h1 ↦ by
            rcases hp3.mpr ((card_transBall_one_inter_eq_one_iff hne).mp h1) with h | h
            · exact c3 h
            · exact c4 h
          have h0 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) = 0 := by omega
          simp [c1, c2, c3, c4, h0]

private lemma sum_Ico_ite_and (a b c : ℕ) (P : Prop) [Decidable P] (v : ℕ) :
    (∑ j ∈ Finset.Ico a b, if j = c ∧ P then v else 0) =
      if c ∈ Finset.Ico a b ∧ P then v else 0 := by
  by_cases hP : P
  · by_cases hc : c ∈ Finset.Ico a b <;> simp [hP, hc]
  · simp [hP]

private lemma sum_range_Ico_ite_eq (r d v : ℕ) (hd : 1 ≤ d) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
      if j = i + d ∧ P i then v else 0) =
      v * #((Finset.range r).filter (fun i ↦ i + d < r ∧ P i)) := by
  have hinner : ∀ i ∈ Finset.range r,
      (∑ j ∈ Finset.Ico (i + 1) r, if j = i + d ∧ P i then v else 0) =
        if i + d < r ∧ P i then v else 0 := fun i _ ↦ by
    rw [sum_Ico_ite_and]
    have hle : i + 1 ≤ i + d := by omega
    by_cases hp : i + d < r ∧ P i
    · have hid : i + d ∈ Finset.Ico (i + 1) r := Finset.mem_Ico.mpr ⟨hle, hp.1⟩
      simp [hp, hid]
    · simp [Finset.mem_Ico, hle, hp]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Nat.mul_comm]

/-- Equation (11) (`\label{eq_part2}`, corrected for $q > 2$):
$\sum_{0 \le i < j < r(\mathbf{x})} |\mathcal{T}_{\le 1}(\mathbf{x}^{(i)}) \cap
\mathcal{T}_{\le 1}(\mathbf{x}^{(j)})| =
2 r_1' + 2 r_1^{\mathrm{pair}} + r_2^{\mathrm{in}} + r_3^{\mathrm{in}}$. -/
theorem sum_card_transBall_one_delRun_inter {α : Type*} [DecidableEq α] (x : List α) :
    ∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
        #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) =
      2 * rOnePrime x + 2 * rOnePair x + rTwoIn x + rThreeIn x := by
  set r := runCount x
  have hrew :
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
        #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) =
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
        if j = i + 2 ∧ i + 1 ∈ runIdxOnePrime x then 2 else 0) +
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
        if j = i + 4 ∧ i ∈ runIdxOnePair x then 2 else 0) +
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
        if j = i + 2 ∧ i ∈ runIdxTwoIn x then 1 else 0) +
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
        if j = i + 3 ∧ i ∈ runIdxThreeIn x then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact card_transBall_one_delRun_inter_eq x
      (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  rw [hrew, sum_range_Ico_ite_eq r 2 2 (by omega), sum_range_Ico_ite_eq r 4 2 (by omega),
    sum_range_Ico_ite_eq r 2 1 (by omega), sum_range_Ico_ite_eq r 3 1 (by omega)]
  simp only [Nat.one_mul]
  have hc1 : #((Finset.range r).filter (fun i ↦ i + 2 < r ∧ i + 1 ∈ runIdxOnePrime x)) =
      rOnePrime x := by
    have himg : ((Finset.range r).filter (fun i ↦ i + 2 < r ∧ i + 1 ∈ runIdxOnePrime x)).image
        (· + 1) = runIdxOnePrime x := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨i, ⟨_, _, hp⟩, hik⟩ ↦ hik ▸ hp, fun hp ↦ ?_⟩
      rcases mem_runIdxOnePrime.mp hp with ⟨hk0, hk1, _, _⟩
      exact ⟨k - 1, ⟨by omega, by omega, by rwa [show k - 1 + 1 = k by omega]⟩, by omega⟩
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)] at hcard
    exact hcard
  have hc2 : #((Finset.range r).filter (fun i ↦ i + 4 < r ∧ i ∈ runIdxOnePair x)) =
      rOnePair x := by
    rw [rOnePair_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2.2, fun hp ↦ ⟨by have := (mem_runIdxOnePair.mp hp).1; omega,
      (mem_runIdxOnePair.mp hp).1, hp⟩⟩
  have hc3 : #((Finset.range r).filter (fun i ↦ i + 2 < r ∧ i ∈ runIdxTwoIn x)) =
      rTwoIn x := by
    rw [rTwoIn_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2.2, fun hp ↦ ⟨by have := (mem_runIdxTwoIn.mp hp).1; omega,
      (mem_runIdxTwoIn.mp hp).1, hp⟩⟩
  have hc4 : #((Finset.range r).filter (fun i ↦ i + 3 < r ∧ i ∈ runIdxThreeIn x)) =
      rThreeIn x := by
    rw [rThreeIn_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2.2, fun hp ↦ ⟨by have := (mem_runIdxThreeIn.mp hp).1; omega,
      (mem_runIdxThreeIn.mp hp).1, hp⟩⟩
  rw [hc1, hc2, hc3, hc4]

/-! ### Section 5: Triple intersections of run-deletion balls (Lemma III.5 and Equation (12)) -/

/-- Lemma III.5 (`\label{lem_threeseq}`, nonemptiness characterization): for
$0 \le i < j < k < r(\mathbf{x})$,
$\mathcal{T}_{\le 1}(\mathbf{x}^{(i)}) \cap \mathcal{T}_{\le 1}(\mathbf{x}^{(j)}) \cap
\mathcal{T}_{\le 1}(\mathbf{x}^{(k)}) \ne \emptyset$ if and only if $j = i + 2$, $k = i + 4$, and
$i \in \mathcal{R}_1^{\mathrm{pair}}$ ($l_{i+1} = l_{i+3} = 1$ and $a_i = a_{i+2} = a_{i+4}$). -/
theorem inter_three_transBall_delRun_nonempty_iff {α : Type*} [DecidableEq α] (x : List α)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < runCount x) :
    (transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩
        transBall 1 (delRun x k)).Nonempty ↔
      j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x := by
  have hk_rc := hk
  rw [runCount_def] at hk
  constructor
  · rintro ⟨z, hz⟩
    simp only [Finset.mem_inter] at hz; rcases hz with ⟨⟨hzi, hzj⟩, hzk⟩
    have gij := gap_bounds_of_mem_transBall_inter x hij (hjk.trans hk_rc) hzi hzj
    have gjk := gap_bounds_of_mem_transBall_inter x hjk hk_rc hzj hzk
    have gik := gap_bounds_of_mem_transBall_inter x (hij.trans hjk) hk_rc hzi hzk
    have hj_eq : j = i + 2 := by omega
    have hk_eq : k = i + 4 := by omega
    subst hj_eq hk_eq
    have hne_ik : delRun x i ≠ delRun x (i + 4) := fun hEq ↦
      by have := delRun_injective x (by rw [runCount_def]; omega : i < runCount x) hk_rc hEq; omega
    have hle2 := card_transBall_one_inter_le_two (x := delRun x i) (y := delRun x (i + 4)) hne_ik
    have hpos : 1 ≤ #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 4))) :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzi, hzk⟩⟩
    have hnot1 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 4))) ≠ 1 := fun h1 ↦ by
      rcases (card_transBall_one_inter_eq_one_iff hne_ik).mp h1 with
        ⟨_, _, _, _, _, _, _, hp⟩
      have hd := wordHammingDist_delRun_eq_sub x (i := i) (j := i + 4) (by omega) hk_rc
      have hle3 := wordHammingDist_le_three_of_triple_rot hp; omega
    have h2 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 4))) = 2 := by omega
    rcases (card_transBall_one_inter_eq_two_iff hne_ik).mp h2 with
      ⟨u, v, a, a', ha, h1', h2'⟩ | ⟨u, v, w, a, a', b, b', ha, hb, h1', h2'⟩
    · have hd := wordHammingDist_delRun_eq_sub x (i := i) (j := i + 4) (by omega) hk_rc
      rw [h1', h2', wordHammingDist_append_add rfl, wordHammingDist_self, zero_add,
        wordHammingDist_cons_cons, wordHammingDist_cons_cons, wordHammingDist_self] at hd
      simp [ha, ha.symm] at hd
    · rcases (delRun_eq_double_pair_swap_iff x (by omega : i < i + 4) hk_rc).mp
        ⟨u, v, w, a, a', b, b', ha, hb, h1', h2'⟩ with ⟨_, hl1, hl3, ha02, ha24⟩
      exact ⟨rfl, rfl, mem_runIdxOnePair.mpr ⟨hk_rc, hl1, hl3, ha02, ha24⟩⟩
  · rintro ⟨rfl, rfl, hp⟩
    rcases mem_runIdxOnePair.mp hp with ⟨hi4, hl1, hl3, ha02, ha24⟩
    have hi4' : i + 4 < (runs x).length := runCount_def x ▸ hi4
    rcases run_head_tail_three_spec x i (by omega) with
      ⟨c₀, c₁, c₂, hc0, hc1, hc2, hr0, hr1, hr2, hhd0, hhd2⟩
    rcases run_head_tail_spec x (by rw [runCount_def]; omega : i + 3 < runCount x) with
      ⟨c₃, hc3, hr3, _⟩
    rcases run_head_tail_spec x hi4 with ⟨c₄, hc4, _, hhd4⟩
    have hc02 : c₀ = c₂ := Option.some.inj (hc0.symm.trans (ha02.trans hc2))
    have hc24 : c₂ = c₄ := Option.some.inj (hc2.symm.trans (ha24.trans hc4))
    subst hc02 hc24
    have hrot0 := run_head_cons_tail_eq x (by rw [runCount_def]; omega) hr0
    have hrot2 := run_head_cons_tail_eq x (by rw [runCount_def]; omega) hr2
    have h01 := adj_run_head_ne x (k := i) (by rw [runCount_def]; omega) hc0 hc1
    have h03 := adj_run_head_ne x (k := i + 2) (by rw [runCount_def]; omega) hc2 hc3
    have hr1_eq : (runs x)[i + 1]'(by omega) = [c₁] := by rw [hr1, hl1, List.replicate_one]
    have hr3_eq : (runs x)[i + 3]'(by omega) = [c₃] := by rw [hr3, hl3, List.replicate_one]
    let u := ((runs x).take i).flatten ++ ((runs x)[i]'(by omega)).tail
    let v := ((runs x)[i + 2]'(by omega)).tail
    let w := ((runs x)[i + 4]'hi4').tail ++ ((runs x).drop (i + 5)).flatten
    have htake2 : (runs x).take (i + 2) =
        (runs x).take i ++ [(runs x)[i]'(by omega), (runs x)[i + 1]'(by omega)] := by
      rw [take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega), List.append_assoc]; rfl
    have htake4 : (runs x).take (i + 4) = (runs x).take i ++
        [(runs x)[i]'(by omega), (runs x)[i + 1]'(by omega),
         (runs x)[i + 2]'(by omega), (runs x)[i + 3]'(by omega)] := by
      rw [take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega),
        take_add_one_of_lt _ (by omega), take_add_one_of_lt _ (by omega),
        List.append_assoc, List.append_assoc, List.append_assoc]; rfl
    have hdrop1 : (runs x).drop (i + 1) = ((runs x)[i + 1]'(by omega)) ::
        ((runs x)[i + 2]'(by omega)) :: ((runs x)[i + 3]'(by omega)) ::
        ((runs x)[i + 4]'hi4') :: (runs x).drop (i + 5) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi4']
    have hdrop3 : (runs x).drop (i + 3) =
        ((runs x)[i + 3]'(by omega)) :: ((runs x)[i + 4]'hi4') :: (runs x).drop (i + 5) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi4']
    have hxi : delRun x i = u ++ c₁ :: c₀ :: (v ++ c₃ :: c₀ :: w) := by
      rw [delRun_eq_flatten_split x (by rw [runCount_def]; omega), hdrop1,
        List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, hr1_eq, hhd2, hr3_eq, hhd4]
      dsimp only [u, v, w]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hxj : delRun x (i + 2) = u ++ c₀ :: c₁ :: (v ++ c₃ :: c₀ :: w) := by
      rw [delRun_eq_flatten_split x (by rw [runCount_def]; omega), htake2, hdrop3,
        List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, List.flatten_cons, hhd0, hr1_eq, hr3_eq, hhd4]
      dsimp only [u, v, w]
      simp only [List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.cons_append, hrot0]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hxk : delRun x (i + 4) = (u ++ c₀ :: c₁ :: v) ++ c₀ :: c₃ :: w := by
      rw [delRun_eq_flatten_split x hi4, htake4,
        List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_cons, List.flatten_cons, List.flatten_cons, hhd0, hr1_eq, hhd2, hr3_eq,
        show i + 4 + 1 = i + 5 by omega]
      dsimp only [u, v, w]
      simp only [List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← List.cons_append, hrot0]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [← List.cons_append, hrot2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hxk_mid : delRun x (i + 2) = (u ++ c₀ :: c₁ :: v) ++ c₃ :: c₀ :: w := by simp [hxj]
    refine ⟨delRun x (i + 2), Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr (mem_transSphere1_iff_append.mpr
        ⟨u, v ++ c₃ :: c₀ :: w, c₁, c₀, h01.symm, hxi, hxj⟩)
    · exact self_mem_transBall 1 _
    · rw [transBall_one_eq, Finset.mem_insert]
      exact Or.inr (mem_transSphere1_iff_append.mpr
        ⟨u ++ c₀ :: c₁ :: v, w, c₀, c₃, h03, hxk, hxk_mid⟩)

/-- Lemma III.5 (`\label{lem_threeseq}`, cardinality): when $i \in \mathcal{R}_1^{\mathrm{pair}}$,
$|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)}) \cap \mathcal{T}_{\le 1}(\mathbf{x}^{(i+2)}) \cap
\mathcal{T}_{\le 1}(\mathbf{x}^{(i+4)})| = 1$. -/
theorem card_inter_three_transBall_delRun_eq_one {α : Type*} [DecidableEq α] (x : List α)
    {i : ℕ} (hi : i ∈ runIdxOnePair x) :
    #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) ∩
        transBall 1 (delRun x (i + 4))) = 1 := by
  rcases mem_runIdxOnePair.mp hi with ⟨hi4, hl1, _, ha02, _⟩
  have hne_ij : delRun x i ≠ delRun x (i + 2) := fun hEq ↦
    by have := delRun_injective x (by omega : i < runCount x) (by omega) hEq; omega
  rcases (delRun_eq_pair_swap_iff x (by omega : i < i + 2) (by omega)).mpr ⟨rfl, hl1, ha02⟩ with
    ⟨u, v, a, a', ha, hxi, hxj⟩
  have hij_inter : transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) =
      {delRun x i, delRun x (i + 2)} :=
    (transBall_one_inter_eq_pair_of_mem hne_ij
      (mem_transSphere1_iff_append.mpr ⟨u, v, a', a, ha.symm, hxj, hxi⟩)).1
  have hnot_i : delRun x i ∉ transBall 1 (delRun x (i + 4)) := by
    intro hmem
    have hd_le : wordHammingDist (delRun x (i + 4)) (delRun x i) ≤ 2 := by
      rw [transBall_one_eq, Finset.mem_insert] at hmem
      rcases hmem with (hEq | hsp)
      · rw [hEq, wordHammingDist_self]; omega
      · rcases mem_transSphere1_iff.mp hsp with ⟨m, hm, hEq_tr⟩
        rw [hEq_tr, wordHammingDist_transpose0_eq_two hm]
    have hd_eq := wordHammingDist_delRun_eq_sub x (i := i) (j := i + 4) (by omega) hi4
    rw [wordHammingDist_comm] at hd_le; omega
  rcases (inter_three_transBall_delRun_nonempty_iff x (by omega : i < i + 2)
    (by omega : i + 2 < i + 4) hi4).mpr ⟨rfl, rfl, hi⟩ with ⟨z, hz⟩
  have hsub : transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) ∩
      transBall 1 (delRun x (i + 4)) ⊆ {delRun x (i + 2)} := by
    intro w hw; simp only [Finset.mem_inter] at hw
    have hw12 : w ∈ transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) :=
      Finset.mem_inter.mpr hw.1
    rw [hij_inter, Finset.mem_insert, Finset.mem_singleton] at hw12
    rcases hw12 with (rfl | rfl)
    · exact False.elim (hnot_i hw.2)
    · exact Finset.mem_singleton.mpr rfl
  have hle1 : #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) ∩
      transBall 1 (delRun x (i + 4))) ≤ 1 := by simpa using Finset.card_le_card hsub
  have hge1 : 1 ≤ #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x (i + 2)) ∩
      transBall 1 (delRun x (i + 4))) := Finset.card_pos.mpr ⟨z, hz⟩
  omega

/-- Equation (12) (`\label{eq_part3}`):
$\sum_{0 \le i < j < k < r(\mathbf{x})} |\mathcal{T}_{\le 1}(\mathbf{x}^{(i)}) \cap
\mathcal{T}_{\le 1}(\mathbf{x}^{(j)}) \cap \mathcal{T}_{\le 1}(\mathbf{x}^{(k)})| =
r_1^{\mathrm{pair}}$. -/
theorem sum_card_inter_three_transBall_delRun {α : Type*} [DecidableEq α] (x : List α) :
    ∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
        ∑ k ∈ Finset.Ico (j + 1) (runCount x),
          #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩
            transBall 1 (delRun x k)) = rOnePair x := by
  set r := runCount x
  have hterm : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico (i + 1) r, ∀ k ∈ Finset.Ico (j + 1) r,
      #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩ transBall 1 (delRun x k)) =
        if j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x then 1 else 0 := by
    intro i _ j hj k hk
    by_cases hp : j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x
    · rcases hp with ⟨rfl, rfl, hip⟩
      simp only [true_and, hip, ↓reduceIte]
      exact card_inter_three_transBall_delRun_eq_one x hip
    · have hemp : transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩
          transBall 1 (delRun x k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        exact hp ((inter_three_transBall_delRun_nonempty_iff x
          (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).mp ⟨z, hz⟩)
      simp [hp, hemp]
  have hinner2 : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico (i + 1) r,
      (∑ k ∈ Finset.Ico (j + 1) r,
        if j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x then 1 else 0) =
      if j = i + 2 ∧ i ∈ runIdxOnePair x then 1 else 0 := fun i _ j _ ↦ by
    by_cases hp : j = i + 2 ∧ i ∈ runIdxOnePair x
    · rcases hp with ⟨rfl, hip⟩
      have hi4 : i + 4 ∈ Finset.Ico (i + 2 + 1) r :=
        Finset.mem_Ico.mpr ⟨by omega, (mem_runIdxOnePair.mp hip).1⟩
      have hrew : (∑ k ∈ Finset.Ico (i + 2 + 1) r,
          if i + 2 = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x then 1 else 0) =
          ∑ k ∈ Finset.Ico (i + 2 + 1) r, if k = i + 4 ∧ True then 1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp [hip]
      rw [hrew, sum_Ico_ite_and]; simp [hip, hi4]
    · have hrew : (∑ k ∈ Finset.Ico (j + 1) r,
          if j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          simp [show ¬(j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x) by tauto]
      simp [hrew, hp]
  calc
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r, ∑ k ∈ Finset.Ico (j + 1) r,
        #(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩ transBall 1 (delRun x k))
      = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r, ∑ k ∈ Finset.Ico (j + 1) r,
          if j = i + 2 ∧ k = i + 4 ∧ i ∈ runIdxOnePair x then 1 else 0 :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun k hk ↦ hterm i hi j hj k hk
    _ = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r,
          if j = i + 2 ∧ i ∈ runIdxOnePair x then 1 else 0 :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hinner2 i hi j hj
    _ = 1 * #((Finset.range r).filter (fun i ↦ i + 2 < r ∧ i ∈ runIdxOnePair x)) :=
        sum_range_Ico_ite_eq r 2 1 (by omega) (fun i ↦ i ∈ runIdxOnePair x)
    _ = rOnePair x := by
        rw [Nat.one_mul, rOnePair_def]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2.2, fun hp ↦ ⟨by have := (mem_runIdxOnePair.mp hp).1; omega,
          by have := (mem_runIdxOnePair.mp hp).1; omega, hp⟩⟩

/-! ### Section 6: Exact formula and lower bounds for $|\mathcal{B}_{1,1}(\mathbf{x})|$
(Theorem III.2 and Example III.1) -/

private lemma rTwoIn_le_rGeTwo {α : Type*} [DecidableEq α] (x : List α) :
    rTwoIn x ≤ rGeTwo x := by
  have himg : (runIdxTwoIn x).image (· + 1) ⊆ runIdxGeTwo x := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rcases mem_runIdxTwoIn.mp hi with ⟨hi2, hl1, _⟩
    exact mem_runIdxGeTwo.mpr ⟨by omega, by omega⟩
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)] at hcard
  exact hcard

private lemma rThreeIn_le_rOneDoublePrime {α : Type*} [DecidableEq α] (x : List α) :
    rThreeIn x ≤ rOneDoublePrime x := by
  have himg : (runIdxThreeIn x).image (· + 1) ⊆ runIdxOneDoublePrime x := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rcases mem_runIdxThreeIn.mp hi with ⟨hi3, hl1, _, ha03⟩
    refine mem_runIdxOneDoublePrime.mpr ⟨by omega, by omega, hl1, ?_⟩
    simp only [Nat.add_sub_cancel]
    intro ha02
    have hne := run_head_ne_next x (i := i + 2) (by rw [runCount_def] at hi3 ⊢; omega)
    rw [List.head?_eq_getElem?, List.head?_eq_getElem?] at hne
    exact hne (ha02.symm.trans ha03)
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)] at hcard
  exact hcard

private lemma rOnePair_le_rOnePrime_sub_one {α : Type*} [DecidableEq α] (x : List α) :
    rOnePair x ≤ rOnePrime x - 1 := by
  by_cases hemp : (runIdxOnePair x).Nonempty
  · have hsub1 : (runIdxOnePair x).image (· + 1) ⊆ runIdxOnePrime x := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rcases mem_runIdxOnePair.mp hi with ⟨hi4, hl1, _, ha02, _⟩
      refine mem_runIdxOnePrime.mpr ⟨by omega, by omega, hl1, ?_⟩
      simp only [Nat.add_sub_cancel]
      exact ha02
    let S₁ := (runIdxOnePair x).image (· + 1)
    have hS1_ne : S₁.Nonempty := hemp.image _
    let m := S₁.max' hS1_ne
    rcases Finset.mem_image.mp (Finset.max'_mem S₁ hS1_ne) with ⟨i₀, hi₀, hm_eq⟩
    rcases mem_runIdxOnePair.mp hi₀ with ⟨hi4, _, hl3, _, ha24⟩
    have hm2_in : m + 2 ∈ runIdxOnePrime x := by
      dsimp only [m]; rw [← hm_eq]; exact mem_runIdxOnePrime.mpr
        ⟨by omega, by omega, hl3, by simpa [show i₀ + 3 - 1 = i₀ + 2 by omega] using ha24⟩
    have hm2_not : m + 2 ∉ S₁ := fun hmem ↦ by
      have hle := Finset.le_max' S₁ (m + 2) hmem; omega
    have hcard := Finset.card_le_card (Finset.insert_subset hm2_in hsub1)
    rw [Finset.card_insert_of_notMem hm2_not] at hcard
    have hS1_card : #S₁ = rOnePair x :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)
    rw [rOnePrime_def]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [rOnePair_def, hemp]

private lemma two_le_rGeTwo_add_rOneSide_of_two_le_runCount {α : Type*} [DecidableEq α]
    (x : List α) (hr2 : 2 ≤ runCount x) :
    2 ≤ rGeTwo x + rOneSide x := by
  have hmem_end : ∀ i : ℕ, i < runCount x → i = 0 ∨ i + 1 = runCount x →
      i ∈ runIdxGeTwo x ∪ runIdxOneSide x := fun i hi hside ↦ by
    rw [Finset.mem_union, mem_runIdxGeTwo, mem_runIdxOneSide]
    have hpos := one_le_run_length x hi
    by_cases h2 : 2 ≤ ((runs x)[i]'(runCount_def x ▸ hi)).length
    · exact Or.inl ⟨hi, h2⟩
    · exact Or.inr ⟨hi, hside, by omega⟩
  have hpair : ({0, runCount x - 1} : Finset ℕ) ⊆ runIdxGeTwo x ∪ runIdxOneSide x := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with (rfl | rfl)
    · exact hmem_end 0 (by omega) (Or.inl rfl)
    · exact hmem_end (runCount x - 1) (by omega) (Or.inr (by omega))
  have hdisj : Disjoint (runIdxGeTwo x) (runIdxOneSide x) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have := (mem_runIdxGeTwo.mp hi1).2; have := (mem_runIdxOneSide.mp hi2).2.2; omega
  have hcard := Finset.card_le_card hpair
  rw [Finset.card_pair (by omega), Finset.card_union_of_disjoint hdisj] at hcard; exact hcard

private lemma two_le_rGeTwo_add_rOneSide_of_one_le_rOnePrime {α : Type*} [DecidableEq α]
    (x : List α) (hp : 1 ≤ rOnePrime x) :
    2 ≤ rGeTwo x + rOneSide x := by
  rcases Finset.card_pos.mp hp with ⟨k, hk⟩
  rcases mem_runIdxOnePrime.mp hk with ⟨_, hk1, _, _⟩
  exact two_le_rGeTwo_add_rOneSide_of_two_le_runCount x (by omega)

private lemma one_le_card_delTransBall_one_one {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) :
    1 ≤ #(delTransBall 1 1 x) := by
  have hr_pos : 0 < runCount x := (runCount_pos_iff x).mpr (List.ne_nil_of_length_pos (by omega))
  rw [delTransBall_one_one_eq_biUnion]
  exact Finset.card_pos.mpr ⟨delRun x 0, Finset.mem_biUnion.mpr
    ⟨0, Finset.mem_range.mpr hr_pos, self_mem_transBall 1 _⟩⟩

/-- Theorem III.2 (`\label{thm_DTballsize}`, Equation (9), `\label{eq_DTballsize}`, integer
form, corrected for $q > 2$): for $|\mathbf{x}| \ge 2$,
$|\mathcal{B}_{1,1}(\mathbf{x})| = r^2 - 4 r_1' - r_1'' - r_1^{\mathrm{side}} -
r_1^{\mathrm{pair}} - r_2^{\mathrm{in}} - r_3^{\mathrm{in}}$. -/
theorem card_delTransBall_one_one_eq_int {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) :
    (#(delTransBall 1 1 x) : ℤ) =
      (runCount x : ℤ) ^ 2 - 4 * (rOnePrime x : ℤ) - (rOneDoublePrime x : ℤ) -
        (rOneSide x : ℤ) - (rOnePair x : ℤ) - (rTwoIn x : ℤ) - (rThreeIn x : ℤ) := by
  rw [card_delTransBall_one_one_eq_sum_three]
  have heq1 : (∑ i ∈ Finset.range (runCount x), (#(transBall 1 (delRun x i)) : ℤ)) =
      (runCount x : ℤ) * (rGeTwo x : ℤ) + ((runCount x - 2 : ℕ) : ℤ) * (rOnePrime x : ℤ) +
        ((runCount x - 1 : ℕ) : ℤ) * ((rOneSide x : ℤ) + (rOneDoublePrime x : ℤ)) := by
    exact_mod_cast sum_card_transBall_one_delRun hx
  have heq2 : (∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
      (#(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) : ℤ)) =
      2 * (rOnePrime x : ℤ) + 2 * (rOnePair x : ℤ) + (rTwoIn x : ℤ) + (rThreeIn x : ℤ) := by
    exact_mod_cast sum_card_transBall_one_delRun_inter x
  have heq3 : (∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
      ∑ k ∈ Finset.Ico (j + 1) (runCount x),
        (#(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩
          transBall 1 (delRun x k)) : ℤ)) = (rOnePair x : ℤ) := by
    exact_mod_cast sum_card_inter_three_transBall_delRun x
  rw [heq1, heq2, heq3]
  have hr_part : (runCount x : ℤ) =
      (rGeTwo x : ℤ) + (rOnePrime x : ℤ) + (rOneDoublePrime x : ℤ) + (rOneSide x : ℤ) := by
    exact_mod_cast runCount_eq_rGeTwo_add_rOne x
  have hr1 : 1 ≤ runCount x := (runCount_pos_iff x).mpr (List.ne_nil_of_length_pos (by omega))
  have hsub1 : ((runCount x - 1 : ℕ) : ℤ) = (runCount x : ℤ) - 1 := Nat.cast_sub hr1
  have hprime_term : ((runCount x - 2 : ℕ) : ℤ) * (rOnePrime x : ℤ) =
      ((runCount x : ℤ) - 2) * (rOnePrime x : ℤ) := by
    by_cases hp : rOnePrime x = 0
    · simp [hp]
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hp) with ⟨k, hk⟩
      rcases mem_runIdxOnePrime.mp hk with ⟨_, hk1, _, _⟩
      rw [Nat.cast_sub (by omega : 2 ≤ runCount x)]; norm_num
  rw [hsub1, hprime_term, hr_part]; ring

/-- Theorem III.2 (`\label{thm_DTballsize}`, Equation (9), natural-number form, corrected for
$q > 2$): for $|\mathbf{x}| \ge 2$,
$|\mathcal{B}_{1,1}(\mathbf{x})| + 4 r_1' + r_1'' + r_1^{\mathrm{side}} +
r_1^{\mathrm{pair}} + r_2^{\mathrm{in}} + r_3^{\mathrm{in}} = r^2$. -/
theorem card_delTransBall_one_one_add_eq {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) :
    #(delTransBall 1 1 x) + 4 * rOnePrime x + rOneDoublePrime x + rOneSide x +
        rOnePair x + rTwoIn x + rThreeIn x = runCount x ^ 2 := by
  have hint := card_delTransBall_one_one_eq_int hx; zify; linarith

/-- Theorem III.2 (sharp lower bound for $r_1' = 0$ over arbitrary alphabets): for
$|\mathbf{x}| \ge 2$ and $r_1' = 0$,
$|\mathcal{B}_{1,1}(\mathbf{x})| \ge \max\{(r - 1)^2 + 1, 1\}$ (improving to $\max\{r(r - 1), 1\}$
whenever $r_3^{\mathrm{in}} = 0$, in particular over $\Sigma_2$). -/
theorem card_delTransBall_one_one_ge_of_rOnePrime_eq_zero {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) (hp : rOnePrime x = 0) :
    max ((runCount x - 1) ^ 2 + 1) 1 ≤ #(delTransBall 1 1 x) := by
  have h1 := one_le_card_delTransBall_one_one hx
  refine max_le ?_ h1
  have hpair0 : rOnePair x = 0 := by have := rOnePair_le_rOnePrime_sub_one x; omega
  have hr1 : 1 ≤ runCount x := (runCount_pos_iff x).mpr (List.ne_nil_of_length_pos (by omega))
  have hr_part := runCount_eq_rGeTwo_add_rOne x
  have h2in := rTwoIn_le_rGeTwo x
  have h3in := rThreeIn_le_rOneDoublePrime x
  have heq := card_delTransBall_one_one_add_eq hx
  cases hr_eq : runCount x with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simpa using h1
    | succ k =>
      have hside := two_le_rGeTwo_add_rOneSide_of_two_le_runCount x (by omega)
      have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 1 + 2 * (k + 1) := by ring
      rw [hr_eq] at heq hr_part
      have hgoal_eq : (k + 1 + 1 - 1) ^ 2 + 1 = (k + 1) ^ 2 + 1 := rfl
      rw [hgoal_eq]; omega

/-- Theorem III.2 (binary alphabet lower bound for $r_1' = 0$): for $\mathbf{x} \in \{0, 1\}^n$
with $n \ge 2$ and $r_1'(\mathbf{x}) = 0$,
$|\mathcal{B}_{1,1}(\mathbf{x})| \ge \max\{r(r - 1), 1\}$. -/
theorem card_delTransBall_one_one_ge_of_rOnePrime_eq_zero_fin_two {x : List (Fin 2)}
    (hx : 2 ≤ x.length) (hp : rOnePrime x = 0) :
    max (runCount x * (runCount x - 1)) 1 ≤ #(delTransBall 1 1 x) := by
  have h1 := one_le_card_delTransBall_one_one hx
  refine max_le ?_ h1
  have hpair0 : rOnePair x = 0 := by have := rOnePair_le_rOnePrime_sub_one x; omega
  have hr_part := runCount_eq_rGeTwo_add_rOne x
  have h2in := rTwoIn_le_rGeTwo x
  have h3in : rThreeIn x = 0 := rThreeIn_eq_zero_fin_two x
  have heq := card_delTransBall_one_one_add_eq hx
  cases hr_eq : runCount x with
  | zero => simp
  | succ m =>
    have hsq : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
    rw [hr_eq] at heq hr_part
    have hsub : m + 1 - 1 = m := rfl
    rw [hsub]; omega

/-- Theorem III.2 (lower bound for $r_1' = 1$): for $|\mathbf{x}| \ge 2$ and $r_1' = 1$,
$|\mathcal{B}_{1,1}(\mathbf{x})| \ge r(r - 2)$. -/
theorem card_delTransBall_one_one_ge_of_rOnePrime_eq_one {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) (hp : rOnePrime x = 1) :
    runCount x * (runCount x - 2) ≤ #(delTransBall 1 1 x) := by
  have hpair0 : rOnePair x = 0 := by have := rOnePair_le_rOnePrime_sub_one x; omega
  have hside := two_le_rGeTwo_add_rOneSide_of_one_le_rOnePrime x (by omega)
  have hr_part := runCount_eq_rGeTwo_add_rOne x
  have h2in := rTwoIn_le_rGeTwo x
  have h3in := rThreeIn_le_rOneDoublePrime x
  have heq := card_delTransBall_one_one_add_eq hx
  have hsq : runCount x ^ 2 = runCount x * (runCount x - 2) + 2 * runCount x := by
    cases h : runCount x with
    | zero => omega
    | succ m => cases m with | zero => omega | succ _ => simp [sq]; ring
  omega

/-- Theorem III.2 (lower bound for $r_1' \ge 2$): for $|\mathbf{x}| \ge 2$ and $r_1' \ge 2$,
$|\mathcal{B}_{1,1}(\mathbf{x})| \ge r(r - 5) + 9$ (over $\mathbb{Z}$). -/
theorem card_delTransBall_one_one_ge_of_two_le_rOnePrime {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) (hp : 2 ≤ rOnePrime x) :
    ((runCount x : ℤ) * ((runCount x : ℤ) - 5) + 9) ≤ (#(delTransBall 1 1 x) : ℤ) := by
  have hpair : (rOnePair x : ℤ) ≤ (rOnePrime x : ℤ) - 1 := by
    have := rOnePair_le_rOnePrime_sub_one x; omega
  have hside : (2 : ℤ) ≤ (rGeTwo x : ℤ) + (rOneSide x : ℤ) := by
    exact_mod_cast two_le_rGeTwo_add_rOneSide_of_one_le_rOnePrime x (by omega)
  have hr_part : (runCount x : ℤ) =
      (rGeTwo x : ℤ) + (rOnePrime x : ℤ) + (rOneDoublePrime x : ℤ) + (rOneSide x : ℤ) := by
    exact_mod_cast runCount_eq_rGeTwo_add_rOne x
  have h2in : (rTwoIn x : ℤ) ≤ (rGeTwo x : ℤ) := by exact_mod_cast rTwoIn_le_rGeTwo x
  have h3in : (rThreeIn x : ℤ) ≤ (rOneDoublePrime x : ℤ) := by
    exact_mod_cast rThreeIn_le_rOneDoublePrime x
  have heq := card_delTransBall_one_one_eq_int hx
  have hge0_2 : (0 : ℤ) ≤ rGeTwo x := Nat.cast_nonneg _
  have hge0_dp : (0 : ℤ) ≤ rOneDoublePrime x := Nat.cast_nonneg _
  have hge0_s : (0 : ℤ) ≤ rOneSide x := Nat.cast_nonneg _
  nlinarith

/-- Theorem III.2 (unified lower bound for $r(\mathbf{x}) \ge 3$): for $|\mathbf{x}| \ge 2$ and
$r(\mathbf{x}) \ge 3$, $|\mathcal{B}_{1,1}(\mathbf{x})| \ge r(r - 5) + 9$ (over $\mathbb{Z}$). -/
theorem card_delTransBall_one_one_ge_of_three_le_runCount {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) (hr : 3 ≤ runCount x) :
    ((runCount x : ℤ) * ((runCount x : ℤ) - 5) + 9) ≤ (#(delTransBall 1 1 x) : ℤ) := by
  have hrZ : (3 : ℤ) ≤ runCount x := by exact_mod_cast hr
  by_cases hp0 : rOnePrime x = 0
  · have h0 : (((runCount x - 1) ^ 2 + 1 : ℕ) : ℤ) ≤ (#(delTransBall 1 1 x) : ℤ) := by
      exact_mod_cast
        (le_max_left _ _).trans (card_delTransBall_one_one_ge_of_rOnePrime_eq_zero hx hp0)
    have hsub : ((runCount x - 1 : ℕ) : ℤ) = (runCount x : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [Nat.cast_add, Nat.cast_pow, hsub, Nat.cast_one] at h0; nlinarith
  · by_cases hp1 : rOnePrime x = 1
    · have h1 : ((runCount x * (runCount x - 2) : ℕ) : ℤ) ≤ (#(delTransBall 1 1 x) : ℤ) := by
        exact_mod_cast card_delTransBall_one_one_ge_of_rOnePrime_eq_one hx hp1
      have hsub : ((runCount x - 2 : ℕ) : ℤ) = (runCount x : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [Nat.cast_mul, hsub] at h1; nlinarith
    · exact card_delTransBall_one_one_ge_of_two_le_rOnePrime hx (by omega)

/-- Example III.1: for $\mathbf{x} = 0201001 \in \Sigma_3^7$, $r(\mathbf{x}) = 6$,
$r_1' = r_1^{\mathrm{side}} = 2$, $r_1'' = r_1^{\mathrm{pair}} = r_2^{\mathrm{in}} = 1$,
$r_3^{\mathrm{in}} = 0$, and $|\mathcal{B}_{1,1}(\mathbf{x})| = 23$. -/
theorem example_delTransBall_one_one :
    let x : List (Fin 3) := [0, 2, 0, 1, 0, 0, 1]
    runCount x = 6 ∧ rOnePrime x = 2 ∧ rOneSide x = 2 ∧ rOneDoublePrime x = 1 ∧
      rOnePair x = 1 ∧ rTwoIn x = 1 ∧ rThreeIn x = 0 ∧ #(delTransBall 1 1 x) = 23 := by
  dsimp only
  rw [delTransBall_one_one_eq_biUnion]
  decide

/-- Counterexample showing that for $q > 2$ (`x = [0, 1, 2, 0] : List (Fin 3)`), $r(\mathbf{x}) = 4$
and $r_1'(\mathbf{x}) = 0$, yet $|\mathcal{B}_{1,1}(\mathbf{x})| = 11 < 12 = \max\{r(r - 1), 1\}$
because $r_3^{\mathrm{in}}(\mathbf{x}) = 1$ (runs $0$ and $3$ yield
$|\mathcal{T}_{\le 1}(\mathbf{x}^{(0)}) \cap \mathcal{T}_{\le 1}(\mathbf{x}^{(3)})| = 1$). -/
theorem thm_DTballsize_counterexample_0120 :
    let x : List (Fin 3) := [0, 1, 2, 0]
    runCount x = 4 ∧ rOnePrime x = 0 ∧ rThreeIn x = 1 ∧
      #(delTransBall 1 1 x) = 11 ∧
      #(delTransBall 1 1 x) < max (runCount x * (runCount x - 1)) 1 := by
  dsimp only
  rw [delTransBall_one_one_eq_biUnion]
  decide

end Papers.arxiv_2507_04806
