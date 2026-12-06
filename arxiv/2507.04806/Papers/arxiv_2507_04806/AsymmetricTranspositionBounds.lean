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

public import Papers.arxiv_2507_04806.AsymmetricTranspositionBalls

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Codes Correcting Deletions and Asymmetric Transpositions

This module formalizes Lemma VII.1 (`\label{lem_asyballsize}`, lines 928–936)
intermediate-chain discrepancy analysis and Theorem VII.1 (`\label{thm_asybound}`,
lines 955–973) of Section VII (`\label{sec_boundasy}`) of Zuo Ye and Gennian Ge, "On the
Maximum Size of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under
standard Lean axioms, building on `Papers.«arxiv-2507.04806».AsymmetricTranspositionBalls`.

## Main declarations

- **Lemma VII.1 intermediate-chain counterexample (`\label{lem_asyballsize}`)**:
  `lem_asyballsize_chain_counterexample_r11`.
- **Weight function and asymptotic code-size upper bound (Theorem VII.1)**:
  `asyRunWeight`, `thm_asybound`.

## Source correspondence

- Section VII (`\label{sec_boundasy}`, lines 928–973):
  - Lemma VII.1 (`\label{lem_asyballsize}`, lines 928–936):
    `lem_asyballsize_chain_counterexample_r11` (see `AsymmetricTranspositionBalls` for
    `lem_asyballsize_binom` and `lem_asyballsize`).
  - Theorem VII.1 (`\label{thm_asybound}`, lines 955–957): `thm_asybound`.

## Formalization notes

- In Lemma VII.1 (`\label{lem_asyballsize}`, lines 928–936), both the binomial lower bound
  (`lem_asyballsize_binom`) and the real lower bound (`lem_asyballsize`) individually hold
  against $|\mathcal{B}_s^{t^+, t^-}(\mathbf{x})|$, whereas the printed intermediate chain
  inequality comparing the binomial bound directly to the real bound fails for $s = 1$,
  $t^+ = 1$, $t^- = 2$ at $r = 11$ (`lem_asyballsize_chain_counterexample_r11`, where the
  binomial bound vanishes while the real bound equals $9/64 > 0$).
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! #### Section 3: Run-Count Enumeration and Theorem VII.1 (`\label{thm_asybound}`) -/

private theorem runCount_le_length_asy (x : List (Fin 2)) : runCount x ≤ x.length := by
  induction x using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    have hb := ih b; rw [runCount_cons_cons]; split_ifs <;> simp at hb ⊢ <;> omega

private def binWordsWithRuns (m r : ℕ) : Finset (List (Fin 2)) :=
  (wordsOfLength 2 m).filter (fun y ↦ runCount y = r)

private theorem card_binWordsWithRuns {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    #(binWordsWithRuns m r) = 2 * Nat.choose (m - 1) (r - 1) := by
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    have hall1 : ∀ y ∈ wordsOfLength 2 1, runCount y = 1 := by
      intro y hy; rcases List.length_eq_one_iff.mp (mem_wordsOfLength.mp hy) with ⟨_, rfl⟩; rfl
    by_cases hr1 : r = 1
    · subst hr1; rw [binWordsWithRuns, Finset.filter_true_of_mem hall1, card_wordsOfLength]; simp
    · have hemp : binWordsWithRuns 1 r = ∅ := by
        ext y
        simp only [binWordsWithRuns, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hy hrc; exact hr1 (hrc.symm.trans (hall1 y hy))
      rw [hemp, Finset.card_empty, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)]
  | succ m hm ih =>
    let sameSet := (binWordsWithRuns m r).image (fun w ↦ w.headD 0 :: w)
    let diffSet := (binWordsWithRuns m (r - 1)).biUnion fun w ↦
      ((Finset.univ : Finset (Fin 2)).erase (w.headD 0)).image (fun a ↦ a :: w)
    have hsplit : binWordsWithRuns (m + 1) r = sameSet ∪ diffSet := by
      ext y
      simp only [binWordsWithRuns, Finset.mem_filter, mem_wordsOfLength, Finset.mem_union,
        sameSet, diffSet, Finset.mem_image, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hlen, hrc⟩
        cases y with
        | nil => simp at hlen
        | cons a w =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by have := hm; omega)
          rcases List.exists_cons_of_ne_nil hw_ne with ⟨b, t, rfl⟩
          rw [runCount_cons_cons] at hrc
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte] at hrc; exact Or.inl ⟨a :: t, ⟨hlen, hrc⟩, by simp⟩
          · simp only [hab, ↓reduceIte] at hrc
            exact Or.inr ⟨b :: t, ⟨hlen, by have := hr; omega⟩, a, hab, rfl⟩
      · rintro (⟨w, ⟨hlen, hrc⟩, rfl⟩ | ⟨w, ⟨hlen, hrc⟩, a, hab, rfl⟩)
        · have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by have := hm; omega)
          rcases List.exists_cons_of_ne_nil hw_ne with ⟨b, t, rfl⟩
          exact ⟨by simp [hlen], by simpa using hrc⟩
        · have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by have := hm; omega)
          rcases List.exists_cons_of_ne_nil hw_ne with ⟨b, t, rfl⟩
          simp only [List.headD_cons] at hab
          have := (runCount_pos_iff (b :: t)).mpr (List.cons_ne_nil b t)
          simp only [List.length_cons, runCount_cons_cons, hab, ↓reduceIte]
          exact ⟨by simpa using hlen, by rw [hrc]; omega⟩
    have hdisj : Disjoint sameSet diffSet := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩
      rcases Finset.mem_image.mp hy2' with ⟨a, ha, hEq⟩
      rcases List.cons.inj hEq with ⟨ha_eq, rfl⟩; exact (Finset.mem_erase.mp ha).1 ha_eq
    have hcard_same : #sameSet = #(binWordsWithRuns m r) :=
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
    have hcard_diff : #diffSet = #(binWordsWithRuns m (r - 1)) := by
      rw [Finset.card_biUnion]
      · have heach : ∀ w ∈ binWordsWithRuns m (r - 1),
            #(((Finset.univ : Finset (Fin 2)).erase (w.headD 0)).image (fun a ↦ a :: w)) = 1 :=
          fun w _ ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
      · intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨_, _, hEq⟩
        exact hne (List.cons.inj hEq).2.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_same, hcard_diff]
    by_cases hr1 : r = 1
    · subst hr1
      have hemp0 : binWordsWithRuns m 0 = ∅ := by
        ext w
        simp only [binWordsWithRuns, Finset.mem_filter, mem_wordsOfLength, Finset.notMem_empty,
          iff_false, not_and]; intro hlen _
        have : 1 ≤ runCount w := (runCount_pos_iff w).mpr (List.ne_nil_of_length_pos (by omega))
        omega
      rw [hemp0, Finset.card_empty, Nat.add_zero, ih (by omega)]; simp
    · rw [ih hr, ih (by omega), ← Nat.mul_add]; congr 1
      calc Nat.choose (m - 1) (r - 1) + Nat.choose (m - 1) (r - 1 - 1)
          = Nat.choose (m - 1) (r - 2) + Nat.choose (m - 1) ((r - 2) + 1) := by
              rw [show r - 1 = (r - 2) + 1 by omega]
              simp only [Nat.add_sub_cancel]; rw [Nat.add_comm]
        _ = Nat.choose ((m - 1) + 1) ((r - 2) + 1) :=
              (Nat.choose_succ_succ (m - 1) (r - 2)).symm
        _ = Nat.choose m (r - 1) := by
              rw [show (m - 1) + 1 = m by omega, show (r - 2) + 1 = r - 1 by omega]

private theorem card_binWords_runCount_lt_le {m R : ℕ} (hm : 1 ≤ m) :
    (((wordsOfLength 2 m).filter (fun y ↦ runCount y < R)).card : ℝ) ≤
      (R : ℝ) * (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R := by
  have hsub : (wordsOfLength 2 m).filter (fun y ↦ runCount y < R) ⊆
      (Finset.Ico 1 R).biUnion (binWordsWithRuns m) := by
    intro y hy; rcases Finset.mem_filter.mp hy with ⟨hym, hlt⟩
    have hlen : y.length = m := mem_wordsOfLength.mp hym
    have hr1 : 1 ≤ runCount y := (runCount_pos_iff y).mpr (List.ne_nil_of_length_pos (by omega))
    exact Finset.mem_biUnion.mpr
      ⟨runCount y, Finset.mem_Ico.mpr ⟨hr1, hlt⟩, Finset.mem_filter.mpr ⟨hym, rfl⟩⟩
  have hcast : (((wordsOfLength 2 m).filter (fun y ↦ runCount y < R)).card : ℝ) ≤
      ∑ r ∈ Finset.Ico 1 R, (#(binWordsWithRuns m r) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have heach :
      ∀ r ∈ Finset.Ico 1 R, (#(binWordsWithRuns m r) : ℝ) ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R := by
    intro r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hrR⟩
    rw [card_binWordsWithRuns hm hr1]
    have hc_part : Nat.choose (m - 1) (r - 1) ≤ (m + 1) ^ R := by
      calc Nat.choose (m - 1) (r - 1) ≤ (m - 1) ^ (r - 1) := Nat.choose_le_pow _ _
        _ ≤ (m + 1) ^ (r - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (m + 1) ^ R := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast Nat.mul_le_mul_left 2 hc_part
  calc (((wordsOfLength 2 m).filter (fun y ↦ runCount y < R)).card : ℝ)
      ≤ ∑ r ∈ Finset.Ico 1 R, (#(binWordsWithRuns m r) : ℝ) := hcast
    _ ≤ ∑ _r ∈ Finset.Ico 1 R, (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R := Finset.sum_le_sum heach
    _ = ((R - 1 : ℕ) : ℝ) * ((2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (R : ℝ) * (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R := by
          have hR1 : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
          have hnonneg : 0 ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R := by positivity
          nlinarith

private theorem add_one_mul_choose_eq_asy (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1); have h2 := ih k
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢; linarith

private theorem choose_mul_prod_add_eq_asy {m r : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r) (k : ℕ) :
    Nat.choose (m - 1) (r - 1) * ∏ j ∈ Finset.range k, (m + j) =
      Nat.choose (m - 1 + k) (r - 1 + k) * ∏ j ∈ Finset.range k, (r + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← Nat.mul_assoc, ih]
    have hsucc := add_one_mul_choose_eq_asy (m - 1 + k) (r - 1 + k)
    have hm_eq : m - 1 + k + 1 = m + k := by omega
    have hr_eq : r - 1 + k + 1 = r + k := by omega
    rw [hm_eq, hr_eq] at hsucc
    have hstep : Nat.choose (m - 1 + k) (r - 1 + k) * (m + k) =
        Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) * (r + k) := by
      rw [show m - 1 + (k + 1) = m + k by omega, show r - 1 + (k + 1) = r + k by omega]
      linarith
    calc ((Nat.choose (m - 1 + k) (r - 1 + k) * ∏ j ∈ Finset.range k, (r + j)) * (m + k))
        = (Nat.choose (m - 1 + k) (r - 1 + k) * (m + k)) * ∏ j ∈ Finset.range k, (r + j) := by ring
      _ = (Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) * (r + k)) *
            ∏ j ∈ Finset.range k, (r + j) := by rw [hstep]
      _ = Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) *
            ((∏ j ∈ Finset.range k, (r + j)) * (r + k)) := by ring

private theorem tendsto_poly_div_two_pow_atTop (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop hlog_pos)
  have hscaled := hcomp.const_mul ((2 : ℝ) / (Real.log (2 : ℝ)) ^ d)
  rw [mul_zero] at hscaled; refine hscaled.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
  have hexp : Real.exp (-(Real.log (2 : ℝ) * ((n + 1 : ℕ) : ℝ))) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [Real.exp_neg, show Real.log (2 : ℝ) * ((n + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) by ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp, mul_pow, pow_succ]
  field_simp [pow_ne_zero d (ne_of_gt hlog_pos), pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]

private noncomputable def asyRunWeight (s tPlus tMinus r : ℕ) : ℝ :=
  let r₀ := max (4 * s + 1) (8 * tPlus + 3)
  let shift := 2 * tPlus + 2 * tMinus
  if r < r₀ + shift then 1
  else 1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
    ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
    ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus)

private theorem asyRunWeight_pos (s tPlus tMinus r : ℕ) :
    0 < asyRunWeight s tPlus tMinus r := by
  dsimp only [asyRunWeight]; split_ifs with hlt
  · norm_num
  · have hfs : 0 < ((((r : ℝ) - ((2 * tPlus + 2 * tMinus : ℕ) : ℝ)) - 1 - 2 * (s : ℝ)) /
        (2 * (s : ℝ))) ^ s := by
      cases hs : s with
      | zero => simp
      | succ s' =>
        have hnat : 4 * (s' + 1) + 1 + (2 * tPlus + 2 * tMinus) ≤ r := by omega
        have hreal : (4 * (s' + 1) + 1 + (2 * tPlus + 2 * tMinus) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hnat
        have h2 : (0 : ℝ) < ((r : ℝ) - ((2 * tPlus + 2 * tMinus : ℕ) : ℝ)) - 1 -
            2 * ((s' + 1 : ℕ) : ℝ) := by push_cast at hreal ⊢; linarith
        positivity
    have hfp : 0 < ((((r : ℝ) - ((2 * tPlus + 2 * tMinus : ℕ) : ℝ)) - 2) /
        (4 * (tPlus : ℝ))) ^ tPlus := by
      cases htP : tPlus with
      | zero => simp
      | succ tPlus' =>
        have hnat : 8 * (tPlus' + 1) + 3 + (2 * (tPlus' + 1) + 2 * tMinus) ≤ r := by omega
        have hreal : (8 * (tPlus' + 1) + 3 + (2 * (tPlus' + 1) + 2 * tMinus) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hnat
        have h2 : (0 : ℝ) < ((r : ℝ) - ((2 * (tPlus' + 1) + 2 * tMinus : ℕ) : ℝ)) - 2 := by
          push_cast at hreal ⊢; linarith
        positivity
    have hfm : 0 < ((((r : ℝ) - ((2 * tPlus + 2 * tMinus : ℕ) : ℝ)) - 2 - 8 * (tPlus : ℝ)) /
        (4 * (tMinus : ℝ))) ^ tMinus := by
      cases htM : tMinus with
      | zero => simp
      | succ tMinus' =>
        have hnat : 8 * tPlus + 3 + (2 * tPlus + 2 * (tMinus' + 1)) ≤ r := by omega
        have hreal : (8 * tPlus + 3 + (2 * tPlus + 2 * (tMinus' + 1)) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hnat
        have h2 : (0 : ℝ) < ((r : ℝ) - ((2 * tPlus + 2 * (tMinus' + 1) : ℕ) : ℝ)) - 2 -
            8 * (tPlus : ℝ) := by push_cast at hreal ⊢; linarith
        positivity
    positivity

private theorem asyRunWeight_ball_ge_one {s tPlus tMinus n : ℕ} (hs : s ≤ n)
    {x : List (Fin 2)} (hx : x.length = n) :
    1 ≤ ∑ y ∈ asyDelTransBall s tPlus tMinus x, asyRunWeight s tPlus tMinus (runCount y) := by
  let r₀ := max (4 * s + 1) (8 * tPlus + 3); let shift := 2 * tPlus + 2 * tMinus
  by_cases hex_small : ∃ y ∈ asyDelTransBall s tPlus tMinus x, runCount y < r₀ + shift
  · rcases hex_small with ⟨y₀, hy₀, hlt⟩
    have hw1 : asyRunWeight s tPlus tMinus (runCount y₀) = 1 := by
      dsimp only [asyRunWeight, r₀, shift] at hlt ⊢; simp only [hlt, ↓reduceIte]
    calc (1 : ℝ) = asyRunWeight s tPlus tMinus (runCount y₀) := hw1.symm
      _ ≤ ∑ y ∈ asyDelTransBall s tPlus tMinus x, asyRunWeight s tPlus tMinus (runCount y) :=
          Finset.single_le_sum
            (fun y _ ↦ le_of_lt (asyRunWeight_pos s tPlus tMinus (runCount y))) hy₀
  · push Not at hex_small
    have hdrop_mem : x.drop s ∈ asyDelTransBall s tPlus tMinus x := by
      have hdel : x.drop s ∈ delBall s x := mem_delBall.mpr ⟨List.drop_sublist s x, by simp; omega⟩
      simpa using append_mem_asyDelTransBall (v := []) hdel
        (mem_asyDelTransBall.mpr ⟨0, Nat.zero_le _, 0, Nat.zero_le _, HasAsyDelTransSeq.refl []⟩)
    have hrx_ge : max (4 * s + 1) (8 * tPlus + 2) ≤ runCount x := by
      have hR_le := hex_small (x.drop s) hdrop_mem
      have hrc_le := runCount_le_of_mem_asyDelTransBall hdrop_mem
      dsimp only [r₀, shift] at hR_le; omega
    have hrx_ge3 : r₀ ≤ runCount x := by
      have hR_le := hex_small (x.drop s) hdrop_mem
      have hrc_le := runCount_le_of_mem_asyDelTransBall hdrop_mem
      dsimp only [r₀, shift] at hR_le ⊢; omega
    have hlow := lem_asyballsize (tMinus := tMinus) x hrx_ge
    have hterm_ge : ∀ y ∈ asyDelTransBall s tPlus tMinus x,
        1 / (#(asyDelTransBall s tPlus tMinus x) : ℝ) ≤
          asyRunWeight s tPlus tMinus (runCount y) := by
      intro y hy; have hRy := hex_small y hy
      have hrc_y := runCount_le_of_mem_asyDelTransBall hy
      have hsub_le : (runCount y : ℝ) - (shift : ℝ) ≤ (runCount x : ℝ) := by
        have : (runCount y : ℝ) ≤ (runCount x : ℝ) + (shift : ℝ) := by
          exact_mod_cast (show runCount y ≤ runCount x + shift by dsimp only [shift]; omega)
        linarith
      have hR_real : ((r₀ + shift : ℕ) : ℝ) ≤ (runCount y : ℝ) := by exact_mod_cast hRy
      have hpos_y := asyRunWeight_pos s tPlus tMinus (runCount y)
      have hnot_lt : ¬(runCount y < r₀ + shift) := by omega
      dsimp only [asyRunWeight, r₀, shift] at hpos_y hnot_lt ⊢
      simp only [hnot_lt, ↓reduceIte] at hpos_y ⊢
      refine one_div_le_one_div_of_le (one_div_pos.mp hpos_y) ?_
      refine le_trans ?_ hlow
      have hfs_le :
          ((((runCount y : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s ≤
            (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s := by
        cases s with
        | zero => simp
        | succ s' =>
          have h1 : (4 * (s' + 1) + 1 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_left (4 * (s' + 1) + 1) (8 * tPlus + 3)
          have hnn : 0 ≤ (((runCount y : ℝ) - (shift : ℝ)) - 1 - 2 * ((s' + 1 : ℕ) : ℝ)) /
              (2 * ((s' + 1 : ℕ) : ℝ)) := by
            push_cast at hR_real ⊢; exact div_nonneg (by linarith) (by positivity)
          exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right (by linarith) (by positivity)) _
      have hfp_le :
          ((((runCount y : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus ≤
            (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus := by
        cases tPlus with
        | zero => simp
        | succ tPlus' =>
          have h1 : (8 * (tPlus' + 1) + 3 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_right (4 * s + 1) (8 * (tPlus' + 1) + 3)
          have hnn : 0 ≤ (((runCount y : ℝ) - (shift : ℝ)) - 2) /
              (4 * ((tPlus' + 1 : ℕ) : ℝ)) := by
            push_cast at hR_real ⊢; exact div_nonneg (by linarith) (by positivity)
          exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right (by linarith) (by positivity)) _
      have hfm_le :
          ((((runCount y : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus ≤
            (((runCount x : ℝ) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus := by
        cases tMinus with
        | zero => simp
        | succ tMinus' =>
          have h1 : (8 * tPlus + 3 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_right (4 * s + 1) (8 * tPlus + 3)
          have hnn : 0 ≤ (((runCount y : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) /
              (4 * ((tMinus' + 1 : ℕ) : ℝ)) := by
            push_cast at hR_real ⊢; exact div_nonneg (by linarith) (by positivity)
          exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right (by linarith) (by positivity)) _
      have hnn_y2 :
          0 ≤ ((((runCount y : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus := by
        cases tPlus with
        | zero => simp
        | succ tPlus' =>
          have h1 : (8 * (tPlus' + 1) + 3 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_right (4 * s + 1) (8 * (tPlus' + 1) + 3)
          push_cast at hR_real ⊢; exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
      have hnn_y3 :
          0 ≤ ((((runCount y : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) /
            (4 * (tMinus : ℝ))) ^ tMinus := by
        cases tMinus with
        | zero => simp
        | succ tMinus' =>
          have h1 : (8 * tPlus + 3 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_right (4 * s + 1) (8 * tPlus + 3)
          push_cast at hR_real ⊢; exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
      have hnn_x1 : 0 ≤ (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s := by
        cases s with
        | zero => simp
        | succ s' =>
          have h1 : (4 * (s' + 1) + 1 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_left (4 * (s' + 1) + 1) (8 * tPlus + 3)
          have hrx_real : (r₀ : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hrx_ge3
          push_cast at h1 hrx_real ⊢; exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
      have hnn_x2 : 0 ≤ (((runCount x : ℝ) - 2) / (4 * (tPlus : ℝ))) ^ tPlus := by
        cases tPlus with
        | zero => simp
        | succ tPlus' =>
          have h1 : (8 * (tPlus' + 1) + 3 : ℝ) ≤ (r₀ : ℝ) := by
            exact_mod_cast le_max_right (4 * s + 1) (8 * (tPlus' + 1) + 3)
          have hrx_real : (r₀ : ℝ) ≤ (runCount x : ℝ) := by exact_mod_cast hrx_ge3
          push_cast at h1 hrx_real ⊢; exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
      exact mul_le_mul (mul_le_mul hfs_le hfp_le hnn_y2 hnn_x1) hfm_le hnn_y3
        (mul_nonneg hnn_x1 hnn_x2)
    have hcard_pos : (0 : ℝ) < (#(asyDelTransBall s tPlus tMinus x) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x.drop s, hdrop_mem⟩
    calc (1 : ℝ) = (#(asyDelTransBall s tPlus tMinus x) : ℝ) *
            (1 / (#(asyDelTransBall s tPlus tMinus x) : ℝ)) := by
          rw [mul_one_div, div_self (ne_of_gt hcard_pos)]
      _ ≤ ∑ y ∈ asyDelTransBall s tPlus tMinus x, asyRunWeight s tPlus tMinus (runCount y) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_ge

private theorem inv_pow_sub_div_le_asy {R r d c k : ℕ}
    (hRr : R ≤ r) (hR : d + 1 ≤ R) (hc : 1 ≤ c) :
    ((((r : ℝ) - (d : ℝ)) / ((c : ℝ) * (k : ℝ)))⁻¹) ^ k ≤
      ((((c : ℝ) * (k : ℝ) * (R : ℝ)) / ((R : ℝ) - (d : ℝ))) / (r : ℝ)) ^ k := by
  cases k with
  | zero => simp
  | succ k' =>
    set k := k' + 1
    have hR_real : (d : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hR
    have hRr_real : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hRr
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hdenR : 0 < (R : ℝ) - (d : ℝ) := by linarith
    have hdenr : 0 < (r : ℝ) - (d : ℝ) := by linarith
    have hck_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) := mul_pos hc_pos hk_pos
    have hnum_pos : 0 < (c : ℝ) * (k : ℝ) * (R : ℝ) := mul_pos hck_pos hR_pos
    have hprod_nn : 0 ≤ ((r : ℝ) - (R : ℝ)) * (d : ℝ) := mul_nonneg (sub_nonneg.mpr hRr_real) hd_nn
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_div, div_div, div_le_div_iff₀ hdenr (mul_pos hdenR hr_pos)]; nlinarith

private theorem asyHighSum_le {s tPlus tMinus n : ℕ} (hns : 2 * s + 2 ≤ n) :
    let shift := 2 * tPlus + 2 * tMinus
    let R := max (4 * s + 1) (8 * tPlus + 3) + shift
    let t := s + tPlus + tMinus
    let cs : ℝ := if s = 0 then 1
      else (2 * (s : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 1 - 2 * (s : ℝ))
    let cp : ℝ := if tPlus = 0 then 1
      else (4 * (tPlus : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 2)
    let cm : ℝ := if tMinus = 0 then 1
      else (4 * (tMinus : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ))
    let C_main : ℝ :=
      (cs ^ s) * (cp ^ tPlus) * (cm ^ tMinus) * (2 : ℝ) ^ t * (2 : ℝ) ^ t / ((1 / 2 : ℝ) ^ t)
    ∑ y ∈ (wordsOfLength 2 (n - s)).filter (fun y ↦ ¬runCount y < R),
      asyRunWeight s tPlus tMinus (runCount y) ≤
      C_main * ((2 : ℝ) ^ n / (n : ℝ) ^ t) := by
  intro shift R t cs cp cm C_main
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := n - s; have hm1 : 1 ≤ m := by omega
  let C_r : ℝ := (cs ^ s) * (cp ^ tPlus) * (cm ^ tMinus) * (2 : ℝ) ^ t
  have hcs_pos : 0 < cs := by
    dsimp only [cs]; split_ifs with hs0
    · norm_num
    · have : (4 * s + 1 + shift : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (show 4 * s + 1 + shift ≤ R by dsimp only [R, shift]; omega)
      have : (0 : ℝ) < (s : ℝ) := by positivity
      have : 0 < (R : ℝ) - (shift : ℝ) - 1 - 2 * (s : ℝ) := by linarith
      positivity
  have hcp_pos : 0 < cp := by
    dsimp only [cp]; split_ifs with hp0
    · norm_num
    · have : (8 * tPlus + 3 + shift : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (show 8 * tPlus + 3 + shift ≤ R by dsimp only [R, shift]; omega)
      have : (0 : ℝ) < (tPlus : ℝ) := by positivity
      have : 0 < (R : ℝ) - (shift : ℝ) - 2 := by linarith
      positivity
  have hcm_pos : 0 < cm := by
    dsimp only [cm]; split_ifs with hm0
    · norm_num
    · have : (8 * tPlus + 3 + shift : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (show 8 * tPlus + 3 + shift ≤ R by dsimp only [R, shift]; omega)
      have : (0 : ℝ) < (tMinus : ℝ) := by positivity
      have : 0 < (R : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ) := by linarith
      positivity
  have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
  have hpart : (wordsOfLength 2 m).filter (fun y ↦ ¬runCount y < R) =
      (Finset.Icc R m).biUnion (binWordsWithRuns m) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, binWordsWithRuns,
      mem_wordsOfLength]
    refine ⟨fun ⟨hlen, hge⟩ ↦ ⟨runCount y, ⟨by omega, hlen ▸ runCount_le_length_asy y⟩,
      ⟨hlen, rfl⟩⟩, fun ⟨_, _, hlen, rfl⟩ ↦ ⟨hlen, by omega⟩⟩
  rw [hpart, Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2))]
  have hprod_m_ge :
      ((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t ≤ ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ) := by
    have hm_ge_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
      linarith
    have hnat_prod : m ^ t ≤ ∏ j ∈ Finset.range t, (m + j) := by
      calc m ^ t = ∏ _j ∈ Finset.range t, m := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range t, (m + j) := Finset.prod_le_prod fun j _ ↦ Nat.le_add_right m j
    calc ((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t = ((1 / 2 : ℝ) * (n : ℝ)) ^ t := (mul_pow _ _ t).symm
      _ ≤ (m : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hm_ge_half t
      _ ≤ ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ) := by exact_mod_cast hnat_prod
  have hprod_m_pos : (0 : ℝ) < ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hprod_m_ge
  have hfiber : ∀ r ∈ Finset.Icc R m,
      ∑ y ∈ binWordsWithRuns m r, asyRunWeight s tPlus tMinus (runCount y) ≤
        (C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
          (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hrR, _⟩
    have hr1 : 1 ≤ r := le_trans hR1 hrR; have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hnot_lt : ¬(r < R) := by omega
    have hw_const : ∑ y ∈ binWordsWithRuns m r, asyRunWeight s tPlus tMinus (runCount y) =
        (#(binWordsWithRuns m r) : ℝ) *
          (1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus)) := by
      have hcongr : ∑ y ∈ binWordsWithRuns m r, asyRunWeight s tPlus tMinus (runCount y) =
          ∑ _y ∈ binWordsWithRuns m r,
            (1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
              ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
              ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) /
                (4 * (tMinus : ℝ))) ^ tMinus)) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hrcy : runCount y = r := (Finset.mem_filter.mp hy).2
        dsimp only [asyRunWeight, shift, R] at *; rw [hrcy]; simp only [hnot_lt, ↓reduceIte]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hw_const, card_binWordsWithRuns hm1 hr1]
    have hinvs : ((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)))⁻¹ ^ s ≤
        (cs / (r : ℝ)) ^ s := by
      cases hs : s with
      | zero => simp
      | succ s' =>
        dsimp only [cs]; simp only [hs, Nat.add_one_ne_zero, ↓reduceIte]
        have h := inv_pow_sub_div_le_asy (R := R) (r := r) (d := shift + 1 + 2 * (s' + 1))
          (c := 2) (k := s' + 1) hrR (by dsimp only [R, shift]; omega) (by norm_num)
        have hsub1 : (r : ℝ) - ((shift + 1 + 2 * (s' + 1) : ℕ) : ℝ) =
            (r : ℝ) - (shift : ℝ) - 1 - 2 * ((s' + 1 : ℕ) : ℝ) := by push_cast; ring
        have hsub2 : (R : ℝ) - ((shift + 1 + 2 * (s' + 1) : ℕ) : ℝ) =
            (R : ℝ) - (shift : ℝ) - 1 - 2 * ((s' + 1 : ℕ) : ℝ) := by push_cast; ring
        have hc2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rwa [hsub1, hsub2, hc2] at h
    have hinvp : ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ)))⁻¹ ^ tPlus ≤
        (cp / (r : ℝ)) ^ tPlus := by
      cases htP : tPlus with
      | zero => simp
      | succ tPlus' =>
        dsimp only [cp]; simp only [htP, Nat.add_one_ne_zero, ↓reduceIte]
        have h := inv_pow_sub_div_le_asy (R := R) (r := r) (d := shift + 2)
          (c := 4) (k := tPlus' + 1) hrR (by dsimp only [R, shift]; omega) (by norm_num)
        have hsub1 : (r : ℝ) - ((shift + 2 : ℕ) : ℝ) = (r : ℝ) - (shift : ℝ) - 2 := by
          push_cast; ring
        have hsub2 : (R : ℝ) - ((shift + 2 : ℕ) : ℝ) = (R : ℝ) - (shift : ℝ) - 2 := by
          push_cast; ring
        have hc4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rwa [hsub1, hsub2, hc4] at h
    have hinvm :
        ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ)))⁻¹ ^ tMinus ≤
          (cm / (r : ℝ)) ^ tMinus := by
      cases htM : tMinus with
      | zero => simp
      | succ tMinus' =>
        dsimp only [cm]; simp only [htM, Nat.add_one_ne_zero, ↓reduceIte]
        have h := inv_pow_sub_div_le_asy (R := R) (r := r) (d := shift + 2 + 8 * tPlus)
          (c := 4) (k := tMinus' + 1) hrR (by dsimp only [R, shift]; omega) (by norm_num)
        have hsub1 : (r : ℝ) - ((shift + 2 + 8 * tPlus : ℕ) : ℝ) =
            (r : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ) := by push_cast; ring
        have hsub2 : (R : ℝ) - ((shift + 2 + 8 * tPlus : ℕ) : ℝ) =
            (R : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ) := by push_cast; ring
        have hc4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rwa [hsub1, hsub2, hc4] at h
    have hprod_le_2rt : ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) ≤ (2 : ℝ) ^ t * (r : ℝ) ^ t := by
      have hnat_prod : ∏ j ∈ Finset.range t, (r + j) ≤ (2 * r) ^ t := by
        calc ∏ j ∈ Finset.range t, (r + j) ≤ ∏ _j ∈ Finset.range t, (2 * r) :=
              Finset.prod_le_prod fun j hj ↦ by
                have := Finset.mem_range.mp hj; dsimp only [R, t] at hrR this; omega
          _ = (2 * r) ^ t := by rw [Finset.prod_const, Finset.card_range]
      have hcast : ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) ≤ ((2 * r) ^ t : ℕ) := by
        exact_mod_cast hnat_prod
      rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hcast
    have hrt_pos : (0 : ℝ) < (r : ℝ) ^ t := by positivity
    have hprod_r_pos : (0 : ℝ) < ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ by omega)
    have hinv_prod :
        1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus) ≤
          C_r / ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) := by
      rw [show 1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus) =
          ((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)))⁻¹ ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ)))⁻¹ ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ)))⁻¹ ^ tMinus by
        simp only [one_div, mul_inv, inv_pow]]
      have hcs_r_nn : 0 ≤ (cs / (r : ℝ)) ^ s :=
        pow_nonneg (div_nonneg (le_of_lt hcs_pos) (le_of_lt hr_pos)) s
      have hcp_r_nn : 0 ≤ (cp / (r : ℝ)) ^ tPlus :=
        pow_nonneg (div_nonneg (le_of_lt hcp_pos) (le_of_lt hr_pos)) tPlus
      have hinvp_nn :
          0 ≤ ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ)))⁻¹ ^ tPlus := by
        have h1 : (shift + 2 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (show shift + 2 ≤ r by dsimp only [R, shift] at hrR ⊢; omega)
        exact pow_nonneg (inv_nonneg.mpr (div_nonneg (by linarith) (by positivity))) tPlus
      have hinvm_nn :
          0 ≤ ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) /
            (4 * (tMinus : ℝ)))⁻¹ ^ tMinus := by
        have h1 : (shift + 2 + 8 * tPlus : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (show shift + 2 + 8 * tPlus ≤ r by dsimp only [R, shift] at hrR ⊢; omega)
        exact pow_nonneg (inv_nonneg.mpr (div_nonneg (by linarith) (by positivity))) tMinus
      calc ((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)))⁻¹ ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ)))⁻¹ ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ)))⁻¹ ^ tMinus
          ≤ (cs / (r : ℝ)) ^ s * (cp / (r : ℝ)) ^ tPlus * (cm / (r : ℝ)) ^ tMinus :=
              mul_le_mul (mul_le_mul hinvs hinvp hinvp_nn hcs_r_nn)
                hinvm hinvm_nn (mul_nonneg hcs_r_nn hcp_r_nn)
        _ = (cs ^ s * cp ^ tPlus * cm ^ tMinus) / (r : ℝ) ^ t := by
              dsimp only [t]; rw [div_pow, div_pow, div_pow, pow_add, pow_add]; ring
        _ ≤ C_r / ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hrt_pos hprod_r_pos]; dsimp only [C_r]
              calc (cs ^ s * cp ^ tPlus * cm ^ tMinus) * ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ)
                  ≤ (cs ^ s * cp ^ tPlus * cm ^ tMinus) * ((2 : ℝ) ^ t * (r : ℝ) ^ t) :=
                      mul_le_mul_of_nonneg_left hprod_le_2rt (by positivity)
                _ = cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t * (r : ℝ) ^ t := by ring
    have hcast_card :
        ((2 * Nat.choose (m - 1) (r - 1) : ℕ) : ℝ) =
          (2 : ℝ) * (Nat.choose (m - 1) (r - 1) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    have habsorb :
        (Nat.choose (m - 1) (r - 1) : ℝ) * (C_r / ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ)) =
          (C_r / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
            (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) := by
      have hnat_eq :
          ((Nat.choose (m - 1) (r - 1) * ∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ) =
            ((Nat.choose (m - 1 + t) (r - 1 + t) * ∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ) := by
        exact_mod_cast choose_mul_prod_add_eq_asy hm1 hr1 t
      rw [Nat.cast_mul, Nat.cast_mul] at hnat_eq
      field_simp [ne_of_gt hprod_r_pos, ne_of_gt hprod_m_pos]; linarith
    rw [hcast_card]
    calc ((2 : ℝ) * (Nat.choose (m - 1) (r - 1) : ℝ)) *
          (1 / (((((r : ℝ) - (shift : ℝ)) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
            ((((r : ℝ) - (shift : ℝ)) - 2) / (4 * (tPlus : ℝ))) ^ tPlus *
            ((((r : ℝ) - (shift : ℝ)) - 2 - 8 * (tPlus : ℝ)) / (4 * (tMinus : ℝ))) ^ tMinus))
        ≤ ((2 : ℝ) * (Nat.choose (m - 1) (r - 1) : ℝ)) *
            (C_r / ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ)) := by gcongr
      _ = (2 : ℝ) * ((Nat.choose (m - 1) (r - 1) : ℝ) *
            (C_r / ((∏ j ∈ Finset.range t, (r + j) : ℕ) : ℝ))) := by ring
      _ = (2 : ℝ) * ((C_r / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
            (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ)) := by rw [habsorb]
      _ = (C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
            (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) := by ring
  have hbinom_sum :
      ∑ r ∈ Finset.Icc R m, (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) ≤ (2 : ℝ) ^ (m - 1 + t) := by
    have himg :
        ∑ r ∈ Finset.Icc R m, (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) =
          ∑ i ∈ (Finset.Icc R m).image (fun r ↦ r - 1 + t), (Nat.choose (m - 1 + t) i : ℝ) := by
      rw [Finset.sum_image]; intro r₁ hr₁ r₂ hr₂ hEq
      have hR1 := (Finset.mem_Icc.mp hr₁).1; have hR2 := (Finset.mem_Icc.mp hr₂).1
      dsimp only at hEq; omega
    rw [himg]
    have hsub_bin :
        ∑ i ∈ (Finset.Icc R m).image (fun r ↦ r - 1 + t), (Nat.choose (m - 1 + t) i : ℝ) ≤
          ∑ i ∈ Finset.range (m - 1 + t + 1), (Nat.choose (m - 1 + t) i : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro i hi; rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hrm := (Finset.mem_Icc.mp hr).2; exact Finset.mem_range.mpr (by omega)
    have hbin_full :
        ∑ i ∈ Finset.range (m - 1 + t + 1), (Nat.choose (m - 1 + t) i : ℝ) =
          (2 : ℝ) ^ (m - 1 + t) := by
      have h := add_pow (1 : ℝ) (1 : ℝ) (m - 1 + t); norm_num at h; exact h.symm
    exact hsub_bin.trans (le_of_eq hbin_full)
  have hpref_pos : 0 < C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ) := by positivity
  calc ∑ r ∈ Finset.Icc R m, ∑ y ∈ binWordsWithRuns m r, asyRunWeight s tPlus tMinus (runCount y)
      ≤ ∑ r ∈ Finset.Icc R m,
          (C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
            (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) := Finset.sum_le_sum hfiber
    _ = (C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
          ∑ r ∈ Finset.Icc R m, (Nat.choose (m - 1 + t) (r - 1 + t) : ℝ) := by
          rw [Finset.mul_sum]
    _ ≤ (C_r * (2 : ℝ) / ((∏ j ∈ Finset.range t, (m + j) : ℕ) : ℝ)) *
          (2 : ℝ) ^ (m - 1 + t) := mul_le_mul_of_nonneg_left hbinom_sum (le_of_lt hpref_pos)
    _ ≤ (C_r * (2 : ℝ) / (((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t)) *
          (2 : ℝ) ^ (m - 1 + t) := by gcongr
    _ ≤ C_main * ((2 : ℝ) ^ n / (n : ℝ) ^ t) := by
          have h2_exp : (2 : ℝ) * (2 : ℝ) ^ (m - 1 + t) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ t := by
            rw [← pow_succ', ← pow_add]; refine pow_le_pow_right₀ (by norm_num) ?_
            dsimp only [m]; omega
          dsimp only [C_main, C_r]
          have hnn_pref :
              0 ≤ (cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t) /
                (((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t) := by positivity
          calc ((cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t) * (2 : ℝ) /
                  (((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t)) * (2 : ℝ) ^ (m - 1 + t)
              = ((cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t) /
                  (((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t)) * ((2 : ℝ) * (2 : ℝ) ^ (m - 1 + t)) := by ring
            _ ≤ ((cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t) /
                  (((1 / 2 : ℝ) ^ t) * (n : ℝ) ^ t)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ t) :=
                mul_le_mul_of_nonneg_left h2_exp hnn_pref
            _ = ((cs ^ s * cp ^ tPlus * cm ^ tMinus * (2 : ℝ) ^ t * (2 : ℝ) ^ t) /
                  ((1 / 2 : ℝ) ^ t)) * ((2 : ℝ) ^ n / (n : ℝ) ^ t) := by ring

/-- Theorem VII.1 (`\label{thm_asybound}`): for non-negative integers $s, t^+, t^-$ with
$t = s + t^+ + t^- \ge 1$, there exist $n_0 \in \mathbb{N}$ and $C > 0$ depending only on
$s, t^+, t^-$ such that for all $n \ge n_0$ and any binary code $\mathcal{C} \subseteq \{0, 1\}^n$
correcting $s$ deletions, at most $t^+$ $0$-right shifts, and at most $t^-$ $0$-left shifts,
$|\mathcal{C}| \le C \frac{2^n}{n^{s + t^+ + t^-}}$. -/
theorem thm_asybound {s tPlus tMinus : ℕ} :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ n₀,
      ∀ C_code : Finset (List (Fin 2)),
        (∀ x ∈ C_code, x.length = n) →
        IsAsyDelTransCode s tPlus tMinus C_code →
        (C_code.card : ℝ) ≤
          C * ((2 : ℝ) ^ n / (n : ℝ) ^ (s + tPlus + tMinus)) := by
  let t : ℕ := s + tPlus + tMinus; let shift : ℕ := 2 * tPlus + 2 * tMinus
  let R : ℕ := max (4 * s + 1) (8 * tPlus + 3) + shift
  let cs : ℝ := if s = 0 then 1
    else (2 * (s : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 1 - 2 * (s : ℝ))
  let cp : ℝ := if tPlus = 0 then 1
    else (4 * (tPlus : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 2)
  let cm : ℝ := if tMinus = 0 then 1
    else (4 * (tMinus : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ))
  let C_main : ℝ :=
    (cs ^ s) * (cp ^ tPlus) * (cm ^ tMinus) * (2 : ℝ) ^ t * (2 : ℝ) ^ t / ((1 / 2 : ℝ) ^ t)
  have hCmain_pos : 0 < C_main := by
    have hcs : 0 < cs := by
      dsimp only [cs]; split_ifs with hs0
      · norm_num
      · have : (4 * s + 1 + shift : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (show 4 * s + 1 + shift ≤ R by dsimp only [R]; omega)
        have : (0 : ℝ) < (s : ℝ) := by positivity
        have : 0 < (R : ℝ) - (shift : ℝ) - 1 - 2 * (s : ℝ) := by linarith
        positivity
    have hcp : 0 < cp := by
      dsimp only [cp]; split_ifs with hp0
      · norm_num
      · have : (8 * tPlus + 3 + shift : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (show 8 * tPlus + 3 + shift ≤ R by dsimp only [R]; omega)
        have : (0 : ℝ) < (tPlus : ℝ) := by positivity
        have : 0 < (R : ℝ) - (shift : ℝ) - 2 := by linarith
        positivity
    have hcm : 0 < cm := by
      dsimp only [cm]; split_ifs with hm0
      · norm_num
      · have : (8 * tPlus + 3 + shift : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (show 8 * tPlus + 3 + shift ≤ R by dsimp only [R]; omega)
        have : (0 : ℝ) < (tMinus : ℝ) := by positivity
        have : 0 < (R : ℝ) - (shift : ℝ) - 2 - 8 * (tPlus : ℝ) := by linarith
        positivity
    dsimp only [C_main]; positivity
  let M_tail : ℝ := (R : ℝ) * (2 : ℝ)
  have hM_pos : 0 < M_tail := by dsimp only [M_tail, R]; positivity
  have hev_tail : ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℕ) : ℝ) ^ (R + t) / (2 : ℝ) ^ n ≤ 1 / M_tail :=
    ((tendsto_poly_div_two_pow_atTop (R + t)).eventually (gt_mem_nhds (by positivity))).mono
      fun _ h ↦ le_of_lt h
  rcases Filter.eventually_atTop.mp hev_tail with ⟨N_tail, hN_tail⟩
  refine ⟨max (2 * s + 2) N_tail, C_main + 1, by positivity, fun n hn C_code hC_len hC_code ↦ ?_⟩
  have hn_lin : 2 * s + 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_tail : N_tail ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := n - s; let w : List (Fin 2) → ℝ := fun y ↦ asyRunWeight s tPlus tMinus (runCount y)
  have hpack :=
    card_code_le_sum_weights (asyDelTransBall s tPlus tMinus) C_code (wordsOfLength 2 m) w
      ((isAsyDelTransCode_iff_isChannelCode s tPlus tMinus C_code).mp hC_code)
      (fun x hx ↦ asyDelTransBall_subset_wordsOfLength (hC_len x hx) (by omega))
      (fun y _ ↦ le_of_lt (asyRunWeight_pos s tPlus tMinus (runCount y)))
      (fun x hx ↦ asyRunWeight_ball_ge_one (by omega) (hC_len x hx))
  rw [← Finset.sum_filter_add_sum_filter_not (wordsOfLength 2 m) (fun y ↦ runCount y < R) w]
    at hpack
  have hlow_sum :
      ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ runCount y < R), w y ≤
        (2 : ℝ) ^ n / (n : ℝ) ^ t := by
    have heq1 : ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ runCount y < R), w y =
        (((wordsOfLength 2 m).filter (fun y ↦ runCount y < R)).card : ℝ) := by
      have hcongr : ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ runCount y < R), w y =
          ∑ _y ∈ (wordsOfLength 2 m).filter (fun y ↦ runCount y < R), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        dsimp only [w, asyRunWeight]; have hlt := (Finset.mem_filter.mp hy).2
        change runCount y < max (4 * s + 1) (8 * tPlus + 3) + (2 * tPlus + 2 * tMinus) at hlt
        simp only [hlt, ↓reduceIte]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq1]
    have hlt_bound := card_binWords_runCount_lt_le (R := R) (by omega : 1 ≤ m)
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ n + 1 by omega)
    have hn_le_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have htail_eq := hN_tail n hn_tail
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hnt_pos : (0 : ℝ) < (n : ℝ) ^ t := by positivity
    rw [le_div_iff₀ hnt_pos]; rw [div_le_div_iff₀ h2n_pos hM_pos] at htail_eq
    calc (((wordsOfLength 2 m).filter (fun y ↦ runCount y < R)).card : ℝ) * (n : ℝ) ^ t
        ≤ ((R : ℝ) * (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R) * ((n + 1 : ℕ) : ℝ) ^ t := by gcongr
      _ ≤ ((R : ℝ) * (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ R) * ((n + 1 : ℕ) : ℝ) ^ t := by gcongr
      _ = M_tail * ((n + 1 : ℕ) : ℝ) ^ (R + t) := by
            dsimp only [M_tail]; rw [pow_add]; ring
      _ ≤ 1 * (2 : ℝ) ^ n := by linarith
      _ = (2 : ℝ) ^ n := one_mul _
  have hhigh_sum :
      ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ ¬runCount y < R), w y ≤
        C_main * ((2 : ℝ) ^ n / (n : ℝ) ^ t) :=
    asyHighSum_le hn_lin
  calc (C_code.card : ℝ)
      ≤ ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ runCount y < R), w y +
          ∑ y ∈ (wordsOfLength 2 m).filter (fun y ↦ ¬runCount y < R), w y := hpack
    _ ≤ (2 : ℝ) ^ n / (n : ℝ) ^ t + C_main * ((2 : ℝ) ^ n / (n : ℝ) ^ t) :=
          add_le_add hlow_sum hhigh_sum
    _ = (C_main + 1) * ((2 : ℝ) ^ n / (n : ℝ) ^ t) := by ring

/-- Counterexample showing that the intermediate inequality in Lemma VII.1
(`\label{lem_asyballsize}`, lines 932–933) between the binomial lower bound and the real lower
bound fails for $s = 1$, $t^+ = 1$, $t^- = 2$, and
$\mathbf{x} = [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]$ ($r(\mathbf{x}) = 11$):
the binomial lower bound vanishes because $\lfloor \lceil 11/2 \rceil / 2 \rfloor - 2 = 1 < 2$,
whereas the real lower bound equals $9/64 > 0$, while both bounds individually hold below
$|\mathcal{B}_{1}^{1,2}(\mathbf{x})|$ via `lem_asyballsize_binom` and `lem_asyballsize`. -/
theorem lem_asyballsize_chain_counterexample_r11 :
    let x : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
    let binomBound : ℕ :=
      (∑ i ∈ Finset.range (1 + 1), Nat.choose (runCount x / 2 - 1) i) *
        Nat.choose (((runCount x + 1) / 2) / 2) 1 *
        Nat.choose (((runCount x + 1) / 2) / 2 - 2 * 1) 2
    let realBound : ℝ :=
      (((runCount x : ℝ) - 1 - 2 * 1) / (2 * 1)) ^ 1 *
        (((runCount x : ℝ) - 2) / (4 * 1)) ^ 1 *
        (((runCount x : ℝ) - 2 - 8 * 1) / (4 * 2)) ^ 2
    runCount x = 11 ∧ max (4 * 1 + 1) (8 * 1 + 2) ≤ runCount x ∧
      binomBound = 0 ∧ realBound = 9 / 64 ∧ (0 : ℝ) < realBound ∧
      (binomBound : ℝ) < realBound ∧
      (binomBound : ℝ) ≤ (#(asyDelTransBall 1 1 2 x) : ℝ) ∧
      realBound ≤ (#(asyDelTransBall 1 1 2 x) : ℝ) := by
  intro x binomBound realBound
  have hrc : runCount x = 11 := by dsimp only [x]; decide
  have hmax : max (4 * 1 + 1) (8 * 1 + 2) ≤ runCount x := by omega
  have hbinom : binomBound = 0 := by
    dsimp only [binomBound]
    rw [hrc]
    decide
  have hreal : realBound = 9 / 64 := by
    dsimp only [realBound]
    rw [hrc]
    norm_num
  have hreal_pos : (0 : ℝ) < realBound := by
    rw [hreal]
    norm_num
  have hlt : (binomBound : ℝ) < realBound := by
    rw [hbinom, hreal]
    norm_num
  have hball_binom : (binomBound : ℝ) ≤ (#(asyDelTransBall 1 1 2 x) : ℝ) := by
    exact_mod_cast lem_asyballsize_binom (s := 1) (tPlus := 1) (tMinus := 2) x hmax
  have hball_real : realBound ≤ (#(asyDelTransBall 1 1 2 x) : ℝ) := by
    simpa only [realBound, Nat.cast_one, Nat.cast_ofNat] using
      lem_asyballsize (s := 1) (tPlus := 1) (tMinus := 2) x hmax
  exact ⟨hrc, hmax, hbinom, hreal, hreal_pos, hlt, hball_binom, hball_real⟩

end Papers.arxiv_2507_04806
