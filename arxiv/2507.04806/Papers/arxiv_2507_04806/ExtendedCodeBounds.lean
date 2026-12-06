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

public import Papers.arxiv_2507_04806.ExtendedCodeBalls

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Codes Tolerating Insertions and Substitutions

This module formalizes Theorem VI.1 (`\label{thm_extenedbound}`, lines 897–921) of Section VI
(`\label{sec_boundextension}`) of Zuo Ye and Gennian Ge, "On the Maximum Size of Codes Under
the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under standard Lean axioms, building
on `Papers.«arxiv-2507.04806».ExtendedCodeBalls`.

## Main declarations

- **Weight function and asymptotic code-size upper bound (Theorem VI.1)**:
  `extRunWeight`, `thm_extenedbound`.

## Source correspondence

- Section VI (`\label{sec_boundextension}`, lines 897–921):
  - Theorem VI.1 (`\label{thm_extenedbound}`, lines 897–899): `thm_extenedbound`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! #### Section 3: Run-Count Enumeration and Theorem VI.1 (`\label{thm_extenedbound}`) -/

private theorem runCount_le_length_ext {α : Type*} [DecidableEq α] (x : List α) :
    runCount x ≤ x.length := by
  induction x using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t _ ih =>
    have hb := ih b; rw [runCount_cons_cons]; split_ifs <;> simp at hb ⊢ <;> omega

private def wordsWithRuns (q m r : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q m).filter (fun y ↦ runCount y = r)

private theorem card_wordsWithRuns {q m r : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    #(wordsWithRuns q m r) = q * (q - 1) ^ (r - 1) * Nat.choose (m - 1) (r - 1) := by
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    have hall1 : ∀ y ∈ wordsOfLength q 1, runCount y = 1 := by
      intro y hy; rcases List.length_eq_one_iff.mp (mem_wordsOfLength.mp hy) with ⟨_, rfl⟩; rfl
    by_cases hr1 : r = 1
    · subst hr1; rw [wordsWithRuns, Finset.filter_true_of_mem hall1, card_wordsOfLength]; simp
    · have hemp : wordsWithRuns q 1 r = ∅ := by
        ext y; simp only [wordsWithRuns, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hy hrc; exact hr1 (hrc.symm.trans (hall1 y hy))
      rw [hemp, Finset.card_empty, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ m hm ih =>
    let dflt : Fin q := ⟨0, hq⟩
    let sameSet := (wordsWithRuns q m r).image (fun w ↦ w.headD dflt :: w)
    let diffSet := (wordsWithRuns q m (r - 1)).biUnion fun w ↦
      ((Finset.univ : Finset (Fin q)).erase (w.headD dflt)).image (fun a ↦ a :: w)
    have hsplit : wordsWithRuns q (m + 1) r = sameSet ∪ diffSet := by
      ext y; simp only [wordsWithRuns, Finset.mem_filter, mem_wordsOfLength, Finset.mem_union,
        sameSet, diffSet, Finset.mem_image, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hlen, hrc⟩; cases y with
        | nil => simp at hlen
        | cons a w =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hw0 : 0 < w.length := by omega
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw0) with ⟨b, t, rfl⟩
          rw [runCount_cons_cons] at hrc
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte] at hrc; exact Or.inl ⟨a :: t, ⟨hlen, hrc⟩, by simp⟩
          · simp only [hab, ↓reduceIte] at hrc
            exact Or.inr ⟨b :: t, ⟨hlen, by omega⟩, a, hab, rfl⟩
      · rintro (⟨w, ⟨hlen, hrc⟩, rfl⟩ | ⟨w, ⟨hlen, hrc⟩, a, hab, rfl⟩)
        · have hw0 : 0 < w.length := by omega
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw0) with ⟨b, t, rfl⟩
          exact ⟨by simp [hlen], by simpa using hrc⟩
        · have hw0 : 0 < w.length := by omega
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw0) with ⟨b, t, rfl⟩
          rw [List.headD_cons] at hab
          have hpos := (runCount_pos_iff (b :: t)).mpr (List.cons_ne_nil b t)
          simp only [List.length_cons, runCount_cons_cons, hab, ↓reduceIte]
          rw [hrc] at hpos ⊢
          exact ⟨congrArg (· + 1) hlen, by omega⟩
    have hdisj : Disjoint sameSet diffSet := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩
      rcases Finset.mem_image.mp hy2' with ⟨a, ha, hEq⟩
      rcases List.cons.inj hEq with ⟨ha_eq, rfl⟩; exact (Finset.mem_erase.mp ha).1 ha_eq
    have hcard_same : #sameSet = #(wordsWithRuns q m r) :=
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
    have hcard_diff : #diffSet = (q - 1) * #(wordsWithRuns q m (r - 1)) := by
      rw [Finset.card_biUnion]
      · have heach : ∀ w ∈ wordsWithRuns q m (r - 1),
            #(((Finset.univ : Finset (Fin q)).erase (w.headD dflt)).image (fun a ↦ a :: w)) =
              q - 1 := fun w _ ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      · intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨_, _, hEq⟩
        exact hne (List.cons.inj hEq).2.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_same, hcard_diff]
    by_cases hr1 : r = 1
    · subst hr1
      have hemp0 : wordsWithRuns q m 0 = ∅ := by
        ext w; simp only [wordsWithRuns, Finset.mem_filter, mem_wordsOfLength, Finset.notMem_empty,
          iff_false, not_and]; intro hlen _
        have : 1 ≤ runCount w := (runCount_pos_iff w).mpr (List.ne_nil_of_length_pos (by omega))
        omega
      rw [hemp0, Finset.card_empty, Nat.mul_zero, Nat.add_zero, ih (by omega)]; simp
    · rw [ih hr, ih (by omega)]
      have hpow : (q - 1) * (q * (q - 1) ^ (r - 1 - 1) * Nat.choose (m - 1) (r - 1 - 1)) =
          q * (q - 1) ^ (r - 1) * Nat.choose (m - 1) (r - 2) := by
        have hsub : r - 1 = (r - 1 - 1) + 1 := by omega
        have hsub2 : r - 1 - 1 = r - 2 := by omega
        calc (q - 1) * (q * (q - 1) ^ (r - 1 - 1) * Nat.choose (m - 1) (r - 1 - 1))
            = q * ((q - 1) ^ (r - 1 - 1) * (q - 1)) * Nat.choose (m - 1) (r - 2) := by
              rw [hsub2]; ring
          _ = q * (q - 1) ^ (r - 1) * Nat.choose (m - 1) (r - 2) := by rw [← pow_succ, ← hsub]
      rw [hpow, ← Nat.mul_add]; congr 1
      have hm_eq : m = (m - 1) + 1 := by omega
      have hr_eq : r - 1 = (r - 2) + 1 := by omega
      conv_rhs => rw [hm_eq, hr_eq]
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hr_eq]; ring

private theorem card_wordsOfLength_runCount_lt_le {q m R : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (((wordsOfLength q m).filter (fun y ↦ runCount y < R)).card : ℝ) ≤
      (R : ℝ) * (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R := by
  have hsub : (wordsOfLength q m).filter (fun y ↦ runCount y < R) ⊆
      (Finset.Ico 1 R).biUnion (wordsWithRuns q m) := by
    intro y hy; rcases Finset.mem_filter.mp hy with ⟨hym, hlt⟩
    have hlen : y.length = m := mem_wordsOfLength.mp hym
    have hr1 : 1 ≤ runCount y := (runCount_pos_iff y).mpr (List.ne_nil_of_length_pos (by omega))
    exact Finset.mem_biUnion.mpr
      ⟨runCount y, Finset.mem_Ico.mpr ⟨hr1, hlt⟩, Finset.mem_filter.mpr ⟨hym, rfl⟩⟩
  have hcast : (((wordsOfLength q m).filter (fun y ↦ runCount y < R)).card : ℝ) ≤
      ∑ r ∈ Finset.Ico 1 R, (#(wordsWithRuns q m r) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have heach :
      ∀ r ∈ Finset.Ico 1 R, (#(wordsWithRuns q m r) : ℝ) ≤ (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R := by
    intro r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hrR⟩
    rw [card_wordsWithRuns hq hm hr1]
    have hq_part : q * (q - 1) ^ (r - 1) ≤ q ^ R := by
      calc q * (q - 1) ^ (r - 1) ≤ q * q ^ (r - 1) :=
            Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.sub_le q 1) _)
        _ = q ^ r := (pow_succ' q (r - 1)).symm.trans (by congr 1; omega)
        _ ≤ q ^ R := Nat.pow_le_pow_right hq (by omega)
    have hc_part : Nat.choose (m - 1) (r - 1) ≤ (m + 1) ^ R := by
      calc Nat.choose (m - 1) (r - 1) ≤ (m - 1) ^ (r - 1) := Nat.choose_le_pow _ _
        _ ≤ (m + 1) ^ (r - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (m + 1) ^ R := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast Nat.mul_le_mul hq_part hc_part
  calc (((wordsOfLength q m).filter (fun y ↦ runCount y < R)).card : ℝ)
      ≤ ∑ r ∈ Finset.Ico 1 R, (#(wordsWithRuns q m r) : ℝ) := hcast
    _ ≤ ∑ _r ∈ Finset.Ico 1 R, (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R := Finset.sum_le_sum heach
    _ = ((R - 1 : ℕ) : ℝ) * ((q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (R : ℝ) * (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R := by
          have hR1 : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
          have hnn : 0 ≤ (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R := by positivity
          nlinarith

private theorem add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih => cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1); have h2 := ih k
      have hp1 := Nat.choose_succ_succ n k; have hp2 := Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
              (Nat.choose n k + Nat.choose n (k + 1)) := by rw [hp1]; ring
        _ = (k + 1) * Nat.choose (n + 1) (k + 1) + (k + 2) * Nat.choose (n + 1) (k + 2) +
              Nat.choose (n + 1) (k + 1) := by rw [h1, h2, hp1]
        _ = (k + 2) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) := by ring
        _ = (k + 2) * Nat.choose (n + 1 + 1) (k + 1 + 1) := by rw [hp2]

private theorem choose_mul_prod_add_eq {m r : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r) (k : ℕ) :
    Nat.choose (m - 1) (r - 1) * ∏ j ∈ Finset.range k, (m + j) =
      Nat.choose (m - 1 + k) (r - 1 + k) * ∏ j ∈ Finset.range k, (r + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← Nat.mul_assoc, ih]
    have hsucc := add_one_mul_choose_eq (m - 1 + k) (r - 1 + k)
    have hm1' : m - 1 + (k + 1) = m + k := by omega
    have hr1' : r - 1 + (k + 1) = r + k := by omega
    have hm_eq : m - 1 + k + 1 = m + k := by omega
    have hr_eq : r - 1 + k + 1 = r + k := by omega
    rw [hm_eq, hr_eq] at hsucc
    have hstep : Nat.choose (m - 1 + k) (r - 1 + k) * (m + k) =
        Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) * (r + k) := by
      rw [hm1', hr1']; linarith
    calc (Nat.choose (m - 1 + k) (r - 1 + k) * ∏ j ∈ Finset.range k, (r + j)) * (m + k)
        = (Nat.choose (m - 1 + k) (r - 1 + k) * (m + k)) * ∏ j ∈ Finset.range k, (r + j) := by ring
      _ = (Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) * (r + k)) *
            ∏ j ∈ Finset.range k, (r + j) := by rw [hstep]
      _ = Nat.choose (m - 1 + (k + 1)) (r - 1 + (k + 1)) *
            ((∏ j ∈ Finset.range k, (r + j)) * (r + k)) := by ring

private theorem tendsto_poly_div_pow_atTop {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d / (q : ℝ) ^ n) Filter.atTop (nhds 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop hlog_pos)
  have hscaled := hcomp.const_mul ((q : ℝ) / (Real.log (q : ℝ)) ^ d)
  rw [mul_zero] at hscaled; refine hscaled.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
  have hexp : Real.exp (-(Real.log (q : ℝ) * ((n + 1 : ℕ) : ℝ))) = ((q : ℝ) ^ (n + 1))⁻¹ := by
    rw [Real.exp_neg, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
  rw [hexp, mul_pow, pow_succ]
  field_simp [pow_ne_zero d (ne_of_gt hlog_pos), ne_of_gt hq_pos, pow_ne_zero n (ne_of_gt hq_pos)]

private noncomputable def extRunWeight (q sD sI tT tS n : ℕ) (r : ℕ) : ℝ :=
  let r₀ := max (8 * sD + 3) (8 * tT + 7)
  let shift := 2 * sI + 2 * tS + 2 * tT
  let n_qIS := ((q : ℝ) - 1) ^ (sI + tS) *
    (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
    (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS
  if r < r₀ + shift then 1
  else 1 / (n_qIS *
    ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
    ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT)

private theorem extRunWeight_pos {q sD sI tT tS n r : ℕ} (hq : 2 ≤ q)
    (hnI : 8 * sI + 3 ≤ n) (hnS : 4 * tS + 3 ≤ n) :
    0 < extRunWeight q sD sI tT tS n r := by
  dsimp only [extRunWeight]; split_ifs with hlt
  · norm_num
  · have hge : max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) ≤ r := Nat.not_lt.mp hlt
    have hm1 : 8 * sD + 3 ≤ max (8 * sD + 3) (8 * tT + 7) := le_max_left _ _
    have hm2 : 8 * tT + 7 ≤ max (8 * sD + 3) (8 * tT + 7) := le_max_right _ _
    have hrD : (2 * sI + 2 * tS + 2 * tT) + 3 + 4 * sD + 4 * sD ≤ r := by omega
    have hrT : (2 * sI + 2 * tS + 2 * tT) + 7 + 8 * tT ≤ r := by omega
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hfI : 0 < (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI := by
      simpa [sub_sub] using
        div_sub_pow_pos_ext (x := n) (b := 3 + 4 * sI) (c := 4) (k := sI) (by omega) (by norm_num)
    have hfS : 0 < (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS :=
      div_sub_pow_pos_ext (x := n) (b := 3) (c := 4) (k := tS) (by omega) (by norm_num)
    have hfD : 0 < ((((r : ℝ) - ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ)) - 3 - 4 * (sD : ℝ)) /
        (4 * (sD : ℝ))) ^ sD := by
      have h := div_sub_pow_pos_ext (x := r) (b := (2 * sI + 2 * tS + 2 * tT) + 3 + 4 * sD)
        (c := 4) (k := sD) (Or.inr hrD) (by norm_num)
      have hsub : ((r : ℝ) - (((2 * sI + 2 * tS + 2 * tT) + 3 + 4 * sD : ℕ) : ℝ)) =
          ((r : ℝ) - ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ)) - 3 - 4 * (sD : ℝ) := by push_cast; ring
      rwa [hsub] at h
    have hfT : 0 < ((((r : ℝ) - ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ)) - 7) /
        (8 * (tT : ℝ))) ^ tT := by
      have h := div_sub_pow_pos_ext (x := r) (b := (2 * sI + 2 * tS + 2 * tT) + 7)
        (c := 8) (k := tT) (Or.inr hrT) (by norm_num)
      have hsub : ((r : ℝ) - (((2 * sI + 2 * tS + 2 * tT) + 7 : ℕ) : ℝ)) =
          ((r : ℝ) - ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ)) - 7 := by push_cast; ring
      rwa [hsub] at h
    positivity

private theorem extRunWeight_ball_ge_one {q sD sI tT tS n : ℕ} (hq : 2 ≤ q)
    (hn : max (8 * sI + 3) (4 * tS + 3) ≤ n)
    (hsD : sD ≤ n) {x : List (Fin q)} (hx : x.length = n) :
    1 ≤ ∑ y ∈ extDelInsTransSubBall q sD sI tT tS x,
      extRunWeight q sD sI tT tS n (runCount y) := by
  have hnI : 8 * sI + 3 ≤ n := le_of_max_le_left hn
  have hnS : 4 * tS + 3 ≤ n := le_of_max_le_right hn
  let r₀ := max (8 * sD + 3) (8 * tT + 7); let shift := 2 * sI + 2 * tS + 2 * tT
  by_cases hex_small : ∃ y ∈ extDelInsTransSubBall q sD sI tT tS x, runCount y < r₀ + shift
  · rcases hex_small with ⟨y₀, hy₀, hlt⟩
    dsimp only [r₀, shift] at hlt
    have hw1 : extRunWeight q sD sI tT tS n (runCount y₀) = 1 := by
      dsimp only [extRunWeight]; simp only [hlt, ↓reduceIte]
    calc (1 : ℝ) = extRunWeight q sD sI tT tS n (runCount y₀) := hw1.symm
      _ ≤ ∑ y ∈ extDelInsTransSubBall q sD sI tT tS x,
            extRunWeight q sD sI tT tS n (runCount y) :=
          Finset.single_le_sum (fun y _ ↦ le_of_lt (extRunWeight_pos hq hnI hnS)) hy₀
  · push Not at hex_small
    let z0 : Fin q := ⟨0, by omega⟩; let y_wit := x.drop sD ++ List.replicate sI z0
    have hwit_mem : y_wit ∈ extDelInsTransSubBall q sD sI tT tS x := by
      have h1 := delBall_subset_extDelInsTransSubBall q sD x
        (mem_delBall.mpr ⟨List.drop_sublist sD x, by simp; omega⟩)
      have h2 : List.replicate sI z0 ∈ extDelInsTransSubBall q 0 sI tT tS [] := by
        rcases mem_extDelInsTransSubBall.mp (insBall_subset_extDelInsTransSubBall q sI []
          (mem_insBall.mpr ⟨List.nil_sublist (List.replicate sI z0), by simp⟩)) with
          ⟨tT', htT', tS', htS', hseq⟩
        exact mem_extDelInsTransSubBall.mpr ⟨tT', by omega, tS', by omega, hseq⟩
      simpa [y_wit] using append_mem_extDelInsTransSubBall h1 h2
    have hrx_ge : r₀ ≤ runCount x := by
      have hR_le := hex_small y_wit hwit_mem
      have hrc_le := runCount_le_of_mem_extDelInsTransSubBall hwit_mem
      dsimp only [r₀, shift] at hR_le ⊢; omega
    have hlow := lem_extensionlowerbound hq x hrx_ge (hx ▸ hn)
    have hterm_ge : ∀ y ∈ extDelInsTransSubBall q sD sI tT tS x,
        1 / (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) ≤
          extRunWeight q sD sI tT tS n (runCount y) := by
      intro y hy; have hRy := hex_small y hy
      have hrc_y := runCount_le_of_mem_extDelInsTransSubBall hy
      have hpos_y := extRunWeight_pos (q := q) (sD := sD) (sI := sI) (tT := tT) (tS := tS)
        (n := n) (r := runCount y) hq hnI hnS
      dsimp only [r₀, shift] at hRy
      have hnot_lt :
          ¬(runCount y < max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT)) := by
        omega
      dsimp only [extRunWeight] at hpos_y ⊢; simp only [hnot_lt, ↓reduceIte] at hpos_y ⊢
      refine one_div_le_one_div_of_le (one_div_pos.mp (by exact hpos_y)) ?_
      refine le_trans ?_ (by simpa [hx] using hlow)
      have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      have hnqIS_nn : 0 ≤ ((q : ℝ) - 1) ^ (sI + tS) *
          (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
          (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS := by
        have hfI : 0 ≤ (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI := by
          simpa [sub_sub] using le_of_lt (div_sub_pow_pos_ext (x := n) (b := 3 + 4 * sI)
            (c := 4) (k := sI) (by omega) (by norm_num))
        have hfS : 0 ≤ (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS := le_of_lt
          (div_sub_pow_pos_ext (x := n) (b := 3) (c := 4) (k := tS) (by omega) (by norm_num))
        exact mul_nonneg (mul_nonneg (pow_nonneg hq1_nn _) hfI) hfS
      have hfD_le :
          ((((runCount y : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD ≤
            (((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD := by
        dsimp only [shift]
        simpa [sub_sub, add_assoc] using div_sub_pow_mono_ext (y := runCount y) (x := runCount x)
          (shift := 2 * sI + 2 * tS + 2 * tT) (b := 3 + 4 * sD) (c := 4) (k := sD)
          (by omega) (by omega) (by norm_num)
      have hfT_le :
          ((((runCount y : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT ≤
            (((runCount x : ℝ) - 7) / (8 * (tT : ℝ))) ^ tT := by
        dsimp only [shift]
        exact div_sub_pow_mono_ext (y := runCount y) (x := runCount x)
          (shift := 2 * sI + 2 * tS + 2 * tT) (b := 7) (c := 8) (k := tT)
          (by omega) (by omega) (by norm_num)
      have hnn1 : 0 ≤ ((q : ℝ) - 1) ^ (sI + tS) *
          (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
          (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS *
          (((runCount x : ℝ) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD := by
        refine mul_nonneg hnqIS_nn (le_of_lt ?_)
        have h := div_sub_pow_pos_ext (x := runCount x) (b := 3 + 4 * sD) (c := 4) (k := sD)
          (by dsimp only [r₀] at hrx_ge; omega) (by norm_num)
        have hsub : (runCount x : ℝ) - ((3 + 4 * sD : ℕ) : ℝ) =
            (runCount x : ℝ) - 3 - 4 * (sD : ℝ) := by push_cast; ring
        have hc4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rwa [hsub, hc4] at h
      have hnn2 : 0 ≤ ((((runCount y : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT := by
        dsimp only [shift]
        have h := div_sub_pow_pos_ext (x := runCount y)
          (b := (2 * sI + 2 * tS + 2 * tT) + 7) (c := 8) (k := tT) (by omega) (by norm_num)
        have hsub : (runCount y : ℝ) - (((2 * sI + 2 * tS + 2 * tT) + 7 : ℕ) : ℝ) =
            (runCount y : ℝ) - ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ) - 7 := by push_cast; ring
        have hc8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
        rw [hsub, hc8] at h
        exact le_of_lt h
      dsimp only [shift] at hfD_le hfT_le hnn2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfD_le hnqIS_nn) hfT_le hnn2 hnn1
    have hcard_pos : (0 : ℝ) < (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨y_wit, hwit_mem⟩
    calc (1 : ℝ) = (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ) *
            (1 / (#(extDelInsTransSubBall q sD sI tT tS x) : ℝ)) := by
          rw [mul_one_div, div_self (ne_of_gt hcard_pos)]
      _ ≤ ∑ y ∈ extDelInsTransSubBall q sD sI tT tS x,
            extRunWeight q sD sI tT tS n (runCount y) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_ge

private theorem inv_pow_sub_div_le_ext {R r d c k : ℕ}
    (hRr : R ≤ r) (hR : k = 0 ∨ d + 1 ≤ R) (hc : 1 ≤ c) :
    ((((r : ℝ) - (d : ℝ)) / ((c : ℝ) * (k : ℝ)))⁻¹) ^ k ≤
      ((if k = 0 then (1 : ℝ) else ((c : ℝ) * (k : ℝ) * (R : ℝ)) / ((R : ℝ) - (d : ℝ))) /
        (r : ℝ)) ^ k := by
  cases k with
  | zero => simp
  | succ k' =>
    rcases hR with h0 | hR
    · omega
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have hR_r : (d : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hR
      have hRr_r : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hRr
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
      have hck_pos : (0 : ℝ) < (c : ℝ) * ((k' + 1 : ℕ) : ℝ) := mul_pos hc_pos hk_pos
      have hdenR : 0 < (R : ℝ) - (d : ℝ) := by linarith
      have hdenr : 0 < (r : ℝ) - (d : ℝ) := by linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
      have hprod_nn : 0 ≤ ((r : ℝ) - (R : ℝ)) * (d : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hRr_r) (Nat.cast_nonneg d)
      have h1 : ((R : ℝ) - (d : ℝ)) * (r : ℝ) ≤ (R : ℝ) * ((r : ℝ) - (d : ℝ)) := by
        have hdiff : (R : ℝ) * ((r : ℝ) - (d : ℝ)) - ((R : ℝ) - (d : ℝ)) * (r : ℝ) =
            ((r : ℝ) - (R : ℝ)) * (d : ℝ) := by ring
        linarith
      have h2 : (c : ℝ) * ((k' + 1 : ℕ) : ℝ) * (((R : ℝ) - (d : ℝ)) * (r : ℝ)) ≤
          (c : ℝ) * ((k' + 1 : ℕ) : ℝ) * ((R : ℝ) * ((r : ℝ) - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hck_pos)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [inv_div, div_div, div_le_div_iff₀ hdenr (mul_pos hdenR hr_pos)]
      have hdiff2 :
          ((c : ℝ) * ((k' + 1 : ℕ) : ℝ) * (R : ℝ)) * ((r : ℝ) - (d : ℝ)) -
            ((c : ℝ) * ((k' + 1 : ℕ) : ℝ)) * (((R : ℝ) - (d : ℝ)) * (r : ℝ)) =
          (c : ℝ) * ((k' + 1 : ℕ) : ℝ) * ((R : ℝ) * ((r : ℝ) - (d : ℝ))) -
            (c : ℝ) * ((k' + 1 : ℕ) : ℝ) * (((R : ℝ) - (d : ℝ)) * (r : ℝ)) := by ring
      linarith

private noncomputable def extCMain (q sD sI tT tS : ℕ) : ℝ :=
  let shift := 2 * sI + 2 * tS + 2 * tT
  let R := max (8 * sD + 3) (8 * tT + 7) + shift
  let k := sD + tT
  let cD : ℝ := if sD = 0 then 1
    else (4 * (sD : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 3 - 4 * (sD : ℝ))
  let cT : ℝ := if tT = 0 then 1 else (8 * (tT : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 7)
  let cI : ℝ := if sI = 0 then 1 else 1 / (8 * (sI : ℝ))
  let cS : ℝ := if tS = 0 then 1 else 1 / (8 * (tS : ℝ))
  let C_n : ℝ := ((q : ℝ) - 1) ^ (sI + tS) * (cI ^ sI) * (cS ^ tS) * ((1 / 2 : ℝ) ^ k)
  (cD ^ sD) * (cT ^ tT) * (2 : ℝ) ^ k * (q : ℝ) ^ (sI + tT) / (C_n * ((q : ℝ) - 1) ^ k)

private theorem extCMain_pos {q sD sI tT tS : ℕ} (hq : 2 ≤ q) :
    0 < extCMain q sD sI tT tS := by
  dsimp only [extCMain]
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hcD : 0 < if sD = 0 then (1 : ℝ) else
      (4 * (sD : ℝ) * ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ)) /
        (((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) -
          ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ) - 3 - 4 * (sD : ℝ)) := by
    split_ifs with hs0
    · norm_num
    · have h1 : (8 * sD + 3 + (2 * sI + 2 * tS + 2 * tT) : ℝ) ≤
          ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) := by
        exact_mod_cast (show 8 * sD + 3 + (2 * sI + 2 * tS + 2 * tT) ≤
          max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) by omega)
      have : (0 : ℝ) < (sD : ℝ) := Nat.cast_pos.mpr (by omega)
      have : 0 < ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) -
          ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ) - 3 - 4 * (sD : ℝ) := by push_cast at h1 ⊢; linarith
      positivity
  have hcT : 0 < if tT = 0 then (1 : ℝ) else
      (8 * (tT : ℝ) * ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ)) /
        (((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) -
          ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ) - 7) := by
    split_ifs with ht0
    · norm_num
    · have h1 : (8 * tT + 7 + (2 * sI + 2 * tS + 2 * tT) : ℝ) ≤
          ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) := by
        exact_mod_cast (show 8 * tT + 7 + (2 * sI + 2 * tS + 2 * tT) ≤
          max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) by omega)
      have : (0 : ℝ) < (tT : ℝ) := Nat.cast_pos.mpr (by omega)
      have : 0 < ((max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) : ℕ) : ℝ) -
          ((2 * sI + 2 * tS + 2 * tT : ℕ) : ℝ) - 7 := by push_cast at h1 ⊢; linarith
      positivity
  have hcI : 0 < if sI = 0 then (1 : ℝ) else 1 / (8 * (sI : ℝ)) := by split_ifs <;> positivity
  have hcS : 0 < if tS = 0 then (1 : ℝ) else 1 / (8 * (tS : ℝ)) := by split_ifs <;> positivity
  positivity

private theorem extHighSum_le {q sD sI tT tS n : ℕ} (hq : 2 ≤ q)
    (hnI : 8 * sI + 6 ≤ n) (hnS : 4 * tS + 6 ≤ n) (hnsD : 2 * sD + 2 ≤ n) :
    let R := max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT)
    ∑ y ∈ (wordsOfLength q (n - sD + sI)).filter (fun y ↦ ¬runCount y < R),
      extRunWeight q sD sI tT tS n (runCount y) ≤
      extCMain q sD sI tT tS * ((q : ℝ) ^ n / (n : ℝ) ^ (sD + sI + tT + tS)) := by
  intro R
  let shift := 2 * sI + 2 * tS + 2 * tT
  let cD : ℝ := if sD = 0 then 1
    else (4 * (sD : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 3 - 4 * (sD : ℝ))
  let cT : ℝ := if tT = 0 then 1 else (8 * (tT : ℝ) * (R : ℝ)) / ((R : ℝ) - (shift : ℝ) - 7)
  let cI : ℝ := if sI = 0 then 1 else 1 / (8 * (sI : ℝ))
  let cS : ℝ := if tS = 0 then 1 else 1 / (8 * (tS : ℝ))
  let k := sD + tT
  let C_n : ℝ := ((q : ℝ) - 1) ^ (sI + tS) * (cI ^ sI) * (cS ^ tS) * ((1 / 2 : ℝ) ^ k)
  let C_r : ℝ := (cD ^ sD) * (cT ^ tT) * (2 : ℝ) ^ k
  have hq1 : 1 ≤ q := by omega
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge1 : 8 * sD + 3 + (2 * sI + 2 * tS + 2 * tT) ≤ R :=
    Nat.add_le_add_right (le_max_left _ _) _
  have hR_ge2 : 8 * tT + 7 + (2 * sI + 2 * tS + 2 * tT) ≤ R :=
    Nat.add_le_add_right (le_max_right _ _) _
  have hR1 : 1 ≤ R := by omega
  let m := n - sD + sI; have hm1 : 1 ≤ m := by omega
  have hcD_pos : 0 < cD := by
    dsimp only [cD]; split_ifs with hs0
    · norm_num
    · have : (8 * sD + 3 + (2 * sI + 2 * tS + 2 * tT) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      have : (0 : ℝ) < (sD : ℝ) := by positivity
      have : 0 < (R : ℝ) - (shift : ℝ) - 3 - 4 * (sD : ℝ) := by
        dsimp only [shift]; push_cast; linarith
      positivity
  have hcT_pos : 0 < cT := by
    dsimp only [cT]; split_ifs with ht0
    · norm_num
    · have : (8 * tT + 7 + (2 * sI + 2 * tS + 2 * tT) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
      have : (0 : ℝ) < (tT : ℝ) := by positivity
      have : 0 < (R : ℝ) - (shift : ℝ) - 7 := by dsimp only [shift]; push_cast; linarith
      positivity
  have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
  have hcI_pos : 0 < cI := by dsimp only [cI]; split_ifs <;> positivity
  have hcS_pos : 0 < cS := by dsimp only [cS]; split_ifs <;> positivity
  have hCn_pos : 0 < C_n := by dsimp only [C_n]; positivity
  let n_qIS := ((q : ℝ) - 1) ^ (sI + tS) *
    (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI *
    (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS
  have hfI_pos : 0 < (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI := by
    simpa [sub_sub] using
      div_sub_pow_pos_ext (x := n) (b := 3 + 4 * sI) (c := 4) (k := sI) (by omega) (by norm_num)
  have hfS_pos : 0 < (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS :=
    div_sub_pow_pos_ext (x := n) (b := 3) (c := 4) (k := tS) (by omega) (by norm_num)
  have hnqIS_pos : 0 < n_qIS := by dsimp only [n_qIS]; positivity
  have hpart : (wordsOfLength q m).filter (fun y ↦ ¬runCount y < R) =
      (Finset.Icc R m).biUnion (wordsWithRuns q m) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, wordsWithRuns,
      mem_wordsOfLength]
    refine ⟨fun ⟨hlen, hge⟩ ↦ ⟨runCount y, ⟨by omega, hlen ▸ runCount_le_length_ext y⟩,
      ⟨hlen, rfl⟩⟩, fun ⟨_, _, hlen, rfl⟩ ↦ ⟨hlen, by omega⟩⟩
  rw [hpart, Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2))]
  have hprod_m_ge :
      ((1 / 2 : ℝ) ^ k) * (n : ℝ) ^ k ≤ ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ) := by
    have hm_ge_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
      linarith
    have hnat_prod : m ^ k ≤ ∏ j ∈ Finset.range k, (m + j) := by
      calc m ^ k = ∏ _j ∈ Finset.range k, m := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range k, (m + j) := Finset.prod_le_prod fun j _ ↦ Nat.le_add_right m j
    calc ((1 / 2 : ℝ) ^ k) * (n : ℝ) ^ k = ((1 / 2 : ℝ) * (n : ℝ)) ^ k := (mul_pow _ _ k).symm
      _ ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hm_ge_half k
      _ ≤ ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ) := by exact_mod_cast hnat_prod
  have hprod_m_pos : (0 : ℝ) < ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hprod_m_ge
  have hfiber : ∀ r ∈ Finset.Icc R m,
      ∑ y ∈ wordsWithRuns q m r, extRunWeight q sD sI tT tS n (runCount y) ≤
        (C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
          ((Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1)) := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hrR, _⟩
    have hr1 : 1 ≤ r := le_trans hR1 hrR; have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hnot_lt : ¬(r < R) := by omega
    have hw_const : ∑ y ∈ wordsWithRuns q m r, extRunWeight q sD sI tT tS n (runCount y) =
        (#(wordsWithRuns q m r) : ℝ) * (1 / (n_qIS *
          ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
          ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT)) := by
      have hcongr : ∑ y ∈ wordsWithRuns q m r, extRunWeight q sD sI tT tS n (runCount y) =
          ∑ _y ∈ wordsWithRuns q m r, (1 / (n_qIS *
            ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT)) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hrcy : runCount y = r := (Finset.mem_filter.mp hy).2
        dsimp only [extRunWeight, n_qIS, shift] at *; rw [hrcy]
        split_ifs with hlt
        · exact absurd hlt hnot_lt
        · rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hw_const, card_wordsWithRuns hq1 hm1 hr1]
    have hinvD : ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)))⁻¹ ^ sD ≤
        (cD / (r : ℝ)) ^ sD := by
      have h := inv_pow_sub_div_le_ext (R := R) (r := r) (d := shift + 3 + 4 * sD)
        (c := 4) (k := sD) hrR (by dsimp only [R, shift] at hrR ⊢; omega) (by norm_num)
      have hsub1 : (r : ℝ) - ((shift + 3 + 4 * sD : ℕ) : ℝ) =
          (r : ℝ) - (shift : ℝ) - 3 - 4 * (sD : ℝ) := by push_cast; ring
      have hsub2 : (R : ℝ) - ((shift + 3 + 4 * sD : ℕ) : ℝ) =
          (R : ℝ) - (shift : ℝ) - 3 - 4 * (sD : ℝ) := by push_cast; ring
      have hc4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rwa [hsub1, hsub2, hc4] at h
    have hinvT : ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT ≤
        (cT / (r : ℝ)) ^ tT := by
      have h := inv_pow_sub_div_le_ext (R := R) (r := r) (d := shift + 7)
        (c := 8) (k := tT) hrR (by dsimp only [R, shift] at hrR ⊢; omega) (by norm_num)
      have hsub1 : (r : ℝ) - ((shift + 7 : ℕ) : ℝ) = (r : ℝ) - (shift : ℝ) - 7 := by push_cast; ring
      have hsub2 : (R : ℝ) - ((shift + 7 : ℕ) : ℝ) = (R : ℝ) - (shift : ℝ) - 7 := by push_cast; ring
      have hc8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
      rwa [hsub1, hsub2, hc8] at h
    have hposT_inv : 0 ≤ ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT := by
      have h := div_sub_pow_pos_ext (x := r) (b := shift + 7) (c := 8) (k := tT)
        (by dsimp only [R, shift] at hrR ⊢; omega) (by norm_num)
      have hsub : (r : ℝ) - ((shift + 7 : ℕ) : ℝ) = (r : ℝ) - (shift : ℝ) - 7 := by push_cast; ring
      have hc8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
      rw [hsub, hc8] at h
      rw [inv_pow]
      exact inv_nonneg.mpr (le_of_lt h)
    have hprod_le_2rk : ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (r : ℝ) ^ k := by
      have hnat_prod : ∏ j ∈ Finset.range k, (r + j) ≤ (2 * r) ^ k := by
        calc ∏ j ∈ Finset.range k, (r + j) ≤ ∏ _j ∈ Finset.range k, (2 * r) :=
              Finset.prod_le_prod fun j hj ↦ by
                have := Finset.mem_range.mp hj; dsimp only [k] at this; omega
          _ = (2 * r) ^ k := by rw [Finset.prod_const, Finset.card_range]
      have hcast : ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) ≤ ((2 * r) ^ k : ℕ) := by
        exact_mod_cast hnat_prod
      rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hcast
    have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
    have hprod_r_pos : (0 : ℝ) < ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) := by
      have hnat_pos : 0 < ∏ j ∈ Finset.range k, (r + j) :=
        Finset.prod_pos fun j _ ↦ by omega
      exact Nat.cast_pos.mpr hnat_pos
    have hinv_prod :
        1 / (n_qIS * ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT) ≤
          C_r / (n_qIS * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ)) := by
      have hmul_inv :
          ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)))⁻¹ ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT ≤
            C_r / ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) := by
        calc ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)))⁻¹ ^ sD *
              ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT
            ≤ (cD / (r : ℝ)) ^ sD * (cT / (r : ℝ)) ^ tT :=
                mul_le_mul hinvD hinvT hposT_inv
                  (pow_nonneg (div_nonneg (le_of_lt hcD_pos) (le_of_lt hr_pos)) _)
          _ = (cD ^ sD * cT ^ tT) / (r : ℝ) ^ k := by
                dsimp only [k]; rw [div_pow, div_pow, pow_add]; ring
          _ ≤ C_r / ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) := by
                rw [div_le_div_iff₀ hrk_pos hprod_r_pos]
                dsimp only [C_r]
                calc (cD ^ sD * cT ^ tT) * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ)
                    ≤ (cD ^ sD * cT ^ tT) * ((2 : ℝ) ^ k * (r : ℝ) ^ k) :=
                        mul_le_mul_of_nonneg_left hprod_le_2rk (by positivity)
                  _ = cD ^ sD * cT ^ tT * (2 : ℝ) ^ k * (r : ℝ) ^ k := by ring
      rw [show 1 / (n_qIS *
            ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT) =
          (1 / n_qIS) * (((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)))⁻¹ ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT) by
        simp only [one_div, mul_inv, inv_pow]; ring]
      calc (1 / n_qIS) * (((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ)))⁻¹ ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ)))⁻¹ ^ tT)
          ≤ (1 / n_qIS) * (C_r / ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul_inv (by positivity)
        _ = C_r / (n_qIS * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ)) := by ring
    have hcast_card : ((q * (q - 1) ^ (r - 1) * Nat.choose (m - 1) (r - 1) : ℕ) : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) ^ (r - 1) * (Nat.choose (m - 1) (r - 1) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]
    have habsorb :
        (Nat.choose (m - 1) (r - 1) : ℝ) *
            (C_r / (n_qIS * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ))) =
          (C_r / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
            (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) := by
      have hnat_eq :
          ((Nat.choose (m - 1) (r - 1) * ∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ) =
            ((Nat.choose (m - 1 + k) (r - 1 + k) * ∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ) := by
        exact_mod_cast choose_mul_prod_add_eq hm1 hr1 k
      rw [Nat.cast_mul, Nat.cast_mul] at hnat_eq
      field_simp [ne_of_gt hnqIS_pos, ne_of_gt hprod_r_pos, ne_of_gt hprod_m_pos]; linarith
    rw [hcast_card]
    calc ((q : ℝ) * ((q : ℝ) - 1) ^ (r - 1) * (Nat.choose (m - 1) (r - 1) : ℝ)) *
          (1 / (n_qIS * ((((r : ℝ) - (shift : ℝ)) - 3 - 4 * (sD : ℝ)) / (4 * (sD : ℝ))) ^ sD *
            ((((r : ℝ) - (shift : ℝ)) - 7) / (8 * (tT : ℝ))) ^ tT))
        ≤ ((q : ℝ) * ((q : ℝ) - 1) ^ (r - 1) * (Nat.choose (m - 1) (r - 1) : ℝ)) *
            (C_r / (n_qIS * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ))) := by gcongr
      _ = (q : ℝ) * ((q : ℝ) - 1) ^ (r - 1) * ((Nat.choose (m - 1) (r - 1) : ℝ) *
            (C_r / (n_qIS * ((∏ j ∈ Finset.range k, (r + j) : ℕ) : ℝ)))) := by ring
      _ = (q : ℝ) * ((q : ℝ) - 1) ^ (r - 1) *
            ((C_r / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
              (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ)) := by rw [habsorb]
      _ = (C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
            ((Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1)) := by ring
  have hnqIS_ge :
      ((q : ℝ) - 1) ^ (sI + tS) * (cI ^ sI) * (cS ^ tS) * (n : ℝ) ^ (sI + tS) ≤ n_qIS := by
    have hfI_ge : (cI * (n : ℝ)) ^ sI ≤
        (((n : ℝ) - 3 - 4 * (sI : ℝ)) / (4 * (sI : ℝ))) ^ sI := by
      cases sI with
      | zero => simp
      | succ sI' =>
        dsimp only [cI]; simp only [Nat.add_one_ne_zero, ↓reduceIte]
        have hsI_pos : (0 : ℝ) < ((sI' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ge : (8 * (sI' + 1) + 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI
        have hdiv : (1 / (8 * ((sI' + 1 : ℕ) : ℝ))) * (n : ℝ) ≤
            ((n : ℝ) - 3 - 4 * ((sI' + 1 : ℕ) : ℝ)) / (4 * ((sI' + 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast at hn_ge ⊢; nlinarith
        exact pow_le_pow_left₀ (by positivity) hdiv _
    have hfS_ge : (cS * (n : ℝ)) ^ tS ≤ (((n : ℝ) - 3) / (4 * (tS : ℝ))) ^ tS := by
      cases tS with
      | zero => simp
      | succ tS' =>
        dsimp only [cS]; simp only [Nat.add_one_ne_zero, ↓reduceIte]
        have htS_pos : (0 : ℝ) < ((tS' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ge : (4 * (tS' + 1) + 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnS
        have hdiv : (1 / (8 * ((tS' + 1 : ℕ) : ℝ))) * (n : ℝ) ≤
            ((n : ℝ) - 3) / (4 * ((tS' + 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast at hn_ge ⊢; nlinarith
        exact pow_le_pow_left₀ (by positivity) hdiv _
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hfI_ge hfS_ge (by positivity) (le_of_lt hfI_pos))
      (pow_nonneg (le_of_lt hq1_pos) (sI + tS))
    calc ((q : ℝ) - 1) ^ (sI + tS) * (cI ^ sI) * (cS ^ tS) * (n : ℝ) ^ (sI + tS)
        = ((q : ℝ) - 1) ^ (sI + tS) * ((cI * (n : ℝ)) ^ sI * (cS * (n : ℝ)) ^ tS) := by
            rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ n_qIS := by simpa [n_qIS, mul_assoc] using hmul
  have hdenom_prod_ge :
      C_n * (n : ℝ) ^ (sD + sI + tT + tS) ≤ n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ) := by
    have hmul := mul_le_mul hnqIS_ge hprod_m_ge (by positivity) (le_of_lt hnqIS_pos)
    have heq1 : (((q : ℝ) - 1) ^ (sI + tS) * (cI ^ sI) * (cS ^ tS) * (n : ℝ) ^ (sI + tS)) *
        (((1 / 2 : ℝ) ^ k) * (n : ℝ) ^ k) = C_n * (n : ℝ) ^ (sD + sI + tT + tS) := by
      have ht_eq : sI + tS + k = sD + sI + tT + tS := by dsimp only [k]; omega
      dsimp only [C_n]; rw [← ht_eq, pow_add]; ring
    linarith
  have hbinom_sum :
      ∑ r ∈ Finset.Icc R m,
          (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1) ≤
        (q : ℝ) ^ (m - 1 + k) / ((q : ℝ) - 1) ^ k := by
    have hmul_sum : ((q : ℝ) - 1) ^ k *
        (∑ r ∈ Finset.Icc R m,
          (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1)) =
        ∑ r ∈ Finset.Icc R m,
          (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1 + k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
    have himg : ∑ r ∈ Finset.Icc R m,
        (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1 + k) =
        ∑ i ∈ (Finset.Icc R m).image (fun r ↦ r - 1 + k),
          (Nat.choose (m - 1 + k) i : ℝ) * ((q : ℝ) - 1) ^ i := by
      rw [Finset.sum_image]; intro r₁ hr₁ r₂ hr₂ hEq
      have hr₁_ge := (Finset.mem_Icc.mp hr₁).1; have hr₂_ge := (Finset.mem_Icc.mp hr₂).1
      dsimp only at hEq; omega
    have hreindex : ∑ r ∈ Finset.Icc R m,
        (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1 + k) ≤
        ∑ i ∈ Finset.range (m - 1 + k + 1),
          (Nat.choose (m - 1 + k) i : ℝ) * ((q : ℝ) - 1) ^ i := by
      rw [himg]; refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro i hi; rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hrm := (Finset.mem_Icc.mp hr).2; exact Finset.mem_range.mpr (by omega)
    have hbin_full : ∑ i ∈ Finset.range (m - 1 + k + 1),
        (Nat.choose (m - 1 + k) i : ℝ) * ((q : ℝ) - 1) ^ i = (q : ℝ) ^ (m - 1 + k) := by
      have h := add_pow ((q : ℝ) - 1) 1 (m - 1 + k)
      simp only [one_pow, mul_one, sub_add_cancel] at h
      simpa [mul_comm] using h.symm
    rw [le_div_iff₀' (by positivity), hmul_sum]; exact hreindex.trans (le_of_eq hbin_full)
  have hpref_pos : 0 < C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ)) :=
    div_pos (mul_pos hCr_pos (by positivity)) (mul_pos hnqIS_pos hprod_m_pos)
  calc ∑ r ∈ Finset.Icc R m, ∑ y ∈ wordsWithRuns q m r, extRunWeight q sD sI tT tS n (runCount y)
      ≤ ∑ r ∈ Finset.Icc R m,
          (C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
            ((Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1)) :=
          Finset.sum_le_sum hfiber
    _ = (C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
          ∑ r ∈ Finset.Icc R m,
            (Nat.choose (m - 1 + k) (r - 1 + k) : ℝ) * ((q : ℝ) - 1) ^ (r - 1) := by
          rw [Finset.mul_sum]
    _ ≤ (C_r * (q : ℝ) / (n_qIS * ((∏ j ∈ Finset.range k, (m + j) : ℕ) : ℝ))) *
          ((q : ℝ) ^ (m - 1 + k) / ((q : ℝ) - 1) ^ k) :=
          mul_le_mul_of_nonneg_left hbinom_sum (le_of_lt hpref_pos)
    _ ≤ (C_r * (q : ℝ) / (C_n * (n : ℝ) ^ (sD + sI + tT + tS))) *
          ((q : ℝ) ^ (m - 1 + k) / ((q : ℝ) - 1) ^ k) := by gcongr
    _ = extCMain q sD sI tT tS * ((q : ℝ) ^ n / (n : ℝ) ^ (sD + sI + tT + tS)) := by
          have hq_exp : (q : ℝ) * (q : ℝ) ^ (m - 1 + k) = (q : ℝ) ^ n * (q : ℝ) ^ (sI + tT) := by
            rw [← pow_succ', ← pow_add]; congr 1; dsimp only [m, k]; omega
          dsimp only [extCMain, C_r, C_n, cD, cT, cI, cS, shift, k]
          calc (cD ^ sD * cT ^ tT * (2 : ℝ) ^ k * (q : ℝ) /
                  (C_n * (n : ℝ) ^ (sD + sI + tT + tS))) *
                ((q : ℝ) ^ (m - 1 + k) / ((q : ℝ) - 1) ^ k)
              = cD ^ sD * cT ^ tT * (2 : ℝ) ^ k * ((q : ℝ) * (q : ℝ) ^ (m - 1 + k)) /
                  (C_n * ((q : ℝ) - 1) ^ k * (n : ℝ) ^ (sD + sI + tT + tS)) := by ring
            _ = cD ^ sD * cT ^ tT * (2 : ℝ) ^ k * ((q : ℝ) ^ n * (q : ℝ) ^ (sI + tT)) /
                  (C_n * ((q : ℝ) - 1) ^ k * (n : ℝ) ^ (sD + sI + tT + tS)) := by rw [hq_exp]
            _ = (cD ^ sD * cT ^ tT * (2 : ℝ) ^ k * (q : ℝ) ^ (sI + tT) /
                  (C_n * ((q : ℝ) - 1) ^ k)) *
                  ((q : ℝ) ^ n / (n : ℝ) ^ (sD + sI + tT + tS)) := by ring

/-- Theorem VI.1 (`\label{thm_extenedbound}`): for fixed $q \ge 2$ and non-negative integers
$s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}}, t_{\mathrm{S}}$ with
$t = s_{\mathrm{D}} + s_{\mathrm{I}} + t_{\mathrm{T}} + t_{\mathrm{S}} \ge 1$, there exist
$n_0 \in \mathbb{N}$ and $C > 0$ depending only on $q, s_{\mathrm{D}}, s_{\mathrm{I}},
t_{\mathrm{T}}, t_{\mathrm{S}}$ such that for all $n \ge n_0$ and any
$(s_{\mathrm{D}}, s_{\mathrm{I}}, t_{\mathrm{T}}, t_{\mathrm{S}})$-correcting code
$\mathcal{C} \subseteq \Sigma_q^n$,
$|\mathcal{C}| \le C \frac{q^n}{n^{s_{\mathrm{D}} + s_{\mathrm{I}} + t_{\mathrm{T}}
+ t_{\mathrm{S}}}}$. -/
theorem thm_extenedbound {q sD sI tT tS : ℕ} (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ n₀,
      ∀ C_code : Finset (List (Fin q)),
        (∀ x ∈ C_code, x.length = n) →
        IsExtErrorCode q sD sI tT tS C_code →
        (C_code.card : ℝ) ≤
          C * ((q : ℝ) ^ n / (n : ℝ) ^ (sD + sI + tT + tS)) := by
  have hq1 : 1 ≤ q := by omega
  let t := sD + sI + tT + tS; let shift := 2 * sI + 2 * tS + 2 * tT
  let R := max (8 * sD + 3) (8 * tT + 7) + shift
  let C_main := extCMain q sD sI tT tS; have hCmain_pos : 0 < C_main := extCMain_pos hq
  let M_tail : ℝ := (R : ℝ) * (q : ℝ) ^ R * (2 : ℝ) ^ R
  have hM_pos : 0 < M_tail := by dsimp only [M_tail, R]; positivity
  have hev_tail : ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℕ) : ℝ) ^ (R + t) / (q : ℝ) ^ n ≤ 1 / M_tail :=
    ((tendsto_poly_div_pow_atTop hq (R + t)).eventually (gt_mem_nhds (by positivity))).mono
      fun _ h ↦ le_of_lt h
  rcases Filter.eventually_atTop.mp hev_tail with ⟨N_tail, hN_tail⟩
  let N_lin := max (max (8 * sI + 6) (4 * tS + 6)) (max (2 * sD + 2) (sI + 1))
  refine ⟨max N_lin N_tail, C_main + 1, by positivity, fun n hn C_code hC_len hC_code ↦ ?_⟩
  have hn_lin : N_lin ≤ n := le_trans (le_max_left _ _) hn
  have hn_tail : N_tail ≤ n := le_trans (le_max_right _ _) hn
  have hnI : 8 * sI + 6 ≤ n := le_of_max_le_left (le_of_max_le_left hn_lin)
  have hnS : 4 * tS + 6 ≤ n := le_of_max_le_right (le_of_max_le_left hn_lin)
  have hnsD : 2 * sD + 2 ≤ n := le_of_max_le_left (le_of_max_le_right hn_lin)
  have hnsI : sI + 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn_lin)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := n - sD + sI
  let w : List (Fin q) → ℝ := fun y ↦ extRunWeight q sD sI tT tS n (runCount y)
  have hpack :=
    card_code_le_sum_weights (extDelInsTransSubBall q sD sI tT tS) C_code (wordsOfLength q m) w
      ((isExtErrorCode_iff_isChannelCode q sD sI tT tS C_code).mp hC_code)
      (fun x hx ↦ extDelInsTransSubBall_subset_wordsOfLength (hC_len x hx) (by omega))
      (fun y _ ↦ le_of_lt (extRunWeight_pos hq (by omega) (by omega)))
      (fun x hx ↦ extRunWeight_ball_ge_one hq (by omega) (by omega) (hC_len x hx))
  rw [← Finset.sum_filter_add_sum_filter_not (wordsOfLength q m) (fun y ↦ runCount y < R) w]
    at hpack
  have hlow_sum :
      ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ runCount y < R), w y ≤
        (q : ℝ) ^ n / (n : ℝ) ^ t := by
    have heq1 : ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ runCount y < R), w y =
        (((wordsOfLength q m).filter (fun y ↦ runCount y < R)).card : ℝ) := by
      have hcongr : ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ runCount y < R), w y =
          ∑ _y ∈ (wordsOfLength q m).filter (fun y ↦ runCount y < R), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        dsimp only [w, extRunWeight]; have hlt := (Finset.mem_filter.mp hy).2
        change runCount y < max (8 * sD + 3) (8 * tT + 7) + (2 * sI + 2 * tS + 2 * tT) at hlt
        simp only [hlt, ↓reduceIte]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq1]
    have hlt_bound := card_wordsOfLength_runCount_lt_le (q := q) (m := m) (R := R) hq1 (by omega)
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ 2 * (n + 1) by omega)
    have hn_le_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have htail_eq := hN_tail n hn_tail
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
    have hnt_pos : (0 : ℝ) < (n : ℝ) ^ t := by positivity
    rw [le_div_iff₀ hnt_pos]; rw [div_le_div_iff₀ hqn_pos hM_pos] at htail_eq
    calc (((wordsOfLength q m).filter (fun y ↦ runCount y < R)).card : ℝ) * (n : ℝ) ^ t
        ≤ ((R : ℝ) * (q : ℝ) ^ R * ((m + 1 : ℕ) : ℝ) ^ R) * ((n + 1 : ℕ) : ℝ) ^ t := by gcongr
      _ ≤ ((R : ℝ) * (q : ℝ) ^ R * (2 * ((n + 1 : ℕ) : ℝ)) ^ R) * ((n + 1 : ℕ) : ℝ) ^ t := by
            gcongr
      _ = M_tail * ((n + 1 : ℕ) : ℝ) ^ (R + t) := by
            dsimp only [M_tail]; rw [mul_pow, pow_add]; ring
      _ ≤ 1 * (q : ℝ) ^ n := by linarith
      _ = (q : ℝ) ^ n := one_mul _
  have hhigh_sum :
      ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ ¬runCount y < R), w y ≤
        C_main * ((q : ℝ) ^ n / (n : ℝ) ^ t) :=
    extHighSum_le hq hnI hnS hnsD
  calc (C_code.card : ℝ)
      ≤ ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ runCount y < R), w y +
          ∑ y ∈ (wordsOfLength q m).filter (fun y ↦ ¬runCount y < R), w y := hpack
    _ ≤ (q : ℝ) ^ n / (n : ℝ) ^ t + C_main * ((q : ℝ) ^ n / (n : ℝ) ^ t) :=
          add_le_add hlow_sum hhigh_sum
    _ = (C_main + 1) * ((q : ℝ) ^ n / (n : ℝ) ^ t) := by ring

end Papers.arxiv_2507_04806
