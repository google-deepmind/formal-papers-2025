module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16955.PreliminaryAndLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Three Mutation-Acyclicity Criteria and Markov Constant Upper Bound

Establishes the elementary rank-3 mutation-acyclicity criteria below threshold $2$
(`[FT2017, Lemma 3.3 and Corollary 4.8]`, proved from scratch) and the upper bound
$\|[B]\| \le \sqrt{C(B)}$ for mutation-acyclic rank-3 real quivers with $C(B) \le 4$ from
Section 2.3 of `arXiv:2505.16955v3`.

## Main declarations

- `Papers.arxiv_2505_16955.isMutationAcyclic_of_quiverNorm_lt_two`,
  `Papers.arxiv_2505_16955.isMutationAcyclic_of_quiverNorm_le_two_of_minWeight_lt_two`,
  `Papers.arxiv_2505_16955.isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two`
- `Papers.arxiv_2505_16955.quiverNorm_le_sqrt_markovConstant_of_isAcyclic`,
  `Papers.arxiv_2505_16955.markovConstant_nonneg_of_isMutationAcyclic`,
  `Papers.arxiv_2505_16955.quiverNorm_le_sqrt_markovConstant_of_isMutationAcyclic`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four`

## Source correspondence

- `main.tex` lines 552, 643 (`[FT2017, Lemma 3.3 and Corollary 4.8]`):
  `isMutationAcyclic_of_quiverNorm_lt_two`,
  `isMutationAcyclic_of_quiverNorm_le_two_of_minWeight_lt_two`,
  `isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two`.
- `main.tex` lines 526--547 (upper bound $\|[Q]\| \le \sqrt{C(Q)}$ for mutation-acyclic quivers
  with $C(Q) \le 4$): `quiverNorm_le_sqrt_markovConstant_of_isAcyclic`,
  `markovConstant_nonneg_of_isMutationAcyclic`,
  `quiverNorm_le_sqrt_markovConstant_of_isMutationAcyclic`,
  `isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix
open scoped ENNReal

/-! ### 1. Elementary Rank-3 Mutation-Acyclicity Criteria below Threshold 2 -/

private lemma isMutationAcyclic_iff_normalForm {B C : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) {σ : Fin 3 ≃ Fin 3} {s : Bool}
    (hsub : (if s then -B else B).submatrix σ σ = C) :
    B.IsMutationAcyclic ↔ C.IsMutationAcyclic := by
  rw [← hsub, isMutationAcyclic_submatrix_equiv_iff]
  cases s with
  | false => simp
  | true => simp [isMutationAcyclic_neg_iff hB]

private lemma isAcyclic_signedQuiverMatrix_of_nonneg_neg {x q r : ℝ}
    (hx : 0 ≤ x) (hq : 0 < q) :
    (signedQuiverMatrix x (-q) r).IsAcyclicWeightedQuiver := by
  rw [← not_isCyclicWeightedQuiver_iff,
    isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
  simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two, signedQuiverMatrix_two_zero]
  rintro (⟨_, hq', _⟩ | ⟨hx', _, _⟩) <;> linarith

private lemma isMutationAcyclic_of_weight_sum_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) {A : Matrix (Fin 3) (Fin 3) ℝ}, Aᵀ = -A →
      maxWeight A ≤ 2 - δ → maxWeight A + midWeight A + minWeight A ≤ n * δ →
        A.IsMutationAcyclic
  | 0, A, hA, _, hsum => by
    by_cases hcyc : A.IsCyclicWeightedQuiver
    · exfalso
      have hr : 0 < minWeight A := minWeight_pos_of_isCyclic hA hcyc
      have hmd : 0 ≤ midWeight A := midWeight_nonneg A
      have hmx : 0 ≤ maxWeight A := maxWeight_nonneg A
      simp only [Nat.cast_zero, zero_mul] at hsum
      linarith
    · exact (not_isCyclicWeightedQuiver_iff.mp hcyc).isMutationAcyclic
  | n + 1, A, hA, hmax, hsum => by
    by_cases hcyc : A.IsCyclicWeightedQuiver
    · obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hA hcyc
      set p := maxWeight A
      set q := midWeight A
      set r := minWeight A
      have hr : 0 < r := minWeight_pos_of_isCyclic hA hcyc
      have hrq : r ≤ q := minWeight_le_midWeight A
      have hqp : q ≤ p := midWeight_le_maxWeight A
      have hq : 0 < q := hr.trans_le hrq
      rw [isMutationAcyclic_iff_normalForm hA hsub]
      let M := (cyclicQuiverMatrix p q r).orderedMatrixMutation 2
      have hMeq : M = signedQuiverMatrix (p - q * r) (-q) r :=
        orderedMatrixMutation_cyclicQuiverMatrix_two hq.le hr.le
      rw [← isMutationAcyclic_orderedMatrixMutation_iff (cyclicQuiverMatrix p q r) 2]
      change M.IsMutationAcyclic
      rcases le_or_gt 0 (p - q * r) with hdiff | hdiff
      · rw [hMeq]
        exact (isAcyclic_signedQuiverMatrix_of_nonneg_neg hdiff hq).isMutationAcyclic
      · have hw_pos : 0 < q * r - p := by linarith
        have hp_pos : 0 < p := hq.trans_le hqp
        have hr1 : 1 < r := by
          by_contra hr1
          push Not at hr1
          have : q * r ≤ p * 1 := mul_le_mul hqp hr1 hr.le hp_pos.le
          linarith
        have hdrop : δ < 2 * p - q * r := by
          have hqr_le : q * r ≤ q * p := mul_le_mul_of_nonneg_left (hrq.trans hqp) hq.le
          have hp1 : 1 < p := hr1.trans_le (hrq.trans hqp)
          have h2q : δ ≤ 2 - q := by linarith
          have hpδ : δ < p * (2 - q) := by nlinarith
          linarith
        have hw_le : q * r - p ≤ 2 - δ := by linarith
        have hM_skew : Mᵀ = -M :=
          skewSymm_orderedMatrixMutation (skewSymm_cyclicQuiverMatrix p q r) 2
        have hM_max : maxWeight M ≤ 2 - δ := by
          rw [hMeq, maxWeight_def]
          simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
            signedQuiverMatrix_two_zero, abs_of_neg hdiff, abs_neg, abs_of_pos hq, abs_of_pos hr]
          exact max_le (by linarith) (max_le (hqp.trans hmax) ((hrq.trans hqp).trans hmax))
        have hM_sum : maxWeight M + midWeight M + minWeight M ≤ n * δ := by
          rw [sum_sortedWeights, hMeq]
          simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
            signedQuiverMatrix_two_zero, abs_of_neg hdiff, abs_neg, abs_of_pos hq, abs_of_pos hr]
          push_cast at hsum
          linarith
        exact isMutationAcyclic_of_weight_sum_bound hδ n hM_skew hM_max hM_sum
    · exact (not_isCyclicWeightedQuiver_iff.mp hcyc).isMutationAcyclic

/-- Every skew-symmetric `3 × 3` real quiver with `B.quiverNorm < 2` is mutation-acyclic. -/
theorem isMutationAcyclic_of_quiverNorm_lt_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hnorm : B.quiverNorm < 2) : B.IsMutationAcyclic := by
  set δ := 2 - B.quiverNorm
  have hδ : 0 < δ := by linarith
  have hmax : maxWeight B ≤ 2 - δ := by rw [maxWeight_eq_quiverNorm hB]; linarith
  let n : ℕ := ⌈(maxWeight B + midWeight B + minWeight B) / δ⌉₊
  have hsum : maxWeight B + midWeight B + minWeight B ≤ n * δ := by
    have hceil : (maxWeight B + midWeight B + minWeight B) / δ ≤ n := Nat.le_ceil _
    rwa [div_le_iff₀ hδ] at hceil
  exact isMutationAcyclic_of_weight_sum_bound hδ n hB hmax hsum

private lemma isMutationAcyclic_cyclicQuiverMatrix_two_of_mid_lt_two {q r : ℝ}
    (hr : 0 < r) (hrq : r ≤ q) (hq2 : q < 2) :
    (cyclicQuiverMatrix 2 q r).IsMutationAcyclic := by
  have hq : 0 < q := hr.trans_le hrq
  have hr2 : r < 2 := hrq.trans_lt hq2
  rw [← isMutationAcyclic_orderedMatrixMutation_iff (cyclicQuiverMatrix 2 q r) 2,
    orderedMatrixMutation_cyclicQuiverMatrix_two hq.le hr.le]
  rcases le_or_gt 0 (2 - q * r) with hdiff | hdiff
  · exact (isAcyclic_signedQuiverMatrix_of_nonneg_neg hdiff hq).isMutationAcyclic
  · refine isMutationAcyclic_of_quiverNorm_lt_two (skewSymm_signedQuiverMatrix _ _ _) ?_
    rw [← maxWeight_eq_quiverNorm (skewSymm_signedQuiverMatrix _ _ _), maxWeight_def]
    simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_zero, abs_of_neg hdiff, abs_neg, abs_of_pos hq, abs_of_pos hr]
    exact max_lt (by nlinarith) (max_lt hq2 hr2)

/-- Every skew-symmetric `3 × 3` real quiver with `B.quiverNorm ≤ 2` and `minWeight B < 2` is
mutation-acyclic. -/
theorem isMutationAcyclic_of_quiverNorm_le_two_of_minWeight_lt_two {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hnorm : B.quiverNorm ≤ 2) (hmin : minWeight B < 2) :
    B.IsMutationAcyclic := by
  rcases lt_or_eq_of_le hnorm with hlt | heq
  · exact isMutationAcyclic_of_quiverNorm_lt_two hB hlt
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · obtain ⟨σ, s, hsub⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hB hcyc
    have hmax2 : maxWeight B = 2 := by rw [maxWeight_eq_quiverNorm hB, heq]
    set q := midWeight B
    set r := minWeight B
    have hr : 0 < r := minWeight_pos_of_isCyclic hB hcyc
    have hrq : r ≤ q := minWeight_le_midWeight B
    have hq2 : q ≤ 2 := hmax2 ▸ midWeight_le_maxWeight B
    rw [hmax2] at hsub
    rw [isMutationAcyclic_iff_normalForm hB hsub]
    rcases lt_or_eq_of_le hq2 with hq_lt | hq_eq
    · exact isMutationAcyclic_cyclicQuiverMatrix_two_of_mid_lt_two hr hrq hq_lt
    · rw [hq_eq, ← isMutationAcyclic_orderedMatrixMutation_iff (cyclicQuiverMatrix 2 2 r) 2,
        orderedMatrixMutation_cyclicQuiverMatrix_two (by norm_num) hr.le]
      rcases le_or_gt 0 (2 - 2 * r) with hdiff | hdiff
      · exact (isAcyclic_signedQuiverMatrix_of_nonneg_neg hdiff (by norm_num)).isMutationAcyclic
      · let M := signedQuiverMatrix (2 - 2 * r) (-2) r
        have hM_skew : Mᵀ = -M := skewSymm_signedQuiverMatrix _ _ _
        have hM_cyc : M.IsCyclicWeightedQuiver :=
          (isCyclicWeightedQuiver_fin_three_iff hM_skew).mpr
            (Or.inr ⟨by simp [M, hdiff], by simp [M], by simp [M, hr]⟩)
        obtain ⟨σ', s', hsub'⟩ := exists_submatrix_eq_cyclicQuiverMatrix_of_isCyclic hM_skew hM_cyc
        have hM_max : maxWeight M = 2 := by
          rw [maxWeight_def]
          simp only [M, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
            signedQuiverMatrix_two_zero, abs_of_neg hdiff, abs_neg, abs_of_pos hr,
            show |(2 : ℝ)| = 2 by norm_num]
          rw [max_eq_left hmin.le, max_eq_right (by linarith)]
        have hM_min : 0 < minWeight M := minWeight_pos_of_isCyclic hM_skew hM_cyc
        have hM_mid_lt : midWeight M < 2 := by
          rw [midWeight_def, hM_max, minWeight_def]
          simp only [M, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
            signedQuiverMatrix_two_zero, abs_of_neg hdiff, abs_neg, abs_of_pos hr,
            show |(2 : ℝ)| = 2 by norm_num, min_eq_right hmin.le]
          rcases le_total (-(2 - 2 * r)) r with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
        rw [isMutationAcyclic_iff_normalForm hM_skew hsub', hM_max]
        exact isMutationAcyclic_cyclicQuiverMatrix_two_of_mid_lt_two hM_min
          (minWeight_le_midWeight M) hM_mid_lt
  · exact (not_isCyclicWeightedQuiver_iff.mp hcyc).isMutationAcyclic

/-- Every skew-symmetric `3 × 3` real quiver with `B.quiverNorm ≤ 2` either satisfies
`IsMarkovQuiver B` or is mutation-acyclic. -/
theorem isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hnorm : B.quiverNorm ≤ 2) :
    IsMarkovQuiver B ∨ B.IsMutationAcyclic := by
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · have hmax : maxWeight B ≤ 2 := by rwa [maxWeight_eq_quiverNorm hB]
    have hmin_le : minWeight B ≤ 2 :=
      (minWeight_le_midWeight B).trans ((midWeight_le_maxWeight B).trans hmax)
    rcases lt_or_eq_of_le hmin_le with hmin_lt | hmin_eq
    · exact Or.inr (isMutationAcyclic_of_quiverNorm_le_two_of_minWeight_lt_two hB hnorm hmin_lt)
    · left
      rw [isMarkovQuiver_iff_sorted]
      have hmid := minWeight_le_midWeight B
      have hmx := midWeight_le_maxWeight B
      exact ⟨hcyc, by linarith, by linarith, hmin_eq⟩
  · exact Or.inr (not_isCyclicWeightedQuiver_iff.mp hcyc).isMutationAcyclic

/-! ### 2. Markov Constant Upper Bound for Mutation-Acyclic Quivers -/

/-- Every acyclic skew-symmetric `3 × 3` real quiver has `0 ≤ markovConstant B` and
`B.quiverNorm ≤ Real.sqrt (markovConstant B)`. -/
theorem quiverNorm_le_sqrt_markovConstant_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hacyc : B.IsAcyclicWeightedQuiver) :
    0 ≤ markovConstant B ∧ B.quiverNorm ≤ Real.sqrt (markovConstant B) := by
  have hC : markovConstant B =
      |B 0 1| ^ 2 + |B 1 2| ^ 2 + |B 2 0| ^ 2 + |B 0 1| * |B 1 2| * |B 2 0| := by
    rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def]
  have hprod : 0 ≤ |B 0 1| * |B 1 2| * |B 2 0| := by positivity
  have hC0 : 0 ≤ markovConstant B := by rw [hC]; positivity
  refine ⟨hC0, ?_⟩
  rw [← maxWeight_eq_quiverNorm hB, maxWeight_def]
  refine max_le (Real.le_sqrt_of_sq_le ?_)
    (max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)) <;>
    nlinarith [sq_nonneg |B 0 1|, sq_nonneg |B 1 2|, sq_nonneg |B 2 0|]

/-- Every mutation-acyclic skew-symmetric `3 × 3` real quiver has nonnegative Markov constant. -/
theorem markovConstant_nonneg_of_isMutationAcyclic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic) : 0 ≤ markovConstant B := by
  obtain ⟨B₀, hB₀, hB₀_acyc⟩ := isMutationAcyclic_iff.mp hacyc
  rw [← markovConstant_of_mem_orderedMutationClass hB hB₀]
  exact (quiverNorm_le_sqrt_markovConstant_of_isAcyclic
    (skewSymm_of_mem_orderedMutationClass hB hB₀) hB₀_acyc).1

private lemma le_sqrt_of_cyclicMarkov_eq {a b c C : ℝ}
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hb : b ≤ Real.sqrt C) (hc : c ≤ Real.sqrt C)
    (hC0 : 0 ≤ C) (hC4 : C ≤ 4) (heq : cyclicMarkov a b c = C) :
    a ≤ Real.sqrt C := by
  by_contra ha
  push Not at ha
  set s := Real.sqrt C
  have hs0 : 0 ≤ s := Real.sqrt_nonneg C
  have hs_sq : s ^ 2 = C := Real.sq_sqrt hC0
  have hs2 : s ≤ 2 := by nlinarith
  have hbc : b * c ≤ s ^ 2 := by
    have := mul_le_mul hb hc hc0 hs0
    nlinarith
  have hid : cyclicMarkov a b c - s ^ 2 =
      (a - s) * ((a - s) + (2 - s) * s + (s ^ 2 - b * c)) + (b - c) ^ 2 + (2 - s) * b * c := by
    rw [cyclicMarkov_def]; ring
  have hfac : 0 < (a - s) + (2 - s) * s + (s ^ 2 - b * c) := by nlinarith
  have hpos1 : 0 < (a - s) * ((a - s) + (2 - s) * s + (s ^ 2 - b * c)) :=
    mul_pos (by linarith) hfac
  have hpos2 : 0 ≤ (2 - s) * b * c :=
    mul_nonneg (mul_nonneg (by linarith) hb0) hc0
  nlinarith [sq_nonneg (b - c)]

private lemma quiverNorm_orderedMatrixMutation_le_sqrt_markovConstant
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (hC0 : 0 ≤ markovConstant A)
    (hC4 : markovConstant A ≤ 4) (hnorm : A.quiverNorm ≤ Real.sqrt (markovConstant A))
    (k : Fin 3) :
    (A.orderedMatrixMutation k).quiverNorm ≤ Real.sqrt (markovConstant A) := by
  let A' := A.orderedMatrixMutation k
  have hA' : A'ᵀ = -A' := skewSymm_orderedMatrixMutation hA k
  have hC' : markovConstant A' = markovConstant A := markovConstant_orderedMatrixMutation hA k
  by_cases hcyc' : A'.IsCyclicWeightedQuiver
  · have h01 : |A 0 1| ≤ Real.sqrt (markovConstant A) :=
      (A.abs_apply_le_quiverNorm 0 1).trans hnorm
    have h12 : |A 1 2| ≤ Real.sqrt (markovConstant A) :=
      (A.abs_apply_le_quiverNorm 1 2).trans hnorm
    have h20 : |A 2 0| ≤ Real.sqrt (markovConstant A) :=
      (A.abs_apply_le_quiverNorm 2 0).trans hnorm
    have hcm : cyclicMarkov |A' 0 1| |A' 1 2| |A' 2 0| = markovConstant A := by
      rw [← hC', markovConstant_of_isCyclic hcyc']
    rw [← maxWeight_eq_quiverNorm hA', maxWeight_def]
    fin_cases k
    · have hb : |A' 0 1| ≤ Real.sqrt (markovConstant A) := by simp [A', h01]
      have hc : |A' 2 0| ≤ Real.sqrt (markovConstant A) := by simp [A', h20]
      have ha : |A' 1 2| ≤ Real.sqrt (markovConstant A) :=
        le_sqrt_of_cyclicMarkov_eq (abs_nonneg _) (abs_nonneg _) hb hc hC0 hC4
          (by rw [← hcm, cyclicMarkov_def, cyclicMarkov_def]; ring)
      exact max_le hb (max_le ha hc)
    · have hb : |A' 0 1| ≤ Real.sqrt (markovConstant A) := by simp [A', h01]
      have hc : |A' 1 2| ≤ Real.sqrt (markovConstant A) := by simp [A', h12]
      have ha : |A' 2 0| ≤ Real.sqrt (markovConstant A) :=
        le_sqrt_of_cyclicMarkov_eq (abs_nonneg _) (abs_nonneg _) hb hc hC0 hC4
          (by rw [← hcm, cyclicMarkov_def, cyclicMarkov_def]; ring)
      exact max_le hb (max_le hc ha)
    · have hb : |A' 1 2| ≤ Real.sqrt (markovConstant A) := by simp [A', h12]
      have hc : |A' 2 0| ≤ Real.sqrt (markovConstant A) := by simp [A', h20]
      have ha : |A' 0 1| ≤ Real.sqrt (markovConstant A) :=
        le_sqrt_of_cyclicMarkov_eq (abs_nonneg _) (abs_nonneg _) hb hc hC0 hC4 hcm
      exact max_le ha (max_le hb hc)
  · rw [← hC']
    exact (quiverNorm_le_sqrt_markovConstant_of_isAcyclic hA'
      (not_isCyclicWeightedQuiver_iff.mp hcyc')).2

/-- For every mutation-acyclic skew-symmetric `3 × 3` real quiver `B` with `markovConstant B ≤ 4`,
every `B' ∈ B.orderedMutationClass` satisfies `B'.quiverNorm ≤ Real.sqrt (markovConstant B)`. -/
theorem quiverNorm_le_sqrt_markovConstant_of_isMutationAcyclic
    {B B' : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B ≤ 4) (hB' : B' ∈ B.orderedMutationClass) :
    B'.quiverNorm ≤ Real.sqrt (markovConstant B) := by
  obtain ⟨B₀, hB₀_mem, hB₀_acyc⟩ := isMutationAcyclic_iff.mp hacyc
  rw [← orderedMutationClass_eq_of_mem hB₀_mem] at hB'
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  have hC₀ : markovConstant B₀ = markovConstant B :=
    markovConstant_of_mem_orderedMutationClass hB hB₀_mem
  rw [← hC₀] at hC ⊢
  obtain ⟨hC0, hB₀_norm⟩ := quiverNorm_le_sqrt_markovConstant_of_isAcyclic hB₀_skew hB₀_acyc
  suffices ∀ (w : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ), Aᵀ = -A →
      0 ≤ markovConstant A → markovConstant A ≤ 4 →
      A.quiverNorm ≤ Real.sqrt (markovConstant A) →
      (A.orderedMatrixAtWord w).quiverNorm ≤ Real.sqrt (markovConstant A) by
    rcases mem_orderedMutationClass_iff.mp hB' with ⟨w, rfl⟩
    exact this w B₀ hB₀_skew hC0 hC hB₀_norm
  intro w
  induction w with
  | nil => intro A _ _ _ h; simpa using h
  | cons k w ih =>
    intro A hA hA0 hA4 hAnorm
    rw [orderedMatrixAtWord_cons, ← markovConstant_orderedMatrixMutation hA k]
    refine ih (A.orderedMatrixMutation k) (skewSymm_orderedMatrixMutation hA k) ?_ ?_ ?_
    · rwa [markovConstant_orderedMatrixMutation hA k]
    · rwa [markovConstant_orderedMatrixMutation hA k]
    · rw [markovConstant_orderedMatrixMutation hA k]
      exact quiverNorm_orderedMatrixMutation_le_sqrt_markovConstant hA hA0 hA4 hAnorm k

/-- Every mutation-acyclic skew-symmetric `3 × 3` real quiver `B` with `markovConstant B ≤ 4` is
mutation-bounded with `B.mutationClassNorm ≤ ENNReal.ofReal (Real.sqrt (markovConstant B))`. -/
theorem isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B ≤ 4) :
    B.IsMutationBounded ∧
      B.mutationClassNorm ≤ ENNReal.ofReal (Real.sqrt (markovConstant B)) := by
  have hle : B.mutationClassNorm ≤ ENNReal.ofReal (Real.sqrt (markovConstant B)) :=
    (mutationClassNorm_le_ofReal_iff (Real.sqrt_nonneg _)).mpr fun B' hB' ↦
      quiverNorm_le_sqrt_markovConstant_of_isMutationAcyclic hB hacyc hC hB'
  exact ⟨isMutationBounded_iff.mpr (hle.trans_lt ENNReal.ofReal_lt_top), hle⟩


end Papers.arxiv_2505_16955
