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

public import Papers.arxiv_2507_04806.DelTransCodeBounds

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section IV Parameter Counterexamples and Refinements

This module provides compiling counterexamples on genuine sequence carriers for the two parameter
discrepancies in Section IV of Zuo Ye and Gennian Ge, "On the Maximum Size of Codes Under the
Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), together with the shifted-cutoff corollary for
Theorem IV.3, under standard Lean axioms.

## Main declarations

- `thm_1del1trans_threshold_missing_eps_example`: verifies at $q = 2, u = 6, n = 14, \epsilon = 1/2$
  that the paper's unscaled threshold condition on line 610 ($\lambda_{q,u}(n) \le M_{q,u}(n)$)
  holds while $\lambda_{q,u}(n) > \epsilon M_{q,u}(n)$, showing why the omitted $\epsilon$ factor is
  needed in $n_{q,u,\epsilon}$.
- `nuMultiDelMultiTransPaper`: the source paper's factor
  $\nu(s,t,u) = \frac{[u + 2s + 2t + 1]_{s + t - 1}}{(u - s - t + 1)^s (u + s - t)^t}$ (line 720).
- `nuMultiDelMultiTrans_paper_counterexample`: verifies at $q = 2, s = 1, t = 1, u = 7, n = 10$
  both $\nu(1,1,7) = 22/7 < 9/2 = \nu^*(1,1,7)$ and that the LP weight sum
  $\sum_{\mathbf{y} \in \Sigma_2^9} w_{\mathbf{y}}$ strictly exceeds the Equation (18) right-hand
  side formed with $\nu(1,1,7)$.
- `thm_multidelmultitran_paper_nu`: corollary of `thm_multidelmultitran` showing that the paper's
  exact Theorem IV.3 upper bound with $\nu(s,t,u)$ holds for all
  $n \ge n_{q,s,t,u+s+t,\epsilon}$.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-- Counterexample witnessing the omitted $\epsilon$ factor in the threshold condition of
Theorem IV.1 (`\label{thm_1del1trans}`, line 610): at $q = 2$, $u = 6$, $n = 14$, and
$\epsilon = 1/2$, we have $\lambda_{2,6}(14) \le M_{2,6}(14)$ while
$\frac{1}{2} M_{2,6}(14) < \lambda_{2,6}(14)$, where
$M_{q,u}(n) = \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$. -/
theorem thm_1del1trans_threshold_missing_eps_example :
    let M : ℝ := ((6 + 2 : ℝ) * (6 + 3 : ℝ) * (2 : ℝ)) /
      (((6 : ℝ) * ((6 : ℝ) - 5) + 9) * ((2 : ℝ) - 1) ^ 2) *
      ((2 : ℝ) ^ 14 / ((14 : ℝ) * ((14 : ℝ) - 1)))
    lambda1Del1Trans 2 6 14 ≤ M ∧ (1 / 2 : ℝ) * M < lambda1Del1Trans 2 6 14 := by
  rw [lambda1Del1Trans_def]
  have h1 : Finset.Icc 4 6 = ({4, 5, 6} : Finset ℕ) := by decide
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Finset.sum_insert, Nat.choose]

/-- The factor $\nu(s,t,u) = \frac{[u + 2s + 2t + 1]_{s + t - 1}}{(u - s - t + 1)^s (u + s - t)^t}$
printed in Subsection IV.C (line 720), which equals $\nu^*(s, t, u + s + t)$. -/
noncomputable def nuMultiDelMultiTransPaper (s t u : ℕ) : ℝ :=
  (fallingFact (u + 2 * s + 2 * t + 1) (s + t - 1) : ℝ) /
    ((((u : ℝ) - (s : ℝ) - (t : ℝ) + 1) ^ s) * (((u : ℝ) + (s : ℝ) - (t : ℝ)) ^ t))

/-- Definitional unfolding of `nuMultiDelMultiTransPaper`. -/
theorem nuMultiDelMultiTransPaper_def (s t u : ℕ) :
    nuMultiDelMultiTransPaper s t u =
      (fallingFact (u + 2 * s + 2 * t + 1) (s + t - 1) : ℝ) /
        ((((u : ℝ) - (s : ℝ) - (t : ℝ) + 1) ^ s) * (((u : ℝ) + (s : ℝ) - (t : ℝ)) ^ t)) := rfl

/-- Counterexample for Subsection IV.C (`\label{thm_multidelmultitran}`, lines 720 and 753):
at $q = 2, s = 1, t = 1, u = 7, n = 10$, the printed factor satisfies
$\nu(1, 1, 7) = 22/7 < 9/2 = \nu^*(1, 1, 7)$, and the LP weight sum
$\sum_{\mathbf{y} \in \Sigma_2^9} w_{\mathbf{y}}$ strictly exceeds the Equation (18) right-hand
side formed with $\nu(1, 1, 7)$. -/
theorem nuMultiDelMultiTrans_paper_counterexample :
    let w : List (Fin 2) → ℝ := fun y ↦
      if runCount y < rThreshold 1 1 then 1
      else 1 / ((((runCount y : ℝ) - 2 * 1 - 2 * 1 - 1) / (2 * 1)) ^ 1 *
        (((runCount y : ℝ) - 2 * 1 - 2) / (4 * 1)) ^ 1)
    let lamPaper : ℝ :=
      (2 : ℝ) * ∑ r ∈ Finset.range (rThreshold 1 1 - 1),
          (Nat.choose (10 - 1 - 1) r : ℝ) * ((2 : ℝ) - 1) ^ r +
        ∑ r ∈ Finset.Icc (rThreshold 1 1 - 1) 7,
          ((2 : ℝ) * (2 * (1 : ℝ)) ^ 1 * (4 * (1 : ℝ)) ^ 1 * ((2 : ℝ) - 1) ^ r /
            (((r : ℝ) - 2 * 1 - 2 * 1) ^ 1 * ((r : ℝ) - 1 - 2 * 1) ^ 1)) *
            (Nat.choose (10 - 1 - 1) r : ℝ) -
        ((2 : ℝ) * (2 * (1 : ℝ)) ^ 1 * (4 * (1 : ℝ)) ^ 1 / ((2 : ℝ) - 1) ^ (1 + 1)) *
          (nuMultiDelMultiTransPaper 1 1 7 / (fallingFact (10 + 1 - 1) (1 + 1 - 1) : ℝ)) *
          ∑ r ∈ Finset.range (7 + 1 + 1 + 1), (Nat.choose (10 + 1 - 1) r : ℝ) * ((2 : ℝ) - 1) ^ r
    let mainPaper : ℝ :=
      ((2 * (1 : ℝ)) ^ 1 * (4 * (2 : ℝ) * (1 : ℝ)) ^ 1 * nuMultiDelMultiTransPaper 1 1 7) /
        ((2 : ℝ) - 1) ^ (1 + 1) * ((2 : ℝ) ^ 10 / (fallingFact (10 + 1 - 1) (1 + 1 - 1) : ℝ))
    nuMultiDelMultiTransPaper 1 1 7 < nuMultiDelMultiTrans 1 1 7 ∧
      lamPaper + mainPaper < ∑ y ∈ wordsOfLength 2 9, w y := by
  intro w lamPaper mainPaper
  have hmaps : ∀ y ∈ wordsOfLength 2 9, runCount y ∈ Finset.Icc 1 9 := fun y hy ↦ by
    have hlen := mem_wordsOfLength.mp hy
    exact Finset.mem_Icc.mpr ⟨(runCount_pos_iff y).mpr (by rintro rfl; simp at hlen),
      (runCount_le_length y).trans hlen.le⟩
  have hsum_w : ∑ y ∈ wordsOfLength 2 9, w y =
      ∑ r ∈ Finset.Icc 1 9,
        (2 * (2 - 1) ^ (r - 1) * Nat.choose (9 - 1) (r - 1) : ℕ) *
          (if r < rThreshold 1 1 then (1 : ℝ)
          else 1 / ((((r : ℝ) - 2 * 1 - 2 * 1 - 1) / (2 * 1)) ^ 1 *
            (((r : ℝ) - 2 * 1 - 2) / (4 * 1)) ^ 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr9⟩
    have hconst : ∑ y ∈ (wordsOfLength 2 9).filter (fun y ↦ runCount y = r), w y =
        ∑ _y ∈ (wordsOfLength 2 9).filter (fun y ↦ runCount y = r),
          (if r < rThreshold 1 1 then (1 : ℝ)
          else 1 / ((((r : ℝ) - 2 * 1 - 2 * 1 - 1) / (2 * 1)) ^ 1 *
            (((r : ℝ) - 2 * 1 - 2) / (4 * 1)) ^ 1)) :=
      Finset.sum_congr rfl fun y hy ↦ by dsimp only [w]; rw [(Finset.mem_filter.mp hy).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_wordsOfLength_runCount_eq 2 9 r hr1 hr9]
  have hnu_paper : nuMultiDelMultiTransPaper 1 1 7 = 22 / 7 := by
    rw [nuMultiDelMultiTransPaper_def, fallingFact_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hnu_star : nuMultiDelMultiTrans 1 1 7 = 9 / 2 := by
    rw [nuMultiDelMultiTrans_def, fallingFact_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  refine ⟨by rw [hnu_paper, hnu_star]; norm_num, ?_⟩
  rw [hsum_w]
  dsimp only [lamPaper, mainPaper]
  rw [hnu_paper]
  have hrT : rThreshold 1 1 = 8 := by decide
  have hff10 : fallingFact (10 + 1 - 1) (1 + 1 - 1) = 90 := by decide
  have hIcc1 : Finset.Icc 1 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 7 7 = ({7} : Finset ℕ) := by decide
  rw [hrT, hff10, hIcc1, show 8 - 1 = 7 by rfl, hIcc2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Finset.sum_insert, Nat.choose]

/-- Corollary of Theorem IV.3 (`thm_multidelmultitran`): because
$\nu(s, t, u) = \nu^*(s, t, u + s + t)$, the paper's exact upper bound with the printed factor
$\nu(s, t, u)$ holds for all $n \ge n_{q, s, t, u + s + t, \epsilon}$. -/
theorem thm_multidelmultitran_paper_nu {q s t u n : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u)
    (hε0 : 0 < ε) (hn : thresholdMultiDelMultiTrans q s t (u + s + t) ε ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode s t C) : (C.card : ℝ) ≤
      (1 + ε) * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t *
          nuMultiDelMultiTransPaper s t u) / ((q : ℝ) - 1) ^ (s + t)) *
        ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) := by
  have hnu_eq : nuMultiDelMultiTrans s t (u + s + t) = nuMultiDelMultiTransPaper s t u := by
    rw [nuMultiDelMultiTrans_def, nuMultiDelMultiTransPaper_def]
    rw [show u + s + t + s + t + 1 = u + 2 * s + 2 * t + 1 by omega]
    push_cast
    congr 2 <;> ring
  rw [← hnu_eq]
  exact thm_multidelmultitran hq hs ht (by omega) hε0 hn C hClen hC

end Papers.arxiv_2507_04806
