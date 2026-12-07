/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree
   Authors: Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   Source: https://arxiv.org/abs/2507.05827v1 (arXiv:2507.05827v1)
   Copyright: Copyright © 2025 Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this formalization. -/

public import Papers.arxiv_2507_05827.TripartitionClaims

/-!
# Cut-Excess Lower Bound Case Analysis for Judicious Tripartitions

This module proves the five-case arithmetic inequality `tri_claim_lb3cut` showing that extending
the partial tripartition part `X3'` by a maximum $2$-cut of `G - X3'` achieves non-negative cut
excess over `2 * w(G) / 3 + d_w(G) / 3`.

## Main declarations

- **Cut-excess lower bound**: `tri_claim_lb3cut`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 3
proof of `\label{thm:max32}`, Claim `\label{cl:lb3cut}`, Cases 1–5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

section CutLowerBoundCases

private lemma lb3cut_case1 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hn3 : 1 ≤ n3) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc0 : 0 ≤ c) (hc3 : c < 3) (hθ0 : 0 ≤ θ)
    (hδ1 : 2 * W + 3 * θ ≤ (3 * (n3 : ℝ) - 2 + c) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hi : 1 ≤ (n : ℤ) - 3 * (n3 : ℤ)) : 0 ≤ diff := by
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn3_ge1 : (1 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by linarith
  have hi_real : (1 : ℝ) ≤ (n : ℝ) - 3 * (n3 : ℝ) := by exact_mod_cast hi
  have hd1_pos : 0 < 3 * (n3 : ℝ) - 2 + c := by linarith
  have hθ_term : 0 ≤ θ / 2 * (1 - 1 / m) :=
    mul_nonneg (by linarith) (one_sub_inv_nonneg (by linarith))
  have hΔ_lb : 2 * W / (3 * (n3 : ℝ) - 2 + c) ≤ Δ := (div_le_iff₀ hd1_pos).mpr (by linarith)
  have hstep1 : (3 * m - 5 + 2 * c) / (9 * m * (3 * (n3 : ℝ) - 2 + c)) * W ≤
      (3 * m - 5 + 2 * c) / (18 * m) * Δ := by
    have hcoef : 0 ≤ (3 * m - 5 + 2 * c) / (18 * m) := div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hΔ_lb hcoef
    have hid : (3 * m - 5 + 2 * c) / (18 * m) * (2 * W / (3 * (n3 : ℝ) - 2 + c)) =
        (3 * m - 5 + 2 * c) / (9 * m * (3 * (n3 : ℝ) - 2 + c)) * W := by field_simp; ring
    linarith
  have hmono : (3 * m + 1) / (9 * m * (3 * (n3 : ℝ) + 1)) ≤
      (3 * m - 5 + 2 * c) / (9 * m * (3 * (n3 : ℝ) - 2 + c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m - 5 + 2 * c) * (9 * m * (3 * (n3 : ℝ) + 1)) -
        (3 * m + 1) * (9 * m * (3 * (n3 : ℝ) - 2 + c)) =
        9 * m * ((3 - c) * (3 * ((n : ℝ) - 3 * (n3 : ℝ)) - 1)) := by dsimp only [m]; ring
    have hp : 0 ≤ 9 * m * ((3 - c) * (3 * ((n : ℝ) - 3 * (n3 : ℝ)) - 1)) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) ≤
      (3 * m + 1) / (9 * m * (3 * (n3 : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m + 1) * (9 * (n : ℝ) * m) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) * (9 * m * (3 * (n3 : ℝ) + 1)) =
        27 * m * (((n : ℝ) - 2 * (n3 : ℝ)) * ((n : ℝ) - 3 * (n3 : ℝ) - 1)) := by
      dsimp only [m]; ring
    have hp : 0 ≤ 27 * m * (((n : ℝ) - 2 * (n3 : ℝ)) * ((n : ℝ) - 3 * (n3 : ℝ) - 1)) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hW_lb := (mul_le_mul_of_nonneg_right (hcmp.trans hmono) hW0).trans hstep1
  change (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W + θ / 2 * (1 - 1 / m) ≤ diff at hLB0
  linarith

private lemma lb3cut_case2 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc0 : 0 ≤ c) (hθ0 : 0 ≤ θ) (havg : 2 * W ≤ (n : ℝ) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) ≤ -5) : 0 ≤ diff := by
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ_term : 0 ≤ θ / 2 * (1 - 1 / m) :=
    mul_nonneg (by linarith) (one_sub_inv_nonneg (by linarith))
  have hΔ_lb : 2 * W / (n : ℝ) ≤ Δ := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hc_mono : (3 * m - 5) / (18 * m) ≤ (3 * m - 5 + 2 * c) / (18 * m) := by gcongr; linarith
  have hΔ_nonneg : 0 ≤ Δ := (div_nonneg (by linarith) hn_pos.le).trans hΔ_lb
  have hstep : (3 * m - 5) / (18 * m) * (2 * W / (n : ℝ)) ≤
      (3 * m - 5 + 2 * c) / (18 * m) * Δ :=
    (mul_le_mul_of_nonneg_left hΔ_lb (div_nonneg (by linarith) (by linarith))).trans
      (mul_le_mul_of_nonneg_right hc_mono hΔ_nonneg)
  have hid : (3 * m - 5) / (18 * m) * (2 * W / (n : ℝ)) -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W =
      (3 * (n3 : ℝ) - (n : ℝ) - 5) / (9 * (n : ℝ) * m) * W := by dsimp only [m]; field_simp; ring
  have hi_real : (n : ℝ) - 3 * (n3 : ℝ) ≤ -5 := by exact_mod_cast hi
  have hW_nonneg : 0 ≤ (3 * (n3 : ℝ) - (n : ℝ) - 5) / (9 * (n : ℝ) * m) * W :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) hW0
  change (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W + θ / 2 * (1 - 1 / m) ≤ diff at hLB0
  linarith

private lemma lb3cut_case3 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc0 : 0 ≤ c) (hθ0 : 0 ≤ θ)
    (hδ1 : 2 * W + 3 * θ ≤ (3 * (n3 : ℝ) - 2 + c) * Δ)
    (hLBt : (3 * ((n : ℝ) - (n3 : ℝ) - 1) - 5 + 2 * c) /
          (18 * ((n : ℝ) - (n3 : ℝ) - 1)) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) /
          (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ) - 1)) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ) - 1)) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = 0 ∨ (n : ℤ) - 3 * (n3 : ℤ) = -2) : 0 ≤ diff := by
  have hn3_ge2 : 2 ≤ n3 := by rcases hi with h | h <;> omega
  have hm_ge4 : 4 ≤ n - n3 := by rcases hi with h | h <;> omega
  let m1 : ℝ := (n : ℝ) - (n3 : ℝ) - 1
  have hm1_ge3 : (3 : ℝ) ≤ m1 := by
    have h4 := cast_sub_ge n n3 4 (by omega) hm_ge4
    push_cast at h4; dsimp only [m1]; linarith
  have hn3_ge2r : (2 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd0_pos : 0 < 3 * (n3 : ℝ) - 2 := by linarith
  have hd1_pos : 0 < 3 * (n3 : ℝ) - 2 + c := by linarith
  have hθ_term : 0 ≤ θ / 2 * (1 - 1 / m1) :=
    mul_nonneg (by linarith) (one_sub_inv_nonneg (by linarith))
  have hΔ_lb : 2 * W / (3 * (n3 : ℝ) - 2 + c) ≤ Δ := (div_le_iff₀ hd1_pos).mpr (by linarith)
  have hstep1 : (3 * m1 - 5 + 2 * c) / (9 * m1 * (3 * (n3 : ℝ) - 2 + c)) * W ≤
      (3 * m1 - 5 + 2 * c) / (18 * m1) * Δ := by
    have hcoef : 0 ≤ (3 * m1 - 5 + 2 * c) / (18 * m1) := div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hΔ_lb hcoef
    have hid : (3 * m1 - 5 + 2 * c) / (18 * m1) * (2 * W / (3 * (n3 : ℝ) - 2 + c)) =
        (3 * m1 - 5 + 2 * c) / (9 * m1 * (3 * (n3 : ℝ) - 2 + c)) * W := by field_simp; ring
    linarith
  have hi_le0 : (n : ℝ) - 3 * (n3 : ℝ) ≤ 0 := by
    rcases hi with h | h
    · have hr : (n : ℝ) - 3 * (n3 : ℝ) = 0 := by exact_mod_cast h
      linarith
    · have hr : (n : ℝ) - 3 * (n3 : ℝ) = -2 := by exact_mod_cast h
      linarith
  have hmono : (3 * m1 - 5) / (9 * m1 * (3 * (n3 : ℝ) - 2)) ≤
      (3 * m1 - 5 + 2 * c) / (9 * m1 * (3 * (n3 : ℝ) - 2 + c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m1 - 5 + 2 * c) * (9 * m1 * (3 * (n3 : ℝ) - 2)) -
        (3 * m1 - 5) * (9 * m1 * (3 * (n3 : ℝ) - 2 + c)) =
        9 * m1 * (c * (4 - 3 * ((n : ℝ) - 3 * (n3 : ℝ)))) := by dsimp only [m1]; ring
    have hp : 0 ≤ 9 * m1 * (c * (4 - 3 * ((n : ℝ) - 3 * (n3 : ℝ)))) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) / (9 * (n : ℝ) * m1) ≤
      (3 * m1 - 5) / (9 * m1 * (3 * (n3 : ℝ) - 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m1 - 5) * (9 * (n : ℝ) * m1) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) * (9 * m1 * (3 * (n3 : ℝ) - 2)) =
        27 * m1 * (((n : ℝ) - 3 * (n3 : ℝ) + 2) * (n3 : ℝ) +
          ((n : ℝ) - 3 * (n3 : ℝ)) ^ 2 - 4) := by dsimp only [m1]; ring
    have hp : 0 ≤ 27 * m1 * (((n : ℝ) - 3 * (n3 : ℝ) + 2) * (n3 : ℝ) +
        ((n : ℝ) - 3 * (n3 : ℝ)) ^ 2 - 4) := by
      refine mul_nonneg (by positivity) ?_
      rcases hi with h | h
      · have hr : (n : ℝ) - 3 * (n3 : ℝ) = 0 := by exact_mod_cast h
        rw [hr]; nlinarith
      · have hr : (n : ℝ) - 3 * (n3 : ℝ) = -2 := by exact_mod_cast h
        rw [hr]; nlinarith
    linarith
  have hW_lb := (mul_le_mul_of_nonneg_right (hcmp.trans hmono) hW0).trans hstep1
  change (3 * m1 - 5 + 2 * c) / (18 * m1) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) / (9 * (n : ℝ) * m1) * W +
      θ / 2 * (1 - 1 / m1) ≤ diff at hLBt
  linarith

private lemma lb3cut_case4 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc0 : 0 ≤ c) (hc3 : c < 3) (hθ0 : 0 ≤ θ)
    (hδ2 : 4 * W - 3 * θ ≤ (3 * ((n : ℝ) - (n3 : ℝ)) + 2 - c) * Δ)
    (hLBt : (3 * ((n : ℝ) - (n3 : ℝ) - 1) - 5 + 2 * c) /
          (18 * ((n : ℝ) - (n3 : ℝ) - 1)) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) /
          (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ) - 1)) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ) - 1)) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = -4) : 0 ≤ diff := by
  have hn3_ge4 : 4 ≤ n3 := by omega
  have hm_ge4 : 4 ≤ n - n3 := by omega
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  let m1 : ℝ := m - 1
  have hm_ge4r : (4 : ℝ) ≤ m := cast_sub_ge n n3 4 (by omega) hm_ge4
  have hm1_ge3 : (3 : ℝ) ≤ m1 := by dsimp only [m1]; linarith
  have hn3_ge4r : (4 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm1_ne : m1 ≠ 0 := by linarith
  have hd2_pos : 0 < 3 * m + 2 - c := by linarith
  have hd2_ne : 3 * m + 2 - c ≠ 0 := hd2_pos.ne'
  have hd2_0_pos : 0 < 3 * m + 2 := by linarith
  have hΔ_lb : (4 * W - 3 * θ) / (3 * m + 2 - c) ≤ Δ := (div_le_iff₀ hd2_pos).mpr (by linarith)
  have hc_nonneg : 0 ≤ (3 * m1 - 5 + 2 * c) / (18 * m1) :=
    div_nonneg (by dsimp only [m1]; linarith) (by linarith)
  have hstep1 := mul_le_mul_of_nonneg_left hΔ_lb hc_nonneg
  have hsplit : (3 * m1 - 5 + 2 * c) / (18 * m1) * ((4 * W - 3 * θ) / (3 * m + 2 - c)) +
      θ / 2 * (1 - 1 / m1) =
      (6 * m1 - 10 + 4 * c) / (9 * m1 * (3 * m + 2 - c)) * W +
        θ / 2 * (1 - 1 / m1 - (3 * m1 - 5 + 2 * c) / (3 * m1 * (3 * m + 2 - c))) := by
    field_simp; ring
  have hθ_coef : 0 ≤ 1 - 1 / m1 - (3 * m1 - 5 + 2 * c) / (3 * m1 * (3 * m + 2 - c)) := by
    have heq : 1 - 1 / m1 - (3 * m1 - 5 + 2 * c) / (3 * m1 * (3 * m + 2 - c)) =
        ((3 * m1 - 4) * (3 * m + 2 - c) + (10 - 3 * c)) / (3 * m1 * (3 * m + 2 - c)) := by
      field_simp; dsimp only [m1]; ring
    rw [heq]
    exact div_nonneg (by nlinarith) (by positivity)
  have hmono : (6 * m1 - 10) / (9 * m1 * (3 * m + 2)) ≤
      (6 * m1 - 10 + 4 * c) / (9 * m1 * (3 * m + 2 - c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (6 * m1 - 10 + 4 * c) * (9 * m1 * (3 * m + 2)) -
        (6 * m1 - 10) * (9 * m1 * (3 * m + 2 - c)) = 9 * m1 * (c * (18 * m - 8)) := by ring
    have hp : 0 ≤ 9 * m1 * (c * (18 * m - 8)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) / (9 * (n : ℝ) * m1) ≤
      (6 * m1 - 10) / (9 * m1 * (3 * m + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi_eq : (n : ℝ) = 3 * (n3 : ℝ) - 4 := by
      exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 4)
    have hdiff : (6 * m1 - 10) * (9 * (n : ℝ) * m1) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) * (9 * m1 * (3 * m + 2)) =
        9 * m1 * (24 * (n3 : ℝ) - 60) := by dsimp only [m1, m]; rw [hi_eq]; ring
    have hp : 0 ≤ 9 * m1 * (24 * (n3 : ℝ) - 60) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hW_lb := mul_le_mul_of_nonneg_right (hcmp.trans hmono) hW0
  have hθ_nonneg :
      0 ≤ θ / 2 * (1 - 1 / m1 - (3 * m1 - 5 + 2 * c) / (3 * m1 * (3 * m + 2 - c))) :=
    mul_nonneg (by linarith) hθ_coef
  change (3 * m1 - 5 + 2 * c) / (18 * m1) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6) / (9 * (n : ℝ) * m1) * W +
      θ / 2 * (1 - 1 / m1) ≤ diff at hLBt
  linarith

private lemma lb3cut_case5_1 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc1 : 1 < c) (hc3 : c < 3) (hθ0 : 0 ≤ θ) (h4W3θ : 0 ≤ 4 * W - 3 * θ)
    (hδ2 : 4 * W - 3 * θ ≤ (3 * ((n : ℝ) - (n3 : ℝ)) + 2 - c) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = -3) : 0 ≤ diff := by
  have hn3_ge3 : 3 ≤ n3 := by omega
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn3_ge3r : (3 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd2_pos : 0 < 3 * m + 2 - c := by linarith
  have hd2_1_pos : 0 < 3 * m + 1 := by linarith
  have hΔ_lb : (4 * W - 3 * θ) / (3 * m + 2 - c) ≤ Δ := (div_le_iff₀ hd2_pos).mpr (by linarith)
  have hc_nonneg : 0 ≤ (3 * m - 5 + 2 * c) / (18 * m) := div_nonneg (by linarith) (by linarith)
  have hstep1 := mul_le_mul_of_nonneg_left hΔ_lb hc_nonneg
  have hc_mono : (m - 1) / (6 * m * (3 * m + 1)) ≤
      (3 * m - 5 + 2 * c) / (18 * m * (3 * m + 2 - c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m - 5 + 2 * c) * (6 * m * (3 * m + 1)) -
        (m - 1) * (18 * m * (3 * m + 2 - c)) = 6 * m * ((c - 1) * (9 * m - 1)) := by ring
    have hp : 0 ≤ 6 * m * ((c - 1) * (9 * m - 1)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hterm : (m - 1) / (6 * m * (3 * m + 1)) * (4 * W - 3 * θ) ≤
      (3 * m - 5 + 2 * c) / (18 * m) * Δ := by
    calc (m - 1) / (6 * m * (3 * m + 1)) * (4 * W - 3 * θ)
        ≤ (3 * m - 5 + 2 * c) / (18 * m * (3 * m + 2 - c)) * (4 * W - 3 * θ) :=
            mul_le_mul_of_nonneg_right hc_mono h4W3θ
      _ = (3 * m - 5 + 2 * c) / (18 * m) * ((4 * W - 3 * θ) / (3 * m + 2 - c)) := by field_simp
      _ ≤ (3 * m - 5 + 2 * c) / (18 * m) * Δ := hstep1
  have hsplit : (m - 1) / (6 * m * (3 * m + 1)) * (4 * W - 3 * θ) + θ / 2 * (1 - 1 / m) =
      2 * (m - 1) / (3 * m * (3 * m + 1)) * W +
        θ / 2 * (1 - 1 / m - (m - 1) / (m * (3 * m + 1))) := by field_simp; ring
  have hθ_coef : 0 ≤ 1 - 1 / m - (m - 1) / (m * (3 * m + 1)) := by
    rw [show 1 - 1 / m - (m - 1) / (m * (3 * m + 1)) =
      (3 * m * (m - 1)) / (m * (3 * m + 1)) by field_simp; ring]
    exact div_nonneg (by nlinarith) (by positivity)
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) ≤
      2 * (m - 1) / (3 * m * (3 * m + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi_eq : (n : ℝ) = 3 * (n3 : ℝ) - 3 := by
      exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 3)
    have hdiff : 2 * (m - 1) * (9 * (n : ℝ) * m) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) * (3 * m * (3 * m + 1)) = 18 * m * (2 * (n3 : ℝ) - 4) := by
      dsimp only [m]; rw [hi_eq]; ring
    have hp : 0 ≤ 18 * m * (2 * (n3 : ℝ) - 4) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hW_lb := mul_le_mul_of_nonneg_right hcmp hW0
  have hθ_nonneg := mul_nonneg (by linarith : 0 ≤ θ / 2) hθ_coef
  change (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W + θ / 2 * (1 - 1 / m) ≤ diff at hLB0
  linarith

private lemma lb3cut_case5_2a (W Δ c θ diff : ℝ) (n n3 : ℕ) (hn3 : 2 ≤ n3) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc1 : 1 < c) (hc_ub : (3 * (n3 : ℝ) + 1) * (c - 1) ≤ 6 * (n3 : ℝ) - 1)
    (hθ0 : 0 ≤ θ)
    (hΔ_lb : 2 * (6 * (n3 : ℝ) - 1) / ((c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2)) * W ≤ Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = -1) : 0 ≤ diff := by
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn3_ge2r : (2 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc1_pos : 0 < c - 1 := by linarith
  have hθ_term : 0 ≤ θ / 2 * (1 - 1 / m) :=
    mul_nonneg (by linarith) (one_sub_inv_nonneg (by linarith))
  have hc_nonneg : 0 ≤ (3 * m - 5 + 2 * c) / (18 * m) := div_nonneg (by linarith) (by linarith)
  have hstep1 : (3 * (m - 1) + 2 * (c - 1)) * (6 * (n3 : ℝ) - 1) /
      (9 * (n : ℝ) * m * (3 * (n3 : ℝ) + 2) * (c - 1)) * W ≤
      (3 * m - 5 + 2 * c) / (18 * m) * Δ := by
    have hmul := mul_le_mul_of_nonneg_left hΔ_lb hc_nonneg
    have hid : (3 * m - 5 + 2 * c) / (18 * m) *
        (2 * (6 * (n3 : ℝ) - 1) / ((c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2)) * W) =
        (3 * (m - 1) + 2 * (c - 1)) * (6 * (n3 : ℝ) - 1) /
          (9 * (n : ℝ) * m * (3 * (n3 : ℝ) + 2) * (c - 1)) * W := by field_simp; ring
    linarith
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) ≤
      (3 * (m - 1) + 2 * (c - 1)) * (6 * (n3 : ℝ) - 1) /
        (9 * (n : ℝ) * m * (3 * (n3 : ℝ) + 2) * (c - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi_eq : (n : ℝ) = 3 * (n3 : ℝ) - 1 := by
      exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 1)
    have hdiff : (3 * (m - 1) + 2 * (c - 1)) * (6 * (n3 : ℝ) - 1) * (9 * (n : ℝ) * m) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) * (9 * (n : ℝ) * m * (3 * (n3 : ℝ) + 2) * (c - 1)) =
        9 * (n : ℝ) * m *
          (6 * ((n3 : ℝ) - 1) * ((6 * (n3 : ℝ) - 1) - (3 * (n3 : ℝ) + 1) * (c - 1))) := by
      dsimp only [m]; rw [hi_eq]; ring
    have hq : 0 ≤ 6 * ((n3 : ℝ) - 1) * ((6 * (n3 : ℝ) - 1) - (3 * (n3 : ℝ) + 1) * (c - 1)) := by
      have h1 : 0 ≤ (6 * (n3 : ℝ) - 1) - (3 * (n3 : ℝ) + 1) * (c - 1) := by linarith
      nlinarith
    have hp := mul_nonneg (by positivity : 0 ≤ 9 * (n : ℝ) * m) hq
    linarith
  have hW_lb := (mul_le_mul_of_nonneg_right hcmp hW0).trans hstep1
  change (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W + θ / 2 * (1 - 1 / m) ≤ diff at hLB0
  linarith

private lemma lb3cut_case5_2b (W Δ c θ diff : ℝ) (n n3 : ℕ) (hn3 : 2 ≤ n3) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hc2 : 2 ≤ c) (hc3 : c < 3) (hθ0 : 0 ≤ θ) (h4W3θ : 0 ≤ 4 * W - 3 * θ)
    (hδ2 : 4 * W - 3 * θ ≤ (3 * ((n : ℝ) - (n3 : ℝ)) + 2 - c) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = -1) : 0 ≤ diff := by
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn3_ge2r : (2 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd2_pos : 0 < 3 * m + 2 - c := by linarith
  have hΔ_lb : (4 * W - 3 * θ) / (3 * m + 2 - c) ≤ Δ := (div_le_iff₀ hd2_pos).mpr (by linarith)
  have hc_nonneg : 0 ≤ (3 * m - 5 + 2 * c) / (18 * m) := div_nonneg (by linarith) (by linarith)
  have hstep1 := mul_le_mul_of_nonneg_left hΔ_lb hc_nonneg
  have hc_mono : (3 * m - 1) / (54 * m ^ 2) ≤
      (3 * m - 5 + 2 * c) / (18 * m * (3 * m + 2 - c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (3 * m - 5 + 2 * c) * (54 * m ^ 2) -
        (3 * m - 1) * (18 * m * (3 * m + 2 - c)) = 18 * m * ((c - 2) * (9 * m - 1)) := by ring
    have hp : 0 ≤ 18 * m * ((c - 2) * (9 * m - 1)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hterm : (3 * m - 1) / (54 * m ^ 2) * (4 * W - 3 * θ) ≤
      (3 * m - 5 + 2 * c) / (18 * m) * Δ := by
    calc (3 * m - 1) / (54 * m ^ 2) * (4 * W - 3 * θ)
        ≤ (3 * m - 5 + 2 * c) / (18 * m * (3 * m + 2 - c)) * (4 * W - 3 * θ) :=
            mul_le_mul_of_nonneg_right hc_mono h4W3θ
      _ = (3 * m - 5 + 2 * c) / (18 * m) * ((4 * W - 3 * θ) / (3 * m + 2 - c)) := by field_simp
      _ ≤ (3 * m - 5 + 2 * c) / (18 * m) * Δ := hstep1
  have hsplit : (3 * m - 1) / (54 * m ^ 2) * (4 * W - 3 * θ) + θ / 2 * (1 - 1 / m) =
      2 * (3 * m - 1) / (27 * m ^ 2) * W + θ / 2 * (1 - 1 / m - (3 * m - 1) / (9 * m ^ 2)) := by
    field_simp; ring
  have hθ_coef : 0 ≤ 1 - 1 / m - (3 * m - 1) / (9 * m ^ 2) := by
    rw [show 1 - 1 / m - (3 * m - 1) / (9 * m ^ 2) =
      (9 * m ^ 2 - 12 * m + 1) / (9 * m ^ 2) by field_simp; ring]
    exact div_nonneg (by nlinarith) (by positivity)
  have hcmp : (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) ≤
      2 * (3 * m - 1) / (27 * m ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi_eq : (n : ℝ) = 3 * (n3 : ℝ) - 1 := by
      exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 1)
    have hdiff : 2 * (3 * m - 1) * (9 * (n : ℝ) * m) -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) * (27 * m ^ 2) = 9 * m * (6 * (n3 : ℝ) - 4) := by
      dsimp only [m]; rw [hi_eq]; ring
    have hp : 0 ≤ 9 * m * (6 * (n3 : ℝ) - 4) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hW_lb := mul_le_mul_of_nonneg_right hcmp hW0
  have hθ_nonneg := mul_nonneg (by linarith : 0 ≤ θ / 2) hθ_coef
  change (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W + θ / 2 * (1 - 1 / m) ≤ diff at hLB0
  linarith

private lemma lb3cut_case5 (W Δ c θ diff : ℝ) (n n3 : ℕ) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hΔ0 : 0 < Δ) (hc3 : c < 3) (hθ0 : 0 ≤ θ) (h4W3θ : 0 ≤ 4 * W - 3 * θ)
    (hδ2 : 4 * W - 3 * θ ≤ (3 * ((n : ℝ) - (n3 : ℝ)) + 2 - c) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hθ2 : ∀ (_ : 2 ≤ n3),
      ((n : ℝ) - (n3 : ℝ) - 1) / (3 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * W +
        (2 - c * ((n3 : ℝ) + 1)) * ((n : ℝ) - (n3 : ℝ) - 1) /
          (6 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * Δ ≤
      θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))))
    (hi : (n : ℤ) - 3 * (n3 : ℤ) = -1 ∨ (n : ℤ) - 3 * (n3 : ℤ) = -3) : 0 ≤ diff := by
  have hn3_ge2 : 2 ≤ n3 := by rcases hi with h | h <;> omega
  have hLB2 := tri_claim5b W Δ c θ diff n n3 hn3_ge2 hm3 hLB0 (hθ2 hn3_ge2)
  let i : ℤ := (n : ℤ) - 3 * (n3 : ℤ)
  let m : ℝ := (n : ℝ) - (n3 : ℝ)
  have hm_ge3 : (3 : ℝ) ≤ m := cast_sub_ge n n3 3 (by omega) hm3
  have hn3_ge2r : (2 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3_ge2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A : ℝ := 3 * (m - 1) * ((n3 : ℝ) + 1) - 2 * ((n3 : ℝ) - 1)
  let Bq : ℝ := 12 * (n3 : ℝ) ^ 2 + (11 * (i : ℝ) - 3) * (n3 : ℝ) + 3 * (i : ℝ) ^ 2 + (i : ℝ)
  let α : ℝ := (1 - c) * (n : ℝ) * A * Δ + 2 * Bq * W
  have hden_pos : 0 < 18 * (n : ℝ) * m * ((n3 : ℝ) - 1) := by
    have : 0 < (n3 : ℝ) - 1 := by linarith
    positivity
  have hLB2_eq : α / (18 * (n : ℝ) * m * ((n3 : ℝ) - 1)) ≤ diff := by
    have hid : α / (18 * (n : ℝ) * m * ((n3 : ℝ) - 1)) =
        (1 - c) * A / (18 * m * ((n3 : ℝ) - 1)) * Δ +
          Bq / (9 * (n : ℝ) * m * ((n3 : ℝ) - 1)) * W := by dsimp only [α]; field_simp; ring
    rw [hid]; exact hLB2
  by_cases hα : 0 ≤ α
  · exact (div_nonneg hα hden_pos.le).trans hLB2_eq
  · push Not at hα
    have hA_pos : 0 < A := by
      rcases hi with h | h
      · have hn_eq : (n : ℝ) = 3 * (n3 : ℝ) - 1 := by
          exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 1)
        have hA_eq : A = 2 * ((n3 : ℝ) - 1) * (3 * (n3 : ℝ) + 2) := by
          dsimp only [A, m]; rw [hn_eq]; ring
        rw [hA_eq]; nlinarith
      · have hn3_ge3r : (3 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n3)
        have hn_eq : (n : ℝ) = 3 * (n3 : ℝ) - 3 := by
          exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 3)
        have hA_eq : A = 6 * (n3 : ℝ) ^ 2 - 8 * (n3 : ℝ) - 10 := by
          dsimp only [A, m]; rw [hn_eq]; ring
        rw [hA_eq]; nlinarith
    have hBq_nonneg : 0 ≤ Bq := by
      rcases hi with h | h
      · have hi_eq : (i : ℝ) = -1 := by dsimp only [i]; exact_mod_cast h
        have hB_eq : Bq = 2 * ((n3 : ℝ) - 1) * (6 * (n3 : ℝ) - 1) := by
          dsimp only [Bq]; rw [hi_eq]; ring
        rw [hB_eq]; nlinarith
      · have hi_eq : (i : ℝ) = -3 := by dsimp only [i]; exact_mod_cast h
        have hB_eq : Bq = 12 * ((n3 : ℝ) - 1) * ((n3 : ℝ) - 2) := by
          dsimp only [Bq]; rw [hi_eq]; ring
        rw [hB_eq]; nlinarith
    have h1c_neg : (1 - c) * ((n : ℝ) * A * Δ) < 0 := by
      have h2BW : 0 ≤ 2 * Bq * W := mul_nonneg (by linarith) hW0
      dsimp only [α] at hα; linarith
    have hc1 : 1 < c := by
      have hnAΔ : 0 < (n : ℝ) * A * Δ := by positivity
      by_contra! hle
      exact absurd (mul_nonneg (by linarith : 0 ≤ 1 - c) hnAΔ.le) h1c_neg.not_ge
    rcases hi with h | h
    · by_cases hc2 : 2 ≤ c
      · exact lb3cut_case5_2b W Δ c θ diff n n3 hn3_ge2 hm3 hW0 hc2 hc3 hθ0 h4W3θ hδ2 hLB0 h
      · push Not at hc2
        have hc_ub : (3 * (n3 : ℝ) + 1) * (c - 1) ≤ 6 * (n3 : ℝ) - 1 := by nlinarith
        have hΔ_lb :
            2 * (6 * (n3 : ℝ) - 1) / ((c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2)) * W ≤ Δ := by
          have hi_eq : (i : ℝ) = -1 := by dsimp only [i]; exact_mod_cast h
          have hn_eq : (n : ℝ) = 3 * (n3 : ℝ) - 1 := by
            exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) - 1)
          have hA_eq : A = 2 * ((n3 : ℝ) - 1) * (3 * (n3 : ℝ) + 2) := by
            dsimp only [A, m]; rw [hn_eq]; ring
          have hB_eq : Bq = 2 * ((n3 : ℝ) - 1) * (6 * (n3 : ℝ) - 1) := by
            dsimp only [Bq]; rw [hi_eq]; ring
          have hmul : 4 * ((n3 : ℝ) - 1) * (6 * (n3 : ℝ) - 1) * W <
              2 * ((n3 : ℝ) - 1) * ((c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2)) * Δ := by
            dsimp only [α] at hα; rw [hA_eq, hB_eq] at hα; linarith
          have hcancel :
              2 * (6 * (n3 : ℝ) - 1) * W ≤ (c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2) * Δ := by
            have h0 : 0 < 2 * ((n3 : ℝ) - 1) := by linarith
            nlinarith
          have hc1p : 0 < c - 1 := by linarith
          have hden : 0 < (c - 1) * (n : ℝ) * (3 * (n3 : ℝ) + 2) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          linarith
        exact lb3cut_case5_2a W Δ c θ diff n n3 hn3_ge2 hm3 hW0 hc1 hc_ub hθ0 hΔ_lb hLB0 h
    · exact lb3cut_case5_1 W Δ c θ diff n n3 hm3 hW0 hc1 hc3 hθ0 h4W3θ hδ2 hLB0 h

/-- Five-case arithmetic lower bound proving nonnegativity of the tripartition cut excess `diff0`
under the degree-sum, average-degree, and `θ` constraints. -/
theorem tri_claim_lb3cut (W Δ c θ diff0 diff_t : ℝ) (n n3 : ℕ)
    (hn3 : 1 ≤ n3) (hm3 : 3 ≤ n - n3)
    (hW0 : 0 ≤ W) (hΔ0 : 0 < Δ) (hc0 : 0 ≤ c) (hc3 : c < 3) (hθ0 : 0 ≤ θ)
    (h4W3θ : 0 ≤ 4 * W - 3 * θ) (havg : 2 * W ≤ (n : ℝ) * Δ)
    (hδ1 : 2 * W + 3 * θ ≤ (3 * (n3 : ℝ) - 2 + c) * Δ)
    (hδ2 : 4 * W - 3 * θ ≤ (3 * ((n : ℝ) - (n3 : ℝ)) + 2 - c) * Δ)
    (hLB0 : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff0)
    (hLBt : let t' : ℝ := if Even (n - n3) then 1 else 0
      (3 * ((n : ℝ) - (n3 : ℝ) - t') - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ) - t')) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ) - 6 * t') /
          (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ) - t')) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ) - t')) ≤ diff_t)
    (hdiff_eq : diff_t = diff0)
    (hθ2 : ∀ (_ : 2 ≤ n3),
      ((n : ℝ) - (n3 : ℝ) - 1) / (3 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * W +
        (2 - c * ((n3 : ℝ) + 1)) * ((n : ℝ) - (n3 : ℝ) - 1) /
          (6 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * Δ ≤
      θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ)))) :
    0 ≤ diff0 := by
  let i : ℤ := (n : ℤ) - 3 * (n3 : ℤ)
  have hpart : 1 ≤ i ∨ i ≤ -5 ∨ (i = 0 ∨ i = -2) ∨ i = -4 ∨ (i = -1 ∨ i = -3) := by omega
  rcases hpart with h1 | h2 | h3 | h4 | h5
  · exact lb3cut_case1 W Δ c θ diff0 n n3 hn3 hm3 hW0 hc0 hc3 hθ0 hδ1 hLB0 h1
  · exact lb3cut_case2 W Δ c θ diff0 n n3 hm3 hW0 hc0 hθ0 havg hLB0 h2
  · have heven : Even (n - n3) := by
      rcases h3 with h | h
      · exact ⟨n3, by omega⟩
      · exact ⟨n3 - 1, by omega⟩
    dsimp only at hLBt
    rw [ite_eq_left heven, hdiff_eq, mul_one] at hLBt
    exact lb3cut_case3 W Δ c θ diff0 n n3 hm3 hW0 hc0 hθ0 hδ1 hLBt h3
  · have heven : Even (n - n3) := ⟨n3 - 2, by omega⟩
    dsimp only at hLBt
    rw [ite_eq_left heven, hdiff_eq, mul_one] at hLBt
    exact lb3cut_case4 W Δ c θ diff0 n n3 hm3 hW0 hc0 hc3 hθ0 hδ2 hLBt h4
  · exact lb3cut_case5 W Δ c θ diff0 n n3 hm3 hW0 hΔ0 hc3 hθ0 h4W3θ hδ2 hLB0 hθ2 h5

end CutLowerBoundCases

end Papers.arxiv_2507_05827
