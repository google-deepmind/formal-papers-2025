module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import Papers.arxiv_2504_07501.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repaired Edge-Count Bounds for Enomoto's Toughness Parameter

Establishes genuine `SimpleGraph` counterexamples to Lemma 4.1(a) and Lemma 4.1(b) of
`arXiv:2504.07501v2` as stated for Chvátal's `t`-toughness (`IsTough`), and proves the sharp
repaired edge-count sufficiency theorems for Enomoto's toughness parameter `τ'(G) ≥ t`
(`HasTauPrimeGe`), together with extremal sharpness families attaining exact equality in both
repaired edge thresholds, all under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2504_07501.counterexample_lemma_4_1_a`,
  `Papers.arxiv_2504_07501.not_lemma_4_1_a_isTough_witness`: infinite family
  `extremalJoinClique t (n - t - 1) 1 1` and `t = 2, n = 12` witness satisfying all hypotheses of
  Lemma 4.1(a) while failing `IsTough`.
- `Papers.arxiv_2504_07501.counterexample_lemma_4_1_b`,
  `Papers.arxiv_2504_07501.not_lemma_4_1_b_isTough_witness`: infinite family
  `extremalJoinClique d (n - (k + 1) * d) (k * d) 1` and `k = 1, t = 1, d = 2, n = 22` witness
  satisfying all hypotheses of Lemma 4.1(b) while failing `IsTough`.
- `Papers.arxiv_2504_07501.hasTauPrimeGe_of_card_edgeFinset_gt_choose`: sharp repaired
  Lemma 4.1(a) proving `HasTauPrimeGe G (t : ℝ)` from `(n - 1).choose 2 + t - 1 < #E(G)`.
- `Papers.arxiv_2504_07501.hasTauPrimeGe_of_card_edgeFinset_gt_choose_minDegree`,
  `Papers.arxiv_2504_07501.hasTauPrimeGe_of_card_edgeFinset_gt_minDegree`: sharp repaired
  Lemma 4.1(b) in `Nat.choose` and real-binomial forms proving `HasTauPrimeGe G t`.
- `Papers.arxiv_2504_07501.hasTauPrimeGe_and_not_isTough_witness_a`,
  `Papers.arxiv_2504_07501.hasTauPrimeGe_and_not_isTough_witness_b`,
  `Papers.arxiv_2504_07501.not_hasTauPrimeGe_extremalJoinClique_sharp_a`,
  `Papers.arxiv_2504_07501.not_hasTauPrimeGe_extremalJoinClique_sharp_b`: intended-domain
  separation witnesses and single-edge sharpness families for the repaired bounds.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Section 4, Lemma 4.1(a),(b),
  lines 986–999).

## Formalization Notes
- In `lu.tex` lines 986–999, Lemma 4.1(a) and Lemma 4.1(b) (cited from H. Z. Chen, J. X. Li, and
  S. J. Xu, *Graphs Combin.* 41 (2025)) introduce Enomoto's parameter
  `τ'(G) = min { |S| / (c(G - S) - 1) }` in the preceding sentence, which satisfies `τ'(G) ≥ t`
  on `K_t ∨ (K_{n - t - 1} + K_1)` and `K_δ ∨ (K_{n - (k + 1)δ} + (kδ)K_1)` (`t = 1 / k`),
  whereas the lemma conclusion is written as `t`-toughness (`IsTough G t`). Deleting the join
  clique gives `τ ≤ t / 2 < t` in part (a) and `τ ≤ δ / (kδ + 1) < 1 / k = t` in part (b).
  Replacing the conclusion by `HasTauPrimeGe G t` (`τ'(G) ≥ t`) yields the exact sharp results
  proved below; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph

/-! ### 1. Algebraic and Binomial Helpers -/

section Helpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))

private lemma int_two_mul_choose_two {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two m)
  push_cast [hm] at h; exact h

private lemma real_choose_two_eq {m : ℕ} (hm : 1 ≤ m) :
    ((m.choose 2 : ℕ) : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two m)
  push_cast [hm] at h; linarith

private lemma two_le_nat_of_pos_add_one_le {t : ℝ} (ht : 0 < t) {d : ℕ} (hδ : t + 1 ≤ (d : ℝ)) :
    2 ≤ d := by
  have hd_lt : 1 < d := by exact_mod_cast (by linarith : (1 : ℝ) < (d : ℝ))
  omega

private lemma order_lower_bounds_of_reciprocal_max {k d n : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {t : ℝ}
    (ht : 1 / t = (k : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((d : ℝ) * ((d : ℝ) + 4) + 1) / t + 9 * (d : ℝ) + 6)) ≤ (n : ℝ)) :
    0 < t ∧ t * (k : ℝ) = 1 ∧
      (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
        2 * (k : ℤ) * (n : ℤ) ∧
      ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ) ∧
      (k + 1) * d + 10 ≤ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_eq : t = 1 / (k : ℝ) := by rw [← ht, one_div_one_div]
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have htk : t * (k : ℝ) = 1 :=
    one_div_mul_cancel (ne_of_gt hk_pos) ▸ congrArg (· * (k : ℝ)) ht_eq
  have hn1_cleared :
      (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ) ≤
        2 * (k : ℝ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hn)
      (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hident :
        2 * (k : ℝ) * (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5) =
          (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      rw [ht_eq]; field_simp; ring
    rwa [hident] at hmul
  have hn2_cleared :
      ((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) + 9 * (d : ℝ) + 6 ≤ 6 * (n : ℝ) := by
    have hn2_real := (le_max_right _ _).trans hn
    have hdiv : ((d : ℝ) * ((d : ℝ) + 4) + 1) / t = ((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) := by
      rw [div_eq_mul_one_div, ht]
    linarith
  have hn1_int :
      (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
        2 * (k : ℤ) * (n : ℤ) := by exact_mod_cast hn1_cleared
  have hn2_int :
      ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ) := by
    exact_mod_cast hn2_cleared
  have hn_nat : (k + 1) * d + 10 ≤ n := by
    have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hd_z : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have hle_z : ((k : ℤ) + 1) * (d : ℤ) + 10 ≤ (n : ℤ) := by nlinarith
    exact_mod_cast hle_z
  exact ⟨ht_pos, htk, hn1_int, hn2_int, hn_nat⟩

private lemma real_edge_threshold_eq_nat {k d n : ℕ} (hk : 1 ≤ k) (hkn : k * d + 2 ≤ n)
    {t : ℝ} (ht : 1 / t = (k : ℝ)) :
    ((n : ℝ) - (d : ℝ) / t - 1) * ((n : ℝ) - (d : ℝ) / t - 2) / 2 +
        ((d : ℝ) + t) * (d : ℝ) / t =
      (((n - k * d - 1).choose 2 + d * (k * d + 1) : ℕ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have ht_eq : t = 1 / (k : ℝ) := by rw [← ht, one_div_one_div]
  have hcast_m : ((n - k * d - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
  have hd_div : (d : ℝ) / t = (k : ℝ) * (d : ℝ) := by rw [div_eq_mul_one_div, ht, mul_comm]
  have hterm2 : ((d : ℝ) + t) * (d : ℝ) / t = ((d * (k * d + 1) : ℕ) : ℝ) := by
    rw [ht_eq]; push_cast; field_simp
  rw [Nat.cast_add, real_choose_two_eq (by omega), hcast_m, hd_div, hterm2]; ring

private lemma choose_contradiction_order {t n b s : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ n) (hb : 1 ≤ b) (hs_tb : s < t * b) (hsb : s + b + 1 ≤ n)
    (hm : (n - 1).choose 2 + t ≤ (n - b).choose 2 + s * b) : False := by
  have hm_z : (2 : ℤ) * (((n - 1).choose 2 : ℤ) + (t : ℤ)) ≤
      (2 : ℤ) * (((n - b).choose 2 : ℤ) + (s : ℤ) * (b : ℤ)) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hm
  have hL := int_two_mul_choose_two (by omega : 1 ≤ n - 1)
  have hR := int_two_mul_choose_two (by omega : 1 ≤ n - b)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hL; rw [Nat.cast_sub (by omega)] at hR
  have hB1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hT2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hN_bd : 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hS_tb : (s : ℤ) + 1 ≤ (t : ℤ) * (b : ℤ) := by exact_mod_cast hs_tb
  have hS_nb : (s : ℤ) + (b : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hsb
  let N : ℤ := n; let B : ℤ := b; let S : ℤ := s; let T : ℤ := t
  have hquad : (N - 1) * (N - 2) + 2 * T ≤ (N - B) * (N - B - 1) + 2 * S * B := by linarith
  by_cases hcase : 2 * B * T + B + 2 * T ≤ 2 * N
  · have hprod := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B - 1)
      (by linarith : 2 * B * T + B + 2 * T - 2 * N ≤ 0)
    nlinarith [hquad, hprod, hS_tb, hB1]
  · push Not at hcase
    have hBT : 2 * T ≤ B := by nlinarith [hcase, hN_bd, hT2]
    have hBsq : 2 * B * T ≤ B ^ 2 := by nlinarith [hBT, hT2]
    nlinarith [hquad, hcase, hBsq, hS_nb, hB1]

private lemma choose_contradiction_minDegree_ge {k d n s : ℕ} (hk : 1 ≤ k) (hds : d ≤ s)
    (hsr : (k + 1) * s + 2 ≤ n) (hkn : k * d + 2 ≤ n)
    (hn1 : (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
      2 * (k : ℤ) * (n : ℤ))
    (hm : (n - k * d - 1).choose 2 + d * (k * d + 1) + 1 ≤
      (n - k * s - 1).choose 2 + s * (k * s + 1)) : False := by
  have hm_z :
      (2 : ℤ) * (((n - k * d - 1).choose 2 : ℤ) + (d : ℤ) * ((k : ℤ) * (d : ℤ) + 1) + 1) ≤
        (2 : ℤ) * (((n - k * s - 1).choose 2 : ℤ) + (s : ℤ) * ((k : ℤ) * (s : ℤ) + 1)) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hm
  have hks_le : k * s + 2 ≤ n := by
    have : (k + 1) * s = k * s + s := by ring
    omega
  have hL := int_two_mul_choose_two (by omega : 1 ≤ n - k * d - 1)
  have hR := int_two_mul_choose_two (by omega : 1 ≤ n - k * s - 1)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at hL hR
  have hd_le_s : (d : ℤ) ≤ (s : ℤ) := by exact_mod_cast hds
  have hk_ge1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hsr_z : ((k : ℤ) + 1) * (s : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hsr
  let K : ℤ := k; let D : ℤ := d; let S : ℤ := s; let N : ℤ := n
  have hquad : (N - K * D - 1) * (N - K * D - 2) + 2 * D * (K * D + 1) + 2 ≤
      (N - K * S - 1) * (N - K * S - 2) + 2 * S * (K * S + 1) := by linarith
  set w : ℤ := S - D; set k0 : ℤ := K - 1
  set M1 : ℤ := (N - 2) - (K + 1) * S
  set M2 : ℤ := 2 * K * N - ((2 * K ^ 2 + 6 * K + 4) * D + K ^ 2 + 10 * K)
  have hw : 0 ≤ w := by linarith
  have hk0 : 0 ≤ k0 := by linarith
  have hM1 : 0 ≤ M1 := by linarith
  have hM2 : 0 ≤ M2 := by linarith
  have hK_eq : K = 1 + k0 := by ring
  have hS_eq : S = D + w := by ring
  have hident :
      2 * (K + 1) * (((N - K * S - 1) * (N - K * S - 2) + 2 * S * (K * S + 1)) -
          ((N - K * D - 1) * (N - K * D - 2) + 2 * D * (K * D + 1))) =
        -w * (2 * (K ^ 2 + 2 * K) * M1 + K * M2 + k0 ^ 3 + 11 * k0 ^ 2 + 17 * k0 + 3) := by
    simp only [M1, M2]; rw [hK_eq, hS_eq]; ring
  have hinner : 0 ≤ 2 * (K ^ 2 + 2 * K) * M1 + K * M2 + k0 ^ 3 + 11 * k0 ^ 2 + 17 * k0 + 3 := by
    rw [hK_eq]; positivity
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hinner
  have hdiff_pos : 0 < ((N - K * S - 1) * (N - K * S - 2) + 2 * S * (K * S + 1)) -
      ((N - K * D - 1) * (N - K * D - 2) + 2 * D * (K * D + 1)) := by linarith [hquad]
  linarith [mul_pos (by linarith : 0 < 2 * (K + 1)) hdiff_pos]

private lemma choose_contradiction_minDegree_lt {k d n s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hsd : s < d) (hsp : s + (d + 1 - s) * (k * s + 2) ≤ n) (hkn : k * d + 2 ≤ n)
    (hn2 : ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ))
    (hm : (n - k * d - 1).choose 2 + d * (k * d + 1) + 1 ≤
      (n - (d + 1 - s) * (k * s + 1)).choose 2 +
        s * ((k * s + 1) * (d + 1 - s)) + (k * s + 1) * (d + 1 - s).choose 2) : False := by
  set p : ℕ := d + 1 - s; set b : ℕ := k * s + 1
  have hm_z :
      (2 : ℤ) * (((n - k * d - 1).choose 2 : ℤ) + (d : ℤ) * ((k : ℤ) * (d : ℤ) + 1) + 1) ≤
        (2 : ℤ) * (((n - p * b).choose 2 : ℤ) +
          (s : ℤ) * ((b : ℤ) * (p : ℤ)) + (b : ℤ) * (p.choose 2 : ℤ)) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hm
  have hnpb_ge1 : 1 ≤ n - p * b := by
    have : p * (k * s + 2) = p * b + p := by
      rw [show k * s + 2 = b + 1 by omega, mul_add, mul_one]
    omega
  have hL := int_two_mul_choose_two (by omega : 1 ≤ n - k * d - 1)
  have hR1 := int_two_mul_choose_two hnpb_ge1
  have hR2 := int_two_mul_choose_two (by omega : 1 ≤ p)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at hL
  rw [Nat.cast_sub (by omega), Nat.cast_mul] at hR1
  have hbR2 := congrArg ((b : ℤ) * ·) hR2
  have hp_eq : (p : ℤ) = (d : ℤ) + 1 - (s : ℤ) := by dsimp only [p]; omega
  have hb_eq : (b : ℤ) = (k : ℤ) * (s : ℤ) + 1 := by dsimp only [b]; push_cast; ring
  have hs1_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
  have hsd_z : (s : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hsd
  have hK1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  let K : ℤ := k; let D : ℤ := d; let S : ℤ := s; let N : ℤ := n
  let P : ℤ := p; let B : ℤ := b
  have hquad : (N - K * D - 1) * (N - K * D - 2) + 2 * D * (K * D + 1) + 2 ≤
      (N - P * B) * (N - P * B - 1) + 2 * S * (B * P) + B * P * (P - 1) := by linarith
  set u : ℤ := S - 1; set v : ℤ := D - S
  set M : ℤ := 6 * N - ((D * (D + 4) + 1) * K + 9 * D + 6)
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hM : 0 ≤ M := by linarith
  have hS_eq : S = 1 + u := by ring
  have hD_eq : D = 1 + u + v := by ring
  have hident :
      6 * (((N - P * B) * (N - P * B - 1) + 2 * S * (B * P) + B * P * (P - 1)) -
        ((N - K * D - 1) * (N - K * D - 2) + 2 * D * (K * D + 1))) =
        -v * (2 * M * (K * u + 1) + 2 * K ^ 2 * u * ((u - v) ^ 2 + u * v) +
          K * (8 * u ^ 2 + 4 * u * v + 6 * u + 2 * v ^ 2 + 6 * v + 6) + 6 * (1 + u + v)) := by
    simp only [P, B, M]
    rw [hp_eq, hb_eq, show (d : ℤ) = 1 + u + v from hD_eq, show (s : ℤ) = 1 + u from hS_eq]; ring
  have hinner :
      0 ≤ 2 * M * (K * u + 1) + 2 * K ^ 2 * u * ((u - v) ^ 2 + u * v) +
        K * (8 * u ^ 2 + 4 * u * v + 6 * u + 2 * v ^ 2 + 6 * v + 6) + 6 * (1 + u + v) := by
    positivity
  linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hinner]

private lemma not_hasTauPrimeGe_extremalJoinClique {s a b p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p)
    {t : ℝ} (ht : (s : ℝ) < t * (b : ℝ)) :
    ¬ HasTauPrimeGe (extremalJoinClique s a b p) t := by
  let S : Finset (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := Finset.univ.image Sum.inl
  have hcomp := componentsCard_extremalJoinClique_inl (s := s) ha (b := b) hp
  have hS_card : S.card = s := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  intro hT
  have hb1 : 1 ≤ b := by
    by_contra hb0
    rw [show b = 0 by omega, Nat.cast_zero, mul_zero] at ht
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [hasTauPrimeGe_iff] at hT
  have hle := hT.2 S (by rw [hcomp]; omega)
  rw [hcomp, show (1 + b - 1 : ℕ) = b by omega, hS_card] at hle; linarith

end Helpers

/-! ### 2. Genuine-Carrier Counterexamples Refuting `IsTough` in Lemma 4.1(a) and Lemma 4.1(b) -/

section Counterexamples

/-- Infinite family of genuine `SimpleGraph` counterexamples to the `t`-toughness conclusion when
only `2 * t ^ 2 + 2 * t ≤ n` and `(n - 1).choose 2 + t - 1 < #E(G)` are assumed: for `t ≥ 2` and
`n ≥ 2 * t ^ 2 + 2 * t`, `extremalJoinClique t (n - t - 1) 1 1` (`K_t ∨ (K_{n - t - 1} + K_1)`) is
connected of order `n` and size `(n - 1).choose 2 + t > (n - 1).choose 2 + t - 1`, yet fails
`IsTough _ (t : ℝ)` because deleting `K_t` leaves `2` components with `t < 2 * t`. -/
theorem counterexample_lemma_4_1_a {t n : ℕ} (ht : 2 ≤ t) (hn : 2 * t ^ 2 + 2 * t ≤ n) :
    (extremalJoinClique t (n - t - 1) 1 1).Connected ∧
      Fintype.card (Fin t ⊕ (Fin (n - t - 1) ⊕ Σ _ : Fin 1, Fin 1)) = n ∧
      (n - 1).choose 2 + t - 1 < (extremalJoinClique t (n - t - 1) 1 1).edgeFinset.card ∧
      ¬ IsTough (extremalJoinClique t (n - t - 1) 1 1) (t : ℝ) := by
  have ht2 : 2 * t ≤ 2 * t ^ 2 := by nlinarith
  have ha : 1 ≤ n - t - 1 := by omega
  have hcard : Fintype.card (Fin t ⊕ (Fin (n - t - 1) ⊕ Σ _ : Fin 1, Fin 1)) = n := by
    rw [card_extremalJoinClique_verts]; omega
  have hedges :
      (extremalJoinClique t (n - t - 1) 1 1).edgeFinset.card = (n - 1).choose 2 + t := by
    rw [card_edgeFinset_extremalJoinClique_one, show t + (n - t - 1) = n - 1 by omega, mul_one]
  have hnot : ¬ IsTough (extremalJoinClique t (n - t - 1) 1 1) (t : ℝ) := by
    apply not_isTough_extremalJoinClique ha le_rfl le_rfl
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    push_cast; linarith
  exact ⟨connected_extremalJoinClique (by omega) (n - t - 1) 1 1, hcard,
    by rw [hedges]; omega, hnot⟩

/-- Concrete `t = 2, n = 12` counterexample (`extremalJoinClique 2 9 1 1`, i.e.
`K_2 ∨ (K_9 + K_1)`): connected of order `12` with `57 > 56 = 11.choose 2 + 2 - 1` edges, yet not
`2`-tough. -/
theorem not_lemma_4_1_a_isTough_witness :
    (extremalJoinClique 2 9 1 1).Connected ∧
      Fintype.card (Fin 2 ⊕ (Fin 9 ⊕ Σ _ : Fin 1, Fin 1)) = 12 ∧
      (extremalJoinClique 2 9 1 1).edgeFinset.card = 57 ∧
      (12 - 1).choose 2 + 2 - 1 < (extremalJoinClique 2 9 1 1).edgeFinset.card ∧
      ¬ IsTough (extremalJoinClique 2 9 1 1) 2 := by
  have hgen := counterexample_lemma_4_1_a (t := 2) (n := 12) (by decide) (by decide)
  have hedges : (extremalJoinClique 2 9 1 1).edgeFinset.card = 57 := by
    rw [card_edgeFinset_extremalJoinClique_one]; decide
  exact ⟨hgen.1, hgen.2.1, hedges, hgen.2.2.1, by simpa using hgen.2.2.2⟩

/-- Infinite family of genuine `SimpleGraph` counterexamples to the `t`-toughness conclusion under
the reciprocal-integer toughness, minimum-degree, order, and edge-count hypotheses: for `k ≥ 1`,
`d ≥ 2`, `t = 1 / (k : ℝ)`, and `n` at least the maximum of the two order bounds,
`extremalJoinClique d (n - (k + 1) * d) (k * d) 1` (`K_d ∨ (K_{n - (k + 1)d} + (kd)K_1)`) is
connected of order `n` and minimum degree `d`, satisfies both edge-count bounds strictly, yet
fails `IsTough _ t` since deleting `K_d` leaves `1 + k * d` components (`d < (1 + k * d) / k`). -/
theorem counterexample_lemma_4_1_b {k d n : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {t : ℝ}
    (ht : t = 1 / (k : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((d : ℝ) * ((d : ℝ) + 4) + 1) / t + 9 * (d : ℝ) + 6)) ≤ (n : ℝ)) :
    (extremalJoinClique d (n - (k + 1) * d) (k * d) 1).Connected ∧
      Fintype.card (Fin d ⊕ (Fin (n - (k + 1) * d) ⊕ Σ _ : Fin (k * d), Fin 1)) = n ∧
      (extremalJoinClique d (n - (k + 1) * d) (k * d) 1).minDegree = d ∧
      1 / t = (k : ℝ) ∧
      t + 1 ≤ ((extremalJoinClique d (n - (k + 1) * d) (k * d) 1).minDegree : ℝ) ∧
      (n - k * d - 1).choose 2 + d * (k * d + 1) <
        (extremalJoinClique d (n - (k + 1) * d) (k * d) 1).edgeFinset.card ∧
      ((n : ℝ) - (d : ℝ) / t - 1) * ((n : ℝ) - (d : ℝ) / t - 2) / 2 +
          ((d : ℝ) + t) * (d : ℝ) / t <
        ((extremalJoinClique d (n - (k + 1) * d) (k * d) 1).edgeFinset.card : ℝ) ∧
      ¬ IsTough (extremalJoinClique d (n - (k + 1) * d) (k * d) 1) t := by
  let G := extremalJoinClique d (n - (k + 1) * d) (k * d) 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_inv : 1 / t = (k : ℝ) := by rw [ht, one_div_one_div]
  obtain ⟨-, -, -, -, hn_nat⟩ := order_lower_bounds_of_reciprocal_max hk hd ht_inv hn
  have hmul_1 : (k + 1) * d = d + k * d := by ring
  have ha1 : 1 ≤ n - (k + 1) * d := by omega
  have hkd1 : 1 ≤ k * d := Nat.mul_pos hk (by omega)
  have hcard : Fintype.card (Fin d ⊕ (Fin (n - (k + 1) * d) ⊕ Σ _ : Fin (k * d), Fin 1)) = n := by
    rw [card_extremalJoinClique_verts]; omega
  have hmindeg : G.minDegree = d := by
    simpa [G] using minDegree_extremalJoinClique (s := d) (a := n - (k + 1) * d) (b := k * d)
      (p := 1) (by omega) hkd1 le_rfl ha1
  have hδ : t + 1 ≤ (G.minDegree : ℝ) := by
    rw [hmindeg, ht]
    have ht_le1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hedges_gt : (n - k * d - 1).choose 2 + d * (k * d + 1) < G.edgeFinset.card := by
    change _ < (extremalJoinClique d (n - (k + 1) * d) (k * d) 1).edgeFinset.card
    rw [card_edgeFinset_extremalJoinClique_one, show d + (n - (k + 1) * d) = n - k * d by omega]
    have hchoose : (n - k * d).choose 2 = (n - k * d - 1) + (n - k * d - 1).choose 2 := by
      conv_lhs => rw [show n - k * d = (n - k * d - 1) + 1 by omega]
      simpa using Nat.choose_succ_succ' (n - k * d - 1) 1
    have hmul_d : d * (k * d + 1) = d * (k * d) + d := by ring
    omega
  have hedges_real :
      ((n : ℝ) - (d : ℝ) / t - 1) * ((n : ℝ) - (d : ℝ) / t - 2) / 2 +
        ((d : ℝ) + t) * (d : ℝ) / t < (G.edgeFinset.card : ℝ) := by
    rw [real_edge_threshold_eq_nat hk (by omega) ht_inv]; exact_mod_cast hedges_gt
  have hnot : ¬ IsTough G t := by
    apply not_isTough_extremalJoinClique ha1 hkd1 le_rfl
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hdiv : (d : ℝ) < (1 / (k : ℝ)) * (1 + (k : ℝ) * (d : ℝ)) := by field_simp; linarith
    simpa [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hdiv
  exact ⟨connected_extremalJoinClique (by omega) (n - (k + 1) * d) (k * d) 1, hcard, hmindeg,
    ht_inv, hδ, hedges_gt, hedges_real, hnot⟩

/-- Concrete `k = 1, t = 1, d = 2, n = 22` counterexample (`extremalJoinClique 2 18 2 1`, i.e.
`K_2 ∨ (K_{18} + 2 K_1)`): connected of order `22` and minimum degree `2`, with `194 > 177` edges
exceeding the threshold, yet failing `1`-toughness. -/
theorem not_lemma_4_1_b_isTough_witness :
    (extremalJoinClique 2 18 2 1).Connected ∧
      Fintype.card (Fin 2 ⊕ (Fin 18 ⊕ Σ _ : Fin 2, Fin 1)) = 22 ∧
      (extremalJoinClique 2 18 2 1).minDegree = 2 ∧
      (extremalJoinClique 2 18 2 1).edgeFinset.card = 194 ∧
      (22 - 1 * 2 - 1).choose 2 + 2 * (1 * 2 + 1) <
        (extremalJoinClique 2 18 2 1).edgeFinset.card ∧
      ((22 : ℝ) - (2 : ℝ) / 1 - 1) * ((22 : ℝ) - (2 : ℝ) / 1 - 2) / 2 +
          ((2 : ℝ) + 1) * (2 : ℝ) / 1 <
        ((extremalJoinClique 2 18 2 1).edgeFinset.card : ℝ) ∧
      ¬ IsTough (extremalJoinClique 2 18 2 1) 1 := by
  have hgen := counterexample_lemma_4_1_b (k := 1) (d := 2) (n := 22) (t := 1)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hedges : (extremalJoinClique 2 18 2 1).edgeFinset.card = 194 := by
    rw [card_edgeFinset_extremalJoinClique_one]; decide
  exact ⟨hgen.1, hgen.2.1, hgen.2.2.1, hedges, hgen.2.2.2.2.2.1,
    hgen.2.2.2.2.2.2.1, hgen.2.2.2.2.2.2.2⟩

end Counterexamples

/-! ### 3. Sharp Repaired Edge-Count Theorems for Enomoto's Parameter `HasTauPrimeGe` -/

section RepairedBounds

/-- Sharp repaired edge-count bound for Enomoto's toughness parameter without minimum-degree
constraint: if `G` is a connected finite graph of order `n ≥ 2 * t ^ 2 + 2 * t` (`t ≥ 2`) with
`(n - 1).choose 2 + t - 1 < #E(G)`, then `HasTauPrimeGe G (t : ℝ)` (`τ'(G) ≥ t`). -/
theorem hasTauPrimeGe_of_card_edgeFinset_gt_choose {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ Fintype.card V)
    (hm : (Fintype.card V - 1).choose 2 + t - 1 < G.edgeFinset.card) :
    HasTauPrimeGe G (t : ℝ) := by
  classical
  by_contra hnot
  obtain ⟨S, hc, hSlt⟩ := (not_hasTauPrimeGe_iff_of_connected hG).mp hnot
  set c : ℕ := G.componentsCard (S : Set V)
  have : NeZero c := ⟨by omega⟩
  have hs_tb : S.card < t * (c - 1) := by exact_mod_cast hSlt
  obtain ⟨P, hP, -, hpos⟩ := exists_antitone_isSeparatedComplementPartition (r := c) le_rfl
  have hsb : S.card + (c - 1) + 1 ≤ Fintype.card V := by
    have hsum : c ≤ ∑ i : Fin c, (P i).card := by
      simpa [c] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpos i
    have htot := hP.card_add_sum_eq; omega
  have hedge_le :
      G.edgeFinset.card ≤ (Fintype.card V - (c - 1)).choose 2 + S.card * (c - 1) := by
    have h1 := card_edgeFinset_le_extremalJoinClique_one_of_le_componentsCard (r := c) le_rfl
    rw [card_edgeFinset_extremalJoinClique_one] at h1
    simpa [c, show S.card + (Fintype.card V - S.card - (c - 1)) = Fintype.card V - (c - 1)
      by omega] using h1
  exact choose_contradiction_order ht hn (by omega) hs_tb hsb (by omega)

/-- Sharp repaired edge-count bound for Enomoto's toughness parameter involving minimum degree
(`Nat.choose` form): if `G` is a connected finite graph of order `n` and minimum degree `δ` with
`1 / t = k` (`k ≥ 1`), `t + 1 ≤ δ`, `n` at least the maximum of the two order thresholds, and
`(n - k * δ - 1).choose 2 + δ * (k * δ + 1) < #E(G)`, then `HasTauPrimeGe G t` (`τ'(G) ≥ t`). -/
theorem hasTauPrimeGe_of_card_edgeFinset_gt_choose_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {t : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (ht : 1 / t = (k : ℝ)) (hδ : t + 1 ≤ (G.minDegree : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (G.minDegree : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / t +
        9 * (G.minDegree : ℝ) + 6)) ≤ (Fintype.card V : ℝ))
    (hm : (Fintype.card V - k * G.minDegree - 1).choose 2 +
      G.minDegree * (k * G.minDegree + 1) < G.edgeFinset.card) :
    HasTauPrimeGe G t := by
  classical
  have ht_pos : 0 < t := by
    rw [← one_div_one_div t, ht]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hd2 : 2 ≤ G.minDegree := two_le_nat_of_pos_add_one_le ht_pos hδ
  obtain ⟨-, htk, hn1_int, hn2_int, hn_nat⟩ := order_lower_bounds_of_reciprocal_max hk hd2 ht hn
  have hkd_le : k * G.minDegree + 2 ≤ Fintype.card V := by
    have : (k + 1) * G.minDegree = k * G.minDegree + G.minDegree := by ring
    omega
  by_contra hnot
  obtain ⟨S, hc, hSlt⟩ := (not_hasTauPrimeGe_iff_of_connected hG).mp hnot
  set c : ℕ := G.componentsCard (S : Set V)
  have hs1 : 1 ≤ S.card := Finset.one_le_card.mpr (nonempty_of_two_le_componentsCard hG hc)
  have hks_lt : k * S.card < c - 1 := by
    have hmul := mul_lt_mul_of_pos_left hSlt (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
    have hkt_one : (k : ℝ) * (t * ((c - 1 : ℕ) : ℝ)) = ((c - 1 : ℕ) : ℝ) := by
      rw [show (k : ℝ) * (t * ((c - 1 : ℕ) : ℝ)) = (t * (k : ℝ)) * ((c - 1 : ℕ) : ℝ) by ring,
        htk, one_mul]
    rw [hkt_one] at hmul; exact_mod_cast hmul
  set r : ℕ := k * S.card + 2
  have hr_le : r ≤ c := by omega
  have : NeZero r := ⟨by omega⟩
  by_cases hds : G.minDegree ≤ S.card
  · obtain ⟨P, hP, -, hpos⟩ := exists_antitone_isSeparatedComplementPartition hr_le
    have hsr_le : (k + 1) * S.card + 2 ≤ Fintype.card V := by
      have hsum : r ≤ ∑ i : Fin r, (P i).card := by
        simpa [r] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpos i
      have htot := hP.card_add_sum_eq
      have hmul : (k + 1) * S.card + 2 = S.card + (k * S.card + 2) := by ring
      omega
    have hedge_le :
        G.edgeFinset.card ≤
          (Fintype.card V - k * S.card - 1).choose 2 + S.card * (k * S.card + 1) := by
      have h1 := card_edgeFinset_le_extremalJoinClique_one_of_le_componentsCard hr_le
      rw [card_edgeFinset_extremalJoinClique_one, show r - 1 = k * S.card + 1 by omega] at h1
      have hsub2 : S.card + (Fintype.card V - S.card - (k * S.card + 1)) =
          Fintype.card V - k * S.card - 1 := by
        have : (k + 1) * S.card = S.card + k * S.card := by ring
        omega
      simpa [hsub2] using h1
    exact choose_contradiction_minDegree_ge hk hds hsr_le hkd_le hn1_int (by omega)
  · push Not at hds
    have : Nonempty V := ⟨(nonempty_of_two_le_componentsCard hG hc).choose⟩
    let p : ℕ := G.minDegree + 1 - S.card
    let b : ℕ := k * S.card + 1
    have hdeg : ∀ v : V, v ∉ S → G.minDegree ≤ G.degree v := fun v _ ↦ G.minDegree_le_degree v
    have hsp_le : S.card + p * r ≤ Fintype.card V :=
      add_mul_le_card_of_le_componentsCard hr_le hdeg
    have hedge_le :
        G.edgeFinset.card ≤
          (Fintype.card V - p * b).choose 2 + S.card * (b * p) + b * p.choose 2 := by
      have hdeg_p : ∀ v : V, v ∉ S → S.card + p - 1 ≤ G.degree v := fun v hv ↦ by
        rw [show S.card + p - 1 = G.minDegree by omega]; exact hdeg v hv
      have h1 :=
        card_edgeFinset_le_extremalJoinClique_of_le_componentsCard hr_le (by omega) hdeg_p
      rw [card_edgeFinset_extremalJoinClique_eq_add_choose, show r - 1 = b by omega] at h1
      have hpb_le : S.card + p * b ≤ Fintype.card V := by
        have : p * r = p * b + p := by rw [show r = b + 1 by omega, mul_add, mul_one]
        omega
      simpa [show S.card + (Fintype.card V - S.card - p * b) = Fintype.card V - p * b by omega]
        using h1
    exact choose_contradiction_minDegree_lt hk hs1 hds hsp_le hkd_le hn2_int
      (Nat.succ_le_of_lt (hm.trans_le hedge_le))

/-- Sharp repaired edge-count bound for Enomoto's toughness parameter involving minimum degree
(real-binomial form): if `G` is a connected finite graph of order `n` and minimum degree `δ` with
`∃ k ≥ 1, 1 / t = k`, `t + 1 ≤ δ`, `n` at least the maximum of the two order thresholds, and
`(n - δ / t - 1) * (n - δ / t - 2) / 2 + (δ + t) * δ / t < #E(G)`, then `HasTauPrimeGe G t`. -/
theorem hasTauPrimeGe_of_card_edgeFinset_gt_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {t : ℝ}
    (ht : ∃ k : ℕ, 1 ≤ k ∧ 1 / t = (k : ℝ)) (hδ : t + 1 ≤ (G.minDegree : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (G.minDegree : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / t +
        9 * (G.minDegree : ℝ) + 6)) ≤ (Fintype.card V : ℝ))
    (hm : ((Fintype.card V : ℝ) - (G.minDegree : ℝ) / t - 1) *
        ((Fintype.card V : ℝ) - (G.minDegree : ℝ) / t - 2) / 2 +
        ((G.minDegree : ℝ) + t) * (G.minDegree : ℝ) / t < (G.edgeFinset.card : ℝ)) :
    HasTauPrimeGe G t := by
  obtain ⟨k, hk, hkt⟩ := ht
  have ht_pos : 0 < t := by
    rw [← one_div_one_div t, hkt]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hd2 : 2 ≤ G.minDegree := two_le_nat_of_pos_add_one_le ht_pos hδ
  obtain ⟨-, -, -, -, hn_nat⟩ := order_lower_bounds_of_reciprocal_max hk hd2 hkt hn
  have hkd_le : k * G.minDegree + 2 ≤ Fintype.card V := by
    have : (k + 1) * G.minDegree = k * G.minDegree + G.minDegree := by ring
    omega
  rw [real_edge_threshold_eq_nat hk hkd_le hkt] at hm
  exact hasTauPrimeGe_of_card_edgeFinset_gt_choose_minDegree hG hk hkt hδ hn
    (by exact_mod_cast hm)

end RepairedBounds

/-! ### 4. Sharpness of the Repaired Bounds and Strict Separation `HasTauPrimeGe` vs. `IsTough` -/

section SharpnessAndSeparation

/-- The graph `extremalJoinClique 2 9 1 1` satisfies `HasTauPrimeGe _ 2` while failing
`IsTough _ 2`, witnessing non-vacuity and strict separation of the two toughness notions. -/
theorem hasTauPrimeGe_and_not_isTough_witness_a :
    HasTauPrimeGe (extremalJoinClique 2 9 1 1) 2 ∧ ¬ IsTough (extremalJoinClique 2 9 1 1) 2 := by
  obtain ⟨hconn, hcard, -, hm, hnot⟩ := not_lemma_4_1_a_isTough_witness
  refine ⟨?_, hnot⟩
  simpa using hasTauPrimeGe_of_card_edgeFinset_gt_choose hconn (t := 2) (by decide)
    (by rw [hcard]; decide) (by rwa [hcard])

/-- The graph `extremalJoinClique 2 18 2 1` satisfies `HasTauPrimeGe _ 1` while failing
`IsTough _ 1`, witnessing intended-domain non-vacuity of the minimum-degree repaired theorem. -/
theorem hasTauPrimeGe_and_not_isTough_witness_b :
    HasTauPrimeGe (extremalJoinClique 2 18 2 1) 1 ∧
      ¬ IsTough (extremalJoinClique 2 18 2 1) 1 := by
  obtain ⟨hconn, hcard, hdeg, -, -, hm_real, hnot⟩ := not_lemma_4_1_b_isTough_witness
  exact ⟨hasTauPrimeGe_of_card_edgeFinset_gt_minDegree hconn ⟨1, le_rfl, by norm_num⟩
    (by rw [hdeg]; norm_num) (by rw [hcard, hdeg]; norm_num) (by rwa [hcard, hdeg]), hnot⟩

/-- Sharpness of `hasTauPrimeGe_of_card_edgeFinset_gt_choose`: `extremalJoinClique (t - 1) (n - t)
1 1` (`t ≥ 2`, `n ≥ 2 * t ^ 2 + 2 * t`) attains `#E(G) = (n - 1).choose 2 + t - 1` and fails
`HasTauPrimeGe _ (t : ℝ)`. -/
theorem not_hasTauPrimeGe_extremalJoinClique_sharp_a {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ n) :
    (extremalJoinClique (t - 1) (n - t) 1 1).Connected ∧
      Fintype.card (Fin (t - 1) ⊕ (Fin (n - t) ⊕ Σ _ : Fin 1, Fin 1)) = n ∧
      (extremalJoinClique (t - 1) (n - t) 1 1).edgeFinset.card = (n - 1).choose 2 + t - 1 ∧
      ¬ HasTauPrimeGe (extremalJoinClique (t - 1) (n - t) 1 1) (t : ℝ) := by
  have ht2 : 2 * t ≤ 2 * t ^ 2 := by nlinarith
  refine ⟨connected_extremalJoinClique (by omega) (n - t) 1 1,
    by rw [card_extremalJoinClique_verts]; omega,
    by rw [card_edgeFinset_extremalJoinClique_one, show t - 1 + (n - t) = n - 1 by omega,
         mul_one]; omega, ?_⟩
  apply not_hasTauPrimeGe_extremalJoinClique (by omega) le_rfl
  simpa using (by exact_mod_cast (by omega : t - 1 < t) : ((t - 1 : ℕ) : ℝ) < t)

/-- Sharpness of `hasTauPrimeGe_of_card_edgeFinset_gt_choose_minDegree`:
`extremalJoinClique d (n - (k + 1) * d - 1) (k * d + 1) 1` (`k ≥ 1`, `d ≥ 2`, `t = 1 / k`) has
order `n`, minimum degree `d`, and `#E(G) = (n - k * d - 1).choose 2 + d * (k * d + 1)`, while
failing `HasTauPrimeGe _ t`. -/
theorem not_hasTauPrimeGe_extremalJoinClique_sharp_b {k d n : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {t : ℝ} (ht : t = 1 / (k : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((d : ℝ) * ((d : ℝ) + 4) + 1) / t + 9 * (d : ℝ) + 6)) ≤ (n : ℝ)) :
    (extremalJoinClique d (n - (k + 1) * d - 1) (k * d + 1) 1).Connected ∧
      Fintype.card (Fin d ⊕ (Fin (n - (k + 1) * d - 1) ⊕ Σ _ : Fin (k * d + 1), Fin 1)) = n ∧
      (extremalJoinClique d (n - (k + 1) * d - 1) (k * d + 1) 1).minDegree = d ∧
      (extremalJoinClique d (n - (k + 1) * d - 1) (k * d + 1) 1).edgeFinset.card =
        (n - k * d - 1).choose 2 + d * (k * d + 1) ∧
      ¬ HasTauPrimeGe (extremalJoinClique d (n - (k + 1) * d - 1) (k * d + 1) 1) t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_inv : 1 / t = (k : ℝ) := by rw [ht, one_div_one_div]
  obtain ⟨-, -, -, -, hn_nat⟩ := order_lower_bounds_of_reciprocal_max hk hd ht_inv hn
  have hmul_1 : (k + 1) * d = d + k * d := by ring
  have ha1 : 1 ≤ n - (k + 1) * d - 1 := by omega
  refine ⟨connected_extremalJoinClique (by omega) (n - (k + 1) * d - 1) (k * d + 1) 1,
    by rw [card_extremalJoinClique_verts]; omega,
    by simpa using minDegree_extremalJoinClique (s := d) (a := n - (k + 1) * d - 1)
         (b := k * d + 1) (p := 1) (by omega) (by omega) le_rfl ha1,
    by rw [card_edgeFinset_extremalJoinClique_one,
         show d + (n - (k + 1) * d - 1) = n - k * d - 1 by omega], ?_⟩
  apply not_hasTauPrimeGe_extremalJoinClique ha1 le_rfl
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hlt : (d : ℝ) < (1 / (k : ℝ)) * ((k * d + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; linarith
  simpa [ht] using hlt

end SharpnessAndSeparation

end Papers.arxiv_2504_07501
