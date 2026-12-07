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

public import Papers.arxiv_2504_07501.CliqueJoinShift
public import Papers.arxiv_2504_07501.ErrataCounterexamples
public import Papers.arxiv_2504_07501.SpectralLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Based Distance Signless Laplacian Spectral Bounds for Toughness (`arXiv:2504.07501`)

Proves the order-based distance signless Laplacian spectral radius criteria for graph toughness in
Section 4 of `arXiv:2504.07501v2`, establishing both the direct Wiener/edge-count deductions for
Enomoto's toughness parameter `HasTauPrimeGe` and the full unconditional `t`-toughness theorems
(`IsTough`) as stated, together with non-complete intended-domain witnesses, all under standard
Lean axioms.

## Main declarations
- `Papers.arxiv_2504_07501.hasTauPrimeGe_of_distSignlessLapSpectralRadius_lt_order`,
  `Papers.arxiv_2504_07501.hasTauPrimeGe_of_distSignlessLapSpectralRadius_lt_minDegree`:
  direct Wiener/edge-count deductions of `HasTauPrimeGe` from the spectral radius hypotheses.
- `Papers.arxiv_2504_07501.isTough_of_distSignlessLapSpectralRadius_lt_order`: unconditional
  order-based distance signless Laplacian spectral criterion for `IsTough G (t : ℝ)`.
- `Papers.arxiv_2504_07501.isTough_of_distSignlessLapSpectralRadius_lt_minDegree`: unconditional
  order-and-minimum-degree distance signless Laplacian spectral criterion for `IsTough G t`.
- `Papers.arxiv_2504_07501.isTough_of_distSignlessLapSpectralRadius_lt_order_witness`,
  `Papers.arxiv_2504_07501.isTough_of_distSignlessLapSpectralRadius_lt_minDegree_witness`:
  non-complete connected graph witnesses satisfying all hypotheses of the two spectral theorems.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Theorem 1.3(a),(b), lines
  156–167, and Section 4 proofs, lines 1005–1038).

## Formalization Notes
- In Section 4 (`lu.tex` lines 1005–1038), the proofs of Theorem 1.3(a) and Theorem 1.3(b) deduce
  the edge-count inequalities via `η₁(G) ≥ 4 W(G) / n ≥ 4(n - 1) - 4m / n` and invoke
  Lemma 4.1(a),(b); as documented in `README.md#formalization-notes`, Lemma 4.1(a),(b)
  establish `τ'(G) ≥ t` (`HasTauPrimeGe G t`) rather than `t`-toughness (`IsTough G t`).
  Nevertheless, both Theorem 1.3(a) and Theorem 1.3(b) hold unconditionally as stated for true
  `t`-toughness (`IsTough G t`): on the boundary extremal clique-join families where the edge
  lower bound falls short, non-transmission-regularity produces a strict Perron–Frobenius spectral
  gap above `4 W / n`, verified via the equitable quotient characteristic polynomials. Both the
  Section 4 `HasTauPrimeGe` deductions and the unconditional `IsTough` theorems are proved below.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph

/-! ### 1. Direct Wiener-to-Edge Deductions for Enomoto's Parameter `HasTauPrimeGe` -/

section TauPrimeCorollaries

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))

private lemma nat_cast_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]

private lemma real_two_mul_choose_two {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_nat m)
  rw [Nat.cast_mul, Nat.cast_ofNat, nat_cast_mul_pred hm] at h
  exact h

private lemma minDegree_spectral_threshold_eq {n : ℝ} (hn : n ≠ 0) {t : ℝ} (ht : t ≠ 0) (d : ℝ) :
    2 * n + 4 * d / t + 2 - 2 * (d + t) * (2 * d * t + d + 2 * t) / (n * t ^ 2) =
      4 * (n - 1) - 4 * ((n - d / t - 1) * (n - d / t - 2) / 2 + (d + t) * d / t) / n := by
  field_simp; ring

/-- Direct Wiener-and-size deduction for Enomoto's toughness parameter without minimum-degree
constraint: if `G` is a connected finite graph of order `n ≥ 2 * t ^ 2 + 2 * t` (`t ≥ 2`) with
`η₁(G) < (2 * n ^ 2 + 2 * n - 4 * t) / n`, then `HasTauPrimeGe G (t : ℝ)`. -/
theorem hasTauPrimeGe_of_distSignlessLapSpectralRadius_lt_order {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ Fintype.card V)
    (hη : G.distSignlessLapSpectralRadius <
      (2 * (Fintype.card V : ℝ) ^ 2 + 2 * (Fintype.card V : ℝ) - 4 * (t : ℝ)) /
        (Fintype.card V : ℝ)) :
    HasTauPrimeGe G (t : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  have hn12 : 12 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt := (four_mul_sub_four_mul_card_edgeFinset_div_le_distSignlessLapSpectralRadius hG
    ).trans_lt hη
  have hmul : 4 * (n : ℝ) * ((n : ℝ) - 1) - 4 * (G.edgeFinset.card : ℝ) <
      2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ) := by
    have h1 : (4 * ((n : ℝ) - 1) - 4 * (G.edgeFinset.card : ℝ) / (n : ℝ)) * (n : ℝ) <
        ((2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ)) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hlt hn_pos
    rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at h1
    linarith
  have hchoose := real_two_mul_choose_two (by omega : 1 ≤ n - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hchoose
  have hedge_real : (((n - 1).choose 2 + t - 1 : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ (n - 1).choose 2 + t), Nat.cast_add, Nat.cast_one]
    linarith
  exact hasTauPrimeGe_of_card_edgeFinset_gt_choose hG ht hn (by exact_mod_cast hedge_real)

/-- Direct Wiener-and-size deduction for Enomoto's toughness parameter involving minimum degree:
under the reciprocal-integer toughness, minimum-degree, order, and distance signless Laplacian
spectral radius hypotheses, `HasTauPrimeGe G t` holds. -/
theorem hasTauPrimeGe_of_distSignlessLapSpectralRadius_lt_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {t : ℝ}
    (ht : ∃ k : ℕ, 1 ≤ k ∧ 1 / t = (k : ℝ)) (hδ : t + 1 ≤ (G.minDegree : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (G.minDegree : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / t +
        9 * (G.minDegree : ℝ) + 6)) ≤ (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius <
      2 * (Fintype.card V : ℝ) + 4 * (G.minDegree : ℝ) / t + 2 -
        2 * ((G.minDegree : ℝ) + t) *
          (2 * (G.minDegree : ℝ) * t + (G.minDegree : ℝ) + 2 * t) /
          ((Fintype.card V : ℝ) * t ^ 2)) :
    HasTauPrimeGe G t := by
  obtain ⟨k, hk, hkt⟩ := ht
  have ht_pos : 0 < t := by
    rw [← one_div_one_div t, hkt]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hne : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := (four_mul_sub_four_mul_card_edgeFinset_div_le_distSignlessLapSpectralRadius hG
    ).trans_lt hη
  rw [minDegree_spectral_threshold_eq hn_pos.ne' ht_pos.ne' (G.minDegree : ℝ)] at hlt
  have hdiv : 4 * (((Fintype.card V : ℝ) - (G.minDegree : ℝ) / t - 1) *
        ((Fintype.card V : ℝ) - (G.minDegree : ℝ) / t - 2) / 2 +
        ((G.minDegree : ℝ) + t) * (G.minDegree : ℝ) / t) / (Fintype.card V : ℝ) <
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by linarith
  have hm_mul := (div_lt_div_iff_of_pos_right hn_pos).mp hdiv
  exact hasTauPrimeGe_of_card_edgeFinset_gt_minDegree hG ⟨k, hk, hkt⟩ hδ hn (by linarith)

end TauPrimeCorollaries

/-! ### 2. Shared Equitable-Quotient Numerator Helper and Unconditional Order Criterion -/

section OrderCriterion

private def charpolyScaledNum (s a b p n Y : ℝ) : ℝ :=
  (Y - n * (n + s - 2)) *
      ((Y - n * (2 * n - s - 2)) * (Y - n * (2 * n - s + 2 * (b - 1) * p - 2)) -
        4 * a * b * p * n ^ 2) -
    a * n ^ 2 * (s * (Y - n * (2 * n - s + 2 * (b - 1) * p - 2)) + 2 * b * p * s * n) -
    b * p * n ^ 2 * (2 * a * s * n + s * (Y - n * (2 * n - s - 2)))

private lemma lt_extremalJoinClique_of_charpolyScaledNum_neg {s a b p n : ℕ} {Y : ℝ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) (hsum : s + a + b * p = n)
    (hneg : charpolyScaledNum (s : ℝ) (a : ℝ) (b : ℝ) (p : ℝ) (n : ℝ) Y < 0) :
    Y / (n : ℝ) < (extremalJoinClique s a b p).distSignlessLapSpectralRadius := by
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := ⟨.inl ⟨0, hs⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_r : (s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have heval : (n : ℝ) ^ 3 * ((extremalQuotientMatrix s a b p).charpoly).eval (Y / (n : ℝ)) =
      charpolyScaledNum (s : ℝ) (a : ℝ) (b : ℝ) (p : ℝ) (n : ℝ) Y := by
    rw [eval_charpoly_extremalQuotientMatrix]; dsimp only [charpolyScaledNum]
    rw [hn_r]; field_simp [hn_pos.ne']
  have heval_neg : ((extremalQuotientMatrix s a b p).charpoly).eval (Y / (n : ℝ)) < 0 :=
    neg_of_mul_neg_right (heval.symm ▸ hneg) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
  exact lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_extremalBlockMap hs ha hb hp)
    (isEquitablePartition_extremalJoinClique hs) heval_neg

private lemma diam_le_two_extremalJoinClique_aux {s : ℕ} (hs : 1 ≤ s) (a b p : ℕ)
    (u v : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) :
    (extremalJoinClique s a b p).dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [dist_extremalJoinClique hs a b p huv]; split_ifs <;> omega

private lemma wiener_lower_bound_extremalJoinClique_one {s a b n t : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hsum : s + a + b = n)
    (hcase : b ^ 2 + b + 2 * b * s + 2 * n ≤ 2 * b * n + 2 * t) :
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) ≤
      (extremalJoinClique s a b 1).distSignlessLapSpectralRadius := by
  let H := extremalJoinClique s a b 1
  have hconn := connected_extremalJoinClique hs a b 1
  have hcard : Fintype.card (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin 1)) = n := by
    rw [card_extremalJoinClique_verts]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hW_add := wienerIndex_add_card_edgeFinset_of_dist_le_two hconn
    (diam_le_two_extremalJoinClique_aux hs a b 1)
  rw [hcard, card_edgeFinset_extremalJoinClique_one, show s + a = n - b by omega] at hW_add
  have hW_real : (H.wienerIndex : ℝ) + ((n - b).choose 2 : ℝ) + (s : ℝ) * (b : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) hW_add
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, nat_cast_mul_pred (by omega)] at hc; linarith
  have hch := real_two_mul_choose_two (by omega : 1 ≤ n - b)
  rw [Nat.cast_sub (by omega : b ≤ n)] at hch
  have hcase_r : (b : ℝ) ^ 2 + (b : ℝ) + 2 * (b : ℝ) * (s : ℝ) + 2 * (n : ℝ) ≤
      2 * (b : ℝ) * (n : ℝ) + 2 * (t : ℝ) := by exact_mod_cast hcase
  have hdiv : (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) ≤
      4 * (H.wienerIndex : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hspec := four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hconn
  rw [hcard] at hspec
  exact hdiv.trans hspec

private lemma order_subcase_b_eq_one {s n t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ 2 * t - 1)
    (ht : 2 ≤ t) (hn : 2 * t ^ 2 + 2 * t ≤ n) (hs_nb : s + 2 ≤ n) :
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) <
      (extremalJoinClique s (n - s - 1) 1 1).distSignlessLapSpectralRadius := by
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg hs1 (by omega) le_rfl le_rfl (by omega) ?_
  have ha_r : ((n - s - 1 : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hfact : charpolyScaledNum (s : ℝ) ((n - s - 1 : ℕ) : ℝ) (1 : ℕ) (1 : ℕ) (n : ℝ)
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) =
      -4 * ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 * (t : ℝ)) *
        ((n : ℝ) ^ 3 - (2 * (s : ℝ) + 5) * (n : ℝ) ^ 2 +
          ((s : ℝ) + 8) * (t : ℝ) * (n : ℝ) - 4 * (t : ℝ) ^ 2) := by
    dsimp only [charpolyScaledNum]; rw [ha_r, Nat.cast_one]; ring
  set t0 : ℝ := (t : ℝ) - 2
  set u : ℝ := (n : ℝ) - (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ))
  have ht0 : 0 ≤ t0 := sub_nonneg.mpr (by exact_mod_cast ht)
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hn)
  have hs_le_r : (s : ℝ) ≤ 2 * (t : ℝ) - 1 := by
    have hc : (s : ℝ) ≤ ((2 * t - 1 : ℕ) : ℝ) := by exact_mod_cast hst
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : t ≤ n)
  have hn_ge12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 12 ≤ n)
  have hfac1 : 0 < (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 * (t : ℝ) := by nlinarith
  have hcoeff_s : 0 ≤ (2 * (n : ℝ) ^ 2 - (t : ℝ) * (n : ℝ)) * (2 * (t : ℝ) - 1 - (s : ℝ)) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hlow_s : (n : ℝ) ^ 3 - (4 * (t : ℝ) + 3) * (n : ℝ) ^ 2 +
        (2 * (t : ℝ) + 7) * (t : ℝ) * (n : ℝ) - 4 * (t : ℝ) ^ 2 =
      u ^ 3 + u ^ 2 * (6 * t0 ^ 2 + 26 * t0 + 25) +
        u * (12 * t0 ^ 4 + 104 * t0 ^ 3 + 322 * t0 ^ 2 + 419 * t0 + 190) +
        (8 * t0 ^ 6 + 104 * t0 ^ 5 + 544 * t0 ^ 4 + 1458 * t0 ^ 3 + 2090 * t0 ^ 2 +
          1488 * t0 + 392) := by
    rw [show (n : ℝ) = 2 * (t0 + 2) ^ 2 + 2 * (t0 + 2) + u by dsimp only [t0, u]; ring,
      show (t : ℝ) = t0 + 2 by dsimp only [t0]; ring]; ring
  have hpos_low : 0 < (n : ℝ) ^ 3 - (4 * (t : ℝ) + 3) * (n : ℝ) ^ 2 +
      (2 * (t : ℝ) + 7) * (t : ℝ) * (n : ℝ) - 4 * (t : ℝ) ^ 2 := by rw [hlow_s]; positivity
  rw [hfact]; nlinarith

private lemma order_narrow_b_ge_two {s b n t : ℕ} (ht : 2 ≤ t) (hn : 2 * t ^ 2 + 2 * t ≤ n)
    (hb2 : 2 ≤ b) (hs_tb : s + 1 ≤ t * (b + 1)) (hs_nb : s + b + 1 ≤ n)
    (hgt : 2 * b * n + 2 * t < b ^ 2 + b + 2 * b * s + 2 * n) :
    b = 2 * t - 1 ∨ b = 2 * t := by
  have hgt_z : 2 * (b : ℤ) * (n : ℤ) + 2 * (t : ℤ) <
      (b : ℤ) ^ 2 + (b : ℤ) + 2 * (b : ℤ) * (s : ℤ) + 2 * (n : ℤ) := by exact_mod_cast hgt
  have hA : (b : ℤ) ^ 2 + (b : ℤ) + 2 * (t : ℤ) < 2 * (n : ℤ) := by
    have hs_z : (s : ℤ) ≤ (n : ℤ) - (b : ℤ) - 1 := by omega
    nlinarith [show (0 : ℤ) ≤ 2 * (b : ℤ) by omega]
  have hB : 2 * ((b : ℤ) - 1) * (n : ℤ) <
      (2 * (t : ℤ) + 1) * (b : ℤ) ^ 2 + (2 * (t : ℤ) - 1) * (b : ℤ) - 2 * (t : ℤ) := by
    have hs_z : (s : ℤ) + 1 ≤ (t : ℤ) * ((b : ℤ) + 1) := by exact_mod_cast hs_tb
    nlinarith [show (0 : ℤ) ≤ 2 * (b : ℤ) by omega]
  have hb_le : b ≤ 2 * t := by
    have hmulA := mul_lt_mul_of_pos_left hA (by omega : (0 : ℤ) < (b : ℤ) - 1)
    have hcub : (b : ℤ) ^ 2 * ((b : ℤ) - (2 * (t : ℤ) + 1)) < 0 := by linarith
    have : (b : ℤ) < 2 * (t : ℤ) + 1 := by nlinarith [show (0 : ℤ) < (b : ℤ) ^ 2 by positivity]
    omega
  have hb_ge : 2 * t - 1 ≤ b := by
    by_contra hlt_b
    have hb_upper : (b : ℤ) ≤ 2 * (t : ℤ) - 2 := by omega
    have hb_lower : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
    have ht_z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hn_z : 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hquad_b : 0 ≤ (2 * (t : ℤ) + 1) * ((b : ℤ) - 2) * (2 * (t : ℤ) - 2 - (b : ℤ)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  omega

private lemma order_subcase_b_two_t_sub_one {s b n t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ n) (hb : b = 2 * t - 1) (hs_tb : s + 1 ≤ t * (b + 1))
    (hgt : 2 * b * n + 2 * t < b ^ 2 + b + 2 * b * s + 2 * n) :
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) <
      (extremalJoinClique s (n - s - b) b 1).distSignlessLapSpectralRadius := by
  have hs_max : s + 1 ≤ 2 * t ^ 2 := by
    have : b + 1 = 2 * t := by omega
    rwa [this, show t * (2 * t) = 2 * t ^ 2 by ring] at hs_tb
  have hgt_z : 2 * (b : ℤ) * (n : ℤ) + 2 * (t : ℤ) <
      (b : ℤ) ^ 2 + (b : ℤ) + 2 * (b : ℤ) * (s : ℤ) + 2 * (n : ℤ) := by exact_mod_cast hgt
  have hb_z : (b : ℤ) = 2 * (t : ℤ) - 1 := by omega
  have ht_z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hs_z : (s : ℤ) + 1 ≤ 2 * (t : ℤ) ^ 2 := by exact_mod_cast hs_max
  have hn_eq : n = 2 * t ^ 2 + 2 * t := by
    have hn_z : 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hlt_n : (4 * (t : ℤ) - 4) * ((n : ℤ) - (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ))) < 2 := by
      rw [hb_z] at hgt_z; nlinarith
    have hn_le : n ≤ 2 * t ^ 2 + 2 * t := by
      exact_mod_cast (by nlinarith : (n : ℤ) ≤ 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ))
    omega
  have hs_eq : s = 2 * t ^ 2 - 1 := by
    have hn_z : (n : ℤ) = 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) := by exact_mod_cast hn_eq
    rw [hb_z, hn_z] at hgt_z
    have hs_ge : 2 * t ^ 2 ≤ s + 1 := by
      exact_mod_cast (by nlinarith : 2 * (t : ℤ) ^ 2 ≤ (s : ℤ) + 1)
    omega
  have ha_eq : n - s - b = 2 := by omega
  have hs1 : 1 ≤ s := by
    have : 8 ≤ 2 * t ^ 2 := by nlinarith
    omega
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg hs1 (by omega) (by omega)
    le_rfl (by omega) ?_
  set t0 : ℝ := (t : ℝ) - 2
  have ht0 : 0 ≤ t0 := sub_nonneg.mpr (by exact_mod_cast ht)
  have hpoly : -charpolyScaledNum (s : ℝ) ((n - s - b : ℕ) : ℝ) (b : ℝ) (1 : ℕ) (n : ℝ)
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) =
      256 * t0 ^ 9 + 4928 * t0 ^ 8 + 42560 * t0 ^ 7 + 215968 * t0 ^ 6 + 706848 * t0 ^ 5 +
        1538752 * t0 ^ 4 + 2211776 * t0 ^ 3 + 2005120 * t0 ^ 2 + 1026816 * t0 + 221696 := by
    dsimp only [charpolyScaledNum]
    rw [ha_eq, hs_eq, hb, hn_eq, Nat.cast_sub (by nlinarith), Nat.cast_sub (by omega)]
    push_cast
    rw [show (t : ℝ) = t0 + 2 by dsimp only [t0]; ring]; ring
  linarith [show 0 < -charpolyScaledNum (s : ℝ) ((n - s - b : ℕ) : ℝ) (b : ℝ) (1 : ℕ) (n : ℝ)
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) by rw [hpoly]; positivity]

private lemma order_subcase_b_two_t_split {s b n t : ℕ} (hs1 : 1 ≤ s) (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ n) (hb : b = 2 * t) (ha1 : n - s - b = 1)
    (hs_tb : s + 1 ≤ t * (b + 1)) :
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) <
      (extremalJoinClique s (n - s - b) b 1).distSignlessLapSpectralRadius := by
  rw [ha1]
  have : Nonempty (Fin s ⊕ (Fin 1 ⊕ Σ _ : Fin b, Fin 1)) := ⟨.inl ⟨0, hs1⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_max : n ≤ 2 * t ^ 2 + 3 * t := by
    have : t * (b + 1) = 2 * t ^ 2 + t := by rw [hb]; ring
    omega
  let bd : ℝ := (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ)
  have hs_r : (s : ℝ) = (n : ℝ) - 2 * (t : ℝ) - 1 := by
    have hc := congrArg (Nat.cast (R := ℝ)) (by omega : s + 2 * t + 1 = n)
    push_cast at hc; linarith
  have heval : (n : ℝ) ^ 2 * ((splitQuotientMatrix s (b + 1)).charpoly).eval bd =
      2 * ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 4 * (t : ℝ) ^ 2 - 12 * (t : ℝ) + 8) +
        8 * (t : ℝ) ^ 2 * (n : ℝ) - 16 * (n : ℝ) * (t : ℝ) + 8 * (t : ℝ) ^ 2) := by
    dsimp only [bd]; rw [eval_charpoly_splitQuotientMatrix, hs_r, hb]; push_cast
    field_simp [hn_pos.ne']; ring
  set t0 : ℝ := (t : ℝ) - 2
  have ht0 : 0 ≤ t0 := sub_nonneg.mpr (by exact_mod_cast ht)
  have hn_lo : 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_hi : (n : ℝ) ≤ 2 * (t : ℝ) ^ 2 + 3 * (t : ℝ) := by exact_mod_cast hn_max
  have ht_r : (t : ℝ) = t0 + 2 := by dsimp only [t0]; ring
  have hfactor_le : (n : ℝ) ^ 2 * (2 * (n : ℝ) - 4 * (t : ℝ) ^ 2 - 12 * (t : ℝ) + 8) ≤
      (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) ^ 2 * (-6 * (t : ℝ) + 8) := by
    have hneg_c : -6 * (t : ℝ) + 8 ≤ 0 := by rw [ht_r]; linarith
    have hsq_ge : (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans
      (mul_le_mul_of_nonpos_right hsq_ge hneg_c)
  have hub_ident : 2 * ((2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) ^ 2 * (-6 * (t : ℝ) + 8) +
        8 * (t : ℝ) ^ 2 * (2 * (t : ℝ) ^ 2 + 3 * (t : ℝ)) -
        16 * (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) * (t : ℝ) + 8 * (t : ℝ) ^ 2) =
      -(48 * t0 ^ 5 + 480 * t0 ^ 4 + 1856 * t0 ^ 3 + 3440 * t0 ^ 2 + 3008 * t0 + 960) := by
    rw [ht_r]; ring
  have hprod_neg : (n : ℝ) ^ 2 * ((splitQuotientMatrix s (b + 1)).charpoly).eval bd < 0 := by
    rw [heval]
    have h1 := mul_le_mul_of_nonneg_left hn_hi (by positivity : (0 : ℝ) ≤ 8 * (t : ℝ) ^ 2)
    have h2 : 16 * (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) * (t : ℝ) ≤ 16 * (n : ℝ) * (t : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
    have hpos : 0 < 48 * t0 ^ 5 + 480 * t0 ^ 4 + 1856 * t0 ^ 3 + 3440 * t0 ^ 2 +
        3008 * t0 + 960 := by positivity
    linarith
  exact lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_splitBlockMap hs1 le_rfl)
    (isEquitablePartition_extremalJoinClique_one_one hs1)
    (neg_of_mul_neg_right hprod_neg (sq_nonneg _))

private lemma order_subcase_b_two_t_ge_two {s b n t : ℕ} (hs1 : 1 ≤ s) (ht : 2 ≤ t)
    (hb : b = 2 * t) (ha2 : 2 ≤ n - s - b) (hs_tb : s + 1 ≤ t * (b + 1))
    (hgt : 2 * b * n + 2 * t < b ^ 2 + b + 2 * b * s + 2 * n) :
    (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) <
      (extremalJoinClique s (n - s - b) b 1).distSignlessLapSpectralRadius := by
  have hn_gt : 2 * t ^ 2 + 3 * t ≤ n := by
    have hgt_z : 2 * (b : ℤ) * (n : ℤ) + 2 * (t : ℤ) <
        (b : ℤ) ^ 2 + (b : ℤ) + 2 * (b : ℤ) * (s : ℤ) + 2 * (n : ℤ) := by exact_mod_cast hgt
    have hb_z : (b : ℤ) = 2 * (t : ℤ) := by omega
    have hs_z : (s : ℤ) ≤ (n : ℤ) - 2 * (t : ℤ) - 2 := by omega
    have ht_z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    rw [hb_z] at hgt_z
    have hn_lt : 2 * t ^ 2 + 4 * t < n := by
      exact_mod_cast (by nlinarith : 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) < (n : ℤ))
    omega
  have hs_max : s ≤ 2 * t ^ 2 + t - 1 := by
    have : t * (b + 1) = 2 * t ^ 2 + t := by rw [hb]; ring
    omega
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg hs1 (by omega) (by omega) le_rfl
    (by omega) ?_
  set t0 : ℝ := (t : ℝ) - 2
  set u : ℝ := (n : ℝ) - (2 * (t : ℝ) ^ 2 + 3 * (t : ℝ))
  set w : ℝ := (2 * (t : ℝ) ^ 2 + (t : ℝ) - 1) - (s : ℝ)
  have ht0 : 0 ≤ t0 := sub_nonneg.mpr (by exact_mod_cast ht)
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hn_gt)
  have hw : 0 ≤ w := by
    dsimp only [w]
    have hc : (s : ℝ) ≤ ((2 * t ^ 2 + t - 1 : ℕ) : ℝ) := by exact_mod_cast hs_max
    rw [Nat.cast_sub (by nlinarith)] at hc; push_cast at hc; linarith
  let C_s : ℝ :=
    u ^ 4 * (8 * t0 + 20) + u ^ 3 * (64 * t0 ^ 3 + 504 * t0 ^ 2 + 1328 * t0 + 1168) +
      u ^ 2 * (192 * t0 ^ 5 + 2544 * t0 ^ 4 + 13512 * t0 ^ 3 + 35944 * t0 ^ 2 +
        47792 * t0 + 25344) +
      u * (256 * t0 ^ 7 + 4768 * t0 ^ 6 + 38112 * t0 ^ 5 + 169448 * t0 ^ 4 +
        452176 * t0 ^ 3 + 723232 * t0 ^ 2 + 640960 * t0 + 242432) +
      (128 * t0 ^ 9 + 3072 * t0 ^ 8 + 32800 * t0 ^ 7 + 204464 * t0 ^ 6 + 819664 * t0 ^ 5 +
        2189668 * t0 ^ 4 + 3894112 * t0 ^ 3 + 4440800 * t0 ^ 2 + 2943616 * t0 + 863296)
  let V_max : ℝ :=
    u ^ 5 * (8 * t0 + 16) + u ^ 4 * (64 * t0 ^ 3 + 472 * t0 ^ 2 + 1172 * t0 + 948) +
      u ^ 3 * (192 * t0 ^ 5 + 2448 * t0 ^ 4 + 12600 * t0 ^ 3 + 32488 * t0 ^ 2 +
        41608 * t0 + 20960) +
      u ^ 2 * (256 * t0 ^ 7 + 4640 * t0 ^ 6 + 36384 * t0 ^ 5 + 159272 * t0 ^ 4 +
        418448 * t0 ^ 3 + 656688 * t0 ^ 2 + 567056 * t0 + 206688) +
      u * (128 * t0 ^ 9 + 3008 * t0 ^ 8 + 31840 * t0 ^ 7 + 198192 * t0 ^ 6 +
        795744 * t0 ^ 5 + 2128296 * t0 ^ 4 + 3777416 * t0 ^ 3 + 4273776 * t0 ^ 2 +
        2785888 * t0 + 793792) +
      (192 * t0 ^ 9 + 4032 * t0 ^ 8 + 37600 * t0 ^ 7 + 204192 * t0 ^ 6 + 710300 * t0 ^ 5 +
        1636204 * t0 ^ 4 + 2484800 * t0 ^ 3 + 2384416 * t0 ^ 2 + 1301056 * t0 + 303808)
  have hpoly : -charpolyScaledNum (s : ℝ) ((n - s - b : ℕ) : ℝ) (b : ℝ) (1 : ℕ) (n : ℝ)
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) = w * C_s + V_max := by
    dsimp only [charpolyScaledNum, C_s, V_max]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hb, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one,
      show (n : ℝ) = 2 * (t0 + 2) ^ 2 + 3 * (t0 + 2) + u by dsimp only [t0, u]; ring,
      show (s : ℝ) = 2 * (t0 + 2) ^ 2 + (t0 + 2) - 1 - w by dsimp only [t0, w]; ring,
      show (t : ℝ) = t0 + 2 by dsimp only [t0]; ring]; ring
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  have hV_pos : 0 < V_max := by dsimp only [V_max]; positivity
  linarith [add_pos_of_nonneg_of_pos (mul_nonneg hw hCs_nn) hV_pos]

/-- Unconditional order-based distance signless Laplacian spectral criterion for `t`-toughness:
if `G` is a connected finite graph of order `n ≥ 2 * t ^ 2 + 2 * t` (`t ≥ 2`) with
`η₁(G) < (2 * n ^ 2 + 2 * n - 4 * t) / n`, then `G` is `t`-tough (`IsTough G (t : ℝ)`). -/
theorem isTough_of_distSignlessLapSpectralRadius_lt_order {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t ^ 2 + 2 * t ≤ Fintype.card V)
    (hη : G.distSignlessLapSpectralRadius <
      (2 * (Fintype.card V : ℝ) ^ 2 + 2 * (Fintype.card V : ℝ) - 4 * (t : ℝ)) /
        (Fintype.card V : ℝ)) :
    IsTough G (t : ℝ) := by
  classical
  by_contra hnot
  obtain ⟨S, hc, hSlt⟩ := (not_isTough_iff_of_connected hG).mp hnot
  let n : ℕ := Fintype.card V
  let s : ℕ := S.card
  let c : ℕ := G.componentsCard (S : Set V)
  let b : ℕ := c - 1
  have hs1 : 1 ≤ s := Finset.one_le_card.mpr (nonempty_of_two_le_componentsCard hG hc)
  have hb1 : 1 ≤ b := by omega
  have hs_tb : s + 1 ≤ t * (b + 1) := by
    have hlt_c : s < t * c := by exact_mod_cast hSlt
    rw [show c = b + 1 by omega] at hlt_c
    omega
  have : NeZero c := ⟨by omega⟩
  obtain ⟨P, hP, hanti, hpos⟩ := exists_antitone_isSeparatedComplementPartition (r := c) le_rfl
  have hs_nb : s + b + 1 ≤ n := by
    have hsum : c ≤ ∑ i : Fin c, (P i).card := by
      simpa [c] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpos i
    have htot := hP.card_add_sum_eq; omega
  have hspec_join :=
    distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition hP hG
  have hspec_ext :=
    distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion (c := c) (s := s)
      (n := n) (by omega) hs1 hanti hpos hP.card_add_sum_eq
  have hle_G : (extremalJoinClique s (n - s - b) b 1).distSignlessLapSpectralRadius ≤
      G.distSignlessLapSpectralRadius := hspec_ext.trans hspec_join
  have hbd_le :
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 4 * (t : ℝ)) / (n : ℝ) ≤
        (extremalJoinClique s (n - s - b) b 1).distSignlessLapSpectralRadius := by
    by_cases hwiener : b ^ 2 + b + 2 * b * s + 2 * n ≤ 2 * b * n + 2 * t
    · exact wiener_lower_bound_extremalJoinClique_one hs1 (by omega) (by omega) hwiener
    · push Not at hwiener
      rcases eq_or_lt_of_le hb1 with hbeq | hblt
      · have hb_val : b = 1 := hbeq.symm
        have hs_2t : s ≤ 2 * t - 1 := by rw [hb_val] at hs_tb; omega
        have hs_2n : s + 2 ≤ n := by rw [hb_val] at hs_nb; omega
        rw [hb_val]
        exact (order_subcase_b_eq_one hs1 hs_2t ht hn hs_2n).le
      · rcases order_narrow_b_ge_two ht hn hblt hs_tb hs_nb hwiener with hb_m1 | hb_2t
        · exact (order_subcase_b_two_t_sub_one ht hn hb_m1 hs_tb hwiener).le
        · rcases eq_or_lt_of_le (by omega : 1 ≤ n - s - b) with ha_eq | ha_gt
          · exact (order_subcase_b_two_t_split hs1 ht hn hb_2t ha_eq.symm hs_tb).le
          · exact (order_subcase_b_two_t_ge_two hs1 ht hb_2t ha_gt hs_tb hwiener).le
  linarith [hle_G, hbd_le, hη]

end OrderCriterion

/-! ### 3. Unconditional Order-and-Minimum-Degree Spectral Criterion for `t`-Toughness -/

section MinDegreeCriterion

private lemma minDegree_order_bounds {k d n : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {t : ℝ}
    (ht : 1 / t = (k : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((d : ℝ) * ((d : ℝ) + 4) + 1) / t + 9 * (d : ℝ) + 6)) ≤ (n : ℝ)) :
    0 < t ∧ t * (k : ℝ) = 1 ∧
      (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
        2 * (k : ℤ) * (n : ℤ) ∧
      ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ) ∧
      (k + 3) * d + 6 ≤ n ∧ (k = 1 → 6 * d + 6 ≤ n) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_eq : t = 1 / (k : ℝ) := by rw [← ht, one_div_one_div]
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have htk : t * (k : ℝ) = 1 :=
    one_div_mul_cancel hk_pos.ne' ▸ congrArg (· * (k : ℝ)) ht_eq
  have hn1_r : (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ) ≤
      2 * (k : ℝ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hn)
      (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hid : 2 * (k : ℝ) * (((2 * t ^ 2 + 3 * t + 1) / t) * (d : ℝ) + 1 / (2 * t) + 5) =
        (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      rw [ht_eq]; field_simp; ring
    rwa [hid] at hmul
  have hn2_r : ((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) + 9 * (d : ℝ) + 6 ≤ 6 * (n : ℝ) := by
    have h := (le_max_right _ _).trans hn
    have hdiv : ((d : ℝ) * ((d : ℝ) + 4) + 1) / t = ((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) := by
      rw [div_eq_mul_one_div, ht]
    linarith
  have hn1_z : (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
      2 * (k : ℤ) * (n : ℤ) := by exact_mod_cast hn1_r
  have hn2_z : ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ) := by
    exact_mod_cast hn2_r
  have hgen : (k + 3) * d + 6 ≤ n := by
    have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hd_z : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have hlt_z : 2 * (k : ℤ) * (((k : ℤ) + 3) * (d : ℤ) + 5) < 2 * (k : ℤ) * (n : ℤ) := by
      nlinarith
    have h5 : ((k : ℤ) + 3) * (d : ℤ) + 5 < (n : ℤ) :=
      lt_of_mul_lt_mul_left hlt_z (by positivity)
    have h6_z : (((k + 3) * d + 6 : ℕ) : ℤ) ≤ (n : ℤ) := by push_cast; omega
    exact_mod_cast h6_z
  have hk1 : k = 1 → 6 * d + 6 ≤ n := fun h ↦ by subst h; norm_num at hn1_z; omega
  exact ⟨ht_pos, htk, hn1_z, hn2_z, hgen, hk1⟩

private lemma minDegree_spectral_threshold_eq_rhs2m {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {t : ℝ} (ht : 1 / t = (k : ℝ)) :
    2 * (n : ℝ) + 4 * (d : ℝ) / t + 2 -
        2 * ((d : ℝ) + t) * (2 * (d : ℝ) * t + (d : ℝ) + 2 * t) / ((n : ℝ) * t ^ 2) =
      (4 * (n : ℝ) * ((n : ℝ) - 1) -
          2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
            2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [show t = 1 / (k : ℝ) by rw [← ht, one_div_one_div]]
  field_simp; ring

private lemma wiener_bound_of_twice_edges_le {s a b p n k d : ℕ} (hs1 : 1 ≤ s)
    (hsum : s + a + b * p = n) (hkn : k * d + 2 ≤ n)
    (hm : 2 * (extremalJoinClique s a b p).edgeFinset.card ≤
      (n - k * d - 1) * (n - k * d - 2) + 2 * d * (k * d + 1)) :
    (4 * (n : ℝ) * ((n : ℝ) - 1) -
        2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ) ≤
      (extremalJoinClique s a b p).distSignlessLapSpectralRadius := by
  let H := extremalJoinClique s a b p
  have hconn := connected_extremalJoinClique hs1 a b p
  have hcard : Fintype.card (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) = n := by
    rw [card_extremalJoinClique_verts, hsum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hW_add := wienerIndex_add_card_edgeFinset_of_dist_le_two hconn
    (diam_le_two_extremalJoinClique_aux hs1 a b p)
  rw [hcard] at hW_add
  have hW_r : (H.wienerIndex : ℝ) + (H.edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) hW_add
    rwa [Nat.cast_add, nat_cast_mul_pred (by omega)] at hc
  have hm_r : 2 * (H.edgeFinset.card : ℝ) ≤
      ((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
        2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1) := by
    have hc : ((2 * H.edgeFinset.card : ℕ) : ℝ) ≤
        (((n - k * d - 1) * (n - k * d - 1 - 1) + 2 * d * (k * d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hm
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, nat_cast_mul_pred (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at hc
    push_cast at hc; linarith
  have hdiv : (4 * (n : ℝ) * ((n : ℝ) - 1) -
        2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ) ≤
      4 * (H.wienerIndex : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hspec := four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hconn
  rw [hcard] at hspec
  exact hdiv.trans hspec

private lemma convex_quad_nonpos {A B C x x0 x1 : ℝ} (hA : 0 ≤ A) (hx0 : x0 ≤ x)
    (hx1 : x ≤ x1) (h0 : A * x0 ^ 2 + B * x0 + C ≤ 0) (h1 : A * x1 ^ 2 + B * x1 + C ≤ 0) :
    A * x ^ 2 + B * x + C ≤ 0 := by
  rcases eq_or_lt_of_le (hx0.trans hx1) with heq | hlt
  · rwa [show x = x0 by linarith]
  · have hid : (x1 - x0) * (A * x ^ 2 + B * x + C) =
        (x1 - x) * (A * x0 ^ 2 + B * x0 + C) + (x - x0) * (A * x1 ^ 2 + B * x1 + C) -
          A * (x - x0) * (x1 - x) * (x1 - x0) := by ring
    have ht1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x1 - x) h0
    have ht2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x - x0) h1
    have ht3 : 0 ≤ A * (x - x0) * (x1 - x) * (x1 - x0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)) (by linarith)
    exact nonpos_of_mul_nonpos_right (by rw [hid]; linarith) (by linarith)

private lemma twice_edges_le_of_p_eq_one_k_ge_two {s n k d : ℕ} (hk2 : 2 ≤ k) (hd2 : 2 ≤ d)
    (hs_lo : d + 1 ≤ s) (hs_hi : (k + 1) * s + 1 ≤ n)
    (hn1 : (2 * (k : ℤ) ^ 2 + 6 * (k : ℤ) + 4) * (d : ℤ) + (k : ℤ) ^ 2 + 10 * (k : ℤ) ≤
      2 * (k : ℤ) * (n : ℤ)) :
    2 * (extremalJoinClique s (n - s - k * s) (k * s) 1).edgeFinset.card ≤
      (n - k * d - 1) * (n - k * d - 2) + 2 * d * (k * d + 1) := by
  have hsks : s + k * s + 1 ≤ n := by linarith [show (k + 1) * s = s + k * s by ring]
  have hkd : k * d + 2 ≤ n := by
    have : k * d ≤ k * s := Nat.mul_le_mul_left k (by omega)
    omega
  rw [card_edgeFinset_extremalJoinClique_one, show s + (n - s - k * s) = n - k * s by omega,
    mul_add, two_mul_choose_two_nat]
  suffices hreal :
      ((n : ℝ) - (k : ℝ) * (s : ℝ)) * ((n : ℝ) - (k : ℝ) * (s : ℝ) - 1) +
          2 * (k : ℝ) * (s : ℝ) ^ 2 -
        (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1)) ≤ 0 by
    have h1 : (((n - k * s) * (n - k * s - 1) + 2 * (s * (k * s)) : ℕ) : ℝ) ≤
        (((n - k * d - 1) * (n - k * d - 1 - 1) + 2 * d * (k * d + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
      push_cast; linarith
    exact_mod_cast h1
  let Q : ℝ → ℝ := fun x ↦
    ((k : ℝ) ^ 2 + 2 * (k : ℝ)) * x ^ 2 + (-2 * (k : ℝ) * (n : ℝ) + (k : ℝ)) * x +
      (2 * (n : ℝ) - 2 - (k : ℝ) ^ 2 * (d : ℝ) ^ 2 - 2 * (k : ℝ) * (d : ℝ) ^ 2 +
        2 * (k : ℝ) * (d : ℝ) * (n : ℝ) - 3 * (k : ℝ) * (d : ℝ) - 2 * (d : ℝ))
  rw [show ((n : ℝ) - (k : ℝ) * (s : ℝ)) * ((n : ℝ) - (k : ℝ) * (s : ℝ) - 1) +
      2 * (k : ℝ) * (s : ℝ) ^ 2 -
      (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
        2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1)) = Q (s : ℝ) by dsimp only [Q]; ring]
  set k0 : ℝ := (k : ℝ) - 2
  set d0 : ℝ := (d : ℝ) - 2
  set M2 : ℝ := 2 * (k : ℝ) * (n : ℝ) -
    ((2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ))
  have hk0 : 0 ≤ k0 := sub_nonneg.mpr (by exact_mod_cast hk2)
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (by exact_mod_cast hd2)
  have hM2 : 0 ≤ M2 := by
    dsimp only [M2]
    have hc : ((2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 4) * (d : ℝ) + (k : ℝ) ^ 2 + 10 * (k : ℝ)) ≤
        2 * (k : ℝ) * (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_eq : (k : ℝ) = k0 + 2 := by dsimp only [k0]; ring
  have hd_eq : (d : ℝ) = d0 + 2 := by dsimp only [d0]; ring
  have hk0_ne : k0 + 2 ≠ 0 := by linarith
  have hn_r : (n : ℝ) =
      ((2 * (k0 + 2) ^ 2 + 6 * (k0 + 2) + 4) * (d0 + 2) + (k0 + 2) ^ 2 + 10 * (k0 + 2) + M2) /
        (2 * (k0 + 2)) := by dsimp only [M2]; rw [hk_eq, hd_eq]; field_simp; ring
  have hL : Q ((d : ℝ) + 1) ≤ 0 := by
    have hident : 2 * (k : ℝ) * Q ((d : ℝ) + 1) =
        -(2 * M2 * k0 + 2 * M2 + 4 * d0 * k0 ^ 2 + 16 * d0 * k0 + 8 * d0 +
          20 * k0 ^ 2 + 64 * k0 + 32) := by
      dsimp only [Q]; rw [hn_r, hk_eq, hd_eq]; field_simp; ring
    exact nonpos_of_mul_nonpos_right
      (by rw [hident]; linarith [show 0 ≤ 2 * M2 * k0 + 2 * M2 + 4 * d0 * k0 ^ 2 +
        16 * d0 * k0 + 8 * d0 + 20 * k0 ^ 2 + 64 * k0 + 32 by positivity]) (by positivity)
  have hR : Q (((n : ℝ) - 1) / ((k : ℝ) + 1)) ≤ 0 := by
    have hk3_ne : k0 + 2 + 1 ≠ 0 := by linarith
    have hident : 4 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * Q (((n : ℝ) - 1) / ((k : ℝ) + 1)) =
        -(M2 ^ 2 * k0 + 2 * M2 ^ 2 + 4 * M2 * d0 * k0 ^ 2 + 20 * M2 * d0 * k0 + 24 * M2 * d0 +
          2 * M2 * k0 ^ 3 + 34 * M2 * k0 ^ 2 + 114 * M2 * k0 + 104 * M2 + 4 * d0 * k0 ^ 4 +
          60 * d0 * k0 ^ 3 + 264 * d0 * k0 ^ 2 + 424 * d0 * k0 + 192 * d0 + k0 ^ 5 +
          32 * k0 ^ 4 + 314 * k0 ^ 3 + 1144 * k0 ^ 2 + 1640 * k0 + 704) := by
      dsimp only [Q]; rw [hn_r, hk_eq, hd_eq]; field_simp; ring
    have hpos : 0 ≤ M2 ^ 2 * k0 + 2 * M2 ^ 2 + 4 * M2 * d0 * k0 ^ 2 + 20 * M2 * d0 * k0 +
        24 * M2 * d0 + 2 * M2 * k0 ^ 3 + 34 * M2 * k0 ^ 2 + 114 * M2 * k0 + 104 * M2 +
        4 * d0 * k0 ^ 4 + 60 * d0 * k0 ^ 3 + 264 * d0 * k0 ^ 2 + 424 * d0 * k0 + 192 * d0 +
        k0 ^ 5 + 32 * k0 ^ 4 + 314 * k0 ^ 3 + 1144 * k0 ^ 2 + 1640 * k0 + 704 := by positivity
    exact nonpos_of_mul_nonpos_right (by rw [hident]; linarith) (by positivity)
  have hs_hi_r : (s : ℝ) ≤ ((n : ℝ) - 1) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 1), mul_comm]
    have hc : (((k + 1) * s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_hi
    push_cast at hc; linarith
  exact convex_quad_nonpos (by positivity) (by exact_mod_cast hs_lo) hs_hi_r hL hR

private lemma twice_edges_le_of_p_eq_one_k_eq_one {s n d : ℕ} (hd2 : 2 ≤ d)
    (hs_lo : d + 2 ≤ s) (hs_hi : 2 * s + 1 ≤ n) (hn6 : 6 * d + 6 ≤ n) :
    2 * (extremalJoinClique s (n - s - s) s 1).edgeFinset.card ≤
      (n - d - 1) * (n - d - 2) + 2 * d * (d + 1) := by
  rw [card_edgeFinset_extremalJoinClique_one, show s + (n - s - s) = n - s by omega,
    mul_add, two_mul_choose_two_nat]
  suffices hreal :
      ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) + 2 * (s : ℝ) ^ 2 -
        (((n : ℝ) - (d : ℝ) - 1) * ((n : ℝ) - (d : ℝ) - 2) + 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 0 by
    have h1 : (((n - s) * (n - s - 1) + 2 * (s * s) : ℕ) : ℝ) ≤
        (((n - d - 1) * (n - d - 1 - 1) + 2 * d * (d + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega),
        Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; linarith
    exact_mod_cast h1
  let Q : ℝ → ℝ := fun x ↦
    3 * x ^ 2 + (-2 * (n : ℝ) + 1) * x +
      (2 * (n : ℝ) - 2 - 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) * (n : ℝ) - 5 * (d : ℝ))
  rw [show ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) + 2 * (s : ℝ) ^ 2 -
      (((n : ℝ) - (d : ℝ) - 1) * ((n : ℝ) - (d : ℝ) - 2) + 2 * (d : ℝ) * ((d : ℝ) + 1)) =
      Q (s : ℝ) by dsimp only [Q]; ring]
  set d0 : ℝ := (d : ℝ) - 2
  set m : ℝ := (n : ℝ) - (6 * (d : ℝ) + 6)
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (by exact_mod_cast hd2)
  have hm : 0 ≤ m := by
    dsimp only [m]
    have hc : 6 * (d : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  have hd_eq : (d : ℝ) = d0 + 2 := by dsimp only [d0]; ring
  have hn_eq : (n : ℝ) = 6 * (d0 + 2) + 6 + m := by dsimp only [m, d0]; ring
  rcases eq_or_lt_of_le hs_hi with hodd | heven
  · have hm1 : 0 ≤ m - 1 := by
      have hc : 6 * (d : ℝ) + 7 ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 * d + 7 ≤ n)
      dsimp only [m]; linarith
    set m1 : ℝ := m - 1
    have hs_val : (s : ℝ) = ((n : ℝ) - 1) / 2 := by
      have hc := congrArg (Nat.cast (R := ℝ)) hodd; push_cast at hc; linarith
    rw [hs_val]
    have hid : 4 * Q (((n : ℝ) - 1) / 2) = -(4 * d0 * m1 + m1 ^ 2 + 14 * m1) := by
      dsimp only [Q]; rw [hn_eq, hd_eq, show m = m1 + 1 by dsimp only [m1]; ring]; ring
    linarith [show 0 ≤ 4 * d0 * m1 + m1 ^ 2 + 14 * m1 by positivity]
  · have hL : Q ((d : ℝ) + 2) ≤ 0 := by
      have hid : Q ((d : ℝ) + 2) = -(2 * m + 4 * d0 + 8) := by
        dsimp only [Q]; rw [hn_eq, hd_eq]; ring
      rw [hid]; linarith [show 0 ≤ 2 * m + 4 * d0 + 8 by positivity]
    have hR : Q (((n : ℝ) - 2) / 2) ≤ 0 := by
      have hid : 4 * Q (((n : ℝ) - 2) / 2) = -(4 * d0 * m + 8 * d0 + m ^ 2 + 14 * m + 16) := by
        dsimp only [Q]; rw [hn_eq, hd_eq]; ring
      linarith [show 0 ≤ 4 * d0 * m + 8 * d0 + m ^ 2 + 14 * m + 16 by positivity]
    have hs_hi_r : (s : ℝ) ≤ ((n : ℝ) - 2) / 2 := by
      have hc : 2 * (s : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * s + 2 ≤ n)
      linarith
    exact convex_quad_nonpos (by norm_num) (by exact_mod_cast hs_lo) hs_hi_r hL hR

private lemma twice_edges_le_of_two_le_s_lt_d {s n k d : ℕ} (hk : 1 ≤ k) (hs2 : 2 ≤ s)
    (hsd : s < d) (hsp : s + (k * s + 1) * (d + 1 - s) ≤ n) (hkn : k * d + 2 ≤ n)
    (hn2 : ((d : ℤ) * ((d : ℤ) + 4) + 1) * (k : ℤ) + 9 * (d : ℤ) + 6 ≤ 6 * (n : ℤ)) :
    2 * (extremalJoinClique s (n - s - k * s * (d + 1 - s)) (k * s) (d + 1 - s)).edgeFinset.card ≤
      (n - k * d - 1) * (n - k * d - 2) + 2 * d * (k * d + 1) := by
  let p : ℕ := d + 1 - s
  let b : ℕ := k * s
  have hp2 : 2 ≤ p := by omega
  have hsbp : s + b * p + p ≤ n := by
    linarith [show (k * s + 1) * p = b * p + p by dsimp only [b]; ring, hsp]
  rw [card_edgeFinset_extremalJoinClique_eq_add_choose,
    show s + (n - s - b * p) = n - b * p by omega]
  have h2card : 2 * ((n - b * p).choose 2 + s * (b * p) + b * p.choose 2) =
      (n - b * p) * (n - b * p - 1) + 2 * s * (b * p) + b * (p * (p - 1)) := by
    rw [show 2 * ((n - b * p).choose 2 + s * (b * p) + b * p.choose 2) =
      2 * (n - b * p).choose 2 + 2 * s * (b * p) + b * (2 * p.choose 2) by ring,
      two_mul_choose_two_nat, two_mul_choose_two_nat]
  rw [h2card]
  suffices hr :
      ((n : ℝ) - (b : ℝ) * (p : ℝ)) * ((n : ℝ) - (b : ℝ) * (p : ℝ) - 1) +
          2 * (s : ℝ) * ((b : ℝ) * (p : ℝ)) + (b : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1) by
    have hc : (((n - b * p) * (n - b * p - 1) + 2 * s * (b * p) + b * (p * (p - 1)) : ℕ) : ℝ) ≤
        (((n - k * d - 1) * (n - k * d - 1 - 1) + 2 * d * (k * d + 1) : ℕ) : ℝ) := by
      have hL_eq :
          (((n - b * p) * (n - b * p - 1) + 2 * s * (b * p) + b * (p * (p - 1)) : ℕ) : ℝ) =
            ((n : ℝ) - (b : ℝ) * (p : ℝ)) * ((n : ℝ) - (b : ℝ) * (p : ℝ) - 1) +
              2 * (s : ℝ) * ((b : ℝ) * (p : ℝ)) + (b : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp_pred : ((b * (p * (p - 1)) : ℕ) : ℝ) = (b : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Nat.cast_mul, nat_cast_mul_pred (by omega)]
        rw [Nat.cast_add, Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega),
          hp_pred]
        push_cast; ring
      have hR_eq : (((n - k * d - 1) * (n - k * d - 1 - 1) + 2 * d * (k * d + 1) : ℕ) : ℝ) =
          ((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
            2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1) := by
        rw [Nat.cast_add, nat_cast_mul_pred (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast; ring
      rwa [hL_eq, hR_eq]
    exact_mod_cast hc
  set u : ℝ := (s : ℝ) - 2
  set v : ℝ := (d : ℝ) - 1 - (s : ℝ)
  set k0 : ℝ := (k : ℝ) - 1
  set M : ℝ := 6 * (n : ℝ) - (((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) + 9 * (d : ℝ) + 6)
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hs2)
  have hv : 0 ≤ v := by
    dsimp only [v]
    have hc : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hsd
    linarith
  have hk0 : 0 ≤ k0 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hM : 0 ≤ M := by
    dsimp only [M]
    have hc : (((d : ℝ) * ((d : ℝ) + 4) + 1) * (k : ℝ) + 9 * (d : ℝ) + 6) ≤ 6 * (n : ℝ) := by
      exact_mod_cast hn2
    linarith
  have hp_r : (p : ℝ) = v + 2 := by
    dsimp only [p, v]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have hs_r : (s : ℝ) = u + 2 := by dsimp only [u]; ring
  have hd_r : (d : ℝ) = u + v + 3 := by dsimp only [u, v]; ring
  have hk_r : (k : ℝ) = k0 + 1 := by dsimp only [k0]; ring
  have hb_r : (b : ℝ) = (k0 + 1) * (u + 2) := by dsimp only [b]; rw [Nat.cast_mul, hk_r, hs_r]
  have hn_r : (n : ℝ) =
      (M + ((u + v + 3) * (u + v + 7) + 1) * (k0 + 1) + 9 * (u + v + 3) + 6) / 6 := by
    dsimp only [M]; rw [hd_r, hk_r]; ring
  have hid :
      3 * (((n : ℝ) - (b : ℝ) * (p : ℝ)) * ((n : ℝ) - (b : ℝ) * (p : ℝ) - 1) +
          2 * (s : ℝ) * ((b : ℝ) * (p : ℝ)) + (b : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) -
        (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) =
        -(M * (k0 * u * v + k0 * u + k0 * v + k0 + u * v + u + v) +
          (k0 + 1) ^ 2 * u * v * ((u - v) ^ 2 + u * v) +
          k0 ^ 2 * (u ^ 3 + u ^ 2 * v + 2 * u ^ 2 + u * v ^ 2 + 2 * u * v + 2 * u +
            v ^ 3 + 2 * v ^ 2 + 2 * v + 1) +
          k0 * (2 * u ^ 3 + 5 * u ^ 2 * v + 6 * u ^ 2 + 8 * u * v ^ 2 + 29 * u * v + 21 * u +
            2 * v ^ 3 + 12 * v ^ 2 + 33 * v + 22) +
          (u ^ 3 + 4 * u ^ 2 * v + 4 * u ^ 2 + 7 * u * v ^ 2 + 27 * u * v + 16 * u +
            v ^ 3 + 10 * v ^ 2 + 28 * v + 12)) := by
    rw [hn_r, hp_r, hb_r, hs_r, hd_r, hk_r]; ring
  have hpos_rhs :
      0 < M * (k0 * u * v + k0 * u + k0 * v + k0 + u * v + u + v) +
        (k0 + 1) ^ 2 * u * v * ((u - v) ^ 2 + u * v) +
        k0 ^ 2 * (u ^ 3 + u ^ 2 * v + 2 * u ^ 2 + u * v ^ 2 + 2 * u * v + 2 * u +
          v ^ 3 + 2 * v ^ 2 + 2 * v + 1) +
        k0 * (2 * u ^ 3 + 5 * u ^ 2 * v + 6 * u ^ 2 + 8 * u * v ^ 2 + 29 * u * v + 21 * u +
          2 * v ^ 3 + 12 * v ^ 2 + 33 * v + 22) +
        (u ^ 3 + 4 * u ^ 2 * v + 4 * u ^ 2 + 7 * u * v ^ 2 + 27 * u * v + 16 * u +
          v ^ 3 + 10 * v ^ 2 + 28 * v + 12) := by positivity
  linarith

private lemma minDegree_singleton_s_eq_one {n k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d)
    (hgen : (k + 3) * d + 6 ≤ n) (hk1 : k = 1 → 6 * d + 6 ≤ n) :
    (4 * (n : ℝ) * ((n : ℝ) - 1) -
        2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ) <
      (extremalJoinClique 1 (n - 1 - k * d) k d).distSignlessLapSpectralRadius := by
  have hkd_n : k * d + 3 * d + 6 ≤ n := by
    linarith [show (k + 3) * d = k * d + 3 * d by ring, hgen]
  have ha1 : 1 ≤ n - 1 - k * d := by omega
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg le_rfl ha1 hk (by omega) (by omega) ?_
  let Y : ℝ := 4 * (n : ℝ) * ((n : ℝ) - 1) -
    2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
      2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))
  have ha_r : ((n - 1 - k * d : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) * (d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
  set d0 : ℝ := (d : ℝ) - 2
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (by exact_mod_cast hd2)
  have hd_r : (d : ℝ) = d0 + 2 := by dsimp only [d0]; ring
  rcases eq_or_lt_of_le hk with hk_eq | hk2
  · have h1k : k = 1 := hk_eq.symm
    subst h1k
    set m : ℝ := (n : ℝ) - (6 * (d : ℝ) + 6)
    have hm : 0 ≤ m := by
      dsimp only [m]
      have hc : 6 * (d : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hk1 rfl
      linarith
    have hpoly : -charpolyScaledNum (1 : ℕ) ((n - 1 - 1 * d : ℕ) : ℝ) (1 : ℕ) (d : ℝ) (n : ℝ) Y =
        m ^ 5 * (4 * d0 + 8) + m ^ 4 * (116 * d0 ^ 2 + 560 * d0 + 636) +
          m ^ 3 * (1288 * d0 ^ 3 + 9790 * d0 ^ 2 + 23954 * d0 + 18528) +
          m ^ 2 * (7044 * d0 ^ 4 + 72772 * d0 ^ 3 + 274380 * d0 ^ 2 + 442188 * d0 + 251424) +
          m * (19296 * d0 ^ 5 + 251652 * d0 ^ 4 + 1281936 * d0 ^ 3 + 3158132 * d0 ^ 2 +
            3700056 * d0 + 1594368) +
          (21384 * d0 ^ 6 + 337104 * d0 ^ 5 + 2167056 * d0 ^ 4 + 7212640 * d0 ^ 3 +
            12929256 * d0 ^ 2 + 11527056 * d0 + 3754944) := by
      dsimp only [charpolyScaledNum, Y]
      rw [ha_r, show (n : ℝ) = 6 * (d0 + 2) + 6 + m by dsimp only [m, d0]; ring, hd_r,
        Nat.cast_one]; ring
    linarith [show 0 < -charpolyScaledNum (1 : ℕ) ((n - 1 - 1 * d : ℕ) : ℝ) (1 : ℕ) (d : ℝ)
      (n : ℝ) Y by rw [hpoly]; positivity]
  · set k0 : ℝ := (k : ℝ) - 2
    set m : ℝ := (n : ℝ) - (((k : ℝ) + 3) * (d : ℝ) + 6)
    have hk0 : 0 ≤ k0 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ k))
    have hm : 0 ≤ m := by
      dsimp only [m]
      have hc : (((k + 3) * d + 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgen
      push_cast at hc; linarith
    have hpoly : -charpolyScaledNum (1 : ℕ) ((n - 1 - k * d : ℕ) : ℝ) (k : ℝ) (d : ℝ) (n : ℝ) Y =
        m ^ 5 * (k0 * (4 * d0 + 8) + 8 * d0 + 16) +
          m ^ 4 * (k0 ^ 2 * (24 * d0 ^ 2 + 96 * d0 + 96) +
            k0 * (148 * d0 ^ 2 + 696 * d0 + 800) + 200 * d0 ^ 2 + 1000 * d0 + 1180) +
          m ^ 3 * (k0 ^ 3 * (12 * d0 ^ 3 + 72 * d0 ^ 2 + 144 * d0 + 96) +
            k0 ^ 2 * (308 * d0 ^ 3 + 2216 * d0 ^ 2 + 5168 * d0 + 3936) +
            k0 * (1360 * d0 ^ 3 + 10646 * d0 ^ 2 + 27094 * d0 + 22484) +
            1584 * d0 ^ 3 + 12916 * d0 ^ 2 + 33896 * d0 + 28276) +
          m ^ 2 * (k0 ^ 3 * (160 * d0 ^ 4 + 1344 * d0 ^ 3 + 4224 * d0 ^ 2 + 5888 * d0 + 3072) +
            k0 ^ 2 * (1860 * d0 ^ 4 + 18138 * d0 ^ 3 + 65826 * d0 ^ 2 + 105168 * d0 + 62376) +
            k0 * (6240 * d0 ^ 4 + 65958 * d0 ^ 3 + 258234 * d0 ^ 2 + 442760 * d0 + 280408) +
            6320 * d0 ^ 4 + 69756 * d0 ^ 3 + 282288 * d0 ^ 2 + 491628 * d0 + 306128) +
          m * (k0 ^ 4 * (60 * d0 ^ 5 + 564 * d0 ^ 4 + 2112 * d0 ^ 3 + 3936 * d0 ^ 2 +
              3648 * d0 + 1344) +
            k0 ^ 3 * (1044 * d0 ^ 5 + 11354 * d0 ^ 4 + 48706 * d0 ^ 3 + 103260 * d0 ^ 2 +
              108376 * d0 + 45104) +
            k0 ^ 2 * (6412 * d0 ^ 5 + 78200 * d0 ^ 4 + 376756 * d0 ^ 3 + 897368 * d0 ^ 2 +
              1057840 * d0 + 494240) +
            k0 * (16012 * d0 ^ 5 + 210754 * d0 ^ 4 + 1093906 * d0 ^ 3 + 2794932 * d0 ^ 2 +
              3509632 * d0 + 1731104) +
            13768 * d0 ^ 5 + 189868 * d0 ^ 4 + 1025560 * d0 ^ 3 + 2692028 * d0 ^ 2 +
              3390528 * d0 + 1600368) +
          (k0 ^ 5 * (12 * d0 ^ 6 + 140 * d0 ^ 5 + 680 * d0 ^ 4 + 1760 * d0 ^ 3 +
              2560 * d0 ^ 2 + 1984 * d0 + 640) +
            k0 ^ 4 * (260 * d0 ^ 6 + 3330 * d0 ^ 5 + 17506 * d0 ^ 4 + 48448 * d0 ^ 3 +
              74544 * d0 ^ 2 + 60512 * d0 + 20256) +
            k0 ^ 3 * (2208 * d0 ^ 6 + 30862 * d0 ^ 5 + 176386 * d0 ^ 4 + 527940 * d0 ^ 3 +
              873416 * d0 ^ 2 + 757712 * d0 + 269376) +
            k0 ^ 2 * (9060 * d0 ^ 6 + 136758 * d0 ^ 5 + 844994 * d0 ^ 4 + 2734120 * d0 ^ 3 +
              4884504 * d0 ^ 2 + 4567264 * d0 + 1745984) +
            k0 * (17644 * d0 ^ 6 + 282818 * d0 ^ 5 + 1855630 * d0 ^ 4 + 6363968 * d0 ^ 3 +
              11994696 * d0 ^ 2 + 11731824 * d0 + 4627488) +
            12936 * d0 ^ 6 + 216268 * d0 ^ 5 + 1474868 * d0 ^ 4 + 5217988 * d0 ^ 3 +
              9993456 * d0 ^ 2 + 9632304 * d0 + 3500352) := by
      dsimp only [charpolyScaledNum, Y]
      rw [ha_r, show (n : ℝ) = (k0 + 5) * (d0 + 2) + 6 + m by dsimp only [m, k0, d0]; ring,
        show (k : ℝ) = k0 + 2 by dsimp only [k0]; ring, hd_r, Nat.cast_one]; ring
    linarith [show 0 < -charpolyScaledNum (1 : ℕ) ((n - 1 - k * d : ℕ) : ℝ) (k : ℝ) (d : ℝ)
      (n : ℝ) Y by rw [hpoly]; positivity]

private lemma minDegree_singleton_s_eq_d {n k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d)
    (hgen : (k + 3) * d + 6 ≤ n) (hk1 : k = 1 → 6 * d + 6 ≤ n) :
    (4 * (n : ℝ) * ((n : ℝ) - 1) -
        2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ) <
      (extremalJoinClique d (n - d - k * d) (k * d) 1).distSignlessLapSpectralRadius := by
  have hd1 : 1 ≤ d := by omega
  have hkd_n : k * d + 3 * d + 6 ≤ n := by
    linarith [show (k + 3) * d = k * d + 3 * d by ring, hgen]
  have ha1 : 1 ≤ n - d - k * d := by omega
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg hd1 ha1 (Nat.mul_pos hk hd1) le_rfl
    (by omega) ?_
  let Y : ℝ := 4 * (n : ℝ) * ((n : ℝ) - 1) -
    2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
      2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))
  have ha_r : ((n - d - k * d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) - (k : ℝ) * (d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
  set d0 : ℝ := (d : ℝ) - 2
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (by exact_mod_cast hd2)
  have hd_r : (d : ℝ) = d0 + 2 := by dsimp only [d0]; ring
  rcases eq_or_lt_of_le hk with hk_eq | hk2
  · have h1k : k = 1 := hk_eq.symm
    subst h1k
    set m : ℝ := (n : ℝ) - (6 * (d : ℝ) + 6)
    have hm : 0 ≤ m := by
      dsimp only [m]
      have hc : 6 * (d : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hk1 rfl
      linarith
    have hpoly : -charpolyScaledNum (d : ℝ) ((n - d - 1 * d : ℕ) : ℝ) ((1 * d : ℕ) : ℝ) (1 : ℕ)
        (n : ℝ) Y =
        m ^ 5 * (4 * d0 + 8) + m ^ 4 * (116 * d0 ^ 2 + 564 * d0 + 640) +
          m ^ 3 * (1284 * d0 ^ 3 + 9872 * d0 ^ 2 + 24336 * d0 + 18824) +
          m ^ 2 * (6948 * d0 ^ 4 + 72912 * d0 ^ 3 + 278668 * d0 ^ 2 + 453680 * d0 + 258864) +
          m * (18612 * d0 ^ 5 + 247512 * d0 ^ 4 + 1284628 * d0 ^ 3 + 3220608 * d0 ^ 2 +
            3832128 * d0 + 1670112) +
          (19872 * d0 ^ 6 + 320400 * d0 ^ 5 + 2106384 * d0 ^ 4 + 7169968 * d0 ^ 3 +
            13148496 * d0 ^ 2 + 12002688 * d0 + 4014144) := by
      dsimp only [charpolyScaledNum, Y]
      rw [ha_r, show (n : ℝ) = 6 * (d0 + 2) + 6 + m by dsimp only [m, d0]; ring, hd_r,
        Nat.cast_mul, Nat.cast_one]; ring
    linarith [show 0 < -charpolyScaledNum (d : ℝ) ((n - d - 1 * d : ℕ) : ℝ) ((1 * d : ℕ) : ℝ)
      (1 : ℕ) (n : ℝ) Y by rw [hpoly]; positivity]
  · set k0 : ℝ := (k : ℝ) - 2
    set m : ℝ := (n : ℝ) - (((k : ℝ) + 3) * (d : ℝ) + 6)
    have hk0 : 0 ≤ k0 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ k))
    have hm : 0 ≤ m := by
      dsimp only [m]
      have hc : (((k + 3) * d + 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgen
      push_cast at hc; linarith
    have hpoly : -charpolyScaledNum (d : ℝ) ((n - d - k * d : ℕ) : ℝ) ((k * d : ℕ) : ℝ) (1 : ℕ)
        (n : ℝ) Y =
        m ^ 5 * (k0 * (4 * d0 + 8) + 8 * d0 + 16) +
          m ^ 4 * (k0 ^ 2 * (24 * d0 ^ 2 + 96 * d0 + 96) +
            k0 * (148 * d0 ^ 2 + 696 * d0 + 800) + 200 * d0 ^ 2 + 1004 * d0 + 1184) +
          m ^ 3 * (k0 ^ 3 * (12 * d0 ^ 3 + 72 * d0 ^ 2 + 144 * d0 + 96) +
            k0 ^ 2 * (308 * d0 ^ 3 + 2216 * d0 ^ 2 + 5168 * d0 + 3936) +
            k0 * (1356 * d0 ^ 3 + 10652 * d0 ^ 2 + 27140 * d0 + 22520) +
            1576 * d0 ^ 3 + 12972 * d0 ^ 2 + 34228 * d0 + 28544) +
          m ^ 2 * (k0 ^ 3 * (152 * d0 ^ 4 + 1288 * d0 ^ 3 + 4080 * d0 ^ 2 + 5728 * d0 + 3008) +
            k0 ^ 2 * (1784 * d0 ^ 4 + 17620 * d0 ^ 3 + 64528 * d0 ^ 2 + 103760 * d0 + 61824) +
            k0 * (5996 * d0 ^ 4 + 64408 * d0 ^ 3 + 255072 * d0 ^ 2 + 440464 * d0 + 279968) +
            6072 * d0 ^ 4 + 68460 * d0 ^ 3 + 281772 * d0 ^ 2 + 496480 * d0 + 310448) +
          m * (k0 ^ 4 * (48 * d0 ^ 5 + 456 * d0 ^ 4 + 1728 * d0 ^ 3 + 3264 * d0 ^ 2 +
              3072 * d0 + 1152) +
            k0 ^ 3 * (872 * d0 ^ 5 + 9700 * d0 ^ 4 + 42460 * d0 ^ 3 + 91720 * d0 ^ 2 +
              98000 * d0 + 41504) +
            k0 ^ 2 * (5516 * d0 ^ 5 + 69204 * d0 ^ 4 + 341688 * d0 ^ 3 + 831056 * d0 ^ 2 +
              997216 * d0 + 472960) +
            k0 * (14000 * d0 ^ 5 + 190132 * d0 ^ 4 + 1013940 * d0 ^ 3 + 2649544 * d0 ^ 2 +
              3386272 * d0 + 1691776) +
            12144 * d0 ^ 5 + 173428 * d0 ^ 4 + 966652 * d0 ^ 3 + 2607808 * d0 ^ 2 +
              3358352 * d0 + 1608320) +
          (k0 ^ 5 * (8 * d0 ^ 6 + 96 * d0 ^ 5 + 480 * d0 ^ 4 + 1280 * d0 ^ 3 +
              1920 * d0 ^ 2 + 1536 * d0 + 512) +
            k0 ^ 4 * (180 * d0 ^ 6 + 2376 * d0 ^ 5 + 12840 * d0 ^ 4 + 36480 * d0 ^ 3 +
              57600 * d0 ^ 2 + 48000 * d0 + 16512) +
            k0 ^ 3 * (1588 * d0 ^ 6 + 22976 * d0 ^ 5 + 135444 * d0 ^ 4 + 416992 * d0 ^ 3 +
              708256 * d0 ^ 2 + 630144 * d0 + 229696) +
            k0 ^ 2 * (6736 * d0 ^ 6 + 105688 * d0 ^ 5 + 676312 * d0 ^ 4 + 2258832 * d0 ^ 3 +
              4153024 * d0 ^ 2 + 3986368 * d0 + 1561216) +
            k0 * (13440 * d0 ^ 6 + 224584 * d0 ^ 5 + 1530744 * d0 ^ 4 + 5433968 * d0 ^ 3 +
              10561136 * d0 ^ 2 + 10608256 * d0 + 4278336) +
            10016 * d0 ^ 6 + 175064 * d0 ^ 5 + 1244516 * d0 ^ 4 + 4575968 * d0 ^ 3 +
              9077408 * d0 ^ 2 + 9023104 * d0 + 3357248) := by
      dsimp only [charpolyScaledNum, Y]
      rw [ha_r, show (n : ℝ) = (k0 + 5) * (d0 + 2) + 6 + m by dsimp only [m, k0, d0]; ring,
        show (k : ℝ) = k0 + 2 by dsimp only [k0]; ring, hd_r, Nat.cast_mul, Nat.cast_one]; ring
    linarith [show 0 < -charpolyScaledNum (d : ℝ) ((n - d - k * d : ℕ) : ℝ) ((k * d : ℕ) : ℝ)
      (1 : ℕ) (n : ℝ) Y by rw [hpoly]; positivity]

private lemma minDegree_singleton_k_one_s_eq_d_add_one {n d : ℕ} (hd2 : 2 ≤ d)
    (hn6 : 6 * d + 6 ≤ n) :
    (4 * (n : ℝ) * ((n : ℝ) - 1) -
        2 * (((n : ℝ) - (1 : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (1 : ℝ) * (d : ℝ) - 2) +
          2 * (d : ℝ) * ((1 : ℝ) * (d : ℝ) + 1))) / (n : ℝ) <
      (extremalJoinClique (d + 1) (n - (d + 1) - (d + 1)) (d + 1)
        1).distSignlessLapSpectralRadius := by
  have hs1 : 1 ≤ d + 1 := by omega
  refine lt_extremalJoinClique_of_charpolyScaledNum_neg hs1 (by omega) hs1 le_rfl (by omega) ?_
  let Y : ℝ := 4 * (n : ℝ) * ((n : ℝ) - 1) -
    2 * (((n : ℝ) - (1 : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (1 : ℝ) * (d : ℝ) - 2) +
      2 * (d : ℝ) * ((1 : ℝ) * (d : ℝ) + 1))
  set d0 : ℝ := (d : ℝ) - 2
  set m : ℝ := (n : ℝ) - (6 * (d : ℝ) + 6)
  have hd0 : 0 ≤ d0 := sub_nonneg.mpr (by exact_mod_cast hd2)
  have hm : 0 ≤ m := by
    dsimp only [m]
    have hc : 6 * (d : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  have hpoly : -charpolyScaledNum ((d + 1 : ℕ) : ℝ) ((n - (d + 1) - (d + 1) : ℕ) : ℝ)
      ((d + 1 : ℕ) : ℝ) (1 : ℕ) (n : ℝ) Y =
      m ^ 5 * (4 * d0 + 12) + m ^ 4 * (116 * d0 ^ 2 + 688 * d0 + 1020) +
        m ^ 3 * (1284 * d0 ^ 3 + 11336 * d0 ^ 2 + 33344 * d0 + 32676) +
        m ^ 2 * (6948 * d0 ^ 4 + 81168 * d0 ^ 3 + 355212 * d0 ^ 2 + 690120 * d0 + 502200) +
        m * (18612 * d0 ^ 5 + 269724 * d0 ^ 4 + 1560748 * d0 ^ 3 + 4506868 * d0 ^ 2 +
          6493344 * d0 + 3733488) +
        (19872 * d0 ^ 6 + 343080 * d0 ^ 5 + 2461416 * d0 ^ 4 + 9390616 * d0 ^ 3 +
          20086200 * d0 ^ 2 + 22829472 * d0 + 10766304) := by
    dsimp only [charpolyScaledNum, Y]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
      show (n : ℝ) = 6 * (d0 + 2) + 6 + m by dsimp only [m, d0]; ring,
      show (d : ℝ) = d0 + 2 by dsimp only [d0]; ring]; ring
  linarith [show 0 < -charpolyScaledNum ((d + 1 : ℕ) : ℝ) ((n - (d + 1) - (d + 1) : ℕ) : ℝ)
    ((d + 1 : ℕ) : ℝ) (1 : ℕ) (n : ℝ) Y by rw [hpoly]; positivity]

/-- Unconditional order-and-minimum-degree distance signless Laplacian spectral criterion for
`t`-toughness: if `G` is a connected finite graph of order `n` and minimum degree `δ` with
`∃ k ≥ 1, 1 / t = k`, `t + 1 ≤ δ`, `n` at least the maximum of the two order thresholds, and
`η₁(G)` strictly below the spectral threshold, then `G` is `t`-tough (`IsTough G t`). -/
theorem isTough_of_distSignlessLapSpectralRadius_lt_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {t : ℝ}
    (ht : ∃ k : ℕ, 1 ≤ k ∧ 1 / t = (k : ℝ)) (hδ : t + 1 ≤ (G.minDegree : ℝ))
    (hn : max (((2 * t ^ 2 + 3 * t + 1) / t) * (G.minDegree : ℝ) + 1 / (2 * t) + 5)
      ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / t +
        9 * (G.minDegree : ℝ) + 6)) ≤ (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius <
      2 * (Fintype.card V : ℝ) + 4 * (G.minDegree : ℝ) / t + 2 -
        2 * ((G.minDegree : ℝ) + t) *
          (2 * (G.minDegree : ℝ) * t + (G.minDegree : ℝ) + 2 * t) /
          ((Fintype.card V : ℝ) * t ^ 2)) :
    IsTough G t := by
  classical
  obtain ⟨k, hk, hkt⟩ := ht
  let n : ℕ := Fintype.card V
  let d : ℕ := G.minDegree
  have ht_pos : 0 < t := by
    rw [← one_div_one_div t, hkt]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hd2 : 2 ≤ d := by
    have : 1 < d := by exact_mod_cast (by linarith : (1 : ℝ) < (d : ℝ))
    omega
  obtain ⟨-, htk, hn1_z, hn2_z, hgen, hk1_fn⟩ := minDegree_order_bounds hk hd2 hkt hn
  have hkd_le : k * d + 2 ≤ n := by linarith [show (k + 3) * d = k * d + 3 * d by ring]
  change G.distSignlessLapSpectralRadius <
    2 * (n : ℝ) + 4 * (d : ℝ) / t + 2 -
      2 * ((d : ℝ) + t) * (2 * (d : ℝ) * t + (d : ℝ) + 2 * t) / ((n : ℝ) * t ^ 2) at hη
  rw [minDegree_spectral_threshold_eq_rhs2m (by omega) hk hkt] at hη
  by_contra hnot
  obtain ⟨S, hc, hSlt⟩ := (not_isTough_iff_of_connected hG).mp hnot
  let s : ℕ := S.card
  let c : ℕ := G.componentsCard (S : Set V)
  have hs1 : 1 ≤ s := Finset.one_le_card.mpr (nonempty_of_two_le_componentsCard hG hc)
  have hks_lt : k * s < c := by
    have hmul := mul_lt_mul_of_pos_left hSlt (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k)
    rw [show (k : ℝ) * (t * (c : ℝ)) = (t * (k : ℝ)) * (c : ℝ) by ring, htk, one_mul] at hmul
    exact_mod_cast hmul
  let r : ℕ := k * s + 1
  let b : ℕ := k * s
  let p : ℕ := max 1 (d + 1 - s)
  have hr_le : r ≤ c := by omega
  have hp1 : 1 ≤ p := le_max_left 1 _
  have : NeZero r := ⟨by omega⟩
  have : Nonempty V := hG.nonempty
  obtain ⟨P, hP, hanti, hpos, hcard_ge⟩ :=
    exists_antitone_isSeparatedComplementPartition_of_forall_le_degree hr_le
      (fun v _ ↦ G.minDegree_le_degree v)
  have hp_ge : ∀ i : Fin r, p ≤ (P i).card := fun i ↦ max_le (hpos i) (hcard_ge i)
  have hsp_le : s + r * p ≤ n := by
    calc
      s + r * p = s + ∑ _ : Fin r, p := by simp
      _ ≤ s + ∑ i : Fin r, (P i).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hp_ge i) s
      _ = n := hP.card_add_sum_eq
  have hsbp_le : s + b * p + p ≤ n := by
    linarith [show r * p = b * p + p by dsimp only [r, b]; ring, hsp_le]
  have hspec_join :=
    distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition hP hG
  have hspec_ext :=
    distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion (c := r) (s := s)
      (n := n) (p := p) (by omega) hs1 hp1 hanti hp_ge hP.card_add_sum_eq
  have hle_G : (extremalJoinClique s (n - s - b * p) b p).distSignlessLapSpectralRadius ≤
      G.distSignlessLapSpectralRadius := hspec_ext.trans hspec_join
  let bd : ℝ := (4 * (n : ℝ) * ((n : ℝ) - 1) -
      2 * (((n : ℝ) - (k : ℝ) * (d : ℝ) - 1) * ((n : ℝ) - (k : ℝ) * (d : ℝ) - 2) +
        2 * (d : ℝ) * ((k : ℝ) * (d : ℝ) + 1))) / (n : ℝ)
  have hbd_le : bd ≤
      (extremalJoinClique s (n - s - b * p) b p).distSignlessLapSpectralRadius := by
    by_cases hsd : s < d
    · have hp_eq : p = d + 1 - s := max_eq_right (by omega)
      rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
      · have hs_val : s = 1 := hs_eq1.symm
        have hp_d : p = d := by omega
        have hb_k : b = k := by dsimp only [b]; rw [hs_val, mul_one]
        rw [hs_val, hp_d, hb_k]
        exact (minDegree_singleton_s_eq_one hk hd2 hgen hk1_fn).le
      · have hsum_p : s + (n - s - b * (d + 1 - s)) + b * (d + 1 - s) = n := by
          rw [hp_eq] at hsbp_le; omega
        rw [hp_eq]
        exact wiener_bound_of_twice_edges_le hs1 hsum_p hkd_le
          (twice_edges_le_of_two_le_s_lt_d hk hs2 hsd (by rwa [hp_eq] at hsp_le) hkd_le hn2_z)
    · push Not at hsd
      have hp_eq : p = 1 := max_eq_left (by omega)
      have hs_b_le : s + b + 1 ≤ n := by rw [hp_eq, mul_one] at hsbp_le; exact hsbp_le
      rw [hp_eq, mul_one]
      rcases eq_or_lt_of_le hsd with hds_eq | hd_lt_s
      · have hs_val : s = d := hds_eq.symm
        have hb_kd : b = k * d := by dsimp only [b]; rw [hs_val]
        rw [hs_val, hb_kd]
        exact (minDegree_singleton_s_eq_d hk hd2 hgen hk1_fn).le
      · rcases eq_or_lt_of_le hk with hk_eq1 | hk2
        · have hk_val : k = 1 := hk_eq1.symm
          have hb_s : b = s := by dsimp only [b]; rw [hk_val, one_mul]
          rcases eq_or_lt_of_le (by omega : d + 1 ≤ s) with hs_d1 | hs_d2
          · have hs_val : s = d + 1 := hs_d1.symm
            rw [hb_s, hs_val]
            have hlt := minDegree_singleton_k_one_s_eq_d_add_one hd2 (hk1_fn hk_val)
            dsimp only [bd]; rw [hk_val, Nat.cast_one]; exact hlt.le
          · rw [hb_s]
            have hss_le : 2 * s + 1 ≤ n := by rw [hb_s] at hs_b_le; omega
            have h2m : 2 * (extremalJoinClique s (n - s - s) s 1).edgeFinset.card ≤
                (n - 1 * d - 1) * (n - 1 * d - 2) + 2 * d * (1 * d + 1) := by
              rw [one_mul]
              exact twice_edges_le_of_p_eq_one_k_eq_one hd2 hs_d2 hss_le (hk1_fn hk_val)
            have hle := wiener_bound_of_twice_edges_le (s := s) (a := n - s - s) (b := s)
              (p := 1) (n := n) (k := 1) (d := d) hs1 (by omega) (by rw [one_mul]; omega) h2m
            dsimp only [bd]; rw [hk_val]; exact hle
        · have hsr_le : (k + 1) * s + 1 ≤ n := by
            linarith [show (k + 1) * s = s + b by dsimp only [b]; ring, hs_b_le]
          exact wiener_bound_of_twice_edges_le hs1 (by omega) hkd_le
            (twice_edges_le_of_p_eq_one_k_ge_two hk2 hd2 hd_lt_s hsr_le hn1_z)
  linarith [hle_G, hbd_le, hη]

end MinDegreeCriterion

/-! ### 4. Non-Complete Intended-Domain Witnesses -/

section Witnesses

private lemma distSignlessLapSpectralRadius_le_two_mul_sup_transmission {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {M : ℕ} (hM : ∀ v : V, G.transmission v ≤ M) :
    G.distSignlessLapSpectralRadius ≤ 2 * (M : ℝ) := by
  have hne : Nonempty V := hG.nonempty
  let x : V → ℝ := hG.distSignlessLapPerronVec
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hv₀_ge : ∀ u : V, x u ≤ x v₀ := fun u ↦ hv₀_max ▸ Finset.le_sup' x (Finset.mem_univ u)
  have hx_pos : 0 < x v₀ := hG.distSignlessLapPerronVec_pos v₀
  have heig := hG.distSignlessLapSpectralRadius_mul_perronVec v₀
  have hsum_le : ∑ u : V, (G.dist u v₀ : ℝ) * (x u + x v₀) ≤
      2 * (G.transmission v₀ : ℝ) * x v₀ := by
    calc
      ∑ u : V, (G.dist u v₀ : ℝ) * (x u + x v₀)
          ≤ ∑ u : V, (G.dist u v₀ : ℝ) * (2 * x v₀) :=
            Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (by linarith [hv₀_ge u]) (Nat.cast_nonneg _)
      _ = (∑ u : V, (G.dist v₀ u : ℝ)) * (2 * x v₀) := by
            rw [← Finset.sum_mul]
            exact congrArg (· * (2 * x v₀)) (Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm])
      _ = 2 * (G.transmission v₀ : ℝ) * x v₀ := by rw [G.transmission_def, Nat.cast_sum]; ring
  have hM_r : (G.transmission v₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM v₀
  exact le_of_mul_le_mul_right (heig ▸ hsum_le.trans (by nlinarith)) hx_pos

private lemma root_lt_fifty_of_witness_charpoly {x : ℝ}
    (h : (x - 20) * ((x - 41) ^ 2 - 77) = 0) : x < 50 := by
  rcases mul_eq_zero.mp h with h20 | hquad
  · linarith
  · nlinarith [sq_nonneg (x - 50)]

/-- Non-complete intended-domain witness (`t = 2`, `n = 12`) for
`isTough_of_distSignlessLapSpectralRadius_lt_order`: deleting a single edge from `K_{12}` produces
a connected non-complete graph satisfying the strict spectral bound and hence `2`-toughness. -/
theorem isTough_of_distSignlessLapSpectralRadius_lt_order_witness :
    let G : SimpleGraph (Fin 12) := (⊤ : SimpleGraph (Fin 12)).deleteEdges {s(0, 1)}
    G.Connected ∧ G ≠ ⊤ ∧ 2 * 2 ^ 2 + 2 * 2 ≤ Fintype.card (Fin 12) ∧
      G.distSignlessLapSpectralRadius <
        (2 * (Fintype.card (Fin 12) : ℝ) ^ 2 + 2 * (Fintype.card (Fin 12) : ℝ) - 4 * (2 : ℝ)) /
          (Fintype.card (Fin 12) : ℝ) ∧
      IsTough G 2 := by
  intro G
  have hadj_two : ∀ v : Fin 12, v ≠ 2 → G.Adj v 2 := fun v hv ↦ by
    rw [deleteEdges_adj, top_adj]
    refine ⟨hv, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    omega
  have hconn : G.Connected := ⟨fun u v ↦ by
    have hu2 : G.Reachable u 2 := if hu : u = 2 then hu ▸ Reachable.refl _
      else (hadj_two u hu).reachable
    have hv2 : G.Reachable v 2 := if hv : v = 2 then hv ▸ Reachable.refl _
      else (hadj_two v hv).reachable
    exact hu2.trans hv2.symm⟩
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : G.Adj 0 1 := by rw [h, top_adj]; decide
    rw [deleteEdges_adj] at hadj
    exact hadj.2 (Set.mem_singleton _)
  have hdiam : ∀ u v : Fin 12, G.dist u v ≤ 2 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hu2 : u = 2
      · subst hu2; exact (dist_eq_one_iff_adj.mpr (hadj_two v (Ne.symm huv)).symm).le.trans
          (by omega)
      · by_cases hv2 : v = 2
        · subst hv2; exact (dist_eq_one_iff_adj.mpr (hadj_two u hu2)).le.trans (by omega)
        · exact (dist_le (Walk.cons (hadj_two u hu2)
            (Walk.cons (hadj_two v hv2).symm Walk.nil))).trans (by simp)
  have htr : ∀ v : Fin 12, G.transmission v ≤ 12 := fun v ↦ by
    let w₀ : Fin 12 := if v = 0 then 1 else 0
    have hw₀_ne : w₀ ≠ v := by dsimp only [w₀]; split_ifs with hv0 <;> omega
    rw [G.transmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.dist_self, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ w₀⟩)]
    have hrest : ∑ u ∈ (Finset.univ.erase v).erase w₀, G.dist v u = 10 := by
      have h1 : ∀ u ∈ (Finset.univ.erase v).erase w₀, G.dist v u = 1 := fun u hu ↦ by
        have huw : u ≠ w₀ := (Finset.mem_erase.mp hu).1
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hadj_vu : G.Adj v u := by
          rw [deleteEdges_adj, top_adj]
          refine ⟨huv.symm, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk]
          dsimp only [w₀] at huw; split_ifs at huw <;> omega
        exact dist_eq_one_iff_adj.mpr hadj_vu
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ w₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      rfl
    have hw_le := hdiam v w₀
    omega
  have hspec_le : G.distSignlessLapSpectralRadius ≤ 24 :=
    (distSignlessLapSpectralRadius_le_two_mul_sup_transmission hconn htr).trans (by norm_num)
  have h24_lt : (24 : ℝ) <
      (2 * (12 : ℝ) ^ 2 + 2 * (12 : ℝ) - 4 * (2 : ℝ)) / (12 : ℝ) := by norm_num
  have hη : G.distSignlessLapSpectralRadius <
      (2 * (Fintype.card (Fin 12) : ℝ) ^ 2 + 2 * (Fintype.card (Fin 12) : ℝ) - 4 * (2 : ℝ)) /
        (Fintype.card (Fin 12) : ℝ) := by
    rw [Fintype.card_fin]; exact hspec_le.trans_lt h24_lt
  have htough := isTough_of_distSignlessLapSpectralRadius_lt_order hconn (t := 2) (by decide)
    (by rw [Fintype.card_fin]; decide) hη
  exact ⟨hconn, hne_top, by rw [Fintype.card_fin]; decide, hη, by simpa using htough⟩

/-- Non-complete intended-domain witness (`k = 1`, `t = 1`, `n = 22`, `δ = 2`) for
`isTough_of_distSignlessLapSpectralRadius_lt_minDegree`: `extremalJoinClique 2 19 1 1`
(`K_2 ∨ (K_{19} + K_1)`) is connected, non-complete, and satisfies all degree, order, and strict
spectral hypotheses simultaneously, hence is `1`-tough. -/
theorem isTough_of_distSignlessLapSpectralRadius_lt_minDegree_witness :
    let G := extremalJoinClique 2 19 1 1
    G.Connected ∧ G ≠ ⊤ ∧ G.minDegree = 2 ∧
      Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) = 22 ∧
      max (((2 * (1 : ℝ) ^ 2 + 3 * 1 + 1) / 1) * (G.minDegree : ℝ) + 1 / (2 * 1) + 5)
        ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / 1 +
          9 * (G.minDegree : ℝ) + 6)) ≤
        (Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) ∧
      G.distSignlessLapSpectralRadius <
        2 * (Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) +
          4 * (G.minDegree : ℝ) / 1 + 2 -
          2 * ((G.minDegree : ℝ) + 1) *
            (2 * (G.minDegree : ℝ) * 1 + (G.minDegree : ℝ) + 2 * 1) /
            ((Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) * 1 ^ 2) ∧
      IsTough G 1 := by
  intro G
  have hconn : G.Connected := connected_extremalJoinClique (by decide) 19 1 1
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : G.Adj (.inr (.inl 0)) (.inr (.inr ⟨0, 0⟩)) := by
      rw [h, top_adj]; exact Sum.inr_injective.ne Sum.inl_ne_inr
    exact not_extremalJoinClique_adj_inr_inl_inr_inr 0 ⟨0, 0⟩ hadj
  have hdeg : G.minDegree = 2 := by
    simpa [G] using minDegree_extremalJoinClique (s := 2) (a := 19) (b := 1) (p := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hcard : Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) = 22 := by
    rw [card_extremalJoinClique_verts]
  have hn_ok :
      max (((2 * (1 : ℝ) ^ 2 + 3 * 1 + 1) / 1) * (G.minDegree : ℝ) + 1 / (2 * 1) + 5)
        ((1 / 6 : ℝ) * (((G.minDegree : ℝ) * ((G.minDegree : ℝ) + 4) + 1) / 1 +
          9 * (G.minDegree : ℝ) + 6)) ≤
        (Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) := by
    rw [hdeg, hcard]; norm_num
  have hchar : ∀ x : ℝ,
      ((extremalQuotientMatrix 2 19 1 1).charpoly).eval x = (x - 20) * ((x - 41) ^ 2 - 77) :=
    fun x ↦ by rw [eval_charpoly_extremalQuotientMatrix]; push_cast; ring
  have hroot := eval_charpoly_extremalQuotientMatrix_spectralRadius (s := 2) (a := 19) (b := 1)
    (p := 1) (by decide) (by decide) (by decide) (by decide)
  rw [hchar] at hroot
  have hρ_lt : G.distSignlessLapSpectralRadius < 50 := root_lt_fifty_of_witness_charpoly hroot
  have h50_lt : (50 : ℝ) <
      2 * (22 : ℝ) + 4 * (2 : ℝ) / 1 + 2 -
        2 * ((2 : ℝ) + 1) * (2 * (2 : ℝ) * 1 + (2 : ℝ) + 2 * 1) / ((22 : ℝ) * 1 ^ 2) := by
    norm_num
  have hη : G.distSignlessLapSpectralRadius <
      2 * (Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) +
        4 * (G.minDegree : ℝ) / 1 + 2 -
        2 * ((G.minDegree : ℝ) + 1) *
          (2 * (G.minDegree : ℝ) * 1 + (G.minDegree : ℝ) + 2 * 1) /
          ((Fintype.card (Fin 2 ⊕ (Fin 19 ⊕ Σ _ : Fin 1, Fin 1)) : ℝ) * 1 ^ 2) := by
    rw [hdeg, hcard]; exact hρ_lt.trans h50_lt
  have htough := isTough_of_distSignlessLapSpectralRadius_lt_minDegree hconn
    ⟨1, le_rfl, by norm_num⟩ (by rw [hdeg]; norm_num) hn_ok hη
  exact ⟨hconn, hne_top, hdeg, hcard, hn_ok, hη, htough⟩

end Witnesses

end Papers.arxiv_2504_07501
