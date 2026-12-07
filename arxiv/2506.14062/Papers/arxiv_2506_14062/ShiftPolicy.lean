module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14062.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Shift Policy, `2b`-Level Update Bound, and Summary Repair

This module formalizes the global shift adjustment policy, coarse mass estimator guarantees,
downward-shift and `2b`-level update bounds, and efficient level-summary restoration rules for
the Exact BUcket Sampling (EBUS) algorithm of Hafner and Meligrana (`arXiv:2506.14062v2`).

## Main declarations

- Coarse estimator: `coarseEstimator_le_tailNormalizedMass`,
  `tailNormalizedMass_lt_coarseEstimator_add`, `one_le_tailNormalizedMass`.
- Downward-shift bounds: `approxLevelWeight_downshift_eq`,
  `approxLevelWeight_downshift_cast_int_eq`, `sum_approxLevelWeight_downshift_le`,
  `sum_approxLevelWeight_downshift_cast_int_le`, `totalApproxWeight_downshift_le`,
  `totalApproxWeight_downshift_cast_int_le`.
- Global shift policy: `initShift`, `levelOverflowShift`, `globalOverflowShift`,
  `lazyIncreaseShift`, `eagerUpdateShift`, `initShift_isSafe_and_isGood`,
  `levelOverflowShift_isSafe_and_isGood`, `globalOverflowShift_isSafe_and_isGood`,
  `eagerUpdateShift_isSafe_and_isGood`, `eagerUpdateShift_isSafe`, `deletion_preserves_safety`,
  `exists_deletion_loses_goodness`, `lazyIncreaseShift_isSafe_and_isStronglyGood`,
  `ieee64_lazyIncrease_bounds`, `ieee64_good_and_stronglyGood_overhead_lt`.
- `2b`-level update bound: `approxLevelWeight_eq_unit_of_lt_threshold`,
  `approxLevelWeight_eq_of_lt_min_threshold`, `card_nonunit_levels_of_safe`,
  `card_approxLevelWeight_ne_of_safe_pair`, `card_approxLevelWeight_ne_eagerDecrease`.
- Summary restoration: `approxLevelWeight_upperHalf_eq_of_lt_threshold`,
  `approxLevelWeight_upperHalf_cast_int_eq_of_lt_threshold`, `repair_downward_shift_low`,
  `repair_downward_shift_high`, `repair_upward_shift_low`, `repair_upward_shift_high`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.3 (`lem:coarse-estimator`, `lem:downshift-bounds`, `thm:global-shift-adjustments`,
    IEEE-64 policy instantiation bounds, `lem:unit-bucket-threshold`,
    `cor:low-levels-unchanged`, `thm:max-updated-levels`).
  - Appendix B (`sec:restoration-levels`: `lem:exact-downward-shift`,
    `lem:upper-half-recomputation`, `cor:repair-downward-shift`, `cor:repair-upward-shift`).

## Formalization notes

See Papers/arxiv-2506.14062/README.md (## Formalization Notes): `thm:max-updated-levels`
post-insertion `max G G'` safety proof note
(`MainGuarantee.exists_eagerDecrease_old_shift_post_insertion_unsafe`).
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators

/-! ### Coarse Estimator Bounds -/

section CoarseEstimator

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

private lemma sum_inv_two_pow_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']; simp only [pow_zero, pow_succ', ← Finset.mul_sum]; linarith

private lemma sum_Ico_two_pow_le (a b : ℕ) (c : ℤ) :
    ∑ r ∈ Finset.Ico a b, (2 : ℝ) ^ (-(r : ℤ) + c) ≤ (2 : ℝ) ^ (-(a : ℤ) + c + 1) := by
  rw [show ∑ r ∈ Finset.Ico a b, (2 : ℝ) ^ (-(r : ℤ) + c) =
      (2 : ℝ) ^ (-(a : ℤ) + c) * ∑ k ∈ Finset.range (b - a), ((1 / 2 : ℝ) ^ k) by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow], ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring]
  calc (2 : ℝ) ^ (-(a : ℤ) + c) * ∑ k ∈ Finset.range (b - a), ((1 / 2 : ℝ) ^ k)
      ≤ (2 : ℝ) ^ (-(a : ℤ) + c) * (2 : ℝ) ^ (1 : ℤ) := by
        rw [zpow_one]; exact mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two _) (by positivity)
    _ = (2 : ℝ) ^ (-(a : ℤ) + c + 1) := (zpow_add₀ (by norm_num) _ _).symm

private lemma pred_two_pow_mul_two_pow_lt (b : ℕ) (m : ℕ) :
    ((2 ^ b - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (b : ℤ)) < ((2 ^ m : ℕ) : ℝ) := by
  have hcast : ((2 ^ b - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (b : ℤ) := by
    rw [Nat.cast_sub (Nat.pow_pos (by norm_num))]; simp
  calc ((2 ^ b - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (b : ℤ))
      < (2 : ℝ) ^ (b : ℤ) * (2 : ℝ) ^ ((m : ℤ) - (b : ℤ)) :=
        mul_lt_mul_of_pos_right hcast (by positivity)
    _ = ((2 ^ m : ℕ) : ℝ) := by rw [← zpow_add₀ (by norm_num)]; simp

private lemma tailNormalizedMass_eq_sum_range_of_le (weights : ι → Option (NormalizedWeight fmt))
    {lam : ℤ} (hlam : lam < fmt.eMin + (fmt.N : ℤ)) {M : ℕ} (hNM : fmt.N ≤ M) :
    tailNormalizedMass weights lam =
      ∑ r ∈ Finset.range M,
        (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) := by
  rw [tailNormalizedMass_eq_sum_range weights hlam]
  refine Finset.sum_subset (Finset.range_mono hNM) fun r _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  simp [levelSigSum_eq_zero_of_lt_eMin weights (by omega : lam - (r : ℤ) < fmt.eMin)]

private lemma coarseUpperPart_lt_two_pow {weights : ι → Option (NormalizedWeight fmt)}
    (hact : activeCount weights ≤ 2 ^ fmt.b) (lam : ℤ) (r : ℕ) :
    coarseUpperPart weights lam r < 2 ^ fmt.b := by
  rw [coarseUpperPart_def]
  by_cases h0 : levelSigSum weights (lam - (r : ℤ)) = 0
  · simp [h0]
  · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le
      (levelSigSum_lt_activeCount_mul weights (Nat.pos_of_ne_zero h0))
      (Nat.mul_le_mul_right _ hact))

/-- Lower bound `E ≤ Y_λ` for the coarse estimator whenever `λ < eMin + N`. -/
theorem coarseEstimator_le_tailNormalizedMass (weights : ι → Option (NormalizedWeight fmt))
    {lam : ℤ} (hlam : lam < fmt.eMin + (fmt.N : ℤ)) :
    (coarseEstimator weights lam : ℝ) ≤ tailNormalizedMass weights lam := by
  set M := max fmt.N (fmt.b + 1)
  rw [coarseEstimator_cast_real_eq_sum_floor,
    tailNormalizedMass_eq_sum_range_of_le (M := M) weights hlam (le_max_left _ _)]
  refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
      fun _ _ _ ↦ by positivity)
  have hdiv : (coarseUpperPart weights lam r : ℝ) ≤
      (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(fmt.b : ℤ)) := by
    rw [coarseUpperPart_def, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (levelSigSum weights (lam - (r : ℤ))) (2 ^ fmt.b)
  calc (⌊(coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1)⌋ : ℝ)
      ≤ (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1) := Int.floor_le _
    _ ≤ ((levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(fmt.b : ℤ))) *
          (2 : ℝ) ^ (-(r : ℤ) + 1) := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; omega

/-- Upper bound `Y_λ < E + b + 7` for the coarse estimator when `activeCount weights ≤ 2 ^ b` and
`λ < eMin + N`. -/
theorem tailNormalizedMass_lt_coarseEstimator_add (weights : ι → Option (NormalizedWeight fmt))
    (hact : activeCount weights ≤ 2 ^ fmt.b) {lam : ℤ} (hlam : lam < fmt.eMin + (fmt.N : ℤ)) :
    tailNormalizedMass weights lam < (coarseEstimator weights lam : ℝ) + (fmt.b : ℝ) + 7 := by
  set M := max fmt.N (fmt.b + 1)
  rw [tailNormalizedMass_eq_sum_range_of_le (M := M) weights hlam (le_max_left _ _),
    coarseEstimator_cast_real_eq_sum_floor]
  have hdecomp : ∀ r : ℕ,
      (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) =
        (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1) +
          ((levelSigSum weights (lam - (r : ℤ)) % 2 ^ fmt.b : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) := fun r ↦ by
    have hdiv_mod : (levelSigSum weights (lam - (r : ℤ)) : ℝ) =
        (2 : ℝ) ^ (fmt.b : ℤ) * (coarseUpperPart weights lam r : ℝ) +
          ((levelSigSum weights (lam - (r : ℤ)) % 2 ^ fmt.b : ℕ) : ℝ) := by
      simpa using (by exact_mod_cast (Nat.div_add_mod (levelSigSum weights (lam - (r : ℤ)))
        (2 ^ fmt.b)).symm : (levelSigSum weights (lam - (r : ℤ)) : ℝ) = _)
    rw [hdiv_mod, add_mul]; congr 1
    rw [mul_comm ((2 : ℝ) ^ (fmt.b : ℤ)), mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; omega
  simp_rw [hdecomp, Finset.sum_add_distrib]
  rw [← Finset.sum_range_add_sum_Ico
    (fun r ↦ (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1))
    (le_max_right fmt.N (fmt.b + 1))]
  have hhead :
      ∑ r ∈ Finset.range (fmt.b + 1),
          (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1) <
        (∑ r ∈ Finset.range (fmt.b + 1),
            (⌊(coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1)⌋ : ℝ)) +
          ((fmt.b : ℝ) + 1) := by
    have h := Finset.sum_lt_sum_of_nonempty (s := Finset.range (fmt.b + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun r _ ↦ Int.lt_floor_add_one
        ((coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1)))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    push_cast at h; exact h
  have htail_H :
      ∑ r ∈ Finset.Ico (fmt.b + 1) M,
          (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1) < 2 := by
    calc ∑ r ∈ Finset.Ico (fmt.b + 1) M,
          (coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1)
        ≤ ((2 ^ fmt.b - 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.Ico (fmt.b + 1) M, (2 : ℝ) ^ (-(r : ℤ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_
            (by positivity)
          exact Nat.cast_le.mpr (Nat.le_pred_of_lt (coarseUpperPart_lt_two_pow hact lam r))
      _ ≤ ((2 ^ fmt.b - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (fmt.b : ℤ)) :=
          mul_le_mul_of_nonneg_left (le_trans (sum_Ico_two_pow_le (fmt.b + 1) M 1)
            (le_of_eq (by congr 1; push_cast; omega))) (Nat.cast_nonneg _)
      _ < 2 := by simpa using pred_two_pow_mul_two_pow_lt fmt.b 1
  have hrem_L :
      ∑ r ∈ Finset.range M,
          ((levelSigSum weights (lam - (r : ℤ)) % 2 ^ fmt.b : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) < 4 := by
    calc ∑ r ∈ Finset.range M,
          ((levelSigSum weights (lam - (r : ℤ)) % 2 ^ fmt.b : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ))
        ≤ ((2 ^ fmt.b - 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.Ico 0 M, (2 : ℝ) ^ (-(r : ℤ) + (1 - (fmt.b : ℤ))) := by
          rw [Nat.Ico_zero_eq_range, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [show -(r : ℤ) + 1 - (fmt.b : ℤ) = -(r : ℤ) + (1 - (fmt.b : ℤ)) by omega]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_pred_of_lt
            (Nat.mod_lt _ (Nat.pow_pos (by norm_num))))) (by positivity)
      _ ≤ ((2 ^ fmt.b - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 : ℤ) - (fmt.b : ℤ)) :=
          mul_le_mul_of_nonneg_left (le_trans (sum_Ico_two_pow_le 0 M (1 - (fmt.b : ℤ)))
            (le_of_eq (by congr 1; push_cast; omega))) (Nat.cast_nonneg _)
      _ < 4 := by simpa using pred_two_pow_mul_two_pow_lt fmt.b 2
  linarith

/-- Nonempty samplers satisfy `1 ≤ Y_λ` at the largest nonempty level `λ`. -/
theorem one_le_tailNormalizedMass (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) :
    (1 : ℝ) ≤ tailNormalizedMass weights (topNonemptyLevelExp weights hne) := by
  rw [tailNormalizedMass_eq_sum_range weights
    (by rw [topNonemptyLevelExp_def]; exact fmt.levelExp_lt_eMax (topNonemptyLevelIdx weights hne))]
  set lam := topNonemptyLevelExp weights hne
  have hss_r : (2 : ℝ) ^ ((fmt.b : ℤ) - 1) ≤ (levelSigSum weights (lam - ((0 : ℕ) : ℤ)) : ℝ) := by
    have hb1 : ((fmt.b - 1 : ℕ) : ℤ) = (fmt.b : ℤ) - 1 := by have := fmt.hb; omega
    rw [← show ((2 ^ (fmt.b - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((fmt.b : ℤ) - 1) by
      rw [Nat.cast_pow, ← zpow_natCast, hb1]; norm_num]
    simpa using (by exact_mod_cast two_pow_pred_le_levelSigSum_topNonemptyLevelExp weights hne :
      ((2 ^ (fmt.b - 1) : ℕ) : ℝ) ≤ (levelSigSum weights lam : ℝ))
  have h0_le : (1 : ℝ) ≤ (levelSigSum weights (lam - ((0 : ℕ) : ℤ)) : ℝ) *
      (2 : ℝ) ^ (-((0 : ℕ) : ℤ) + 1 - (fmt.b : ℤ)) := by
    calc (1 : ℝ)
        = (2 : ℝ) ^ ((fmt.b : ℤ) - 1) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) + 1 - (fmt.b : ℤ)) := by
            rw [← zpow_add₀ (by norm_num)]; simp
      _ ≤ (levelSigSum weights (lam - ((0 : ℕ) : ℤ)) : ℝ) *
            (2 : ℝ) ^ (-((0 : ℕ) : ℤ) + 1 - (fmt.b : ℤ)) :=
            mul_le_mul_of_nonneg_right hss_r (by positivity)
  exact le_trans h0_le (Finset.single_le_sum (f := fun r : ℕ ↦
    (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr fmt.hN))

end CoarseEstimator

/-! ### Downward-Shift Bounds and Upper-Half Recomputation -/

section DownshiftAndRepair

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

private lemma floor_mul_div_two_pow_eq_nat_div {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    Int.toNat ⌊x * (2 : ℝ) ^ (d : ℕ)⌋ / 2 ^ d = Int.toNat ⌊x⌋ := by
  set k : ℕ := Int.toNat ⌊x⌋
  set q : ℕ := Int.toNat ⌊x * (2 : ℝ) ^ (d : ℕ)⌋
  have hk_cast : (k : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d : ℕ) := by positivity
  have hq_cast : (q : ℤ) = ⌊x * (2 : ℝ) ^ (d : ℕ)⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hx hpow_pos.le))
  have hq_ge : k * 2 ^ d ≤ q := by
    have : ((k * 2 ^ d : ℕ) : ℤ) ≤ ⌊x * (2 : ℝ) ^ (d : ℕ)⌋ := Int.le_floor.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right
        (by simpa [← hk_cast] using Int.floor_le x) hpow_pos.le)
    omega
  have hq_lt : q < (k + 1) * 2 ^ d := by
    have : ⌊x * (2 : ℝ) ^ (d : ℕ)⌋ < (((k + 1) * 2 ^ d : ℕ) : ℤ) := Int.floor_lt.mpr (by
      push_cast; exact mul_lt_mul_of_pos_right
        (by simpa [← hk_cast] using Int.lt_floor_add_one x) hpow_pos)
    omega
  have := (Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num) : 0 < 2 ^ d)).mpr hq_ge
  have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num) : 0 < 2 ^ d)).mpr hq_lt; omega

private lemma nat_div_add_floor_cast_int (a m : ℕ) (hm : 0 < m) :
    ((a / m : ℕ) : ℤ) = ⌊(a : ℝ) / (m : ℝ)⌋ := by
  symm; rw [Int.floor_eq_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiv : (a : ℝ) = (m : ℝ) * ((a / m : ℕ) : ℝ) + ((a % m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a m).symm
  have hrem_nn : (0 : ℝ) ≤ ((a % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_lt : ((a % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt a hm
  exact ⟨by rw [le_div_iff₀ hm_pos, Int.cast_natCast]; linarith,
    by rw [div_lt_iff₀ hm_pos, Int.cast_natCast]; linarith⟩

private lemma sum_div_le_div_sum {α : Type*} (S : Finset α) (f : α → ℕ) (m : ℕ) :
    ∑ i ∈ S, f i / m ≤ (∑ i ∈ S, f i) / m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (Nat.add_le_add_left ih _) ?_
      rw [Nat.le_div_iff_mul_le hm_pos, add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- Exact rescaling under a downward shift `G' ≤ G` (`ℕ` form). -/
theorem approxLevelWeight_downshift_eq (weights : ι → Option (NormalizedWeight fmt))
    {G' G : ℤ} (hG : G' ≤ G) (ℓ : ℤ) :
    approxLevelWeight weights G' ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else (approxLevelWeight weights G ℓ - 1) / 2 ^ (G - G').toNat + 1 := by
  by_cases h0 : levelSigSum weights ℓ = 0
  · simp [h0]
  · have hpos := Nat.pos_of_ne_zero h0
    rw [approxLevelWeight_eq_of_sigSum_pos G' hpos, approxLevelWeight_eq_of_sigSum_pos G hpos]
    simp only [h0, ↓reduceIte, Nat.add_sub_cancel]
    have hpow_eq : levelExactWeight weights ℓ * (2 : ℝ) ^ G =
        (levelExactWeight weights ℓ * (2 : ℝ) ^ G') * (2 : ℝ) ^ ((G - G').toNat : ℕ) := by
      rw [mul_assoc, ← zpow_natCast (2 : ℝ) (G - G').toNat, ← zpow_add₀ (by norm_num)]
      congr 2; omega
    rw [hpow_eq, floor_mul_div_two_pow_eq_nat_div
      (mul_nonneg (levelExactWeight_nonneg weights ℓ) (by positivity)) _]

/-- Exact rescaling under a downward shift `G' ≤ G` (`Int.floor` form for nonempty levels). -/
theorem approxLevelWeight_downshift_cast_int_eq (weights : ι → Option (NormalizedWeight fmt))
    {G' G : ℤ} (hG : G' ≤ G) {ℓ : ℤ} (hpos : 0 < levelSigSum weights ℓ) :
    (approxLevelWeight weights G' ℓ : ℤ) =
      ⌊((approxLevelWeight weights G ℓ : ℝ) - 1) / (2 : ℝ) ^ (G - G')⌋ + 1 := by
  have hnat := approxLevelWeight_downshift_eq weights hG ℓ
  rw [ite_eq_right fun h ↦ False.elim ((Nat.ne_of_gt hpos) h)] at hnat
  have hA1 : 1 ≤ approxLevelWeight weights G ℓ := by
    rw [approxLevelWeight_eq_of_sigSum_pos G hpos]; omega
  have hcast_eq : (approxLevelWeight weights G' ℓ : ℤ) =
      (((approxLevelWeight weights G ℓ - 1) / 2 ^ (G - G').toNat : ℕ) : ℤ) + 1 := by
    exact_mod_cast hnat
  rw [hcast_eq, nat_div_add_floor_cast_int _ _ (Nat.pow_pos (by norm_num)),
    Nat.cast_sub hA1, Nat.cast_one, Nat.cast_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (by omega)]; norm_num

/-- Downward-shift bound over any set `S` of nonempty levels for `d ≥ 1` (`ℕ` form). -/
theorem sum_approxLevelWeight_downshift_le (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin fmt.N))
    (hS : ∀ i ∈ S, 0 < levelSigSum weights (fmt.levelExp i)) :
    ∑ i ∈ S, approxLevelWeight weights (G - (d : ℤ)) (fmt.levelExp i) ≤
      S.card + (∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) - S.card) / 2 := by
  have h2_le : 2 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hd)
  rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [approxLevelWeight_downshift_eq weights (by omega : G - (d : ℤ) ≤ G) (fmt.levelExp i),
        ite_eq_right fun h ↦ False.elim ((Nat.ne_of_gt (hS i hi)) h),
        show (G - (G - (d : ℤ))).toNat = d by omega, add_comm],
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine Nat.add_le_add_left (le_trans (Finset.sum_le_sum fun i _ ↦
    Nat.div_le_div_left h2_le (by norm_num)) (le_trans (sum_div_le_div_sum S _ 2) ?_)) _
  have hsum1 : ∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) =
      ∑ i ∈ S, ((approxLevelWeight weights G (fmt.levelExp i) - 1) + 1) :=
    Finset.sum_congr rfl fun i hi ↦ (Nat.sub_add_cancel (by
      rw [approxLevelWeight_eq_of_sigSum_pos G (hS i hi)]; omega)).symm
  rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel]

/-- Downward-shift bound over any set `S` of nonempty levels for `d ≥ 1` (`Int.floor` form). -/
theorem sum_approxLevelWeight_downshift_cast_int_le
    (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin fmt.N))
    (hS : ∀ i ∈ S, 0 < levelSigSum weights (fmt.levelExp i)) :
    (∑ i ∈ S, (approxLevelWeight weights (G - (d : ℤ)) (fmt.levelExp i) : ℤ)) ≤
      (S.card : ℤ) +
        ⌊((∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) : ℝ) - (S.card : ℝ)) / 2⌋ := by
  have hle_sum : S.card ≤ ∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) :=
    le_trans (by simp : S.card ≤ ∑ _i ∈ S, 1) (Finset.sum_le_sum fun i hi ↦ by
      rw [approxLevelWeight_eq_of_sigSum_pos G (hS i hi)]; omega)
  rw [← show (((∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) - S.card) / 2 : ℕ) : ℤ) =
      ⌊((∑ i ∈ S, approxLevelWeight weights G (fmt.levelExp i) : ℝ) - (S.card : ℝ)) / 2⌋ by
    rw [nat_div_add_floor_cast_int _ 2 (by norm_num), Nat.cast_sub hle_sum]; norm_num]
  exact_mod_cast sum_approxLevelWeight_downshift_le weights G hd S hS

/-- Global downward-shift bound `A(G - d) ≤ N + A(G) / 2 ^ d` (`ℕ` form, valid for all `d`). -/
theorem totalApproxWeight_downshift_le (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (d : ℕ) :
    totalApproxWeight weights (G - (d : ℤ)) ≤ fmt.N + totalApproxWeight weights G / 2 ^ d := by
  set S := nonemptyLevelIndices weights
  have hsum_eq : ∀ G', totalApproxWeight weights G' =
      ∑ i ∈ S, approxLevelWeight weights G' (fmt.levelExp i) := fun G' ↦
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      change i ∉ nonemptyLevelIndices weights at hi; rw [mem_nonemptyLevelIndices_iff] at hi
      simp [show levelSigSum weights (fmt.levelExp i) = 0 by omega]).symm
  have hcongr : ∑ i ∈ S, approxLevelWeight weights (G - (d : ℤ)) (fmt.levelExp i) =
      ∑ i ∈ S, (1 + (approxLevelWeight weights G (fmt.levelExp i) - 1) / 2 ^ d) :=
    Finset.sum_congr rfl fun i hi ↦ by
      change i ∈ nonemptyLevelIndices weights at hi; rw [mem_nonemptyLevelIndices_iff] at hi
      rw [approxLevelWeight_downshift_eq weights (by omega : G - (d : ℤ) ≤ G) (fmt.levelExp i),
        ite_eq_right fun h ↦ False.elim ((Nat.ne_of_gt hi) h),
        show (G - (G - (d : ℤ))).toNat = d by omega, add_comm]
  rw [hsum_eq (G - (d : ℤ)), hsum_eq G, hcongr, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one]
  exact Nat.add_le_add (nonemptyLevelCount_le_N weights)
    (le_trans (sum_div_le_div_sum S _ (2 ^ d))
      (Nat.div_le_div_right (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _)))

/-- Global downward-shift bound `A(G - d) ≤ N + ⌊A(G) / 2 ^ d⌋` (`Int.floor` form). -/
theorem totalApproxWeight_downshift_cast_int_le (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (d : ℕ) :
    (totalApproxWeight weights (G - (d : ℤ)) : ℤ) ≤
      (fmt.N : ℤ) + ⌊(totalApproxWeight weights G : ℝ) / (2 : ℝ) ^ d⌋ := by
  rw [← show ((totalApproxWeight weights G / 2 ^ d : ℕ) : ℤ) =
      ⌊(totalApproxWeight weights G : ℝ) / (2 : ℝ) ^ d⌋ by
    rw [nat_div_add_floor_cast_int _ (2 ^ d) (Nat.pow_pos (by norm_num))]; push_cast; rfl]
  exact_mod_cast totalApproxWeight_downshift_le weights G d

/-- Upper-half recomputation lemma for `ℓ < η(G) = -b - G` (`ℕ` right-shift form). -/
theorem approxLevelWeight_upperHalf_eq_of_lt_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) {ℓ : ℤ}
    (hℓ : ℓ < upperHalfThreshold fmt G) :
    approxLevelWeight weights G ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else (levelSigSum weights ℓ / 2 ^ fmt.b) / 2 ^ (-(ℓ + G + (fmt.b : ℤ))).toNat + 1 := by
  by_cases h0 : levelSigSum weights ℓ = 0
  · simp [h0]
  · have hpos := Nat.pos_of_ne_zero h0
    rw [approxLevelWeight_eq_of_sigSum_pos G hpos, ite_eq_right fun h ↦ False.elim (h0 h)]
    congr 1; set s := (-(ℓ + G + (fmt.b : ℤ))).toNat
    have hfl := nat_div_add_floor_cast_int (levelSigSum weights ℓ) (2 ^ (fmt.b + s))
      (Nat.pow_pos (by norm_num))
    have hreal_eq : levelExactWeight weights ℓ * (2 : ℝ) ^ G =
        (levelSigSum weights ℓ : ℝ) / ((2 ^ (fmt.b + s) : ℕ) : ℝ) := by
      rw [levelExactWeight_mul_two_zpow, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
        ← zpow_natCast, ← zpow_neg]
      congr 2; rw [upperHalfThreshold_def] at hℓ; omega
    rw [hreal_eq, ← hfl, Int.toNat_natCast, pow_add, Nat.div_div_eq_div_mul]

/-- Upper-half recomputation lemma for `ℓ < η(G) = -b - G` (`Int.floor` form). -/
theorem approxLevelWeight_upperHalf_cast_int_eq_of_lt_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) {ℓ : ℤ}
    (hℓ : ℓ < upperHalfThreshold fmt G) (hpos : 0 < levelSigSum weights ℓ) :
    (approxLevelWeight weights G ℓ : ℤ) =
      ⌊((levelSigSum weights ℓ / 2 ^ fmt.b : ℕ) : ℝ) *
        (2 : ℝ) ^ (ℓ + G + (fmt.b : ℤ))⌋ + 1 := by
  have hnat := approxLevelWeight_upperHalf_eq_of_lt_threshold weights G hℓ
  rw [ite_eq_right fun h ↦ False.elim ((Nat.ne_of_gt hpos) h)] at hnat
  set s := (-(ℓ + G + (fmt.b : ℤ))).toNat
  have hcast : (approxLevelWeight weights G ℓ : ℤ) =
      (((levelSigSum weights ℓ / 2 ^ fmt.b) / 2 ^ s : ℕ) : ℤ) + 1 := by exact_mod_cast hnat
  rw [hcast, nat_div_add_floor_cast_int _ (2 ^ s) (Nat.pow_pos (by norm_num)),
    show ℓ + G + (fmt.b : ℤ) = -(s : ℤ) by rw [upperHalfThreshold_def] at hℓ; omega,
    zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl

end DownshiftAndRepair

/-! ### Global Shift Adjustment Policy -/

section GlobalShiftPolicy

variable {ι : Type*} [Fintype ι]

private lemma two_pow_nat_cast_real (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℤ) := by simp

private lemma two_pow_pred_cast_real {b : ℕ} (hb : 1 ≤ b) :
    ((2 ^ (b - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((b : ℤ) - 1) := by
  have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  rw [Nat.cast_pow, ← zpow_natCast, hb1]; norm_num

private lemma ShiftSchedule.N_lt_two_pow_b_sub_two (p : ShiftSchedule) : p.N < 2 ^ (p.b - 2) := by
  have hKb : p.K ≤ p.b - 2 := by have := p.hR_ge; have := p.hΔ; have := p.hR_lt; omega
  exact lt_of_lt_of_le p.N_lt_two_pow_K (Nat.pow_le_pow_right (n := 2) (by norm_num) hKb)

private lemma levelExactWeight_mul_between_two_pow {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) {G ℓ : ℤ} {k M : ℕ}
    (hlo : 2 ^ k ≤ levelSigSum weights ℓ) (hhi : levelSigSum weights ℓ < 2 ^ (k + 1))
    (hexp : ℓ + G = (M : ℤ) - (k : ℤ)) :
    ((2 ^ M : ℕ) : ℝ) ≤ levelExactWeight weights ℓ * (2 : ℝ) ^ G ∧
      levelExactWeight weights ℓ * (2 : ℝ) ^ G < ((2 ^ (M + 1) : ℕ) : ℝ) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hlo_r : (2 : ℝ) ^ (k : ℤ) ≤ (levelSigSum weights ℓ : ℝ) := by
    rw [← two_pow_nat_cast_real]; exact_mod_cast hlo
  have hhi_r : (levelSigSum weights ℓ : ℝ) < (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by
    rw [← two_pow_nat_cast_real]; exact_mod_cast hhi
  rw [levelExactWeight_mul_two_zpow, hexp, two_pow_nat_cast_real, two_pow_nat_cast_real]
  constructor
  · calc (2 : ℝ) ^ (M : ℤ)
        = (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ ((M : ℤ) - (k : ℤ)) := by
            rw [← zpow_add₀ h2ne]; congr 1; omega
      _ ≤ (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ ((M : ℤ) - (k : ℤ)) :=
            mul_le_mul_of_nonneg_right hlo_r (by positivity)
  · calc (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ ((M : ℤ) - (k : ℤ))
        < (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * (2 : ℝ) ^ ((M : ℤ) - (k : ℤ)) :=
            mul_lt_mul_of_pos_right hhi_r (by positivity)
      _ = (2 : ℝ) ^ ((M + 1 : ℕ) : ℤ) := by rw [← zpow_add₀ h2ne]; congr 1; push_cast; omega

private lemma approxLevelWeight_le_of_mul_lt {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) {M : ℕ}
    (hpos : 0 < levelSigSum weights ℓ)
    (hlt : levelExactWeight weights ℓ * (2 : ℝ) ^ G < ((M : ℕ) : ℝ)) :
    approxLevelWeight weights G ℓ ≤ M := by
  rw [approxLevelWeight_eq_of_sigSum_pos G hpos]
  have hfl_lt : ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ < (M : ℤ) :=
    Int.floor_lt.mpr (by simpa using hlt)
  have hfl_nn := floor_levelExactWeight_mul_nonneg weights G ℓ; omega

private lemma le_approxLevelWeight_of_le_mul {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) {M : ℕ}
    (hle : ((M : ℕ) : ℝ) ≤ levelExactWeight weights ℓ * (2 : ℝ) ^ G) :
    M ≤ approxLevelWeight weights G ℓ := by
  exact_mod_cast le_trans hle (levelExactWeight_mul_le_approxLevelWeight weights G ℓ)

private lemma exists_levelExp_eq_of_levelSigSum_pos {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hpos : 0 < levelSigSum weights ℓ) : ∃ i : Fin fmt.N, fmt.levelExp i = ℓ :=
  fmt.exists_levelExp_eq
    (by by_contra hlt; push Not at hlt; have := levelSigSum_eq_zero_of_lt_eMin weights hlt; omega)
    (by by_contra hge; push Not at hge; have := levelSigSum_eq_zero_of_ge_eMax weights hge; omega)

private lemma levelExactWeight_mul_le_totalExactMass {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) {ℓ : ℤ}
    (hpos : 0 < levelSigSum weights ℓ) :
    levelExactWeight weights ℓ * (2 : ℝ) ^ G ≤ totalExactMass weights G := by
  obtain ⟨i, rfl⟩ := exists_levelExp_eq_of_levelSigSum_pos weights hpos
  exact Finset.single_le_sum (f := fun j : Fin fmt.N ↦
    levelExactWeight weights (fmt.levelExp j) * (2 : ℝ) ^ G)
    (fun j _ ↦ mul_nonneg (levelExactWeight_nonneg weights (fmt.levelExp j)) (by positivity))
    (Finset.mem_univ i)

/-- Initialization global shift `G = L₀ + 1 - b - λ` when inserting the first nonzero weight
into level `λ`. -/
def initShift (p : ShiftSchedule) (lam : ℤ) : ℤ := (p.L₀ : ℤ) + 1 - (p.b : ℤ) - lam

/-- Unfolding formula for `initShift`. -/
lemma initShift_def (p : ShiftSchedule) (lam : ℤ) :
    initShift p lam = (p.L₀ : ℤ) + 1 - (p.b : ℤ) - lam := rfl

/-- Step 1 of the global-shift policy: inserting a single nonzero weight at its top level
`λ` with `initShift p λ` produces a shift that is safe, good (`K`), and strongly good (`L₀`). -/
theorem initShift_isSafe_and_isGood (p : ShiftSchedule) {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (p.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (h1 : activeCount weights = 1) :
    let G := initShift p (topNonemptyLevelExp weights hne)
    IsSafeShift (p.toFloatFormat eMin) weights G ∧
      IsGoodShift (p.toFloatFormat eMin) p.K weights G ∧
      IsStronglyGoodShift (p.toFloatFormat eMin) p.L₀ weights G := by
  classical
  set lam := topNonemptyLevelExp weights hne
  set G := initShift p lam
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp h1
  have hj₀_mem : j₀ ∈ Finset.univ.filter fun j ↦ (weights j).isSome := by
    rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
  rw [Finset.mem_filter] at hj₀_mem
  cases hw₀ : weights j₀ with
  | none => simp [hw₀] at hj₀_mem
  | some w₀ =>
    have hnone : ∀ j ≠ j₀, weights j = none := fun j hj ↦ by
      have hnot : j ∉ Finset.univ.filter fun k ↦ (weights k).isSome := by
        rw [hj₀_eq]; exact Finset.notMem_singleton.mpr hj
      rw [Finset.mem_filter, not_and] at hnot
      cases hwj : weights j with
      | none => rfl
      | some _ => exfalso; exact hnot (Finset.mem_univ j) (by simp [hwj])
    have hss_eq : ∀ r : ℤ, levelSigSum weights r = if w₀.exp = r then w₀.sig else 0 := fun r ↦ by
      rw [levelSigSum_def]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hnone j hj])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp [hw₀]
    have hidx_eq : topNonemptyLevelIdx weights hne = w₀.level := by
      refine le_antisymm ?_ (Finset.le_max' _ _ ((mem_nonemptyLevelIndices_iff weights w₀.level).mpr
        (by rw [hss_eq]; simp [NormalizedWeight.exp_def, w₀.sig_pos])))
      have hmem := Finset.max'_mem (nonemptyLevelIndices weights)
        ((activeCount_pos_iff_nonemptyLevelIndices_nonempty weights).mp hne)
      rw [mem_nonemptyLevelIndices_iff, hss_eq] at hmem
      split_ifs at hmem with heq
      · exact le_of_eq ((p.toFloatFormat eMin).levelExp_injective heq.symm)
      · omega
    have htot_eq : totalApproxWeight weights G = approxLevelWeight weights G lam := by
      change (∑ i : Fin (p.toFloatFormat eMin).N,
        approxLevelWeight weights G ((p.toFloatFormat eMin).levelExp i)) =
        approxLevelWeight weights G lam
      rw [Finset.sum_eq_single w₀.level (fun i _ hi ↦ by
        simp [show levelSigSum weights ((p.toFloatFormat eMin).levelExp i) = 0 by
          rw [hss_eq, NormalizedWeight.exp_def, ite_eq_right
            fun heq ↦ False.elim (hi ((p.toFloatFormat eMin).levelExp_injective heq.symm))]])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
      dsimp only [lam]; rw [topNonemptyLevelExp_def, hidx_eq]
    have hpos := levelSigSum_topNonemptyLevelExp_pos weights hne
    have hlt_sig : levelSigSum weights lam < 2 ^ (p.b - 1 + 1) := by
      have h := levelSigSum_lt_activeCount_mul weights hpos
      rw [h1, one_mul, p.toFloatFormat_b] at h
      rwa [show p.b - 1 + 1 = p.b by have := p.hb; omega]
    obtain ⟨hmass_ge, hmass_lt⟩ := levelExactWeight_mul_between_two_pow (G := G) (k := p.b - 1)
      (M := p.L₀) weights (two_pow_pred_le_levelSigSum_topNonemptyLevelExp weights hne)
      hlt_sig (by dsimp only [G, lam]; rw [initShift_def]; have := p.hb; omega)
    have hstrong : IsStronglyGoodShift (p.toFloatFormat eMin) p.L₀ weights G := by
      change 2 ^ p.L₀ ≤ totalApproxWeight weights G; rw [htot_eq]
      exact le_approxLevelWeight_of_le_mul weights G lam hmass_ge
    exact ⟨by change totalApproxWeight weights G < 2 ^ p.b; rw [htot_eq]
              exact lt_of_le_of_lt (approxLevelWeight_le_of_mul_lt weights G lam hpos hmass_lt)
                (lt_of_lt_of_le (Nat.lt_succ_self _) p.two_pow_L₀_add_one_add_one_le),
      hstrong.isGoodShift p.hKL₀, hstrong⟩

/-- Bucket-overflow downward shift `G_↓ = R - ⌊log₂ SS_ℓ⌋ - ℓ`. -/
def levelOverflowShift (p : ShiftSchedule) (ss_l : ℕ) (ℓ : ℤ) : ℤ :=
  (p.R : ℤ) - (Nat.log 2 ss_l : ℤ) - ℓ

/-- Unfolding formula for `levelOverflowShift`. -/
lemma levelOverflowShift_def (p : ShiftSchedule) (ss_l : ℕ) (ℓ : ℤ) :
    levelOverflowShift p ss_l ℓ = (p.R : ℤ) - (Nat.log 2 ss_l : ℤ) - ℓ := rfl

/-- Real-logarithm form `R - ⌊log₂ SS_ℓ⌋ - ℓ` of `levelOverflowShift` for `0 < SS_ℓ`. -/
theorem levelOverflowShift_eq_floor_logb (p : ShiftSchedule) {ss_l : ℕ} (hpos : 0 < ss_l) (ℓ : ℤ) :
    levelOverflowShift p ss_l ℓ = (p.R : ℤ) - ⌊Real.logb 2 (ss_l : ℝ)⌋ - ℓ := by
  dsimp [levelOverflowShift]
  have h := unitBucketThreshold_eq_floor_logb ieee64FloatFormat 0 hpos
  rw [unitBucketThreshold_def] at h; omega

/-- Step 2 of the global-shift policy: when bucket `ℓ` overflows at `G`, the downward shift
`G' = levelOverflowShift p (levelSigSum weights_new ℓ) ℓ` satisfies `G' < G`, is safe, and is
good (`K`). -/
theorem levelOverflowShift_isSafe_and_isGood (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))}
    {G ℓ : ℤ} (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r ≤ levelSigSum weights_old r)
    (hpos : 0 < levelSigSum weights_new ℓ) (hovf : 2 ^ p.b ≤ approxLevelWeight weights_new G ℓ) :
    let G' := levelOverflowShift p (levelSigSum weights_new ℓ) ℓ
    G' < G ∧ IsSafeShift (p.toFloatFormat eMin) weights_new G' ∧
      IsGoodShift (p.toFloatFormat eMin) p.K weights_new G' := by
  classical
  set k := Nat.log 2 (levelSigSum weights_new ℓ)
  set G' := levelOverflowShift p (levelSigSum weights_new ℓ) ℓ
  obtain ⟨hmass_ge, hmass_lt⟩ := levelExactWeight_mul_between_two_pow (G := G') (M := p.R)
    weights_new (Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos))
    (Nat.lt_pow_succ_log_self (by norm_num) _)
    (by dsimp only [G']; rw [levelOverflowShift_def]; omega)
  have hR_le_A : 2 ^ p.R ≤ totalApproxWeight weights_new G' := by
    exact_mod_cast le_trans hmass_ge
      (le_trans (levelExactWeight_mul_le_totalExactMass weights_new G' hpos)
        (totalExactMass_le_totalApproxWeight weights_new G'))
  have hgood : IsGoodShift (p.toFloatFormat eMin) p.K weights_new G' :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by have := p.hR_ge; omega)) hR_le_A
  have h2b_eq : 2 ^ p.b = 4 * 2 ^ (p.b - 2) := by
    calc 2 ^ p.b = 2 ^ ((p.b - 2) + 2) := by congr 1; have := p.six_le_b; omega
      _ = 4 * 2 ^ (p.b - 2) := by ring
  have h1_le : 1 ≤ 2 ^ (p.b - 2) := Nat.pow_pos (by norm_num)
  have hR1 := p.two_pow_R_add_one_le
  have hlt_G : G' < G := by
    have hfl_nn := floor_levelExactWeight_mul_nonneg weights_new G ℓ
    have hmass_G_ge : ((2 ^ p.b - 1 : ℕ) : ℝ) ≤ levelExactWeight weights_new ℓ * (2 : ℝ) ^ G :=
      le_trans (by exact_mod_cast (by
        rw [approxLevelWeight_eq_of_sigSum_pos (weights := weights_new) G hpos] at hovf; omega :
        ((2 ^ p.b - 1 : ℕ) : ℤ) ≤ ⌊levelExactWeight weights_new ℓ * (2 : ℝ) ^ G⌋)) (Int.floor_le _)
    have hmul_lt := lt_trans hmass_lt
      (lt_of_lt_of_le (by exact_mod_cast (by omega : 2 ^ (p.R + 1) < 2 ^ p.b - 1)) hmass_G_ge)
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp
      (lt_of_mul_lt_mul_left hmul_lt (by rw [levelExactWeight_def]; positivity))
  have hsafe_new : IsSafeShift (p.toFloatFormat eMin) weights_new G' := by
    obtain ⟨i₀, hi₀⟩ := exists_levelExp_eq_of_levelSigSum_pos weights_new hpos
    have hA_i₀ : approxLevelWeight weights_new G' ((p.toFloatFormat eMin).levelExp i₀) ≤
        2 ^ (p.R + 1) := by
      rw [hi₀]; exact approxLevelWeight_le_of_mul_lt weights_new G' ℓ hpos hmass_lt
    set S := (Finset.univ.erase i₀).filter fun i : Fin (p.toFloatFormat eMin).N ↦
      0 < levelSigSum weights_new ((p.toFloatFormat eMin).levelExp i)
    have herase_eq : ∑ i ∈ Finset.univ.erase i₀,
        approxLevelWeight weights_new G' ((p.toFloatFormat eMin).levelExp i) =
        ∑ i ∈ S, approxLevelWeight weights_new G' ((p.toFloatFormat eMin).levelExp i) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ by
        rw [Finset.mem_filter, not_and] at hnot
        simp [show levelSigSum weights_new ((p.toFloatFormat eMin).levelExp i) = 0 by
          have := hnot hi; omega]).symm
    have hdown := sum_approxLevelWeight_downshift_le weights_new G (d := (G - G').toNat)
      (by omega) S (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    rw [show G - ((G - G').toNat : ℤ) = G' by omega] at hdown
    have hA_S_le : ∑ i ∈ S, approxLevelWeight weights_new G ((p.toFloatFormat eMin).levelExp i) ≤
        2 ^ p.b - 1 := by
      have hle_tot : ∑ i ∈ S,
          approxLevelWeight weights_new G ((p.toFloatFormat eMin).levelExp i) ≤
          totalApproxWeight weights_old G := by
        rw [totalApproxWeight_def]
        exact le_trans (Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_erase] at hi
          exact approxLevelWeight_mono_of_levelSigSum_le (hother _ (by
            rw [← hi₀]; exact fun h ↦ hi.1.1 ((p.toFloatFormat eMin).levelExp_injective h))) G)
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      have : totalApproxWeight weights_old G < 2 ^ p.b := by rwa [isSafeShift_iff] at hsafe
      omega
    have hS_card : S.card ≤ p.N - 1 := by
      have h := Finset.card_le_card (Finset.filter_subset
        (fun i : Fin (p.toFloatFormat eMin).N ↦
          0 < levelSigSum weights_new ((p.toFloatFormat eMin).levelExp i)) (Finset.univ.erase i₀))
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h
    have hN_le := p.N_lt_two_pow_b_sub_two
    have htot_split := (Finset.add_sum_erase (Finset.univ (α := Fin (p.toFloatFormat eMin).N))
      (fun i ↦ approxLevelWeight weights_new G' ((p.toFloatFormat eMin).levelExp i))
      (Finset.mem_univ i₀)).symm
    rw [isSafeShift_iff, totalApproxWeight_def, htot_split, herase_eq, p.toFloatFormat_b]; omega
  exact ⟨hlt_G, hsafe_new, hgood⟩

/-- Global-overflow downward shift `G_↓ = G - Δ`. -/
def globalOverflowShift (p : ShiftSchedule) (G : ℤ) : ℤ := G - (p.Δ : ℤ)

/-- Unfolding formula for `globalOverflowShift`. -/
lemma globalOverflowShift_def (p : ShiftSchedule) (G : ℤ) :
    globalOverflowShift p G = G - (p.Δ : ℤ) := rfl

/-- Step 3 of the global-shift policy: when no single bucket overflows (`A_ℓ(G) < 2 ^ b`)
but total approximate weight overflows (`2 ^ b ≤ A(G)`), `G' = globalOverflowShift p G`
satisfies `G' < G`, is safe, and is good (`K`). -/
theorem globalOverflowShift_isSafe_and_isGood (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))}
    {G ℓ : ℤ} (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r ≤ levelSigSum weights_old r)
    (hno_ovf : approxLevelWeight weights_new G ℓ < 2 ^ p.b)
    (hovf : 2 ^ p.b ≤ totalApproxWeight weights_new G) :
    let G' := globalOverflowShift p G
    G' < G ∧ IsSafeShift (p.toFloatFormat eMin) weights_new G' ∧
      IsGoodShift (p.toFloatFormat eMin) p.K weights_new G' := by
  classical
  set G' := globalOverflowShift p G
  have hlt_G : G' < G := by dsimp [G', globalOverflowShift]; have := p.hΔ; omega
  have htot_lt : totalApproxWeight weights_new G < 2 ^ (p.b + 1) := by
    have hpow_add : 2 ^ (p.b + 1) = 2 ^ p.b + 2 ^ p.b := by ring
    have hlt_old : totalApproxWeight weights_old G < 2 ^ p.b := by rwa [isSafeShift_iff] at hsafe
    by_cases hex : ∃ i₀ : Fin (p.toFloatFormat eMin).N, (p.toFloatFormat eMin).levelExp i₀ = ℓ
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsplit := (Finset.add_sum_erase (Finset.univ (α := Fin (p.toFloatFormat eMin).N))
        (fun i ↦ approxLevelWeight weights_new G ((p.toFloatFormat eMin).levelExp i))
        (Finset.mem_univ i₀)).symm
      have herase_le : ∑ i ∈ Finset.univ.erase i₀,
          approxLevelWeight weights_new G ((p.toFloatFormat eMin).levelExp i) ≤
          totalApproxWeight weights_old G := by
        rw [totalApproxWeight_def]
        exact le_trans (Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_erase] at hi
          exact approxLevelWeight_mono_of_levelSigSum_le (hother _ (by
            rw [← hi₀]; exact fun h ↦ hi.1 ((p.toFloatFormat eMin).levelExp_injective h))) G)
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      rw [totalApproxWeight_def, hsplit, hi₀]; omega
    · push Not at hex
      have := totalApproxWeight_mono_of_levelSigSum_le (fun i ↦ hother _ (hex i)) G; omega
  have hsafe_new : IsSafeShift (p.toFloatFormat eMin) weights_new G' := by
    have hdown := totalApproxWeight_downshift_le weights_new G p.Δ
    have hΔ_le : p.Δ ≤ p.b + 1 := by have := p.hR_ge; have := p.hR_lt; omega
    have hdiv_lt := Nat.div_lt_of_lt_mul (by
      rw [← show 2 ^ (p.b + 1) = 2 ^ p.Δ * 2 ^ (p.b + 1 - p.Δ) by
        rw [← Nat.pow_add]; congr 1; omega]
      exact htot_lt)
    have hpow_le := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (by have := p.hΔ; omega : p.b + 1 - p.Δ ≤ p.b - 1)
    have hKb : p.K ≤ p.b - 1 := by have := p.hR_ge; have := p.hΔ; have := p.hR_lt; omega
    have hN_lt : p.N < 2 ^ (p.b - 1) :=
      lt_of_lt_of_le p.N_lt_two_pow_K (Nat.pow_le_pow_right (n := 2) (by norm_num) hKb)
    have h2b : 2 ^ p.b = 2 ^ (p.b - 1) + 2 ^ (p.b - 1) := by
      calc 2 ^ p.b = 2 ^ ((p.b - 1) + 1) := by congr 1; have := p.hb; omega
        _ = 2 ^ (p.b - 1) + 2 ^ (p.b - 1) := by ring
    change totalApproxWeight weights_new G' < 2 ^ p.b; dsimp [G', globalOverflowShift]
    have hfmtN : (p.toFloatFormat eMin).N = p.N := rfl; omega
  have hgood : IsGoodShift (p.toFloatFormat eMin) p.K weights_new G' := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hsub := totalApproxWeight_sub_N_le_totalExactMass weights_new G
    have hovf_r : ((2 ^ p.b : ℕ) : ℝ) ≤ (totalApproxWeight weights_new G : ℝ) := by
      exact_mod_cast hovf
    have hfmtN : ((p.toFloatFormat eMin).N : ℝ) = (p.N : ℝ) := rfl
    have hK_le : ((2 ^ p.K : ℕ) : ℝ) * (2 : ℝ) ^ (p.Δ : ℤ) ≤ totalExactMass weights_new G := by
      have h2 : ((2 ^ p.K : ℕ) : ℝ) * (2 : ℝ) ^ (p.Δ : ℤ) + (p.N : ℝ) ≤ ((2 ^ p.b : ℕ) : ℝ) := by
        rw [← two_pow_nat_cast_real]
        exact_mod_cast (by simpa [pow_add] using p.two_pow_K_add_delta_add_N_le :
          2 ^ p.K * 2 ^ p.Δ + p.N ≤ 2 ^ p.b)
      linarith
    have hK_le_M : ((2 ^ p.K : ℕ) : ℝ) ≤ totalExactMass weights_new G' := by
      rw [show totalExactMass weights_new G' =
        totalExactMass weights_new G * (2 : ℝ) ^ (-(p.Δ : ℤ)) by
          dsimp [G', globalOverflowShift]
          rw [totalExactMass_eq_mul_two_zpow, totalExactMass_eq_mul_two_zpow, mul_assoc,
            ← zpow_add₀ h2ne]; congr 2]
      calc ((2 ^ p.K : ℕ) : ℝ)
          = (((2 ^ p.K : ℕ) : ℝ) * (2 : ℝ) ^ (p.Δ : ℤ)) * (2 : ℝ) ^ (-(p.Δ : ℤ)) := by
              rw [mul_assoc, ← zpow_add₀ h2ne]; simp
        _ ≤ totalExactMass weights_new G * (2 : ℝ) ^ (-(p.Δ : ℤ)) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
    exact_mod_cast le_trans hK_le_M (totalExactMass_le_totalApproxWeight weights_new G')
  exact ⟨hlt_G, hsafe_new, hgood⟩

/-- Combined eager downward shift policy (Steps 2 and 3 of the global-shift policy) after an
update touching level `ℓ`. -/
noncomputable def eagerUpdateShift (p : ShiftSchedule) {eMin : ℤ}
    (weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))) (G ℓ : ℤ) : ℤ :=
  if 2 ^ p.b ≤ approxLevelWeight weights_new G ℓ then
    levelOverflowShift p (levelSigSum weights_new ℓ) ℓ
  else if 2 ^ p.b ≤ totalApproxWeight weights_new G then globalOverflowShift p G else G

/-- Unfolding formula for `eagerUpdateShift`. -/
lemma eagerUpdateShift_def (p : ShiftSchedule) {eMin : ℤ}
    (weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))) (G ℓ : ℤ) :
    eagerUpdateShift p weights_new G ℓ =
      if 2 ^ p.b ≤ approxLevelWeight weights_new G ℓ then
        levelOverflowShift p (levelSigSum weights_new ℓ) ℓ
      else if 2 ^ p.b ≤ totalApproxWeight weights_new G then globalOverflowShift p G
      else G := rfl

private lemma eagerUpdateShift_lt_and_safe (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))} (G ℓ : ℤ)
    (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r ≤ levelSigSum weights_old r) :
    eagerUpdateShift p weights_new G ℓ ≤ G ∧
      IsSafeShift (p.toFloatFormat eMin) weights_new (eagerUpdateShift p weights_new G ℓ) ∧
      (eagerUpdateShift p weights_new G ℓ = G ∨
        IsGoodShift (p.toFloatFormat eMin) p.K weights_new
          (eagerUpdateShift p weights_new G ℓ)) := by
  dsimp [eagerUpdateShift]; split_ifs with h1 h2
  · have hpos : 0 < levelSigSum weights_new ℓ := by
      have h1le : 1 ≤ 2 ^ p.b := Nat.pow_pos (by norm_num)
      exact Nat.pos_of_ne_zero ((approxLevelWeight_eq_zero_iff weights_new G ℓ).not.mp (by omega))
    obtain ⟨hlt, hs, hg⟩ := levelOverflowShift_isSafe_and_isGood p hsafe hother hpos h1
    exact ⟨hlt.le, hs, Or.inr hg⟩
  · obtain ⟨hlt, hs, hg⟩ := globalOverflowShift_isSafe_and_isGood p hsafe hother (not_le.mp h1) h2
    exact ⟨hlt.le, hs, Or.inr hg⟩
  · exact ⟨le_rfl, not_le.mp h2, Or.inl rfl⟩

/-- `eagerUpdateShift` never increases the global shift `G`. -/
lemma eagerUpdateShift_le (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))} (G ℓ : ℤ)
    (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r ≤ levelSigSum weights_old r) :
    eagerUpdateShift p weights_new G ℓ ≤ G :=
  (eagerUpdateShift_lt_and_safe p G ℓ hsafe hother).1

/-- `eagerUpdateShift` preserves safety whenever all levels other than `ℓ` weakly decrease. -/
theorem eagerUpdateShift_isSafe (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))} {G ℓ : ℤ}
    (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r ≤ levelSigSum weights_old r) :
    IsSafeShift (p.toFloatFormat eMin) weights_new (eagerUpdateShift p weights_new G ℓ) :=
  (eagerUpdateShift_lt_and_safe p G ℓ hsafe hother).2.1

/-- `eagerUpdateShift` preserves both safety and goodness (`K`) after an upward update on
level `ℓ` leaving all other levels unchanged. -/
theorem eagerUpdateShift_isSafe_and_isGood (p : ShiftSchedule) {eMin : ℤ}
    {weights_old weights_new : ι → Option (NormalizedWeight (p.toFloatFormat eMin))} {G ℓ : ℤ}
    (hsafe : IsSafeShift (p.toFloatFormat eMin) weights_old G)
    (hgood : IsGoodShift (p.toFloatFormat eMin) p.K weights_old G)
    (hinc : levelSigSum weights_old ℓ ≤ levelSigSum weights_new ℓ)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r = levelSigSum weights_old r) :
    let G' := eagerUpdateShift p weights_new G ℓ
    IsSafeShift (p.toFloatFormat eMin) weights_new G' ∧
      IsGoodShift (p.toFloatFormat eMin) p.K weights_new G' := by
  obtain ⟨_, hs, hcase⟩ := eagerUpdateShift_lt_and_safe p G ℓ hsafe (fun r hr ↦ (hother r hr).le)
  refine ⟨hs, hcase.elim (fun heq ↦ ?_) id⟩
  rw [heq]; refine le_trans hgood (totalApproxWeight_mono_of_levelSigSum_le (fun i ↦ ?_) G)
  by_cases hi : (p.toFloatFormat eMin).levelExp i = ℓ
  · rw [hi]; exact hinc
  · exact (hother _ hi).symm.le

/-- Step 4 of the global-shift policy: any downward update or deletion preserving `G` preserves
safety. -/
theorem deletion_preserves_safety {fmt : FloatFormat}
    {weights_old weights_new : ι → Option (NormalizedWeight fmt)} {G : ℤ}
    (hss : ∀ i : Fin fmt.N, levelSigSum weights_new (fmt.levelExp i) ≤
      levelSigSum weights_old (fmt.levelExp i))
    (hsafe : IsSafeShift fmt weights_old G) : IsSafeShift fmt weights_new G :=
  hsafe.mono_levelSigSum hss

/-- Specialization of `deletion_preserves_safety` to deleting item `j`
(`Function.update weights j none`). -/
theorem deletion_update_preserves_safety [DecidableEq ι] {fmt : FloatFormat}
    (weights : ι → Option (NormalizedWeight fmt)) (j : ι) {G : ℤ}
    (hsafe : IsSafeShift fmt weights G) : IsSafeShift fmt (Function.update weights j none) G :=
  deletion_preserves_safety (fun _ ↦ levelSigSum_erase_le weights j _) hsafe

private def delWitnessWeights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)
  | 0 => some ⟨⟨1074, by decide⟩, 2 ^ 63, by decide, by decide⟩
  | 1 => some ⟨⟨0, by decide⟩, 2 ^ 63, by decide, by decide⟩

/-- Concrete IEEE-64 witness showing that deleting an item at fixed shift `G` preserves safety
while losing `IsGoodShift`. -/
theorem exists_deletion_loses_goodness :
    ∃ (weights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)) (j : Fin 2) (G : ℤ),
      IsSafeShift ieee64FloatFormat weights G ∧
      IsGoodShift ieee64FloatFormat ieee64ShiftSchedule.K weights G ∧
      IsSafeShift ieee64FloatFormat (Function.update weights j none) G ∧
      ¬ IsGoodShift ieee64FloatFormat ieee64ShiftSchedule.K (Function.update weights j none) G := by
  refine ⟨delWitnessWeights, 0, 32, ?_⟩
  have hexp1 : ieee64FloatFormat.levelExp ⟨1074, by decide⟩ = -63 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hexp0 : ieee64FloatFormat.levelExp ⟨0, by decide⟩ = -1137 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hss_before : ∀ i : Fin ieee64FloatFormat.N,
      levelSigSum delWitnessWeights (ieee64FloatFormat.levelExp i) =
        if i.val = 1074 then 2 ^ 63 else if i.val = 0 then 2 ^ 63 else 0 := fun i ↦ by
    rw [levelSigSum_def, Fin.sum_univ_two]; dsimp [delWitnessWeights]
    simp only [NormalizedWeight.exp_def, FloatFormat.levelExp_inj, Fin.ext_iff]; split_ifs <;> omega
  have hss_after : ∀ i : Fin ieee64FloatFormat.N,
      levelSigSum (Function.update delWitnessWeights 0 none) (ieee64FloatFormat.levelExp i) =
        if i.val = 0 then 2 ^ 63 else 0 := fun i ↦ by
    rw [levelSigSum_def, Fin.sum_univ_two]
    change itemLevelSig none (ieee64FloatFormat.levelExp i) +
      itemLevelSig (delWitnessWeights 1) (ieee64FloatFormat.levelExp i) = _
    dsimp [delWitnessWeights]
    simp only [zero_add, NormalizedWeight.exp_def, FloatFormat.levelExp_inj, Fin.ext_iff]
    split_ifs <;> omega
  have hA1 : approxLevelWeight delWitnessWeights 32 (-63) = 2 ^ 32 + 1 := by
    rw [← hexp1, approxLevelWeight_eq_of_sigSum_pos 32 (by rw [hss_before]; norm_num),
      show levelExactWeight delWitnessWeights (ieee64FloatFormat.levelExp ⟨1074, by decide⟩) *
        (2 : ℝ) ^ (32 : ℤ) = ((2 ^ 32 : ℕ) : ℝ) by
        rw [levelExactWeight_def, hss_before]; simp only [↓reduceIte]
        rw [hexp1, mul_assoc, ← zpow_add₀ (by norm_num),
          show (-63 + 32 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        push_cast; norm_num, Int.floor_natCast]; simp
  have hA0 : ∀ w : Fin 2 → Option (NormalizedWeight ieee64FloatFormat),
      levelSigSum w (-1137) = 2 ^ 63 → approxLevelWeight w 32 (-1137) = 1 := fun w hw ↦ by
    rw [approxLevelWeight_eq_of_sigSum_pos 32 (by rw [hw]; norm_num),
      show ⌊levelExactWeight w (-1137) * (2 : ℝ) ^ (32 : ℤ)⌋ = 0 by
        rw [Int.floor_eq_zero_iff, levelExactWeight_def, hw, mul_assoc, ← zpow_add₀ (by norm_num),
          two_pow_nat_cast_real]
        exact ⟨by positivity, by rw [← zpow_add₀ (by norm_num)]
                                 exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)⟩]; simp
  have htot_before : totalApproxWeight delWitnessWeights 32 = 2 ^ 32 + 2 := by
    rw [totalApproxWeight_def, ← Finset.sum_subset (Finset.subset_univ
        ({⟨0, by decide⟩, ⟨1074, by decide⟩} : Finset (Fin ieee64FloatFormat.N))) (fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [approxLevelWeight_eq_zero_iff, hss_before]
      simp [show i.val ≠ 1074 from fun h ↦ hi.2 (Fin.ext h),
        show i.val ≠ 0 from fun h ↦ hi.1 (Fin.ext h)]),
      Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h),
      hexp0, hexp1, hA0 _ (by rw [← hexp0, hss_before]; simp), hA1]; ring
  have htot_after : totalApproxWeight (Function.update delWitnessWeights 0 none) 32 = 1 := by
    rw [totalApproxWeight_def, Finset.sum_eq_single ⟨0, by decide⟩ (fun i _ hi ↦ by
      rw [approxLevelWeight_eq_zero_iff, hss_after]
      simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))),
      hexp0, hA0 _ (by rw [← hexp0, hss_after]; simp)]
  exact ⟨by rw [isSafeShift_iff, htot_before, ieee64FloatFormat_b]; norm_num,
    by rw [isGoodShift_iff, htot_before, ieee64ShiftSchedule_K]; norm_num,
    by rw [isSafeShift_iff, htot_after, ieee64FloatFormat_b]; norm_num,
    by rw [isGoodShift_iff, htot_after, ieee64ShiftSchedule_K]; norm_num⟩

/-- Lazy upward shift `G_↑ = L + 1 - b - ⌊log₂(max{E, 1})⌋ - λ` before sampling. -/
noncomputable def lazyIncreaseShift (p : ShiftSchedule) {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (p.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) : ℤ :=
  (p.L : ℤ) + 1 - (p.b : ℤ) -
    (Nat.log 2 (max (coarseEstimator weights (topNonemptyLevelExp weights hne)) 1) : ℤ) -
    topNonemptyLevelExp weights hne

/-- Unfolding formula for `lazyIncreaseShift`. -/
lemma lazyIncreaseShift_def (p : ShiftSchedule) {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (p.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) :
    lazyIncreaseShift p weights hne =
      (p.L : ℤ) + 1 - (p.b : ℤ) -
        (Nat.log 2 (max (coarseEstimator weights (topNonemptyLevelExp weights hne)) 1) : ℤ) -
        topNonemptyLevelExp weights hne := rfl

/-- Upper bound `A(G_↑) < (b + 10) * 2 ^ L` for the lazy upward shift. -/
theorem lazyIncreaseShift_totalApproxWeight_lt (p : ShiftSchedule) {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (p.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (hact : activeCount weights ≤ 2 ^ p.b) :
    totalApproxWeight weights (lazyIncreaseShift p weights hne) < (p.b + 10) * 2 ^ p.L := by
  set lam := topNonemptyLevelExp weights hne; set E := coarseEstimator weights lam
  set m := max E 1; set t := Nat.log 2 m; set G_up := lazyIncreaseShift p weights hne
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hlam_lt : lam < (p.toFloatFormat eMin).eMin + ((p.toFloatFormat eMin).N : ℤ) := by
    dsimp only [lam]; rw [topNonemptyLevelExp_def]
    exact (p.toFloatFormat eMin).levelExp_lt_eMax (topNonemptyLevelIdx weights hne)
  have hY_lt := tailNormalizedMass_lt_coarseEstimator_add weights hact hlam_lt
  have hY_upper : tailNormalizedMass weights lam <
      (2 : ℝ) ^ ((t + 1 : ℕ) : ℤ) + ((p.b : ℝ) + 7) := by
    have hE_le_m : (E : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left E 1
    have hm_lt_r : (m : ℝ) < (2 : ℝ) ^ ((t + 1 : ℕ) : ℤ) := by
      rw [← two_pow_nat_cast_real]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have : ((p.toFloatFormat eMin).b : ℝ) = (p.b : ℝ) := rfl; linarith
  have hexp_sum : G_up + lam + ((p.toFloatFormat eMin).b : ℤ) - 1 = (p.L : ℤ) - (t : ℤ) := by
    change (p.L : ℤ) + 1 - (p.b : ℤ) - (t : ℤ) - lam + lam +
      ((p.toFloatFormat eMin).b : ℤ) - 1 = (p.L : ℤ) - (t : ℤ)
    rw [p.toFloatFormat_b]; omega
  have hM_lt : totalExactMass weights G_up < ((p.b : ℝ) + 9) * (2 : ℝ) ^ (p.L : ℤ) := by
    rw [totalExactMass_eq_mul_tailNormalizedMass weights hne G_up, hexp_sum]
    calc (2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ)) * tailNormalizedMass weights lam
        < (2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ)) *
            ((2 : ℝ) ^ ((t + 1 : ℕ) : ℤ) + ((p.b : ℝ) + 7)) :=
          mul_lt_mul_of_pos_left hY_upper (by positivity)
      _ = 2 * (2 : ℝ) ^ (p.L : ℤ) + ((p.b : ℝ) + 7) * (2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ)) := by
            rw [mul_add, ← zpow_add₀ h2ne, mul_comm ((2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ))),
              show ((p.L : ℤ) - (t : ℤ)) + ((t + 1 : ℕ) : ℤ) = (p.L : ℤ) + 1 by push_cast; omega,
              zpow_add₀ h2ne, zpow_one, mul_comm]
      _ ≤ ((p.b : ℝ) + 9) * (2 : ℝ) ^ (p.L : ℤ) := by
            have := mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (by omega : (p.L : ℤ) - (t : ℤ) ≤ p.L))
              (by positivity : (0 : ℝ) ≤ (p.b : ℝ) + 7); linarith
  have hA_sub := totalApproxWeight_sub_N_le_totalExactMass weights G_up
  have hN_lt_L : (p.N : ℝ) < (2 : ℝ) ^ (p.L : ℤ) := by
    rw [← two_pow_nat_cast_real]
    exact_mod_cast lt_of_lt_of_le p.N_lt_two_pow_K
      (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_trans p.hKL₀ p.hL₀L))
  have hA_lt_r : (totalApproxWeight weights G_up : ℝ) < (((p.b + 10) * 2 ^ p.L : ℕ) : ℝ) := by
    have hfmtN : ((p.toFloatFormat eMin).N : ℝ) = (p.N : ℝ) := rfl
    rw [show (((p.b + 10) * 2 ^ p.L : ℕ) : ℝ) = ((p.b : ℝ) + 10) * (2 : ℝ) ^ (p.L : ℤ) by
      push_cast; simp]; linarith
  exact_mod_cast hA_lt_r

/-- Step 5 of the global-shift policy: `lazyIncreaseShift` restores a shift `G_↑` that is
both safe and strongly good (`L`). -/
theorem lazyIncreaseShift_isSafe_and_isStronglyGood (p : ShiftSchedule) {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (p.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (hact : activeCount weights ≤ 2 ^ p.b) :
    let G_up := lazyIncreaseShift p weights hne
    IsSafeShift (p.toFloatFormat eMin) weights G_up ∧
      IsStronglyGoodShift (p.toFloatFormat eMin) p.L weights G_up := by
  set lam := topNonemptyLevelExp weights hne; set E := coarseEstimator weights lam
  set m := max E 1; set t := Nat.log 2 m; set G_up := lazyIncreaseShift p weights hne
  have hm_le_Y : (m : ℝ) ≤ tailNormalizedMass weights lam := by
    dsimp [m]; rcases le_total E 1 with h | h
    · rw [max_eq_right h]; simpa using one_le_tailNormalizedMass weights hne
    · rw [max_eq_left h]; exact coarseEstimator_le_tailNormalizedMass weights
        ((p.toFloatFormat eMin).levelExp_lt_eMax (topNonemptyLevelIdx weights hne))
  have h2t_le_m : (2 : ℝ) ^ (t : ℤ) ≤ (m : ℝ) := by
    rw [← two_pow_nat_cast_real]
    exact Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by have := le_max_right E 1; omega))
  have h2t_le_Y : (2 : ℝ) ^ (t : ℤ) ≤ tailNormalizedMass weights lam := le_trans h2t_le_m hm_le_Y
  have hexp_sum : G_up + lam + ((p.toFloatFormat eMin).b : ℤ) - 1 = (p.L : ℤ) - (t : ℤ) := by
    change (p.L : ℤ) + 1 - (p.b : ℤ) - (t : ℤ) - lam + lam +
      ((p.toFloatFormat eMin).b : ℤ) - 1 = (p.L : ℤ) - (t : ℤ)
    rw [p.toFloatFormat_b]; omega
  have hM_ge : ((2 ^ p.L : ℕ) : ℝ) ≤ totalExactMass weights G_up := by
    rw [totalExactMass_eq_mul_tailNormalizedMass weights hne G_up, hexp_sum,
      two_pow_nat_cast_real]
    calc (2 : ℝ) ^ (p.L : ℤ)
        = (2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ)) * (2 : ℝ) ^ (t : ℤ) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      _ ≤ (2 : ℝ) ^ ((p.L : ℤ) - (t : ℤ)) * tailNormalizedMass weights lam :=
            mul_le_mul_of_nonneg_left h2t_le_Y (by positivity)
  exact ⟨lt_trans (lazyIncreaseShift_totalApproxWeight_lt p weights hne hact)
    p.b_add_ten_mul_two_pow_L_lt,
    by exact_mod_cast le_trans hM_ge (totalExactMass_le_totalApproxWeight weights G_up)⟩

/-- Concrete IEEE-64 bounds `2 ^ 46 ≤ A(G_↑) < (64 + 10) * 2 ^ 46 < 2 ^ 53` after a lazy
upward shift. -/
theorem ieee64_lazyIncrease_bounds {eMin : ℤ}
    (weights : ι → Option (NormalizedWeight (ieee64ShiftSchedule.toFloatFormat eMin)))
    (hne : 0 < activeCount weights) (hact : activeCount weights ≤ 2 ^ 64) :
    let G_up := lazyIncreaseShift ieee64ShiftSchedule weights hne
    2 ^ 46 ≤ totalApproxWeight weights G_up ∧
      totalApproxWeight weights G_up < (64 + 10) * 2 ^ 46 ∧
      (64 + 10) * 2 ^ 46 < 2 ^ 53 :=
  ⟨(lazyIncreaseShift_isSafe_and_isStronglyGood ieee64ShiftSchedule weights hne hact).2,
    lazyIncreaseShift_totalApproxWeight_lt ieee64ShiftSchedule weights hne hact, by norm_num⟩

/-- Concrete IEEE-64 rejection-overhead bounds `N / (2 ^ K - N) < 2 ^ (-20)` for good shifts and
`N / (2 ^ L - N) < 2 ^ (-34)` for strongly good shifts (`N = 2098`, `K = 32`, `L = 46`). -/
theorem ieee64_good_and_stronglyGood_overhead_lt :
    (ieee64FloatFormat.N : ℝ) / ((2 : ℝ) ^ ieee64ShiftSchedule.K - (ieee64FloatFormat.N : ℝ)) <
        (2 : ℝ) ^ (-20 : ℤ) ∧
      (ieee64FloatFormat.N : ℝ) / ((2 : ℝ) ^ ieee64ShiftSchedule.L - (ieee64FloatFormat.N : ℝ)) <
        (2 : ℝ) ^ (-34 : ℤ) := by
  rw [ieee64FloatFormat_N, ieee64ShiftSchedule_K, ieee64ShiftSchedule_L]; norm_num

end GlobalShiftPolicy

/-! ### Unit-Bucket Threshold and `2b`-Level Update Bound -/

section UnitThresholdAndBound

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Levels strictly below `θ(G, z) = -b - G - ⌊log₂ z⌋` are unit buckets (`0` or `1`). -/
theorem approxLevelWeight_eq_unit_of_lt_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (G ℓ : ℤ) (hℓ : ℓ < unitBucketThreshold fmt G (activeCount weights)) :
    approxLevelWeight weights G ℓ = if levelSigSum weights ℓ = 0 then 0 else 1 := by
  set t := Nat.log 2 (activeCount weights)
  have hss_lt_z : levelSigSum weights ℓ < activeCount weights * 2 ^ fmt.b := by
    by_cases h0 : levelSigSum weights ℓ = 0
    · rw [h0]; exact Nat.mul_pos hne (Nat.pow_pos (by norm_num))
    · exact levelSigSum_lt_activeCount_mul weights (Nat.pos_of_ne_zero h0)
  have hss_lt : (levelSigSum weights ℓ : ℝ) < (2 : ℝ) ^ ((t + 1 + fmt.b : ℕ) : ℤ) := by
    rw [← two_pow_nat_cast_real]; refine Nat.cast_lt.mpr ?_; rw [pow_add]
    exact lt_trans hss_lt_z (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_pos (by norm_num)))
  have hexp_le : ℓ + G ≤ -((t + 1 + fmt.b : ℕ) : ℤ) := by
    rw [unitBucketThreshold_def] at hℓ; push_cast; omega
  have hmass_lt : levelExactWeight weights ℓ * (2 : ℝ) ^ G < 1 := by
    rw [levelExactWeight_mul_two_zpow]
    calc (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ (ℓ + G)
        ≤ (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ (-((t + 1 + fmt.b : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hexp_le)
            (Nat.cast_nonneg _)
      _ < (2 : ℝ) ^ ((t + 1 + fmt.b : ℕ) : ℤ) * (2 : ℝ) ^ (-((t + 1 + fmt.b : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right hss_lt (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  rw [approxLevelWeight_def, Int.floor_eq_zero_iff.mpr
    ⟨mul_nonneg (levelExactWeight_nonneg weights ℓ) (by positivity), hmass_lt⟩]; simp

/-- Levels strictly below `min (θ(G, z)) (θ(G', z))` have identical unit-bucket approximate
weights `A_ℓ(G) = A_ℓ(G') ∈ {0, 1}` under a shift change from `G` to `G'`. -/
theorem approxLevelWeight_eq_of_lt_min_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (G G' ℓ : ℤ)
    (hℓ : ℓ < min (unitBucketThreshold fmt G (activeCount weights))
      (unitBucketThreshold fmt G' (activeCount weights))) :
    approxLevelWeight weights G ℓ = approxLevelWeight weights G' ℓ ∧
      (approxLevelWeight weights G ℓ = 0 ∨ approxLevelWeight weights G ℓ = 1) := by
  have h1 := approxLevelWeight_eq_unit_of_lt_threshold weights hne G ℓ
    (lt_of_lt_of_le hℓ (min_le_left _ _))
  have h2 := approxLevelWeight_eq_unit_of_lt_threshold weights hne G' ℓ
    (lt_of_lt_of_le hℓ (min_le_right _ _))
  refine ⟨h1.trans h2.symm, ?_⟩; rw [h1]; split_ifs <;> simp

private lemma topNonemptyLevelExp_add_safe_le_zero
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    {G : ℤ} (hsafe : IsSafeShift fmt weights G) :
    topNonemptyLevelExp weights hne + G ≤ 0 := by
  set lam := topNonemptyLevelExp weights hne
  have hA_lt : approxLevelWeight weights G lam < 2 ^ fmt.b :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i : Fin fmt.N ↦ approxLevelWeight weights G (fmt.levelExp i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (topNonemptyLevelIdx weights hne))) hsafe
  have hmass_lt : levelExactWeight weights lam * (2 : ℝ) ^ G < (2 : ℝ) ^ (fmt.b : ℤ) :=
    lt_trans (approxLevelWeight_bounds_of_pos G (levelSigSum_topNonemptyLevelExp_pos weights hne)).2
      (by simpa using (by exact_mod_cast hA_lt :
        (approxLevelWeight weights G lam : ℝ) < ((2 ^ fmt.b : ℕ) : ℝ)))
  have hsig_r : (2 : ℝ) ^ ((fmt.b : ℤ) - 1) ≤ (levelSigSum weights lam : ℝ) := by
    rw [← two_pow_pred_cast_real fmt.hb]
    exact_mod_cast two_pow_pred_le_levelSigSum_topNonemptyLevelExp weights hne
  have hpow_lt : (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + (lam + G)) < (2 : ℝ) ^ (fmt.b : ℤ) := by
    calc (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + (lam + G))
        = (2 : ℝ) ^ ((fmt.b : ℤ) - 1) * (2 : ℝ) ^ (lam + G) := zpow_add₀ (by norm_num) _ _
      _ ≤ (levelSigSum weights lam : ℝ) * (2 : ℝ) ^ (lam + G) :=
            mul_le_mul_of_nonneg_right hsig_r (by positivity)
      _ = levelExactWeight weights lam * (2 : ℝ) ^ G :=
            (levelExactWeight_mul_two_zpow weights G lam).symm
      _ < (2 : ℝ) ^ (fmt.b : ℤ) := hmass_lt
  have hexp_lt := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hpow_lt; omega

private lemma topNonemptyLevelExp_sub_two_mul_b_add_one_le_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (hact : activeCount weights < 2 ^ fmt.b) {G : ℤ}
    (hsafe : IsSafeShift fmt weights G) :
    topNonemptyLevelExp weights hne - 2 * (fmt.b : ℤ) + 1 ≤
      unitBucketThreshold fmt G (activeCount weights) := by
  have hlamG := topNonemptyLevelExp_add_safe_le_zero weights hne hsafe
  have hlog_lt : Nat.log 2 (activeCount weights) < fmt.b := by
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hge
    have := Nat.pow_log_le_self 2 (Nat.ne_of_gt hne); omega
  rw [unitBucketThreshold_def]; omega

private lemma card_filter_levelExp_between_le (fmt : FloatFormat) (lo hi : ℤ) (k : ℕ)
    (hk : hi - lo + 1 ≤ (k : ℤ)) :
    (Finset.univ.filter fun i : Fin fmt.N ↦ lo ≤ fmt.levelExp i ∧ fmt.levelExp i ≤ hi).card ≤
      k := by
  classical
  set F := Finset.univ.filter fun i : Fin fmt.N ↦ lo ≤ fmt.levelExp i ∧ fmt.levelExp i ≤ hi
  let φ : Fin fmt.N → ℕ := fun i ↦ (fmt.levelExp i - lo).toNat
  have hsub : F.image φ ⊆ Finset.range k := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hiF, rfl⟩
    rw [Finset.mem_filter] at hiF; rw [Finset.mem_range]; dsimp [φ]; omega
  have hinj : Set.InjOn φ F := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    dsimp [φ] at heq; exact fmt.levelExp_injective (by omega)
  exact le_trans (Finset.card_image_of_injOn hinj).symm.le
    (le_trans (Finset.card_le_card hsub) (Finset.card_range k).le)

private lemma card_filter_le_two_mul_b_of_threshold
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (P : Fin fmt.N → Prop) [DecidablePred P] {θ : ℤ}
    (hθ : topNonemptyLevelExp weights hne - 2 * (fmt.b : ℤ) + 1 ≤ θ)
    (hlo : ∀ i, P i → θ ≤ fmt.levelExp i)
    (hhi : ∀ i, P i → fmt.levelExp i ≤ topNonemptyLevelExp weights hne) :
    (Finset.univ.filter P).card ≤ 2 * fmt.b := by
  set lam := topNonemptyLevelExp weights hne
  exact le_trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_trans hθ (hlo i (Finset.mem_filter.mp hi).2),
      hhi i (Finset.mem_filter.mp hi).2⟩)
    (card_filter_levelExp_between_le fmt (lam - 2 * (fmt.b : ℤ) + 1) lam (2 * fmt.b) (by omega))

/-- At any safe shift `G` with `0 < z < 2 ^ b`, at most `2b` levels have non-unit bucket size
`1 < A_ℓ(G)`. -/
theorem card_nonunit_levels_of_safe
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (hact : activeCount weights < 2 ^ fmt.b) {G : ℤ} (hsafe : IsSafeShift fmt weights G) :
    (Finset.univ.filter fun i : Fin fmt.N ↦
      1 < approxLevelWeight weights G (fmt.levelExp i)).card ≤ 2 * fmt.b := by
  classical
  refine card_filter_le_two_mul_b_of_threshold weights hne _
    (topNonemptyLevelExp_sub_two_mul_b_add_one_le_threshold weights hne hact hsafe)
    (fun i hi ↦ by
      by_contra hlt; push Not at hlt
      have h := approxLevelWeight_eq_unit_of_lt_threshold weights hne G _ hlt
      split_ifs at h <;> omega)
    (fun i hi ↦ by
      by_contra hgt; push Not at hgt
      simp [levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights hne hgt] at hi)

/-- At most `2b` levels can have different approximate weights between any two safe shifts `G`
and `G'` on the same weight configuration. -/
theorem card_approxLevelWeight_ne_of_safe_pair (weights : ι → Option (NormalizedWeight fmt))
    (hact : activeCount weights < 2 ^ fmt.b) {G G' : ℤ}
    (hsafe : IsSafeShift fmt weights G) (hsafe' : IsSafeShift fmt weights G') :
    (Finset.univ.filter fun i : Fin fmt.N ↦
      approxLevelWeight weights G (fmt.levelExp i) ≠
        approxLevelWeight weights G' (fmt.levelExp i)).card ≤ 2 * fmt.b := by
  classical
  by_cases hne : 0 < activeCount weights
  · have hsafe_H : IsSafeShift fmt weights (max G G') := by
      rcases le_total G G' with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
    have hθ := topNonemptyLevelExp_sub_two_mul_b_add_one_le_threshold weights hne hact hsafe_H
    rw [← min_unitBucketThreshold_eq] at hθ
    refine card_filter_le_two_mul_b_of_threshold weights hne _ hθ
      (fun i hi ↦ by
        by_contra hlt; push Not at hlt
        exact hi (approxLevelWeight_eq_of_lt_min_threshold weights hne G G' _ hlt).1)
      (fun i hi ↦ by
        by_contra hgt; push Not at hgt
        simp [levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights hne hgt] at hi)
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_not.mpr (by
      simp [show levelSigSum weights (fmt.levelExp i) = 0 by
        by_contra hne0
        have := (activeCount_pos_iff_nonemptyLevelIndices_nonempty weights).mpr
          ⟨i, (mem_nonemptyLevelIndices_iff weights i).mpr (Nat.pos_of_ne_zero hne0)⟩
        omega]))]; exact Nat.zero_le _

private lemma approxLevelWeight_congr_sigSum {w₁ w₂ : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ}
    (h : levelSigSum w₁ ℓ = levelSigSum w₂ ℓ) (G : ℤ) :
    approxLevelWeight w₁ G ℓ = approxLevelWeight w₂ G ℓ := by
  rw [approxLevelWeight_def, approxLevelWeight_def, levelExactWeight_def, levelExactWeight_def, h]

private def levelItemCount (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ ∃ w, weights j = some w ∧ w.level = i).card

private lemma sum_levelItemCount_eq_activeCount (weights : ι → Option (NormalizedWeight fmt)) :
    ∑ i : Fin fmt.N, levelItemCount weights i = activeCount weights := by
  classical
  dsimp [levelItemCount]; rw [activeCount_def]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hw : weights j with
  | none => simp
  | some w =>
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, exists_eq_left']
    rw [Finset.sum_eq_single w.level (fun i _ hi ↦ by simp [hi.symm])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp

private lemma levelSigSum_lt_levelItemCount_mul (weights : ι → Option (NormalizedWeight fmt))
    (i : Fin fmt.N) (hpos : 0 < levelSigSum weights (fmt.levelExp i)) :
    levelSigSum weights (fmt.levelExp i) < levelItemCount weights i * 2 ^ fmt.b := by
  classical
  have h2b : 1 ≤ 2 ^ fmt.b := Nat.pow_pos (by norm_num)
  have hsum_le : levelSigSum weights (fmt.levelExp i) ≤
      levelItemCount weights i * (2 ^ fmt.b - 1) :=
    calc levelSigSum weights (fmt.levelExp i)
        ≤ ∑ j : ι, (if ∃ w, weights j = some w ∧ w.level = i then 2 ^ fmt.b - 1 else 0) :=
            Finset.sum_le_sum fun j _ ↦ by
              cases hw : weights j with
              | none => simp
              | some w =>
                simp only [itemLevelSig_some, NormalizedWeight.exp_def, FloatFormat.levelExp_inj,
                  Option.some.injEq, exists_eq_left']
                split_ifs with heq <;> [exact Nat.le_pred_of_lt w.sig_lt; exact Nat.zero_le _]
      _ = levelItemCount weights i * (2 ^ fmt.b - 1) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  have hcnt_pos : 0 < levelItemCount weights i := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hsum_le; omega
  exact lt_of_le_of_lt hsum_le (Nat.mul_lt_mul_of_pos_left (by omega) hcnt_pos)

private lemma two_pow_le_sum_two_pow_add_one {b : ℕ} (hb : 2 ≤ b) :
    2 ^ b ≤ ∑ k ∈ Finset.range b, (2 ^ k + 1) := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 1 with rfl | hne
    · norm_num [Finset.sum_range_succ]
    · rw [Finset.sum_range_succ]; have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have := ih (by omega); omega

/-- Maximum `2b` updated level summaries under an eager downward shift (`G' ≤ G`) during a
single-level update touching level `ℓ`. -/
theorem card_approxLevelWeight_ne_eagerDecrease
    (weights_old weights_new : ι → Option (NormalizedWeight fmt))
    {G G' ℓ : ℤ}
    (hsafe_old : IsSafeShift fmt weights_old G)
    (hG : G' ≤ G)
    (hact_new : activeCount weights_new < 2 ^ fmt.b)
    (hother : ∀ r ≠ ℓ, levelSigSum weights_new r = levelSigSum weights_old r) :
    (Finset.univ.filter fun i : Fin fmt.N ↦
      approxLevelWeight weights_old G (fmt.levelExp i) ≠
        approxLevelWeight weights_new G' (fmt.levelExp i)).card ≤ 2 * fmt.b := by
  classical
  set D := Finset.univ.filter fun i : Fin fmt.N ↦
    approxLevelWeight weights_old G (fmt.levelExp i) ≠
      approxLevelWeight weights_new G' (fmt.levelExp i)
  set U := D.filter fun i : Fin fmt.N ↦ fmt.levelExp i ≠ ℓ
  set T := D.filter fun i : Fin fmt.N ↦ ¬ (fmt.levelExp i ≠ ℓ)
  have hD_card : D.card = U.card + T.card :=
    (Finset.card_filter_add_card_filter_not (s := D) fun i ↦ fmt.levelExp i ≠ ℓ).symm
  have hT_le : T.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    rw [Finset.mem_filter, not_not] at hi₁ hi₂
    exact fmt.levelExp_injective (hi₁.2.trans hi₂.2.symm)
  have hU_le : U.card ≤ 2 * fmt.b - 1 := by
    by_cases hU_emp : U = ∅
    · rw [hU_emp, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨i_wit, hi_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hU_emp
    have hpos_of_U : ∀ i ∈ U, 0 < levelSigSum weights_old (fmt.levelExp i) := fun i hi ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hi; by_contra h0; push Not at h0
      exact hi.1.2 (by simp [show levelSigSum weights_old (fmt.levelExp i) = 0 by omega,
        hother _ hi.2])
    have hne_old : 0 < activeCount weights_old :=
      (activeCount_pos_iff_nonemptyLevelIndices_nonempty weights_old).mpr
        ⟨i_wit, (mem_nonemptyLevelIndices_iff weights_old i_wit).mpr (hpos_of_U i_wit hi_wit)⟩
    have hne_new : 0 < activeCount weights_new :=
      (activeCount_pos_iff_nonemptyLevelIndices_nonempty weights_new).mpr
        ⟨i_wit, (mem_nonemptyLevelIndices_iff weights_new i_wit).mpr
          (by rw [hother _ (Finset.mem_filter.mp hi_wit).2]; exact hpos_of_U i_wit hi_wit)⟩
    by_cases hb1 : fmt.b = 1
    · suffices hU1 : U.card ≤ 1 by omega
      rw [Finset.card_le_one]; intro i₁ hi₁ i₂ hi₂; by_contra hne_i
      have hA₁ : 1 ≤ approxLevelWeight weights_old G (fmt.levelExp i₁) := by
        rw [approxLevelWeight_eq_of_sigSum_pos G (hpos_of_U i₁ hi₁)]; omega
      have hA₂ : 1 ≤ approxLevelWeight weights_old G (fmt.levelExp i₂) := by
        rw [approxLevelWeight_eq_of_sigSum_pos G (hpos_of_U i₂ hi₂)]; omega
      have hle_tot := le_trans (le_of_eq (Finset.sum_pair
        (f := fun i : Fin fmt.N ↦ approxLevelWeight weights_old G (fmt.levelExp i)) hne_i).symm)
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      have : ∑ i : Fin fmt.N, approxLevelWeight weights_old G (fmt.levelExp i) < 2 ^ 1 := by
        have h := hsafe_old; rwa [isSafeShift_iff, totalApproxWeight_def, hb1] at h
      omega
    · have hb2 : 2 ≤ fmt.b := by have := fmt.hb; omega
      set lam_old := topNonemptyLevelExp weights_old hne_old
      have hlamG : lam_old + G ≤ 0 :=
        topNonemptyLevelExp_add_safe_le_zero weights_old hne_old hsafe_old
      have hlog_new : Nat.log 2 (activeCount weights_new) ≤ fmt.b - 1 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (n := 2) (by norm_num)
          (by omega : fmt.b ≤ Nat.log 2 (activeCount weights_new))
        have := Nat.pow_log_le_self 2 (Nat.ne_of_gt hne_new); omega
      have hU_mem : ∀ i ∈ U,
          unitBucketThreshold fmt G (activeCount weights_new) ≤ fmt.levelExp i ∧
            fmt.levelExp i ≤ lam_old := fun i hi ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hi
        exact ⟨by by_contra hlt; push Not at hlt
                  have hmin : fmt.levelExp i <
                      min (unitBucketThreshold fmt G (activeCount weights_new))
                        (unitBucketThreshold fmt G' (activeCount weights_new)) := by
                    rw [min_unitBucketThreshold_eq]; rw [unitBucketThreshold_def] at hlt ⊢; omega
                  exact hi.1.2 ((approxLevelWeight_congr_sigSum (hother _ hi.2) G).symm.trans
                    (approxLevelWeight_eq_of_lt_min_threshold weights_new hne_new G G' _ hmin).1),
          by by_contra hgt; push Not at hgt
             exact hi.1.2 (by simp [levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights_old
               hne_old hgt, hother _ hi.2])⟩
      have hU_bound : ∀ (lo : ℤ) (k : ℕ), (∀ i ∈ U, lo ≤ fmt.levelExp i) →
          lam_old - lo + 1 ≤ (k : ℤ) → U.card ≤ k := fun lo k hlo hk ↦
        le_trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlo i hi, (hU_mem i hi).2⟩)
          (card_filter_levelExp_between_le fmt lo lam_old k hk)
      rcases lt_or_eq_of_le hlamG with hneg | hzero
      · exact hU_bound (lam_old - 2 * (fmt.b : ℤ) + 2) (2 * fmt.b - 1) (fun i hi ↦ by
          have := (hU_mem i hi).1; rw [unitBucketThreshold_def] at this; omega) (by omega)
      · have hU_le_2b : U.card ≤ 2 * fmt.b :=
          hU_bound (lam_old - 2 * (fmt.b : ℤ) + 1) (2 * fmt.b) (fun i hi ↦ by
            have := (hU_mem i hi).1; rw [unitBucketThreshold_def] at this; omega) (by omega)
        by_contra hnot_lt; push Not at hnot_lt
        let ψ : Fin fmt.N → ℕ := fun i ↦ (lam_old - fmt.levelExp i).toNat
        have hψ_img : U.image ψ = Finset.range (2 * fmt.b) :=
          Finset.eq_of_subset_of_card_le (fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨i, hiU, rfl⟩
            have ⟨hb1', hb2'⟩ := hU_mem i hiU; rw [unitBucketThreshold_def] at hb1'
            rw [Finset.mem_range]; dsimp [ψ]; omega)
            (by rw [Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq ↦ by
                  have hb₁ := (hU_mem i₁ (Finset.mem_coe.mp hi₁)).2
                  have hb₂ := (hU_mem i₂ (Finset.mem_coe.mp hi₂)).2
                  dsimp [ψ] at heq; exact fmt.levelExp_injective (by omega)),
                Finset.card_range]; omega)
        have hex_k : ∀ k : ℕ, k < fmt.b →
            ∃ i ∈ U, fmt.levelExp i = lam_old - ((fmt.b + k : ℕ) : ℤ) := fun k hk ↦ by
          rcases Finset.mem_image.mp (by rw [hψ_img, Finset.mem_range]; omega :
            fmt.b + k ∈ U.image ψ) with ⟨i, hiU, hψi⟩
          have hb := hU_mem i hiU; dsimp [ψ] at hψi; exact ⟨i, hiU, by omega⟩
        choose g hg_mem hg_exp using fun x : Fin fmt.b ↦ hex_k x.val x.isLt
        have hg_inj : Function.Injective g := fun x₁ x₂ heq ↦ by
          have h1' := hg_exp x₁; have h2' := hg_exp x₂; rw [heq] at h1'; ext; omega
        have hg_cnt : ∀ x : Fin fmt.b,
            2 ^ x.val + 1 ≤ levelItemCount weights_new (g x) := fun x ↦ by
          have hiU := hg_mem x; have hpos_old := hpos_of_U (g x) hiU
          rw [Finset.mem_filter, Finset.mem_filter] at hiU
          have hpos_new : 0 < levelSigSum weights_new (fmt.levelExp (g x)) :=
            (hother _ hiU.2) ▸ hpos_old
          have hgt1 : 1 < approxLevelWeight weights_old G (fmt.levelExp (g x)) := by
            by_contra hle1; push Not at hle1
            have hA1 : approxLevelWeight weights_old G (fmt.levelExp (g x)) = 1 := by
              rw [approxLevelWeight_eq_of_sigSum_pos G hpos_old] at hle1 ⊢; omega
            have hge1 : 1 ≤ approxLevelWeight weights_new G' (fmt.levelExp (g x)) := by
              rw [approxLevelWeight_eq_of_sigSum_pos G' hpos_new]; omega
            have := le_trans (approxLevelWeight_mono_shift weights_new hG _)
              (by rw [approxLevelWeight_congr_sigSum (hother _ hiU.2) G, hA1])
            exact hiU.1.2 (by omega)
          have hmass_ge1 : (1 : ℝ) ≤ levelExactWeight weights_old (fmt.levelExp (g x)) *
              (2 : ℝ) ^ G := by
            have h2' : (2 : ℝ) ≤ (approxLevelWeight weights_old G (fmt.levelExp (g x)) : ℝ) :=
              Nat.ofNat_le_cast.mpr hgt1
            linarith [(approxLevelWeight_bounds_of_pos G hpos_old).1]
          rw [levelExactWeight_mul_two_zpow, show fmt.levelExp (g x) + G =
            -((fmt.b + x.val : ℕ) : ℤ) by rw [hg_exp x]; omega, zpow_neg, zpow_natCast,
            ← div_eq_mul_inv, one_le_div (by positivity)] at hmass_ge1
          have hpow_le_ss : 2 ^ (fmt.b + x.val) ≤
              levelSigSum weights_old (fmt.levelExp (g x)) := by exact_mod_cast hmass_ge1
          have hpow_lt_cnt : 2 ^ x.val * 2 ^ fmt.b <
              levelItemCount weights_new (g x) * 2 ^ fmt.b := by
            rw [← Nat.pow_add, Nat.add_comm]
            refine lt_of_le_of_lt ?_ (levelSigSum_lt_levelItemCount_mul weights_new (g x) hpos_new)
            rwa [hother _ hiU.2]
          have := Nat.lt_of_mul_lt_mul_right hpow_lt_cnt; omega
        have hsum_le : ∑ k ∈ Finset.range fmt.b, (2 ^ k + 1) ≤ activeCount weights_new := by
          rw [Finset.sum_range (fun k ↦ 2 ^ k + 1), ← sum_levelItemCount_eq_activeCount weights_new]
          exact le_trans (Finset.sum_le_sum fun x _ ↦ hg_cnt x)
            (le_trans (Finset.sum_image (f := levelItemCount weights_new)
                (fun x _ y _ h ↦ hg_inj h)).symm.le
              (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
        have := two_pow_le_sum_two_pow_add_one hb2; omega
  have hb_pos : 1 ≤ fmt.b := fmt.hb; omega

end UnitThresholdAndBound

/-! ### Level-Summary Restoration Rules -/

section SummaryRepair

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Downward-shift summary repair (low band): levels strictly below `θ(G', z)` flatten to unit
buckets `0` or `1`. -/
theorem repair_downward_shift_low (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) {G' ℓ : ℤ}
    (hhi : ℓ < unitBucketThreshold fmt G' (activeCount weights)) :
    approxLevelWeight weights G' ℓ = if levelSigSum weights ℓ = 0 then 0 else 1 :=
  approxLevelWeight_eq_unit_of_lt_threshold weights hne G' ℓ hhi

/-- Downward-shift summary repair (high band): levels at or above `θ(G', z)` rescale directly
from `A_ℓ(G)` via `⌊(A_ℓ(G) - 1) / 2 ^ (G - G')⌋ + 1`. -/
theorem repair_downward_shift_high (weights : ι → Option (NormalizedWeight fmt))
    {G' G : ℤ} (hG : G' < G) (ℓ : ℤ) :
    approxLevelWeight weights G' ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else (approxLevelWeight weights G ℓ - 1) / 2 ^ (G - G').toNat + 1 :=
  approxLevelWeight_downshift_eq weights hG.le ℓ

/-- Combined downward-shift summary repair: for `G' < G`, every level `ℓ ≥ θ(G, z)` lies
either in `[θ(G, z), θ(G', z))` (unit bucket) or in `[θ(G', z), ∞)` (exact downward rescaling
from `A_ℓ(G)`). -/
theorem repair_downward_shift (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) {G' G ℓ : ℤ} (hG : G' < G)
    (hℓ : unitBucketThreshold fmt G (activeCount weights) ≤ ℓ) :
    (unitBucketThreshold fmt G (activeCount weights) ≤ ℓ ∧
        ℓ < unitBucketThreshold fmt G' (activeCount weights) ∧
        approxLevelWeight weights G' ℓ = if levelSigSum weights ℓ = 0 then 0 else 1) ∨
      (unitBucketThreshold fmt G' (activeCount weights) ≤ ℓ ∧
        approxLevelWeight weights G' ℓ =
          if levelSigSum weights ℓ = 0 then 0
          else (approxLevelWeight weights G ℓ - 1) / 2 ^ (G - G').toNat + 1) := by
  rcases lt_or_ge ℓ (unitBucketThreshold fmt G' (activeCount weights)) with hlt | hge
  · exact Or.inl ⟨hℓ, hlt, repair_downward_shift_low weights hne hlt⟩
  · exact Or.inr ⟨hge, repair_downward_shift_high weights hG ℓ⟩

/-- Upward-shift summary repair (middle band): levels strictly below `η(G') = -b - G'` depend
only on the upper `b` bits `H_ℓ = SS_ℓ / 2 ^ b`. -/
theorem repair_upward_shift_low (weights : ι → Option (NormalizedWeight fmt))
    {G' ℓ : ℤ} (hhi : ℓ < upperHalfThreshold fmt G') :
    approxLevelWeight weights G' ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else (levelSigSum weights ℓ / 2 ^ fmt.b) / 2 ^ (-(ℓ + G' + (fmt.b : ℤ))).toNat + 1 :=
  approxLevelWeight_upperHalf_eq_of_lt_threshold weights G' hhi

/-- Upward-shift summary repair (high band): levels at or above `η(G') = -b - G'` are
recomputed directly from the full exact level weight `W_ℓ`. -/
theorem repair_upward_shift_high (weights : ι → Option (NormalizedWeight fmt)) (G' ℓ : ℤ) :
    approxLevelWeight weights G' ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else Int.toNat ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G'⌋ + 1 :=
  approxLevelWeight_def weights G' ℓ

/-- Combined upward-shift summary repair: for `G < G'`, every level `ℓ ∈ [θ(G', z), λ]` lies
either in `[θ(G', z), η(G'))` (upper-half recomputation) or in `[η(G'), λ]` (full-sum
recomputation). -/
theorem repair_upward_shift (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) {G G' ℓ : ℤ} (hG : G < G')
    (hlo : unitBucketThreshold fmt G' (activeCount weights) ≤ ℓ)
    (hhi : ℓ ≤ topNonemptyLevelExp weights hne) :
    min (unitBucketThreshold fmt G (activeCount weights))
        (unitBucketThreshold fmt G' (activeCount weights)) =
      unitBucketThreshold fmt G' (activeCount weights) ∧
    ((unitBucketThreshold fmt G' (activeCount weights) ≤ ℓ ∧
        ℓ < upperHalfThreshold fmt G' ∧
        approxLevelWeight weights G' ℓ =
          if levelSigSum weights ℓ = 0 then 0
          else (levelSigSum weights ℓ / 2 ^ fmt.b) / 2 ^ (-(ℓ + G' + (fmt.b : ℤ))).toNat + 1) ∨
      (upperHalfThreshold fmt G' ≤ ℓ ∧ ℓ ≤ topNonemptyLevelExp weights hne ∧
        approxLevelWeight weights G' ℓ =
          if levelSigSum weights ℓ = 0 then 0
          else Int.toNat ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G'⌋ + 1)) := by
  refine ⟨by rw [min_unitBucketThreshold_eq, max_eq_right hG.le], ?_⟩
  rcases lt_or_ge ℓ (upperHalfThreshold fmt G') with hlt | hge
  · exact Or.inl ⟨hlo, hlt, repair_upward_shift_low weights hlt⟩
  · exact Or.inr ⟨hge, hhi, repair_upward_shift_high weights G' ℓ⟩

end SummaryRepair

end Papers.arxiv_2506_14062
