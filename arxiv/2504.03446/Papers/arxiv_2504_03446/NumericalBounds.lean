module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import Papers.arxiv_2504_03446.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2504_03446.ConvexTail
import Papers.arxiv_2504_03446.PrefixSeries
import Papers.arxiv_2504_03446.PrefixTruncation
import Papers.arxiv_2504_03446.QuadratureBounds

/-!
# Certified Numerical Bounds for `upperBound 1`, `upperBound 2`, `lowerBound 1`, and `c`

Formalizes the certified numerical estimates of Section 1 (`main.tex:85`) of Noah Lebowitz-Lockard,
*On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`):
- `upperBound_one_bounds`: `0.444 < upperBound 1 < 0.445`, showing that the literal $k = 1$
  upper bound slightly exceeds $0.444$ (`upperBound_one_gt_0444_counterexample`);
- `upperBound_two_le_0444`: $k = 2$ yields `upperBound 2 ≤ 0.444`, establishing the paper's
  claimed upper bound `erdosLoxtonConst ≤ 0.444`;
- `lowerBound_one_ge_0349`: sharpened brackets from `QuadratureBounds` yield
  `0.349 ≤ lowerBound 1`;
- `erdosLoxtonConst_numerical_bounds`: `0.349 ≤ erdosLoxtonConst ≤ 0.444`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

private lemma neg_two_div_bounds :
    2 / ((102 / 59 : ℝ) * 1.81897) <
        -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) ∧
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) <
        2 / ((121 / 70 : ℝ) * 1.81655) := by
  have hρ_lo := Real.kalmarConstant_gt_121_div_70
  have hρ_hi := Real.kalmarConstant_lt_102_div_59
  have hdz_lo := Real.neg_deriv_riemannZeta_kalmarConstant_ge
  have hdz_hi := Real.neg_deriv_riemannZeta_kalmarConstant_le
  have hρ_pos : 0 < Real.kalmarConstant := by linarith
  have hdz_pos : 0 < -(deriv riemannZeta (Real.kalmarConstant : ℂ)).re :=
    Real.neg_deriv_riemannZeta_kalmarConstant_pos
  have heq :
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) =
        2 / (Real.kalmarConstant * (-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) := by
    ring
  rw [heq]
  have hden_hi :
      Real.kalmarConstant * (-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re) <
        (102 / 59 : ℝ) * 1.81897 := by
    calc
      Real.kalmarConstant * (-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re)
          ≤ Real.kalmarConstant * 1.81897 := mul_le_mul_of_nonneg_left hdz_hi hρ_pos.le
      _ < (102 / 59 : ℝ) * 1.81897 := mul_lt_mul_of_pos_right hρ_hi (by norm_num)
  have hden_lo :
      (121 / 70 : ℝ) * 1.81655 <
        Real.kalmarConstant * (-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hρ_lo (by norm_num : (0 : ℝ) < 1.81655))
      (mul_le_mul_of_nonneg_left hdz_lo hρ_pos.le)
  exact ⟨div_lt_div_of_pos_left two_pos (mul_pos hρ_pos hdz_pos) hden_hi,
    div_lt_div_of_pos_left two_pos (by positivity) hden_lo⟩

/-- Certified bounds for `upperBound 1`: `0.444 < upperBound 1 < 0.445`. -/
theorem upperBound_one_bounds :
    (0.444 : ℝ) < upperBound 1 ∧ upperBound 1 < (0.445 : ℝ) := by
  have h2_lo : (213 / 706 : ℝ) < (2 : ℝ) ^ (-Real.kalmarConstant) :=
    (le_rpow_neg_div (x := (2 : ℝ)) (r := 213 / 706) 102 59 (by norm_num)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg Real.kalmarConstant_lt_102_div_59))
  have h2_hi : (2 : ℝ) ^ (-Real.kalmarConstant) < (293 / 971 : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (neg_lt_neg Real.kalmarConstant_gt_121_div_70)).trans_le
      (rpow_neg_div_le (x := (2 : ℝ)) (r := 293 / 971) 121 70 (by norm_num))
  have ⟨hc_lo, hc_hi⟩ := neg_two_div_bounds
  have heq :
      upperBound 1 =
        (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) := by
    rw [upperBound_one_eq]; ring
  rw [heq]
  have hf_lo : (1 - 293 / 971 : ℝ) < 1 - (2 : ℝ) ^ (-Real.kalmarConstant) := by linarith
  have hf_hi : 1 - (2 : ℝ) ^ (-Real.kalmarConstant) < (1 - 213 / 706 : ℝ) := by linarith
  have hmul_lo :
      (2 / ((102 / 59 : ℝ) * 1.81897)) * (1 - 293 / 971) <
        (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) :=
    mul_lt_mul hc_lo hf_lo.le (by norm_num) (by positivity)
  have hmul_hi :
      (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) <
        (2 / ((121 / 70 : ℝ) * 1.81655)) * (1 - 213 / 706) :=
    mul_lt_mul hc_hi hf_hi.le (by linarith [hf_lo]) (by positivity)
  norm_num at hmul_lo hmul_hi
  exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that the literal `k = 1` upper bound strictly exceeds `0.444`. -/
theorem upperBound_one_gt_0444_counterexample : (0.444 : ℝ) < upperBound 1 :=
  upperBound_one_bounds.1

/-- Certified `k = 2` upper bound `upperBound 2 ≤ 0.444`, establishing `c ≤ 0.444`. -/
theorem upperBound_two_le_0444 : upperBound 2 ≤ (0.444 : ℝ) := by
  let e1 : ℕ ≃ {m : ℕ // 1 < m} :=
    { toFun := fun n ↦ ⟨n + 2, by omega⟩
      invFun := fun m ↦ m.1 - 2
      left_inv := fun _ ↦ by dsimp only; omega
      right_inv := fun m ↦ by ext; dsimp only; have := m.2; omega }
  have hs1 : HasSum (fun m : {m : ℕ // 1 < m} ↦ (m.1 : ℝ) ^ (-Real.kalmarConstant)) 1 := by
    refine ((e1.symm.hasSum_iff (f := fun n ↦ ((n + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant))).2
      Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one).congr_fun fun m ↦ ?_
    have hm : m.1 - 2 + 2 = m.1 := by have := m.2; omega
    change (m.1 : ℝ) ^ (-Real.kalmarConstant) = ((m.1 - 2 + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant)
    rw [hm]
  have hs3 :
      HasSum (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant))
        (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) := by
    have h := (hasSum_nat_add_iff' 1).2 Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one
    rw [Finset.sum_range_one, zero_add] at h
    norm_num at h
    exact h.congr_fun fun n ↦ by congr 1; push_cast; ring
  have hs2 :
      HasSum (fun m : {m : ℕ // 1 < m} ↦ ((m.1 + 1 : ℕ) : ℝ) ^ (-Real.kalmarConstant))
        (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) := by
    refine ((e1.symm.hasSum_iff
      (f := fun n ↦ ((n + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant))).2 hs3).congr_fun fun m ↦ ?_
    have hm : m.1 - 2 + 3 = m.1 + 1 := by have := m.2; omega
    change ((m.1 + 1 : ℕ) : ℝ) ^ (-Real.kalmarConstant) =
      ((m.1 - 2 + 3 : ℕ) : ℝ) ^ (-Real.kalmarConstant)
    rw [hm]
  have hmul :
      Summable (fun p : {m : ℕ // 1 < m} × {m : ℕ // 1 < m} ↦
        (p.1.1 : ℝ) ^ (-Real.kalmarConstant) * ((p.2.1 + 1 : ℕ) : ℝ) ^ (-Real.kalmarConstant)) :=
    hs1.summable.mul_of_nonneg hs2.summable
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hprod :
      HasSum (fun p : {m : ℕ // 1 < m} × {m : ℕ // 1 < m} ↦
        (p.1.1 : ℝ) ^ (-Real.kalmarConstant) * ((p.2.1 + 1 : ℕ) : ℝ) ^ (-Real.kalmarConstant))
        (1 * (1 - (2 : ℝ) ^ (-Real.kalmarConstant))) :=
    hs1.mul hs2 hmul
  let e2 : RatioTuple 2 ≃ {m : ℕ // 1 < m} × {m : ℕ // 1 < m} :=
    { toFun := fun d ↦ (d 0, d 1)
      invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      left_inv := fun d ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  have hg :
      HasSum (fun d : RatioTuple 2 ↦ (prefixProdSum d) ^ (-Real.kalmarConstant))
        (1 - (2 : ℝ) ^ (-Real.kalmarConstant)) := by
    rw [one_mul] at hprod
    refine ((e2.hasSum_iff).2 hprod).congr_fun fun d ↦ ?_
    have hps : prefixProdSum d = ((d 0).1 : ℝ) * (((d 1).1 + 1 : ℕ) : ℝ) := by
      rw [prefixProdSum_def, prefixProdSumNat_succ, prefixProdSumNat_succ, prefixProdSumNat_zero,
        zero_add, prefixProdNat_def, prefixProdNat_def, Fin.prod_univ_one, Fin.prod_univ_two]
      push_cast
      dsimp only [Function.comp_def, Fin.castSucc_zero]
      ring
    rw [hps, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rfl
  let d₂₂ : RatioTuple 2 := fun _ ↦ ⟨2, by decide⟩
  let h : RatioTuple 2 → ℝ := fun d ↦ if d = d₂₂ then (6 : ℝ) ^ (-Real.kalmarConstant) -
    (7 : ℝ) ^ (-Real.kalmarConstant) else 0
  have hh : HasSum h ((6 : ℝ) ^ (-Real.kalmarConstant) - (7 : ℝ) ^ (-Real.kalmarConstant)) :=
    hasSum_ite_eq d₂₂ _
  have hsub := hg.sub hh
  have hle_sum :
      (∑' d : RatioTuple 2, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) ≤
        1 - (2 : ℝ) ^ (-Real.kalmarConstant) - (6 : ℝ) ^ (-Real.kalmarConstant) +
          (7 : ℝ) ^ (-Real.kalmarConstant) := by
    have hsumm := summable_add_prefixProdSum_rpow_neg (k := 2) (by decide) zero_le_one
    refine (hasSum_le (fun d ↦ ?_) hsumm.hasSum hsub).trans_eq (by ring)
    by_cases hd : d = d₂₂
    · subst hd
      have h6 : prefixProdSum d₂₂ = 6 := by
        rw [prefixProdSum_def, prefixProdSumNat_succ, prefixProdSumNat_succ, prefixProdSumNat_zero,
          zero_add, prefixProdNat_def, prefixProdNat_def, Fin.prod_univ_one, Fin.prod_univ_two]
        simp [d₂₂]
      simp [h, h6]
      norm_num
    · simp only [h, hd, ↓reduceIte, sub_zero]
      exact Real.rpow_le_rpow_of_nonpos (prefixProdSum_pos (by decide) d) (by linarith)
        (neg_nonpos.2 (zero_lt_one.trans Real.one_lt_kalmarConstant).le)
  have h2_lo : (213 / 706 : ℝ) < (2 : ℝ) ^ (-Real.kalmarConstant) :=
    (le_rpow_neg_div (x := (2 : ℝ)) (r := 213 / 706) 102 59 (by norm_num)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg Real.kalmarConstant_lt_102_div_59))
  have h3_lo : (436 / 2913 : ℝ) < (3 : ℝ) ^ (-Real.kalmarConstant) :=
    (le_rpow_neg_div (x := (3 : ℝ)) (r := 436 / 2913) 102 59 (by norm_num)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg Real.kalmarConstant_lt_102_div_59))
  have h6_lo : (213 / 706 : ℝ) * (436 / 2913) ≤ (6 : ℝ) ^ (-Real.kalmarConstant) :=
    le_rpow_neg_mul h2_lo.le h3_lo.le
  have h7_hi : (7 : ℝ) ^ (-Real.kalmarConstant) ≤ (85 / 2456 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg Real.kalmarConstant_gt_121_div_70.le)).trans
      (rpow_neg_div_le (x := (7 : ℝ)) (r := 85 / 2456) 121 70 (by norm_num))
  have hsum_bd :
      (∑' d : RatioTuple 2, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) ≤
        1 - (213 / 706 : ℝ) - (213 / 706 : ℝ) * (436 / 2913) + (85 / 2456 : ℝ) := by
    linarith
  have hsum_nonneg :
      0 ≤ ∑' d : RatioTuple 2, (1 + prefixProdSum d) ^ (-Real.kalmarConstant) :=
    (tsum_add_prefixProdSum_rpow_neg_pos (by decide : 1 ≤ 2) zero_le_one).le
  have hmul_hi :
      upperBound 2 ≤
        (2 / ((121 / 70 : ℝ) * 1.81655)) *
          (1 - (213 / 706 : ℝ) - (213 / 706 : ℝ) * (436 / 2913) + (85 / 2456 : ℝ)) := by
    rw [upperBound_def]
    exact mul_le_mul neg_two_div_bounds.2.le hsum_bd hsum_nonneg (by positivity)
  linarith [show (2 / ((121 / 70 : ℝ) * 1.81655)) *
    (1 - (213 / 706 : ℝ) - (213 / 706 : ℝ) * (436 / 2913) + (85 / 2456 : ℝ)) ≤ 0.444 by norm_num]

/-- Certified lower bound `(0.349 : ℝ) ≤ lowerBound 1`. -/
theorem lowerBound_one_ge_0349 : (0.349 : ℝ) ≤ lowerBound 1 := by
  let δ₀ : ℝ := 1 / 18000
  let s₁ : ℝ := 121 / 70 + 1 / 9000
  have hρ_lo := kalmarConstant_gt_s0
  have hρ_hi := kalmarConstant_lt_s1
  have hdz_hi := neg_deriv_kalmarConstant_le_tight
  have hdz_pos := Real.neg_deriv_riemannZeta_kalmarConstant_pos
  have hρ_pos : 0 < Real.kalmarConstant := by linarith
  have h2_hi :
      (2 : ℝ) ^ (-Real.kalmarConstant) ≤
        (1965 / 6512 : ℝ) / (1 + (1 / 18000 : ℝ) * (693147 / 1000000)) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hρ_lo.le)).trans ?_
    refine (rpow_neg_split_upper (x := (2 : ℝ)) (p := 121 / 70) (δ := δ₀)
      (by norm_num) (by norm_num [δ₀])).trans ?_
    exact div_le_div₀ (by norm_num) (rpow_neg_div_le 121 70 (by norm_num))
      (by norm_num) (by dsimp only [δ₀]; linarith [Real.log_two_gt_d9])
  have h3_hi :
      (3 : ℝ) ^ (-Real.kalmarConstant) ≤
        (2171 / 14501 : ℝ) / (1 + (1 / 18000 : ℝ) * (1098612 / 1000000)) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hρ_lo.le)).trans ?_
    refine (rpow_neg_split_upper (x := (3 : ℝ)) (p := 121 / 70) (δ := δ₀)
      (by norm_num) (by norm_num [δ₀])).trans ?_
    exact div_le_div₀ (by norm_num) (rpow_neg_div_le 121 70 (by norm_num))
      (by norm_num) (by dsimp only [δ₀]; linarith [Real.log_three_gt_d9])
  have hc_lo :
      2 / (s₁ * 1.81841) ≤
        -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) := by
    rw [show -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) =
      2 / (Real.kalmarConstant * (-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hρ_pos hdz_pos)
      (mul_le_mul hρ_hi.le hdz_hi hdz_pos.le (by norm_num [s₁]))
  have hfac_lo :
      1 - (1965 / 6512 : ℝ) / (1 + (1 / 18000 : ℝ) * (693147 / 1000000)) -
          (2171 / 14501 : ℝ) / (1 + (1 / 18000 : ℝ) * (1098612 / 1000000)) ≤
        1 - (2 : ℝ) ^ (-Real.kalmarConstant) - (3 : ℝ) ^ (-Real.kalmarConstant) := by
    linarith
  have heq :
      lowerBound 1 =
        (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (1 - (2 : ℝ) ^ (-Real.kalmarConstant) - (3 : ℝ) ^ (-Real.kalmarConstant)) := by
    rw [lowerBound_one_eq]; ring
  have hmul :
      (2 / (s₁ * 1.81841)) *
          (1 - (1965 / 6512 : ℝ) / (1 + (1 / 18000 : ℝ) * (693147 / 1000000)) -
            (2171 / 14501 : ℝ) / (1 + (1 / 18000 : ℝ) * (1098612 / 1000000))) ≤
        lowerBound 1 := by
    rw [heq]
    exact mul_le_mul hc_lo hfac_lo (by norm_num) (by positivity)
  have hq : (0.349 : ℝ) ≤
      (2 / (s₁ * 1.81841)) *
        (1 - (1965 / 6512 : ℝ) / (1 + (1 / 18000 : ℝ) * (693147 / 1000000)) -
          (2171 / 14501 : ℝ) / (1 + (1 / 18000 : ℝ) * (1098612 / 1000000))) := by
    norm_num [s₁]
  exact hq.trans hmul

/-- Main numerical bounds for the Erdős–Loxton constant: `0.349 ≤ erdosLoxtonConst ≤ 0.444`. -/
theorem erdosLoxtonConst_numerical_bounds :
    (0.349 : ℝ) ≤ erdosLoxtonConst ∧ erdosLoxtonConst ≤ (0.444 : ℝ) :=
  ⟨lowerBound_one_ge_0349.trans (lowerBound_le_erdosLoxtonConst le_rfl),
    (erdosLoxtonConst_le_upperBound (by decide)).trans upperBound_two_le_0444⟩

end Papers.arxiv_2504_03446
