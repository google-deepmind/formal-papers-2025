/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Papers.arxiv_2507_05966.Corollary33NoUncorrSetup

/-!
# Counterexample for Corollary 3.3 Without `HasUncorrelatedUpdateGrad` (`arXiv:2507.05966v1`)

Concrete counterexample (`not_adam_convergence_with_conditions_without_uncorr`) showing that
**even after correcting all algebraic typos** (`effectiveNoise`, cancelling `d^{1/2}` and writing
`√C₃` in Case 1, and using `2 * 512^{1/4}`, `(F(x₀) - F*)^{1/4}`, and `Ĉ₃` in the denominator in
Case 2), both Corollary 3.3 Case 1 and Case 2 fail on `EuclideanSpace ℝ (Fin 2)` over
`Fin 2 → Bool` under all standing hypotheses (Assumptions A, B.3, conditional and unconditional C.3,
pathwise and expected Condition 1, coordinatewise `iIndepFun` and `IdentDistrib` for Condition 2,
Condition 3, exact Case 2 optimal schedules, and `hT_ge`) when `HasUncorrelatedUpdateGrad` is
omitted.

## Main declarations

- `Papers.arxiv_2507_05966.not_adam_convergence_with_conditions_without_uncorr`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`, Section 3, Corollary 3.3,
lines 474–502, Eqs. (12)–(13), and Appendix C, lines 1044–1052).

## Formalization Notes

See `README.md#formalization-notes` (Item 5).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

section CexWithoutUncorrelated

private lemma cexUnc_grad_norm_le (t : ℕ) (ω : Fin 2 → Bool) :
    ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ≤ 80000 * Real.sqrt 2 := by
  rw [cexUncF_grad, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h0 : ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 0)‖ ^ 2 ≤ 80000 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    have hb := cexUncPhiDeriv_bounds ((adamIterate cexUncCfg 0 cexUncGrad t ω) 0)
    exact sq_le_sq' (by linarith) (by linarith)
  have h1 : ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 1)‖ ^ 2 ≤ 80000 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    have hb := cexUncPhiDeriv_bounds ((adamIterate cexUncCfg 0 cexUncGrad t ω) 1)
    exact sq_le_sq' (by linarith) (by linarith)
  refine (Real.sqrt_le_sqrt (add_le_add h0 h1)).trans_eq ?_
  rw [show (80000 : ℝ) ^ 2 + 80000 ^ 2 = 2 * 80000 ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma cexUnc_grad_norm_ge_of_false {t : ℕ} (ht_lo : 160000 ≤ t) (ht_hi : t < 1000000)
    (ω : Fin 2 → Bool) (hfalse : ω 0 = false ∨ ω 1 = false) :
    80000 ≤ ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ := by
  rw [cexUncF_grad, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hsq : ∀ j : Fin 2, ω j = false →
      (80000 : ℝ) ^ 2 ≤ ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) j)‖ ^ 2 := by
    intro j hj
    rw [cexUncIterate_apply_eq, hj]
    have hx_lo := cexUnc_false_ge_80000 ht_lo ht_hi.le
    have hx_hi := (cexUnc_false_trajectory t ht_hi.le).2.1
    rw [cexUncPhiDeriv_plateau hx_lo hx_hi, Real.norm_eq_abs]
    norm_num
  have hle : (80000 : ℝ) ^ 2 ≤
      ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 0)‖ ^ 2 +
        ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 1)‖ ^ 2 := by
    rcases hfalse with h0 | h1
    · linarith [hsq 0 h0, sq_nonneg ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 1)‖]
    · linarith [hsq 1 h1, sq_nonneg ‖cexUncPhiDeriv ((adamIterate cexUncCfg 0 cexUncGrad t ω) 0)‖]
  calc (80000 : ℝ) = Real.sqrt (80000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hle

private lemma cexUnc_hC0_path :
    HasPathwiseGradNormRatioBound 900 1000000 cexUncF
      (adamIterate cexUncCfg 0 cexUncGrad) := by
  refine ⟨by norm_num, fun ω ↦ ?_⟩
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hgoal :
      ((∑ t ∈ Finset.range 1000000,
          ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2) : ℝ) ≤
        (81 / 100 : ℝ) *
          (∑ t ∈ Finset.range 1000000,
            ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖) ^ 2 := by
    by_cases hfalse : ω 0 = false ∨ ω 1 = false
    · have hsum_sq :
          ∑ t ∈ Finset.range 1000000,
            ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2 ≤
          (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 := by
        calc ∑ t ∈ Finset.range 1000000,
              ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
            ≤ ∑ _t ∈ Finset.range 1000000, (80000 * Real.sqrt 2) ^ 2 :=
              Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                (cexUnc_grad_norm_le t ω) 2
          _ = (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 := by simp
      have hsum_lin :
          (840000 * 80000 : ℝ) ≤
            ∑ t ∈ Finset.range 1000000,
              ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ := by
        have hsub : Finset.Ico 160000 1000000 ⊆ Finset.range 1000000 := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          exact Finset.mem_range.mpr ht.2
        have h1 :
            ∑ _t ∈ Finset.Ico 160000 1000000, (80000 : ℝ) ≤
              ∑ t ∈ Finset.Ico 160000 1000000,
                ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [Finset.mem_Ico] at ht
            exact cexUnc_grad_norm_ge_of_false ht.1 ht.2 ω hfalse
        have h2 :
            ∑ t ∈ Finset.Ico 160000 1000000,
              ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ≤
            ∑ t ∈ Finset.range 1000000,
              ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ norm_nonneg _
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
        norm_num at h1
        linarith
      have hsq_ge : (840000 * 80000 : ℝ) ^ 2 ≤
          (∑ t ∈ Finset.range 1000000,
            ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hsum_lin 2
      have hnum : (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 ≤
          (81 / 100 : ℝ) * (840000 * 80000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    · have h0t : ω 0 = true := by cases h : ω 0 <;> [exact absurd (Or.inl h) hfalse; rfl]
      have h1t : ω 1 = true := by cases h : ω 1 <;> [exact absurd (Or.inr h) hfalse; rfl]
      let g : ℕ → ℝ := fun t ↦
        if t = 0 ∨ 1000000 ≤ t then 0 else cexUncPhiDeriv (cexUncScalarState true t).1
      have hg_pos : ∀ {t : ℕ}, 1 ≤ t → t < 1000000 → 0 < g t := by
        intro t ht1 ht2
        have hcond : ¬ (t = 0 ∨ 1000000 ≤ t) := by omega
        simp only [g, hcond, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (cexUnc_true_trajectory t ht2.le).1 ht1
        have h400 : -400000000 ≤ (cexUncScalarState true t).1 := by
          have : (t : ℝ) ≤ 1000000 := by exact_mod_cast ht2.le
          linarith
        have h300 : (cexUncScalarState true t).1 ≤ -300 := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith
        rw [cexUncPhiDeriv_neg_interval h400 h300]
        exact mul_pos cexUncDelta_pos (Real.exp_pos _)
      have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by
        by_cases hcond : t = 0 ∨ 1000000 ≤ t
        · simp [g, hcond]
        · exact (hg_pos (by omega) (by omega)).le
      have hnorm_eq : ∀ t < 1000000,
          ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ = Real.sqrt 2 * g t := by
        intro t ht
        cases t with
        | zero =>
          simp [g, adamIterate_zero, cexUncF_grad_zero]
        | succ m =>
          have hgnn : 0 ≤ g (m + 1) := hg_nn (m + 1)
          have hcond : ¬ (m + 1 = 0 ∨ 1000000 ≤ m + 1) := by omega
          have hg_eq : g (m + 1) = cexUncPhiDeriv (cexUncScalarState true (m + 1)).1 := by
            simp only [g, hcond, ↓reduceIte]
          rw [cexUncF_grad, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
            Fin.sum_univ_two]
          simp only [cexUncIterate_apply_eq, h0t, h1t, ← hg_eq]
          rw [Real.norm_eq_abs, abs_of_nonneg hgnn,
            show g (m + 1) ^ 2 + g (m + 1) ^ 2 = 2 * g (m + 1) ^ 2 by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq hgnn]
      have hg_formula : ∀ {t : ℕ}, 1 ≤ t → t < 1000000 →
          g t = cexUncDelta * Real.exp (-(cexUncScalarState true t).1 / 500) := by
        intro t ht1 ht2
        have hcond : ¬ (t = 0 ∨ 1000000 ≤ t) := by omega
        simp only [g, hcond, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (cexUnc_true_trajectory t ht2.le).1 ht1
        have h400 : -400000000 ≤ (cexUncScalarState true t).1 := by
          have : (t : ℝ) ≤ 1000000 := by exact_mod_cast ht2.le
          linarith
        have h300 : (cexUncScalarState true t).1 ≤ -300 := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith
        exact cexUncPhiDeriv_neg_interval h400 h300
      have hg_step : ∀ {t : ℕ}, 1 ≤ t → t < 999999 →
          (8 / 5 : ℝ) * g t ≤ g (t + 1) ∧ g (t + 1) ≤ (5 / 2 : ℝ) * g t := by
        intro t ht1 ht2
        obtain ⟨hu_lo, hu_hi, hstep⟩ := (cexUnc_true_trajectory t (by omega)).2 (by omega)
        rw [hg_formula ht1 (by omega), hg_formula (by omega) (by omega), hstep]
        have hexp_eq :
            cexUncDelta *
                Real.exp (-((cexUncScalarState true t).1 - cexUncScalarRatio true t) / 500) =
              (cexUncDelta * Real.exp (-(cexUncScalarState true t).1 / 500)) *
                Real.exp (cexUncScalarRatio true t / 500) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [hexp_eq]
        have hpos_g : 0 < cexUncDelta * Real.exp (-(cexUncScalarState true t).1 / 500) :=
          mul_pos cexUncDelta_pos (Real.exp_pos _)
        have hlo_exp : (8 / 5 : ℝ) ≤ Real.exp (cexUncScalarRatio true t / 500) := by
          calc (8 / 5 : ℝ) = (3 / 5 : ℝ) + 1 := by norm_num
            _ ≤ Real.exp (3 / 5 : ℝ) := Real.add_one_le_exp _
            _ ≤ Real.exp (cexUncScalarRatio true t / 500) := Real.exp_le_exp.mpr (by linarith)
        have hhi_exp : Real.exp (cexUncScalarRatio true t / 500) ≤ 5 / 2 :=
          (Real.exp_le_exp.mpr (by linarith)).trans cexUncExp_45_lt.le
        exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlo_exp hpos_g.le,
          by rw [mul_comm (5 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left hhi_exp hpos_g.le⟩
      have hg_tail : ∀ t : ℕ, 1 ≤ t → t ≤ 999999 →
          g t ≤ (5 / 8 : ℝ) ^ (999999 - t) * g 999999 := by
        have aux : ∀ d t : ℕ, 1 ≤ t → t + d = 999999 → g t ≤ (5 / 8 : ℝ) ^ d * g 999999 := by
          intro d
          induction d with
          | zero =>
            intro t _ ht
            simp only [add_zero] at ht
            subst ht
            simp
          | succ d ihd =>
            intro t ht1 ht
            have hstep1 := (hg_step ht1 (by omega)).1
            have ih := ihd (t + 1) (by omega) (by omega)
            calc g t ≤ (5 / 8 : ℝ) * g (t + 1) := by linarith
              _ ≤ (5 / 8 : ℝ) * ((5 / 8 : ℝ) ^ d * g 999999) :=
                  mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = (5 / 8 : ℝ) ^ (d + 1) * g 999999 := by rw [pow_succ']; ring
        intro t ht1 ht2
        exact aux (999999 - t) t ht1 (by omega)
      have hg_sq_sum : ∑ t ∈ Finset.range 1000000, g t ^ 2 ≤ (64 / 39 : ℝ) * g 999999 ^ 2 := by
        have hsplit : ∑ t ∈ Finset.range 1000000, g t ^ 2 =
            g 0 ^ 2 + ∑ t ∈ Finset.Ico 1 1000000, g t ^ 2 := by
          rw [← Nat.Ico_zero_eq_range,
            Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 1000000)]
        have hg0 : g 0 = 0 := by simp [g]
        rw [hsplit, hg0, sq, mul_zero, zero_add]
        have hterm : ∑ t ∈ Finset.Ico 1 1000000, g t ^ 2 ≤
            ∑ t ∈ Finset.Ico 1 1000000, (25 / 64 : ℝ) ^ (999999 - t) * g 999999 ^ 2 := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_Ico] at ht
          have h1 := pow_le_pow_left₀ (hg_nn t) (hg_tail t ht.1 (by omega)) 2
          rw [mul_pow, ← pow_mul, mul_comm (999999 - t) 2, pow_mul] at h1
          norm_num at h1
          exact h1
        have heq_geom :
            ∑ t ∈ Finset.Ico 1 1000000, (25 / 64 : ℝ) ^ (999999 - t) * g 999999 ^ 2 =
              g 999999 ^ 2 * ∑ m ∈ Finset.range 999999, (25 / 64 : ℝ) ^ m := by
          rw [← Finset.sum_mul, mul_comm, Finset.sum_Ico_eq_sum_range]
          refine congrArg (g 999999 ^ 2 * ·) ?_
          have h99 : 1000000 - 1 = 999999 := rfl
          rw [h99]
          have hrefl := Finset.sum_range_reflect (fun m ↦ (25 / 64 : ℝ) ^ m) 999999
          rw [← hrefl]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < 999999 := Finset.mem_range.mp hm
          exact congrArg ((25 / 64 : ℝ) ^ ·) (by omega)
        have hgeom_le : ∑ m ∈ Finset.range 999999, (25 / 64 : ℝ) ^ m ≤ 64 / 39 := by
          rw [geom_sum_eq (by norm_num : (25 / 64 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (25 / 64 : ℝ) ^ 999999 := by positivity
          generalize (25 / 64 : ℝ) ^ 999999 = r at hnn ⊢
          rw [show (r - 1) / (25 / 64 - 1) = (64 / 39 : ℝ) * (1 - r) by ring]
          linarith
        calc ∑ t ∈ Finset.Ico 1 1000000, g t ^ 2
            ≤ g 999999 ^ 2 * ∑ m ∈ Finset.range 999999, (25 / 64 : ℝ) ^ m := hterm.trans_eq heq_geom
          _ ≤ g 999999 ^ 2 * (64 / 39 : ℝ) := mul_le_mul_of_nonneg_left hgeom_le (sq_nonneg _)
          _ = (64 / 39 : ℝ) * g 999999 ^ 2 := by ring
      have hg_lin_sum : (39 / 25 : ℝ) * g 999999 ≤ ∑ t ∈ Finset.range 1000000, g t := by
        have h98 := (hg_step (by omega : 1 ≤ 999998) (by omega)).2
        have h97 := (hg_step (by omega : 1 ≤ 999997) (by omega)).2
        have hsub : Finset.Ico 999997 1000000 ⊆ Finset.range 1000000 := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          exact Finset.mem_range.mpr ht.2
        have hico : ∑ t ∈ Finset.Ico 999997 1000000, g t = g 999997 + g 999998 + g 999999 := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 999997 < 1000000),
            Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 999998 < 1000000),
            Finset.sum_Ico_succ_top (by norm_num : 999999 ≤ 999999), Finset.Ico_self,
            Finset.sum_empty, zero_add]
          ring
        have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hg_nn t
        linarith
      have hL : ∑ t ∈ Finset.range 1000000,
          ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2 =
          2 * ∑ t ∈ Finset.range 1000000, g t ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hnorm_eq t (Finset.mem_range.mp ht), mul_pow, Real.sq_sqrt (by norm_num)]
      have hR : ∑ t ∈ Finset.range 1000000,
          ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ =
          Real.sqrt 2 * ∑ t ∈ Finset.range 1000000, g t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ hnorm_eq t (Finset.mem_range.mp ht)
      rw [hL, hR, mul_pow, Real.sq_sqrt (by norm_num)]
      have hsq_g : (39 / 25 * g 999999) ^ 2 ≤ (∑ t ∈ Finset.range 1000000, g t) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (hg_nn 999999)) hg_lin_sum 2
      nlinarith [sq_nonneg (g 999999)]
  calc (∑ t ∈ Finset.range 1000000,
          ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2) / (1000000 : ℕ)
      ≤ ((81 / 100 : ℝ) *
          (∑ t ∈ Finset.range 1000000,
            ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖) ^ 2) / (1000000 : ℕ) :=
          div_le_div_of_nonneg_right hgoal (by positivity)
    _ = ((900 : ℝ) *
          (∑ t ∈ Finset.range 1000000,
            ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖) / (1000000 : ℕ)) ^ 2 := by
          norm_num; ring

private lemma cexUnc_norm_integral_ge {t : ℕ} (ht_lo : 160000 ≤ t) (ht_hi : t < 1000000) :
    (60000 : ℝ) ≤
      ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
        ∂(Measure.pi cexUncCoordMeasure) := by
  rw [integral_cexUnc_pi]
  have h1 : (80000 : ℝ) ≤
      ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t (fun j ↦ decide (j = 0)))‖ :=
    cexUnc_grad_norm_ge_of_false ht_lo ht_hi _ (Or.inr rfl)
  have h2 : (80000 : ℝ) ≤
      ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t (fun j ↦ decide (j = 1)))‖ :=
    cexUnc_grad_norm_ge_of_false ht_lo ht_hi _ (Or.inl rfl)
  have h3 : (80000 : ℝ) ≤
      ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t (fun _ ↦ false))‖ :=
    cexUnc_grad_norm_ge_of_false ht_lo ht_hi _ (Or.inl rfl)
  linarith [norm_nonneg (gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t (fun _ ↦ true)))]

private lemma cexUnc_hC0_exp :
    let _ : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
    HasExpectedGradNormRatioBound 900 1000000 cexUncF
      (adamIterate cexUncCfg 0 cexUncGrad) := by
  let _ : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (cexUncCoordMeasure i) :=
    isProbabilityMeasure_cexUncCoordMeasure
  refine ⟨by norm_num, ?_⟩
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hterm_sq : ∀ t : ℕ,
      ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
        ∂(Measure.pi cexUncCoordMeasure) ≤ (80000 * Real.sqrt 2) ^ 2 := fun t ↦ by
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (cexUnc_grad_norm_le t ω) 2).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hsum_sq :
      ∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
          ∂(Measure.pi cexUncCoordMeasure) ≤
      (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 := by
    calc ∑ t ∈ Finset.range 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
            ∂(Measure.pi cexUncCoordMeasure)
        ≤ ∑ _t ∈ Finset.range 1000000, (80000 * Real.sqrt 2) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ hterm_sq t
      _ = (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 := by simp
  have hsum_lin :
      (840000 * 60000 : ℝ) ≤
        ∑ t ∈ Finset.range 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
            ∂(Measure.pi cexUncCoordMeasure) := by
    have hsub : Finset.Ico 160000 1000000 ⊆ Finset.range 1000000 := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact Finset.mem_range.mpr ht.2
    have h1 :
        ∑ _t ∈ Finset.Ico 160000 1000000, (60000 : ℝ) ≤
          ∑ t ∈ Finset.Ico 160000 1000000,
            ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
              ∂(Measure.pi cexUncCoordMeasure) :=
      Finset.sum_le_sum fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        exact cexUnc_norm_integral_ge ht.1 ht.2
    have h2 :
        ∑ t ∈ Finset.Ico 160000 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
            ∂(Measure.pi cexUncCoordMeasure) ≤
        ∑ t ∈ Finset.range 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
            ∂(Measure.pi cexUncCoordMeasure) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    norm_num at h1
    linarith
  have hsq_ge : (840000 * 60000 : ℝ) ^ 2 ≤
      (∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
          ∂(Measure.pi cexUncCoordMeasure)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hsum_lin 2
  have hnum : (1000000 : ℝ) * (80000 * Real.sqrt 2) ^ 2 ≤
      (81 / 100 : ℝ) * (840000 * 60000 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hgoal :
      ∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
          ∂(Measure.pi cexUncCoordMeasure) ≤
      (81 / 100 : ℝ) *
        (∑ t ∈ Finset.range 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
            ∂(Measure.pi cexUncCoordMeasure)) ^ 2 := by
    linarith
  calc (∑ t ∈ Finset.range 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ^ 2
            ∂(Measure.pi cexUncCoordMeasure)) / (1000000 : ℕ)
      ≤ ((81 / 100 : ℝ) *
          (∑ t ∈ Finset.range 1000000,
            ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
              ∂(Measure.pi cexUncCoordMeasure)) ^ 2) / (1000000 : ℕ) :=
          div_le_div_of_nonneg_right hgoal (by positivity)
    _ = ((900 : ℝ) *
          (∑ t ∈ Finset.range 1000000,
            ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
              ∂(Measure.pi cexUncCoordMeasure)) / (1000000 : ℕ)) ^ 2 := by
          norm_num; ring

private lemma cexUnc_rpow_identities :
    ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1000 ∧
    ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 1000 ∧
    ((1000000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 * Real.sqrt 1000 ∧
    ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ) = 1000000 * (1000 * Real.sqrt 1000) ∧
    (640000000000 : ℝ) ^ (1 / 2 : ℝ) = 800000 ∧
    (640000000000 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 800 * Real.sqrt 1000 ∧
    (640000000000 : ℝ) ^ (3 / 4 : ℝ) = 800000 * (Real.sqrt 800 * Real.sqrt 1000) := by
  have ht2 : ((1000000 : ℕ) : ℝ) = (1000 : ℝ) ^ (2 : ℝ) := by norm_num
  have hhalf : ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1000 := by
    rw [ht2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hquar : ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 1000 := by
    rw [ht2, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have h34 : ((1000000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1000 * Real.sqrt 1000 := by
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num,
      Real.rpow_add (by norm_num), hhalf, hquar]
  have h74 : ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ) = 1000000 * (1000 * Real.sqrt 1000) := by
    rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, h34]
    norm_num
  have hd2 : (640000000000 : ℝ) = (800000 : ℝ) ^ (2 : ℝ) := by norm_num
  have hdh : (640000000000 : ℝ) ^ (1 / 2 : ℝ) = 800000 := by
    rw [hd2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdq : (640000000000 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 800 * Real.sqrt 1000 := by
    rw [hd2, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, show (800000 : ℝ) = 800 * 1000 by norm_num, Real.sqrt_mul (by norm_num)]
  have hd34 : (640000000000 : ℝ) ^ (3 / 4 : ℝ) = 800000 * (Real.sqrt 800 * Real.sqrt 1000) := by
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num,
      Real.rpow_add (by norm_num), hdh, hdq]
  exact ⟨hhalf, hquar, h34, h74, hdh, hdq, hd34⟩

private lemma isProbabilityMeasure_cexUncPi :
    IsProbabilityMeasure (Measure.pi cexUncCoordMeasure) := by
  let _ := isProbabilityMeasure_cexUncCoordMeasure
  infer_instance

private lemma cexUnc_isStochasticGradient
    (htop : (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)) = ⊤) :
    let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
    let ℱ := cexUncFiltration ms.toMeasurableSpace htop
    @IsStochasticGradient 2 (Fin 2 → Bool) ms cexUncF
      (adamIterate cexUncCfg 0 cexUncGrad) cexUncGrad ℱ := by
  let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
  let _ : MeasureSpace (Fin 2 → Bool) := ms
  let _ : IsProbabilityMeasure (ℙ : Measure (Fin 2 → Bool)) := isProbabilityMeasure_cexUncPi
  let ℱ := cexUncFiltration ms.toMeasurableSpace htop
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (cexUncGrad t) := fun _ ↦
    (@Measurable.of_discrete (Fin 2 → Bool) _ ⊤ _ _ _).stronglyMeasurable
  refine ⟨stronglyAdapted_adamIterate cexUncCfg 0 cexUncGrad ℱ hsg_meas,
    hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
  cases t with
  | zero =>
    change (Measure.pi cexUncCoordMeasure)[cexUncGrad 0 | ⊥] =ᵐ[Measure.pi cexUncCoordMeasure]
      fun ω ↦ gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad 0 ω)
    rw [condExp_bot]
    refine ae_of_all _ fun _ ↦ ?_
    dsimp only
    rw [adamIterate_zero, cexUncF_grad_zero]
    ext j
    have hcoord : (∫ ω, cexUncGrad 0 ω ∂(Measure.pi cexUncCoordMeasure)).ofLp j =
        ∫ ω, (cexUncGrad 0 ω).ofLp j ∂(Measure.pi cexUncCoordMeasure) := by
      let ev : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
      change ev (∫ ω, cexUncGrad 0 ω ∂(Measure.pi cexUncCoordMeasure)) =
        ∫ ω, ev (cexUncGrad 0 ω) ∂(Measure.pi cexUncCoordMeasure)
      exact (ev.integral_comp_comm Integrable.of_finite).symm
    rw [hcoord]
    have hfn : (fun ω : Fin 2 → Bool ↦ (cexUncGrad 0 ω).ofLp j) =
        fun ω ↦ if ω j then cexUncDelta else -cexUncDelta := funext fun ω ↦ by
      rw [cexUncGrad_apply, cexUncScalarGrad_zero]
    rw [hfn, integral_cexUnc_coord j (fun b ↦ if b then cexUncDelta else -cexUncDelta)]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, PiLp.zero_apply]
    ring
  | succ k =>
    change (Measure.pi cexUncCoordMeasure)[cexUncGrad (k + 1) | ℱ (k + 1)] =ᵐ[
        Measure.pi cexUncCoordMeasure]
      fun ω ↦ gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad (k + 1) ω)
    have hsm : StronglyMeasurable[ℱ (k + 1)] (cexUncGrad (k + 1)) :=
      (@Measurable.of_discrete (Fin 2 → Bool) _ ⊤ _ _ _).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (ℱ.le _) hsm Integrable.of_finite]
    exact ae_of_all _ fun ω ↦ cexUncGrad_succ k ω

private lemma cexUnc_hasConditionalBoundedVariance
    (htop : (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)) = ⊤) :
    let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
    let ℱ := cexUncFiltration ms.toMeasurableSpace htop
    @HasConditionalBoundedVariance 2 (Fin 2 → Bool) ms (800 * Real.sqrt 2) cexUncF
      (adamIterate cexUncCfg 0 cexUncGrad) cexUncGrad ℱ := by
  let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
  let _ : MeasureSpace (Fin 2 → Bool) := ms
  let _ : IsProbabilityMeasure (ℙ : Measure (Fin 2 → Bool)) := isProbabilityMeasure_cexUncPi
  let ℱ := cexUncFiltration ms.toMeasurableSpace htop
  refine ⟨by positivity, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hconst : (fun ω : Fin 2 → Bool ↦
        ‖cexUncGrad 0 ω - gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad 0 ω)‖ ^ 2) =
        fun _ ↦ 2 * cexUncDelta ^ 2 := funext fun ω ↦ by
      rw [adamIterate_zero, cexUncF_grad_zero, sub_zero, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      have hc : ∀ j : Fin 2, ‖(cexUncGrad 0 ω) j‖ ^ 2 = cexUncDelta ^ 2 := fun j ↦ by
        rw [cexUncGrad_apply, cexUncScalarGrad_zero, Real.norm_eq_abs, sq_abs]
        cases ω j <;> simp
      rw [hc 0, hc 1]
      ring
    rw [hconst, condExp_const (ℱ.le 0)]
    refine ae_of_all _ fun _ ↦ ?_
    have h2 : 2 * cexUncDelta ^ 2 ≤ 1 / 2 := by
      have hd := cexUncDelta_lt_half
      have hp := cexUncDelta_pos
      nlinarith
    have hσ : (1 / 2 : ℝ) ≤ (800 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  | succ k =>
    have hconst : (fun ω : Fin 2 → Bool ↦
        ‖cexUncGrad (k + 1) ω -
          gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad (k + 1) ω)‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
      rw [cexUncGrad_succ, sub_self, norm_zero, sq, mul_zero]
    rw [hconst, condExp_const (ℱ.le (k + 1))]
    exact ae_of_all _ fun _ ↦ by positivity

private lemma cexUnc_lhs_ge :
    (50400 : ℝ) ≤
      ((1 : ℝ) / (1000000 : ℕ)) * ∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
          ∂(Measure.pi cexUncCoordMeasure) := by
  have hsub : Finset.Ico 160000 1000000 ⊆ Finset.range 1000000 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact Finset.mem_range.mpr ht.2
  have h1 :
      ∑ _t ∈ Finset.Ico 160000 1000000, (60000 : ℝ) ≤
        ∑ t ∈ Finset.Ico 160000 1000000,
          ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
            ∂(Measure.pi cexUncCoordMeasure) :=
    Finset.sum_le_sum fun t ht ↦ by
      rw [Finset.mem_Ico] at ht
      exact cexUnc_norm_integral_ge ht.1 ht.2
  have h2 :
      ∑ t ∈ Finset.Ico 160000 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
          ∂(Measure.pi cexUncCoordMeasure) ≤
      ∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖
          ∂(Measure.pi cexUncCoordMeasure) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
  norm_num at h1 ⊢
  linarith

private lemma cexUnc_rhs_common :
    let C₂_val : ℝ := Real.sqrt 2 * (1000 * Real.sqrt 1000)
    let σ₀_val : ℝ := 800 * Real.sqrt 2
    let σ₁_val : ℝ := 1 / 10 ^ 9
    (Real.sqrt 2 / 150) *
      ((2 * (cexUncF 0 - 0)) / (C₂_val * ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
        (4 * adamRatioBound cexUncCfg * ‖gradient cexUncF 0‖) /
          (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
        (4 * Real.sqrt 1000 * adamRatioBound cexUncCfg * effectiveNoise σ₀_val σ₁_val 2) /
          ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
        (4 * C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
          (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
        (C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
          ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 50400 := by
  intro C₂_val σ₀_val σ₁_val
  obtain ⟨hT12, hT14, _, hT74, _, _, _⟩ := cexUnc_rpow_identities
  have hShat : effectiveNoise σ₀_val σ₁_val 2 = 800 * Real.sqrt 2 := by
    rw [effectiveNoise_apply]
    norm_num [σ₀_val]
  have hLhat : effectiveSmoothness 1 (1 / 10 ^ 15) 1 = 1 := by
    rw [effectiveSmoothness_apply]
    ring
  rw [cexUncF_zero, cexUncF_grad_zero, norm_zero, cexUnc_R_eq, hShat, hLhat,
    hT14, hT12, hT74]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1000_ne : Real.sqrt 1000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hterm1 : (2 * (640000000000 - 0 : ℝ)) / (C₂_val * Real.sqrt 1000) =
      640000 * Real.sqrt 2 := by
    dsimp [C₂_val]
    field_simp [hs2_ne, hs1000_ne]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm2 : (4 * (400 : ℝ) * 0) / (1000 * 1000) = 0 := by ring
  have hterm3 : (4 * Real.sqrt 1000 * 400 * (800 * Real.sqrt 2)) / Real.sqrt 1000 =
      1280000 * Real.sqrt 2 := by
    field_simp [hs1000_ne]
    ring
  have hterm4 : (4 * C₂_val * (400 : ℝ) ^ 2 * 1) / (1000 * Real.sqrt 1000) =
      640000 * Real.sqrt 2 := by
    dsimp [C₂_val]
    field_simp [hs1000_ne]
    ring
  have hterm5 : (C₂_val * (400 : ℝ) ^ 2 * 1) / (1000000 * (1000 * Real.sqrt 1000)) =
      (4 / 25 : ℝ) * Real.sqrt 2 := by
    dsimp [C₂_val]
    field_simp [hs1000_ne]
    ring
  rw [hterm1, hterm2, hterm3, hterm4, hterm5]
  have hval : (Real.sqrt 2 / 150) *
      (640000 * Real.sqrt 2 + 0 + 1280000 * Real.sqrt 2 +
        640000 * Real.sqrt 2 + (4 / 25 : ℝ) * Real.sqrt 2) =
      (5120000 + 8 / 25 : ℝ) / 150 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 2 / 150) *
          (640000 * Real.sqrt 2 + 0 + 1280000 * Real.sqrt 2 +
            640000 * Real.sqrt 2 + (4 / 25 : ℝ) * Real.sqrt 2)
        = ((2560000 + 4 / 25 : ℝ) / 150) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = (5120000 + 8 / 25 : ℝ) / 150 := by rw [this]; ring
  rw [hval]
  norm_num

private lemma cexUnc_rhs2 :
    let C₂_val : ℝ := Real.sqrt 2 * (1000 * Real.sqrt 1000)
    let σ₀_val : ℝ := 800 * Real.sqrt 2
    let σ₁_val : ℝ := 1 / 10 ^ 9
    (Real.sqrt 2 / 150) *
      ((2 * 512 ^ (1 / 4 : ℝ) * adamRatioBound cexUncCfg *
          effectiveNoise σ₀_val σ₁_val 2 ^ (1 / 2 : ℝ) *
          effectiveSmoothness 1 (1 / 10 ^ 15) 1 ^ (1 / 4 : ℝ) *
          (cexUncF 0 - 0) ^ (1 / 4 : ℝ)) / ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
        (4 * adamRatioBound cexUncCfg * ‖gradient cexUncF 0‖) /
          (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
        (C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
          ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 50400 := by
  intro C₂_val σ₀_val σ₁_val
  obtain ⟨hT12, hT14, _, hT74, _, hd14, _⟩ := cexUnc_rpow_identities
  have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hShat : effectiveNoise σ₀_val σ₁_val 2 = 800 * Real.sqrt 2 := by
    rw [effectiveNoise_apply]
    norm_num [σ₀_val]
  have hShat_12 : (effectiveNoise σ₀_val σ₁_val 2) ^ (1 / 2 : ℝ) =
      Real.sqrt 800 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hShat, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow (2 : ℝ), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hLhat : effectiveSmoothness 1 (1 / 10 ^ 15) 1 = 1 := by
    rw [effectiveSmoothness_apply]
    ring
  have hLhat_14 : (effectiveSmoothness 1 (1 / 10 ^ 15) 1) ^ (1 / 4 : ℝ) = 1 := by
    rw [hLhat, Real.one_rpow]
  have h512 : (512 : ℝ) ^ (1 / 4 : ℝ) = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (512 : ℝ) = ((4 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [cexUncF_zero, sub_zero, cexUncF_grad_zero, norm_zero, cexUnc_R_eq, hShat_12, hLhat_14,
    hLhat, hd14, hT14, hT12, hT74, h512]
  have hs1000_ne : Real.sqrt 1000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlead :
      (2 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * 400 * (Real.sqrt 800 * (2 : ℝ) ^ (1 / 4 : ℝ)) * 1 *
        (Real.sqrt 800 * Real.sqrt 1000)) / Real.sqrt 1000 = 2560000 * Real.sqrt 2 := by
    have hsqrt800 : Real.sqrt 800 * Real.sqrt 800 = 800 := Real.mul_self_sqrt (by norm_num)
    calc (2 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * 400 * (Real.sqrt 800 * (2 : ℝ) ^ (1 / 4 : ℝ)) * 1 *
          (Real.sqrt 800 * Real.sqrt 1000)) / Real.sqrt 1000
        = 3200 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            (Real.sqrt 800 * Real.sqrt 800) * (Real.sqrt 1000 / Real.sqrt 1000) := by ring
      _ = 3200 * Real.sqrt 2 * 800 * 1 := by rw [h2_14, hsqrt800, div_self hs1000_ne]
      _ = 2560000 * Real.sqrt 2 := by ring
  have hterm5 : (C₂_val * (400 : ℝ) ^ 2 * 1) / (1000000 * (1000 * Real.sqrt 1000)) =
      (4 / 25 : ℝ) * Real.sqrt 2 := by
    dsimp [C₂_val]
    field_simp [hs1000_ne]
    ring
  rw [hlead, show (4 * (400 : ℝ) * 0) / (1000 * 1000) = 0 by ring, hterm5]
  have hval : (Real.sqrt 2 / 150) *
      (2560000 * Real.sqrt 2 + 0 + (4 / 25 : ℝ) * Real.sqrt 2) =
      (5120000 + 8 / 25 : ℝ) / 150 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 2 / 150) *
          (2560000 * Real.sqrt 2 + 0 + (4 / 25 : ℝ) * Real.sqrt 2)
        = ((2560000 + 4 / 25 : ℝ) / 150) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = (5120000 + 8 / 25 : ℝ) / 150 := by rw [this]; ring
  rw [hval]
  norm_num

/-- **Necessity of `HasUncorrelatedUpdateGrad` in Corollary 3.3 (Cases 1 and 2)**:
even after repairing every algebraic formula (`effectiveNoise`, cancelling `d^{1/2}` and writing
`√C₃` in Case 1, and `2 · 512^{1/4}`, `(F(x₀) - F*)^{1/4}`, and `Ĉ₃` in the denominator in Case 2),
both Corollary 3.3 Case 1 (`Eq. (12)`) and Case 2 (`Eq. (13)`) fail on `EuclideanSpace ℝ (Fin 2)`
over the fair product space `Fin 2 → Bool` under all standing hypotheses (Assumptions A, B.3,
conditional and unconditional C.3, pathwise and expected Condition 1 with `1 ≤ C₀ < √T`, full
coordinatewise `iIndepFun` and `HasIdenticallyDistributedCoords`, Condition 3 `HasGradL1L2Ratio`,
the exact Case 2 optimal schedules, and `hT_ge`) when `HasUncorrelatedUpdateGrad` is omitted. -/
theorem not_adam_convergence_with_conditions_without_uncorr :
    ∃ (ms : MeasureSpace (Fin 2 → Bool)) (ℱ : Filtration ℕ ms.toMeasurableSpace)
      (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 2))
      (g : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ q σ₀ σ₁ p C₀ C₁ C₂ C₃ v_bar F_star : ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume (Fin 2 → Bool) ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      0 < C₂ ∧ 0 < C₃ ∧ 0 < v_bar ∧ 0 < F x₀ - F_star ∧
      C₂ = (F x₀ - F_star) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
          effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ)) ∧
      C₃ = (2 : ℝ) ^ (1 / 2 : ℝ) * effectiveSmoothness L₀ L₁ q ^ (1 / 2 : ℝ) *
        (F x₀ - F_star) ^ (1 / 2 : ℝ) / effectiveNoise σ₀ σ₁ p ∧
      cfg.lr = C₂ / ((T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) ∧
      1 - cfg.beta1 = C₃ / (T : ℝ) ^ (1 / 2 : ℝ) ∧
      (∀ t ∈ Finset.range T, ∀ j : Fin 2,
        v_bar ≤ ∫ ω, adamIterateRatio cfg x₀ g t ω j ∂(@volume (Fin 2 → Bool) ms)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      (∀ t < T, iIndepFun (fun (j : Fin 2) ω ↦ adamIterateRatio cfg x₀ g t ω j)
        (@volume (Fin 2 → Bool) ms)) ∧
      HasIdenticallyDistributedCoords T (adamIterateRatio cfg x₀ g) ∧
      HasGradL1L2Ratio C₁ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ((4 * C₀ * C₁ * C₃ ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) * adamRatioBound cfg * σ₁) / v_bar +
        (4 * C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / (C₃ * v_bar) +
        ((C₁ * C₂ * adamRatioBound cfg ^ 2 * q * L₁) / v_bar) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ T ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume (Fin 2 → Bool) ms) ≤
          (C₁ / v_bar) *
            ((2 * (F x₀ - F_star)) / (C₂ * (T : ℝ) ^ (1 / 4 : ℝ)) +
              (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
              (4 * Real.sqrt C₃ * adamRatioBound cfg * effectiveNoise σ₀ σ₁ p) /
                (T : ℝ) ^ (1 / 4 : ℝ) +
              (4 * C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
                (C₃ * (T : ℝ) ^ (1 / 4 : ℝ)) +
              (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
                (T : ℝ) ^ (7 / 4 : ℝ))) ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume (Fin 2 → Bool) ms) ≤
          (C₁ / v_bar) *
            ((2 * 512 ^ (1 / 4 : ℝ) * adamRatioBound cfg *
                effectiveNoise σ₀ σ₁ p ^ (1 / 2 : ℝ) *
                effectiveSmoothness L₀ L₁ q ^ (1 / 4 : ℝ) *
                (F x₀ - F_star) ^ (1 / 4 : ℝ)) / (T : ℝ) ^ (1 / 4 : ℝ) +
              (4 * adamRatioBound cfg * ‖gradient F x₀‖) / (C₃ * (T : ℝ) ^ (1 / 2 : ℝ)) +
              (C₂ * adamRatioBound cfg ^ 2 * effectiveSmoothness L₀ L₁ q) /
                (T : ℝ) ^ (7 / 4 : ℝ))) := by
  let ms : MeasureSpace (Fin 2 → Bool) := ⟨Measure.pi cexUncCoordMeasure⟩
  let _ : MeasureSpace (Fin 2 → Bool) := ms
  let _ : IsProbabilityMeasure (ℙ : Measure (Fin 2 → Bool)) := isProbabilityMeasure_cexUncPi
  let _ := isProbabilityMeasure_cexUncCoordMeasure
  let ℱ := cexUncFiltration ms.toMeasurableSpace
    (eq_top_iff.mpr fun s _ ↦ (@MeasurableSet.of_discrete (Fin 2 → Bool) _ _ s))
  let C₂_val : ℝ := Real.sqrt 2 * (1000 * Real.sqrt 1000)
  let σ₀_val : ℝ := 800 * Real.sqrt 2
  let σ₁_val : ℝ := 1 / 10 ^ 9
  have hShat : effectiveNoise σ₀_val σ₁_val 2 = 800 * Real.sqrt 2 := by
    rw [effectiveNoise_apply]
    norm_num [σ₀_val]
  have hLhat : effectiveSmoothness 1 (1 / 10 ^ 15) 1 = 1 := by
    rw [effectiveSmoothness_apply]
    ring
  obtain ⟨hT12, _, hT34, _, hd12, _, hd34⟩ := cexUnc_rpow_identities
  have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hShat_12 : (effectiveNoise σ₀_val σ₁_val 2) ^ (1 / 2 : ℝ) =
      Real.sqrt 800 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hShat, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow (2 : ℝ), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hLhat_14 : (effectiveSmoothness 1 (1 / 10 ^ 15) 1) ^ (1 / 4 : ℝ) = 1 := by
    rw [hLhat, Real.one_rpow]
  have hLhat_12 : (effectiveSmoothness 1 (1 / 10 ^ 15) 1) ^ (1 / 2 : ℝ) = 1 := by
    rw [hLhat, Real.one_rpow]
  have hC₂_eq : C₂_val = (cexUncF 0 - 0) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (1 / 4 : ℝ) * adamRatioBound cexUncCfg *
        effectiveNoise σ₀_val σ₁_val 2 ^ (1 / 2 : ℝ) *
        effectiveSmoothness 1 (1 / 10 ^ 15) 1 ^ (1 / 4 : ℝ)) := by
    rw [cexUncF_zero, sub_zero, hd34, hShat_12, hLhat_14, cexUnc_R_eq]
    have hs800 : Real.sqrt 800 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc Real.sqrt 2 * (1000 * Real.sqrt 1000)
        = (800 * 1000 * (Real.sqrt 800 * Real.sqrt 1000)) /
            (400 * Real.sqrt 800 * Real.sqrt 2) := by
          field_simp [hs800, hs2]
          rw [Real.sq_sqrt (by norm_num)]
          ring
      _ = (800000 * (Real.sqrt 800 * Real.sqrt 1000)) /
            ((2 : ℝ) ^ (1 / 4 : ℝ) * 400 * (Real.sqrt 800 * (2 : ℝ) ^ (1 / 4 : ℝ)) * 1) := by
          rw [← h2_14]
          ring
  have hC₃_eq : (1000 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) *
      effectiveSmoothness 1 (1 / 10 ^ 15) 1 ^ (1 / 2 : ℝ) *
      (cexUncF 0 - 0) ^ (1 / 2 : ℝ) / effectiveNoise σ₀_val σ₁_val 2 := by
    rw [cexUncF_zero, sub_zero, hd12, hLhat_12, hShat, ← Real.sqrt_eq_rpow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    ring
  have hlr_eq :
      cexUncCfg.lr = C₂_val / (((1000000 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (2 : ℕ)) := by
    rw [cexUncCfg_lr, hT34]
    have hs2 : Real.sqrt (2 : ℕ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1000 : Real.sqrt 1000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    norm_num [C₂_val]
    field_simp [hs2, hs1000]
  have h1β₁_eq : 1 - cexUncCfg.beta1 = (1000 : ℝ) / ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [cexUncCfg_beta1, hT12]
    norm_num
  have hu_min : ∀ t ∈ Finset.range 1000000, ∀ j : Fin 2,
      (150 : ℝ) ≤ ∫ ω, adamIterateRatio cexUncCfg 0 cexUncGrad t ω j ∂ℙ := by
    intro t ht j
    change (150 : ℝ) ≤
      ∫ ω, adamIterateRatio cexUncCfg 0 cexUncGrad t ω j ∂(Measure.pi cexUncCoordMeasure)
    rw [show (fun ω : Fin 2 → Bool ↦ adamIterateRatio cexUncCfg 0 cexUncGrad t ω j) =
        fun ω ↦ cexUncScalarRatio (ω j) t from funext fun ω ↦ cexUncIterateRatio_eq t ω j,
      integral_cexUnc_coord j (fun b ↦ cexUncScalarRatio b t)]
    simp only [smul_eq_mul]
    have ht_lt : t < 1000000 := Finset.mem_range.mp ht
    have htrue := ((cexUnc_true_trajectory t ht_lt.le).2 ht_lt).1
    have hfalse := cexUncScalarRatio_nonneg false t
    linarith
  have hsg : IsStochasticGradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad) cexUncGrad ℱ :=
    cexUnc_isStochasticGradient _
  have hcond_bdd :
      HasConditionalBoundedVariance σ₀_val cexUncF (adamIterate cexUncCfg 0 cexUncGrad)
        cexUncGrad ℱ :=
    cexUnc_hasConditionalBoundedVariance _
  have hcond_paff :
      HasConditionalPAffineVariance σ₀_val σ₁_val 2 cexUncF
        (adamIterate cexUncCfg 0 cexUncGrad) cexUncGrad ℱ := by
    refine ⟨by positivity, by norm_num, by norm_num, le_rfl, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    filter_upwards [hcond_bdd.condExp_sq_le t] with ω hω
    exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
  have hindep : ∀ t < 1000000,
      iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦
        adamIterateRatio cexUncCfg 0 cexUncGrad t ω j) ℙ := fun t _ ↦ by
    have hpi : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦ ω j)
        (Measure.pi cexUncCoordMeasure) := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hcomp := hpi.comp (fun _ : Fin 2 ↦ fun b ↦ cexUncScalarRatio b t)
      fun _ ↦ Measurable.of_discrete
    exact hcomp.congr fun j ↦ ae_of_all _ fun ω ↦ (cexUncIterateRatio_eq t ω j).symm
  have hC₂_iid :
      HasIdenticallyDistributedCoords 1000000 (adamIterateRatio cexUncCfg 0 cexUncGrad) := by
    intro t _ j k
    have hid : ∀ i : Fin 2, IdentDistrib (fun ω ↦ cexUncScalarRatio (ω i) t)
        (fun b ↦ cexUncScalarRatio b t) (Measure.pi cexUncCoordMeasure) cexUncCoinMeasure := by
      intro i
      have hid0 : IdentDistrib (Function.eval i) id (Measure.pi cexUncCoordMeasure)
          cexUncCoinMeasure :=
        ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
          ((MeasureTheory.measurePreserving_eval cexUncCoordMeasure i).map_eq.trans
            (cexUncCoordMeasure_apply i)).trans Measure.map_id.symm⟩
      exact hid0.comp (Measurable.of_discrete : Measurable fun b ↦ cexUncScalarRatio b t)
    have hjk := (hid j).trans (hid k).symm
    have heq_j : (fun ω ↦ adamIterateRatio cexUncCfg 0 cexUncGrad t ω j) =
        fun ω ↦ cexUncScalarRatio (ω j) t := funext fun ω ↦ cexUncIterateRatio_eq t ω j
    have heq_k : (fun ω ↦ adamIterateRatio cexUncCfg 0 cexUncGrad t ω k) =
        fun ω ↦ cexUncScalarRatio (ω k) t := funext fun ω ↦ cexUncIterateRatio_eq t ω k
    rw [heq_j, heq_k]
    exact hjk
  have hC₃_ratio : HasGradL1L2Ratio (Real.sqrt 2) 1000000 cexUncF
      (adamIterate cexUncCfg 0 cexUncGrad) := by
    refine ⟨by rw [Real.one_le_sqrt]; norm_num, fun t _ ω ↦ ?_⟩
    have hs2 : Real.sqrt (2 : ℕ) / Real.sqrt 2 = 1 := by
      rw [Nat.cast_ofNat, div_self (Real.sqrt_pos.mpr (by norm_num)).ne']
    rw [hs2, one_mul]
    set v := gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two, PiLp.norm_eq_of_L2, Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  have hT_ge :
      ((4 * (900 : ℝ) * Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound cexUncCfg * σ₁_val) / 150 +
        (4 * Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          (1000 * 150) +
        ((Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          150) ^ (1 / 3 : ℝ)) ^ (4 : ℝ) ≤ (1000000 : ℕ) := by
    have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2_12 : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by rw [← Real.sqrt_eq_rpow]; exact hs2
    have h1000_12 : (1000 : ℝ) ^ (1 / 2 : ℝ) < 32 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
    have hs1000 : Real.sqrt 1000 < 32 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hC2_ub : C₂_val < 64000 := by
      dsimp [C₂_val]
      nlinarith [hs2, hs1000]
    have ht1 : (4 * (900 : ℝ) * Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) *
        (2 : ℝ) ^ (1 / 2 : ℝ) * adamRatioBound cexUncCfg * σ₁_val) / 150 < 1 / 10 := by
      rw [cexUnc_R_eq]
      have hprod : Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) < 2 * 32 * 2 := by
        have h1 : 0 ≤ Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) := by positivity
        nlinarith
      dsimp [σ₁_val]
      linarith
    have ht2 : (4 * Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 *
        (1 / 10 ^ 15 : ℝ)) / (1000 * 150) < 1 / 10 := by
      rw [cexUnc_R_eq]
      have hprod : Real.sqrt 2 * C₂_val < 2 * 64000 := by
        nlinarith [hs2, hC2_ub, show 0 ≤ C₂_val by positivity]
      linarith
    have ht3 : ((Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 *
        (1 / 10 ^ 15 : ℝ)) / 150) ^ (1 / 3 : ℝ) ≤ 1 / 10 := by
      rw [cexUnc_R_eq]
      have hprod : Real.sqrt 2 * C₂_val < 2 * 64000 := by
        nlinarith [hs2, hC2_ub, show 0 ≤ C₂_val by positivity]
      have hbase : (Real.sqrt 2 * C₂_val * (400 : ℝ) ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) / 150 <
          (1 / 10 : ℝ) ^ (3 : ℝ) := by
        norm_num
        linarith
      calc ((Real.sqrt 2 * C₂_val * (400 : ℝ) ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) / 150) ^ (1 / 3 : ℝ)
          ≤ ((1 / 10 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase.le (by norm_num)
        _ = 1 / 10 := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
    have hsum_nn : 0 ≤
        (4 * (900 : ℝ) * Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound cexUncCfg * σ₁_val) / 150 +
        (4 * Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          (1000 * 150) +
        ((Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          150) ^ (1 / 3 : ℝ) := by
      rw [cexUnc_R_eq]
      have hσ1_nn : 0 ≤ σ₁_val := by positivity
      have hC2_nn : 0 ≤ C₂_val := by positivity
      positivity
    have hsum_lt :
        (4 * (900 : ℝ) * Real.sqrt 2 * (1000 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          adamRatioBound cexUncCfg * σ₁_val) / 150 +
        (4 * Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          (1000 * 150) +
        ((Real.sqrt 2 * C₂_val * adamRatioBound cexUncCfg ^ 2 * 1 * (1 / 10 ^ 15 : ℝ)) /
          150) ^ (1 / 3 : ℝ) ≤ 1 := by linarith
    have hpow := Real.rpow_le_rpow hsum_nn hsum_lt (by norm_num : (0 : ℝ) ≤ 4)
    rw [Real.one_rpow] at hpow
    exact hpow.trans (by norm_num)
  have hC₀_lt : (900 : ℝ) < Real.sqrt (1000000 : ℕ) := by
    rw [show ((1000000 : ℕ) : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlhs_ge : (50400 : ℝ) ≤
      ((1 : ℝ) / (1000000 : ℕ)) * ∑ t ∈ Finset.range 1000000,
        ∫ ω, ‖gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad t ω)‖ ∂ℙ := cexUnc_lhs_ge
  have hrhs_common :
      (Real.sqrt 2 / 150) *
        ((2 * (cexUncF 0 - 0)) / (C₂_val * ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
          (4 * adamRatioBound cexUncCfg * ‖gradient cexUncF 0‖) /
            (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
          (4 * Real.sqrt 1000 * adamRatioBound cexUncCfg * effectiveNoise σ₀_val σ₁_val 2) /
            ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
          (4 * C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
            (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
          (C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
            ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 50400 := cexUnc_rhs_common
  have hrhs2 :
      (Real.sqrt 2 / 150) *
        ((2 * 512 ^ (1 / 4 : ℝ) * adamRatioBound cexUncCfg *
            effectiveNoise σ₀_val σ₁_val 2 ^ (1 / 2 : ℝ) *
            effectiveSmoothness 1 (1 / 10 ^ 15) 1 ^ (1 / 4 : ℝ) *
            (cexUncF 0 - 0) ^ (1 / 4 : ℝ)) / ((1000000 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
          (4 * adamRatioBound cexUncCfg * ‖gradient cexUncF 0‖) /
            (1000 * ((1000000 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) +
          (C₂_val * adamRatioBound cexUncCfg ^ 2 * effectiveSmoothness 1 (1 / 10 ^ 15) 1) /
            ((1000000 : ℕ) : ℝ) ^ (7 / 4 : ℝ)) < 50400 := cexUnc_rhs2
  refine ⟨ms, ℱ, cexUncCfg, 0, cexUncGrad, 1, 1 / 10 ^ 15, 1, σ₀_val, σ₁_val, 2, 900,
    Real.sqrt 2, C₂_val, 1000, 150, 0, cexUncF, 1000000,
    by change IsProbabilityMeasure (Measure.pi cexUncCoordMeasure); infer_instance,
    by rw [cexUncCfg_lr]; norm_num, by rw [cexUncCfg_beta1],
    by rw [cexUncCfg_beta2]; norm_num, by rw [cexUncCfg_beta2]; norm_num,
    by rw [cexUncCfg_beta1, cexUncCfg_beta2]; norm_num,
    by rw [cexUncCfg_eps]; exact div_pos cexUncDelta_pos (by norm_num),
    zero_lt_one, by norm_num, zero_lt_one, le_rfl,
    by positivity, by norm_num, by norm_num, le_rfl,
    by positivity, by norm_num, by norm_num, by rw [cexUncF_zero]; norm_num,
    hC₂_eq, hC₃_eq, hlr_eq, h1β₁_eq, hu_min,
    fun x ↦ cexUncF_nonneg x, cexUncF_smooth, hsg, hcond_bdd, hcond_paff,
    hcond_bdd.hasBoundedVariance, hcond_paff.hasPAffineVariance,
    by norm_num, hC₀_lt, cexUnc_hC0_path, cexUnc_hC0_exp, hindep, hC₂_iid, hC₃_ratio,
    by norm_num, hT_ge,
    fun hcontra ↦ by linarith only [hcontra, hlhs_ge, hrhs_common],
    fun hcontra ↦ by linarith only [hcontra, hlhs_ge, hrhs2]⟩

end CexWithoutUncorrelated

end Papers.arxiv_2507_05966
