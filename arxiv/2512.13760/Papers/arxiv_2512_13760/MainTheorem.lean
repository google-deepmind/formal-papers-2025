module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Counting the Collatz
   numbers", arXiv:2512.13760 (v2), https://arxiv.org/abs/2512.13760. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_13760.BranchingAndPartitions
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Binary Entropy Bounds, Binomial Asymptotics, and Main Theorem

This module formalizes the remaining results of Section 1 and Section 4 of Chunlei Liu,
*Counting the Collatz numbers* (`arXiv:2512.13760v2`):

1. **Base-2 binary entropy and paper exponents**: `paperBinaryEntropy`, `paperClaimedExponent`
   ($0.3227 < \frac{1}{3} H_2(\frac{1}{2 + \frac{2}{3}\log_4 3}) < 0.3228$),
   `repairedExponentOfRatio`, `paperRepairedExponent` ($t = 414 / 1000$, $> 0.2816$), and
   `optimalRepairedExponent` ($t = 307 / 1000$, $> 0.324 > \mathrm{paperClaimedExponent}$).
2. **Section 4 first lemma erratum and repair**: disproof `lemma_4_1_not_isBigO_one` showing
   $\log_2 \binom{2m}{m} - 2m H_2(1/2) \ne O(1)$ (the true error term is $-\frac{1}{2}\log_2 n
   + O(1)$), together with `abs_logb_two_choose_sub_mul_paperBinaryEntropy_le` and
   `tendsto_logb_two_choose_div_of_tendsto`.
3. **Unconditional Main Theorem (`\label{main}`, Theorem 1.5)**: Although the paper's
   Section 4 proof relies on the refuted unshifted Partition Bound and omits a $(\log x)^{-1/2}$
   Stirling prefactor, specializing `collatzLevelCount_ge_repaired_partition_bound` at
   $t = 307 / 1000$ gives `optimalRepairedExponent > 0.324 > paperClaimedExponent > 0.3227`,
   proving the full literal Theorem `\ref{main}` unconditionally under standard Lean axioms
   (`main_theorem_optimal`, `main_theorem_const_mul`, `main_theorem_littleo`, `main_theorem`,
   `main_theorem_numeric`), alongside the earlier `t = 414 / 1000` sample bounds
   (`main_theorem_repaired`, `main_theorem_repaired_numeric`).
4. **Concrete non-vacuity witnesses** for Collatz numbers, levels, congruence decoding,
   `collatzCount`, `collatzLevelCount`, and `orderedPartitionCount`.

All results in this module are proved unconditionally under standard Lean axioms (zero `sorry`).

## Main declarations

- `paperBinaryEntropy`, `paperBinaryEntropy_apply`, `paperClaimedExponent`,
  `paperClaimedExponent_gt`, `paperClaimedExponent_lt`, `repairedExponentOfRatio`,
  `paperRepairedExponent`, `paperRepairedExponent_gt`, `optimalRepairedExponent`,
  `optimalRepairedExponent_gt`, `paperClaimedExponent_lt_optimalRepairedExponent`.
- `lemma_4_1_not_isBigO_one`, `abs_logb_two_choose_sub_mul_paperBinaryEntropy_le`,
  `tendsto_logb_two_choose_div_of_tendsto`.
- `main_theorem_repaired_of_ratio`, `main_theorem_repaired`, `main_theorem_repaired_numeric`,
  `main_theorem_optimal`, `main_theorem_const_mul`, `main_theorem_littleo`, `main_theorem`,
  `main_theorem_numeric`.
- `collatzNumber_witness_five`, `collatzNumber_witness_level_two`, `partition_bound_witness`.

## Source correspondence

- `collaz.tex` (`arXiv:2512.13760v2`):
  - Section 1 Theorem 1.5 and Section 4 Proof of Theorem `\ref{main}`:
    `paperBinaryEntropy`, `paperClaimedExponent`, `paperClaimedExponent_gt`, `main_theorem`,
    `main_theorem_numeric`, `main_theorem_const_mul`, `main_theorem_littleo`, and
    `main_theorem_optimal`.
  - Section 4 first lemma (`\log_2 \binom{n}{l} = H_2(l/n) n + O(1)`):
    `lemma_4_1_not_isBigO_one`, `abs_logb_two_choose_sub_mul_paperBinaryEntropy_le`,
    `tendsto_logb_two_choose_div_of_tendsto`.

## Formalization Notes

- Section 4 first lemma asserts $\log_2 \binom{n}{l} = H_2(l/n) n + O(1)$ for $\alpha n \le l
  \le n$; for $n = 2m, l = m$ ($\alpha = 1/2$), $\log_2 \binom{2m}{m} - 2m H_2(1/2) \le
  -\frac{1}{2}\log_2(2m+1) \to -\infty$, so the error term is $O(\log n)$ rather than $O(1)$.
- Section 4's Partition Bound omits a factor of $64^l$ (`lemma_4_3_counterexample`,
  `lemma_4_3_counterexample_forall`, `not_unshifted_partition_bound`), and the Section 4 proof
  uses a suboptimal level ratio $l \sim \frac{1}{3 + \log_4 3} \log_4 x$ and omits the
  Stirling $(\log x)^{-1/2}$ factor. Replacing the unshifted Partition Bound by the repaired
  $2^{l-1}$-branching bound at ratio $t = 307 / 1000$ yields asymptotic exponent
  `optimalRepairedExponent > 0.324 > paperClaimedExponent > 0.3227`, proving Theorem `\ref{main}`
  unconditionally without using the refuted Section 4 Partition Bound.
-/

@[expose] public section

namespace Papers.arxiv_2512_13760

/-! ### 1. Base-2 Binary Entropy and Exponents -/

/-- Base-2 binary entropy $H_2(p) = \mathrm{binEntropy}(p) / \ln 2$. -/
noncomputable def paperBinaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `paperBinaryEntropy`. -/
lemma paperBinaryEntropy_def (p : ℝ) :
    paperBinaryEntropy p = Real.binEntropy p / Real.log 2 :=
  rfl

/-- Explicit base-2 logarithm formula $H_2(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$. -/
theorem paperBinaryEntropy_apply (p : ℝ) :
    paperBinaryEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [paperBinaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.logb, Real.logb]
  simp only [Real.negMulLog]
  ring

/-- `paperBinaryEntropy 0 = 0`. -/
@[simp, grind =]
theorem paperBinaryEntropy_zero : paperBinaryEntropy 0 = 0 := by
  simp [paperBinaryEntropy_def]

/-- `paperBinaryEntropy 1 = 0`. -/
@[simp, grind =]
theorem paperBinaryEntropy_one : paperBinaryEntropy 1 = 0 := by
  simp [paperBinaryEntropy_def]

/-- `paperBinaryEntropy 2⁻¹ = 1`. -/
@[simp, grind =]
theorem paperBinaryEntropy_two_inv : paperBinaryEntropy (2⁻¹ : ℝ) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [paperBinaryEntropy_def, Real.binEntropy_two_inv, div_self hlog2]

/-- `paperBinaryEntropy` is nonneg on `[0, 1]`. -/
theorem paperBinaryEntropy_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ paperBinaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_nonneg (by norm_num))

/-- `paperBinaryEntropy` is continuous on `ℝ`. -/
theorem paperBinaryEntropy_continuous : Continuous paperBinaryEntropy :=
  Real.binEntropy_continuous.div_const _

/-- `paperBinaryEntropy` is strictly increasing on `[0, 1 / 2]`. -/
theorem paperBinaryEntropy_strictMonoOn :
    StrictMonoOn paperBinaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [paperBinaryEntropy_def, paperBinaryEntropy_def]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictMonoOn
      ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy) hlog2

/-- `paperBinaryEntropy` is strictly decreasing on `[1 / 2, 1]`. -/
theorem paperBinaryEntropy_strictAntiOn :
    StrictAntiOn paperBinaryEntropy (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [paperBinaryEntropy_def, paperBinaryEntropy_def]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictAntiOn
      ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy) hlog2

/-- The asymptotic exponent $\frac{1}{3} H_2\left(\frac{1}{2 + \frac{2}{3}\log_4 3}\right)$
claimed in the paper's main lower bound. -/
noncomputable def paperClaimedExponent : ℝ :=
  (1 / 3 : ℝ) * paperBinaryEntropy (1 / (2 + (2 / 3 : ℝ) * Real.logb 4 3))

/-- Asymptotic exponent achieved by the repaired partition bound at level ratio $l \sim t \log_4 x$:
$\frac{1}{2}\left(t + \left(\frac{1}{3} + \frac{t}{3}\log_4 3\right)
H_2\left(\frac{t}{\frac{1}{3} + \frac{t}{3}\log_4 3}\right)\right)$. -/
noncomputable def repairedExponentOfRatio (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (t + ((1 / 3 : ℝ) + (t / 3) * Real.logb 4 3) *
      paperBinaryEntropy (t / ((1 / 3 : ℝ) + (t / 3) * Real.logb 4 3)))

/-- Sample repaired exponent at suboptimal ratio $t = 414 / 1000$ ($> 0.2816$); see
`optimalRepairedExponent` at $t = 307 / 1000$ for an exponent exceeding `paperClaimedExponent`. -/
noncomputable def paperRepairedExponent : ℝ :=
  repairedExponentOfRatio (414 / 1000 : ℝ)

/-- Optimal near-midpoint specialization of the repaired partition exponent at $t = 307 / 1000$,
satisfying `paperClaimedExponent < 0.3228 < 0.324 < optimalRepairedExponent`. -/
noncomputable def optimalRepairedExponent : ℝ :=
  repairedExponentOfRatio (307 / 1000 : ℝ)

private lemma logb_four_three_bounds :
    (0.792481 : ℝ) < Real.logb 4 3 ∧ Real.logb 4 3 < (0.792482 : ℝ) := by
  have hlogb : Real.logb 4 3 = Real.log 3 / (2 * Real.log 2) := by
    rw [Real.logb, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hlogb]
  have h2_gt := Real.log_two_gt_d9
  have h2_lt := Real.log_two_lt_d9
  have h3_gt := Real.log_three_gt_d9
  have h3_lt := Real.log_three_lt_d9
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- Numerical lower bound `0.3227 < paperClaimedExponent`. -/
theorem paperClaimedExponent_gt : (0.3227 : ℝ) < paperClaimedExponent := by
  obtain ⟨hl43_gt, hl43_lt⟩ := logb_four_three_bounds
  have hden_gt : (2.528320 : ℝ) < 2 + (2 / 3 : ℝ) * Real.logb 4 3 := by linarith
  have hden_lt : 2 + (2 / 3 : ℝ) * Real.logb 4 3 < (2.528322 : ℝ) := by linarith
  set p := 1 / (2 + (2 / 3 : ℝ) * Real.logb 4 3)
  have hp_ge : (791 / 2000 : ℝ) ≤ p := by
    dsimp [p]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp_le : p ≤ (1 / 2 : ℝ) := by
    dsimp [p]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmono : paperBinaryEntropy (791 / 2000 : ℝ) ≤ paperBinaryEntropy p := by
    rcases eq_or_lt_of_le hp_ge with hEq | hlt
    · rw [hEq]
    · exact le_of_lt (paperBinaryEntropy_strictMonoOn
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp_le⟩ hlt)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_lt := Real.log_three_lt_d9
  have hlog5_gt := Real.log_five_gt_d9
  have hlog2000 : Real.log (2000 : ℝ) = 4 * Real.log 2 + 3 * Real.log 5 := by
    have hEq : (2000 : ℝ) = (2 : ℝ) ^ 4 * (5 : ℝ) ^ 3 := by norm_num
    rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog791 : Real.log (791 : ℝ) ≤ 5 * Real.log 2 + 2 * Real.log 5 - (9 / 800 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (791 : ℝ) / 800 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog800 : Real.log (800 : ℝ) = 5 * Real.log 2 + 2 * Real.log 5 := by
      have hEq : (800 : ℝ) = (2 : ℝ) ^ 5 * (5 : ℝ) ^ 2 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hlog1209 :
      Real.log (1209 : ℝ) ≤ 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + (9 / 1200 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1209 : ℝ) / 1200 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog1200 : Real.log (1200 : ℝ) = 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
      have hEq : (1200 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) * (5 : ℝ) ^ 2 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hent791 :
      paperBinaryEntropy (791 / 2000 : ℝ) * Real.log 2 =
        (791 / 2000 : ℝ) * (Real.log 2000 - Real.log 791) +
          (1209 / 2000 : ℝ) * (Real.log 2000 - Real.log 1209) := by
    rw [paperBinaryEntropy_def, div_mul_cancel₀ _ (by linarith),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - 791 / 2000 = 1209 / 2000 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hent_lb : (0.6711 : ℝ) < paperBinaryEntropy (791 / 2000 : ℝ) * Real.log 2 := by
    linarith
  have hclaim_mul : (0.9681 : ℝ) * Real.log 2 < paperBinaryEntropy p * Real.log 2 := by
    have h1 : paperBinaryEntropy (791 / 2000 : ℝ) * Real.log 2 ≤
        paperBinaryEntropy p * Real.log 2 :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    linarith
  dsimp [paperClaimedExponent]
  rw [show (0.3227 : ℝ) < (1 / 3 : ℝ) * paperBinaryEntropy p ↔
      (0.9681 : ℝ) * Real.log 2 < paperBinaryEntropy p * Real.log 2 by
    constructor <;> intro h <;> nlinarith]
  exact hclaim_mul

/-- Numerical upper bound `paperClaimedExponent < 0.3228`. -/
theorem paperClaimedExponent_lt : paperClaimedExponent < (0.3228 : ℝ) := by
  obtain ⟨hl43_gt, _⟩ := logb_four_three_bounds
  have hden_gt : (2.528320 : ℝ) < 2 + (2 / 3 : ℝ) * Real.logb 4 3 := by linarith
  set p := 1 / (2 + (2 / 3 : ℝ) * Real.logb 4 3)
  have hp_ge : (0 : ℝ) ≤ p := by
    dsimp [p]
    positivity
  have hp_le : p ≤ (989 / 2500 : ℝ) := by
    dsimp [p]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmono : paperBinaryEntropy p ≤ paperBinaryEntropy (989 / 2500 : ℝ) := by
    rcases eq_or_lt_of_le hp_le with hEq | hlt
    · rw [hEq]
    · exact le_of_lt (paperBinaryEntropy_strictMonoOn
        ⟨hp_ge, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog3_gt := Real.log_three_gt_d9
  have hlog5_lt := Real.log_five_lt_d9
  have hlog2500 : Real.log (2500 : ℝ) = 2 * Real.log 2 + 4 * Real.log 5 := by
    have hEq : (2500 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 4 := by norm_num
    rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog989 :
      3 * Real.log 2 + 3 * Real.log 5 - (11 / 989 : ℝ) ≤ Real.log (989 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1000 : ℝ) / 989 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog1000 : Real.log (1000 : ℝ) = 3 * Real.log 2 + 3 * Real.log 5 := by
      have hEq : (1000 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) ^ 3 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hlog1511 :
      2 * Real.log 2 + Real.log 3 + 3 * Real.log 5 + (11 / 1511 : ℝ) ≤ Real.log (1511 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1500 : ℝ) / 1511 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog1500 : Real.log (1500 : ℝ) = 2 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
      have hEq : (1500 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) * (5 : ℝ) ^ 3 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hent989 :
      paperBinaryEntropy (989 / 2500 : ℝ) * Real.log 2 =
        (989 / 2500 : ℝ) * (Real.log 2500 - Real.log 989) +
          (1511 / 2500 : ℝ) * (Real.log 2500 - Real.log 1511) := by
    rw [paperBinaryEntropy_def, div_mul_cancel₀ _ (by linarith),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - 989 / 2500 = 1511 / 2500 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hent_ub :
      paperBinaryEntropy (989 / 2500 : ℝ) * Real.log 2 < (0.9684 : ℝ) * Real.log 2 := by
    linarith
  have hclaim_mul : paperBinaryEntropy p * Real.log 2 < (0.9684 : ℝ) * Real.log 2 := by
    have h1 : paperBinaryEntropy p * Real.log 2 ≤
        paperBinaryEntropy (989 / 2500 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    linarith
  dsimp [paperClaimedExponent]
  rw [show (1 / 3 : ℝ) * paperBinaryEntropy p < (0.3228 : ℝ) ↔
      paperBinaryEntropy p * Real.log 2 < (0.9684 : ℝ) * Real.log 2 by
    constructor <;> intro h <;> nlinarith]
  exact hclaim_mul

/-- Numerical lower bound `0.2816 < paperRepairedExponent`. -/
theorem paperRepairedExponent_gt : (0.2816 : ℝ) < paperRepairedExponent := by
  obtain ⟨hl43_gt, hl43_lt⟩ := logb_four_three_bounds
  set t := (414 / 1000 : ℝ)
  set u := (1 / 3 : ℝ) + (t / 3) * Real.logb 4 3
  set p := t / u
  have hu_gt : (0.44269 : ℝ) < u := by dsimp [u, t]; linarith
  have hu_lt : u < (0.44270 : ℝ) := by dsimp [u, t]; linarith
  have hp_ge : (1 / 2 : ℝ) ≤ p := by
    dsimp [p, t]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp_le : p ≤ (15 / 16 : ℝ) := by
    dsimp [p, t]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hanti : paperBinaryEntropy (15 / 16 : ℝ) ≤ paperBinaryEntropy p := by
    rcases eq_or_lt_of_le hp_le with hEq | hlt
    · rw [hEq]
    · exact le_of_lt (paperBinaryEntropy_strictAntiOn
        ⟨hp_ge, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_lt := Real.log_three_lt_d9
  have hlog5_lt := Real.log_five_lt_d9
  have hent1516 :
      paperBinaryEntropy (15 / 16 : ℝ) * Real.log 2 =
        4 * Real.log 2 - (15 / 16 : ℝ) * (Real.log 3 + Real.log 5) := by
    rw [paperBinaryEntropy_def, div_mul_cancel₀ _ (by linarith),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - 15 / 16 = (16 : ℝ)⁻¹ by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_inv]
    have hlog15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
      have hEq : (15 : ℝ) = 3 * 5 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num)]
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have hEq : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [hEq, Real.log_pow]
      push_cast
      ring
    linarith
  have hent1516_gt : (0.3372 : ℝ) < paperBinaryEntropy (15 / 16 : ℝ) := by
    have hmul_gt : (0.3372 : ℝ) * Real.log 2 < paperBinaryEntropy (15 / 16 : ℝ) * Real.log 2 := by
      nlinarith
    nlinarith
  have hent_p_gt : (0.3372 : ℝ) < paperBinaryEntropy p := lt_of_lt_of_le hent1516_gt hanti
  dsimp [paperRepairedExponent, repairedExponentOfRatio]
  change (0.2816 : ℝ) < (1 / 2 : ℝ) * (t + u * paperBinaryEntropy p)
  have ht_val : t = (0.414 : ℝ) := by dsimp [t]; norm_num
  nlinarith

/-- Numerical lower bound `0.324 < optimalRepairedExponent`. -/
theorem optimalRepairedExponent_gt : (0.324 : ℝ) < optimalRepairedExponent := by
  obtain ⟨hl43_gt, hl43_lt⟩ := logb_four_three_bounds
  set t := (307 / 1000 : ℝ)
  set u := (1 / 3 : ℝ) + (t / 3) * Real.logb 4 3
  set p := t / u
  have hu_gt : (0.4144305 : ℝ) < u := by dsimp [u, t]; linarith
  have hu_lt : u < (0.4144307 : ℝ) := by dsimp [u, t]; linarith
  have hp_ge : (1 / 2 : ℝ) ≤ p := by
    dsimp [p, t]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp_le : p ≤ (371 / 500 : ℝ) := by
    dsimp [p, t]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hanti : paperBinaryEntropy (371 / 500 : ℝ) ≤ paperBinaryEntropy p := by
    rcases eq_or_lt_of_le hp_le with hEq | hlt
    · rw [hEq]
    · exact le_of_lt (paperBinaryEntropy_strictAntiOn
        ⟨hp_ge, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_lt := Real.log_three_lt_d9
  have hlog500 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
    have hEq : (500 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 3 := by norm_num
    rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog371 : Real.log (371 : ℝ) ≤ Real.log 3 + 3 * Real.log 5 - (4 / 375 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (371 : ℝ) / 375 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog375 : Real.log (375 : ℝ) = Real.log 3 + 3 * Real.log 5 := by
      have hEq : (375 : ℝ) = 3 * (5 : ℝ) ^ 3 := by norm_num
      rw [hEq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    linarith
  have hlog129 : Real.log (129 : ℝ) ≤ 3 * Real.log 5 + (4 / 125 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (129 : ℝ) / 125 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hsub
    have hlog125 : Real.log (125 : ℝ) = 3 * Real.log 5 := by
      have hEq : (125 : ℝ) = (5 : ℝ) ^ 3 := by norm_num
      rw [hEq, Real.log_pow]
      push_cast
      ring
    linarith
  have hent371 :
      paperBinaryEntropy (371 / 500 : ℝ) * Real.log 2 =
        (371 / 500 : ℝ) * (Real.log 500 - Real.log 371) +
          (129 / 500 : ℝ) * (Real.log 500 - Real.log 129) := by
    rw [paperBinaryEntropy_def, div_mul_cancel₀ _ (by linarith),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    rw [show (1 : ℝ) - 371 / 500 = 129 / 500 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hent371_gt : (0.8234 : ℝ) < paperBinaryEntropy (371 / 500 : ℝ) := by
    have hmul_gt :
        (0.8234 : ℝ) * Real.log 2 < paperBinaryEntropy (371 / 500 : ℝ) * Real.log 2 := by
      linarith
    nlinarith
  have hent_p_gt : (0.8234 : ℝ) < paperBinaryEntropy p := lt_of_lt_of_le hent371_gt hanti
  dsimp [optimalRepairedExponent, repairedExponentOfRatio]
  change (0.324 : ℝ) < (1 / 2 : ℝ) * (t + u * paperBinaryEntropy p)
  have ht_val : t = (0.307 : ℝ) := by dsimp [t]; norm_num
  nlinarith

/-- Strict separation showing the $t = 307 / 1000$ specialization of the repaired partition bound
strictly exceeds the exponent claimed in Theorem `\ref{main}`. -/
theorem paperClaimedExponent_lt_optimalRepairedExponent :
    paperClaimedExponent < optimalRepairedExponent := by
  have h1 := paperClaimedExponent_lt
  have h2 := optimalRepairedExponent_gt
  linarith

/-! ### 2. Section 4 First Lemma Erratum and Sharp Binomial Entropy Bounds -/

private lemma central_binom_sq_mul_le_sixteen_pow :
    ∀ m : ℕ, (((2 * m).choose m : ℝ) ^ 2) * (2 * (m : ℝ) + 1) ≤ (16 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) =
        ((2 * (2 * (m : ℝ) + 1)) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
      have hnat : (m + 1) * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose m := by
        have hpas : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
          have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            have := (Nat.choose_symm_add (a := m) (b := m + 1)).symm
            simpa [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
          ring
        have hmul := Nat.choose_mul_succ_eq (2 * m) m
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at hmul
        calc (m + 1) * (2 * (m + 1)).choose (m + 1)
            = 2 * ((2 * m + 1).choose m * (m + 1)) := by rw [hpas]; ring
          _ = 2 * ((2 * m).choose m * (2 * m + 1)) := by rw [← hmul]
          _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring
      have hcast : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast hnat
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linarith
    have ih := central_binom_sq_mul_le_sixteen_pow m
    rw [hrec]
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hsq : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) ^ 2 := sq_nonneg _
    have hquad : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) ≤ 4 * ((m : ℝ) + 1) ^ 2 := by nlinarith
    have h23 : 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 := by ring
    calc ((2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((2 * m).choose m : ℝ)) ^ 2) *
          (2 * ((m : ℝ) + 1) + 1)
        = (4 * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) / ((m : ℝ) + 1) ^ 2) *
            (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
          rw [h23]
          field_simp
          ring
      _ ≤ 16 * (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hsq (by positivity))
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ ≤ 16 * (16 : ℝ) ^ m := by linarith
      _ = (16 : ℝ) ^ (m + 1) := by rw [pow_succ']

/-- **Section 4, First Lemma Erratum**: along $n = 2m, l = m$ (which satisfies
$\frac{1}{2} n \le l \le n$), $\log_2 \binom{2m}{m} - 2m H_2(1/2) \le -\frac{1}{2}\log_2(2m + 1)
\to -\infty$, refuting the claimed $O(1)$ remainder. -/
theorem lemma_4_1_not_isBigO_one :
    ¬ ((fun m : ℕ ↦
        Real.logb 2 ((2 * m).choose m : ℝ) -
          (2 * m : ℝ) * paperBinaryEntropy ((m : ℝ) / (2 * m : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let M := max (max N₀ 1) (Nat.ceil ((2 : ℝ) ^ (2 * max C 0 + 1)))
  have hM_ge : N₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_pos : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbound := hN₀ M hM_ge
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hbound
  have hhalf : (M : ℝ) / (2 * M : ℝ) = (2⁻¹ : ℝ) := by
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    field_simp
  have hent : (2 * M : ℝ) * paperBinaryEntropy ((M : ℝ) / (2 * M : ℝ)) = 2 * (M : ℝ) := by
    rw [hhalf, paperBinaryEntropy_two_inv, mul_one]
  have hsq_pos : (0 : ℝ) < (((2 * M).choose M : ℝ) ^ 2) * (2 * (M : ℝ) + 1) := by
    have hc : 0 < (2 * M).choose M := Nat.choose_pos (by omega)
    positivity
  have hlog_le :
      Real.logb 2 ((((2 * M).choose M : ℝ) ^ 2) * (2 * (M : ℝ) + 1)) ≤
        Real.logb 2 ((16 : ℝ) ^ M) :=
    Real.logb_le_logb_of_le (by norm_num) hsq_pos (central_binom_sq_mul_le_sixteen_pow M)
  have hch_ne : (((2 * M).choose M : ℝ) ^ 2) ≠ 0 := by
    have hc : (0 : ℝ) < ((2 * M).choose M : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : M ≤ 2 * M)
    positivity
  rw [Real.logb_mul hch_ne (by linarith : (2 * (M : ℝ) + 1) ≠ 0),
    Real.logb_pow, Real.logb_pow,
    show Real.logb 2 (16 : ℝ) = 4 by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.logb_pow]
      simp] at hlog_le
  push_cast at hlog_le
  have hdiff_le :
      Real.logb 2 ((2 * M).choose M : ℝ) -
        (2 * M : ℝ) * paperBinaryEntropy ((M : ℝ) / (2 * M : ℝ)) ≤
      -(1 / 2 : ℝ) * Real.logb 2 (2 * (M : ℝ) + 1) := by
    rw [hent]
    linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hM_large : (2 : ℝ) ^ (2 * max C 0 + 1) ≤ 2 * (M : ℝ) + 1 := by
    have h1 : (2 : ℝ) ^ (2 * max C 0 + 1) ≤ (M : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right (max N₀ 1) _)
    linarith
  have hlog_large : 2 * max C 0 + 1 ≤ Real.logb 2 (2 * (M : ℝ) + 1) := by
    calc 2 * max C 0 + 1
        = Real.logb 2 ((2 : ℝ) ^ (2 * max C 0 + 1)) := by
          rw [Real.logb_rpow (by norm_num) (by linarith)]
      _ ≤ Real.logb 2 (2 * (M : ℝ) + 1) :=
          Real.logb_le_logb_of_le (by norm_num)
            (Real.rpow_pos_of_pos (by norm_num) (2 * max C 0 + 1)) hM_large
  have habs_ge : max C 0 + (1 / 2 : ℝ) ≤
      |Real.logb 2 ((2 * M).choose M : ℝ) -
        (2 * M : ℝ) * paperBinaryEntropy ((M : ℝ) / (2 * M : ℝ))| := by
    rw [abs_of_nonpos (by linarith [show (0 : ℝ) < 2 * max C 0 + 1 by linarith])]
    linarith
  have hC_le : C ≤ max C 0 := le_max_left _ _
  linarith

/-- **Repaired Section 4, First Lemma**: for all $0 < n$ and $l \le n$,
$$0 \le n H_2(l / n) - \log_2 \binom{n}{l} \le \log_2(n + 1).$$ -/
theorem abs_logb_two_choose_sub_mul_paperBinaryEntropy_le {n l : ℕ} (hn : 0 < n) (hln : l ≤ n) :
    0 ≤ (n : ℝ) * paperBinaryEntropy ((l : ℝ) / n) - Real.logb 2 (n.choose l : ℝ) ∧
      (n : ℝ) * paperBinaryEntropy ((l : ℝ) / n) - Real.logb 2 (n.choose l : ℝ) ≤
        Real.logb 2 (n + 1 : ℝ) := by
  have hup := Real.logb_two_choose_le_mul_binEntropy hn hln
  have hlo := Real.mul_binEntropy_sub_logb_le_logb_two_choose hn hln
  rw [paperBinaryEntropy_def]
  exact ⟨sub_nonneg.mpr (by linarith), sub_le_iff_le_add'.mpr (by linarith)⟩

/-- Normalized limit form of Section 4's first lemma: whenever $l_n \le n$ and $l_n / n \to \rho
\in (0, 1)$, $\frac{1}{n}\log_2 \binom{n}{l_n} \to H_2(\rho)$. -/
theorem tendsto_logb_two_choose_div_of_tendsto {l : ℕ → ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : Filter.Tendsto (fun n : ℕ ↦ (l n : ℝ) / (n : ℝ)) Filter.atTop (nhds ρ)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n.choose (l n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (paperBinaryEntropy ρ)) := by
  rw [paperBinaryEntropy_def]
  exact Real.tendsto_logb_choose_div_of_tendsto hρ hl

/-! ### 3. Main Theorem (`\label{main}`, Theorem 1.5): Unconditional Proofs -/

private lemma logb_two_eq_two_mul_logb_four (x : ℝ) :
    Real.logb 2 x = 2 * Real.logb 4 x := by
  rw [Real.logb, Real.logb, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  field_simp

private lemma tendsto_logb_four_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.logb 4 x) Filter.atTop Filter.atTop :=
  Real.tendsto_logb_atTop (by norm_num)

private lemma rpow_le_natCast_of_logb_le {x y : ℝ} {N : ℕ} (hx : 1 ≤ x) (hN : 1 ≤ N)
    (hlog : y * Real.logb 2 x ≤ Real.logb 2 (N : ℝ)) :
    x ^ y ≤ (N : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc x ^ y
      = ((2 : ℝ) ^ Real.logb 2 x) ^ y := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hx_pos]
    _ = (2 : ℝ) ^ (y * Real.logb 2 x) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = (N : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) hN_pos

private lemma tendsto_floor_linear_div_logb_four {c d : ℝ} (hc : 0 ≤ c) (l : ℝ → ℕ)
    (hl : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / Real.logb 4 x) Filter.atTop (nhds d)) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.floor (c * Real.logb 4 x + (l x : ℝ)) : ℝ) / Real.logb 4 x)
      Filter.atTop (nhds (c + d)) := by
  have hlog_pos : ∀ᶠ x : ℝ in Filter.atTop, 0 < Real.logb 4 x :=
    tendsto_logb_four_atTop.eventually_gt_atTop 0
  have hdiv_zero : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.logb 4 x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_logb_four_atTop
  have hlo : Filter.Tendsto
      (fun x : ℝ ↦ c + (l x : ℝ) / Real.logb 4 x - (1 : ℝ) / Real.logb 4 x)
      Filter.atTop (nhds (c + d)) := by
    simpa using (tendsto_const_nhds.add hl).sub hdiv_zero
  have hhi : Filter.Tendsto
      (fun x : ℝ ↦ c + (l x : ℝ) / Real.logb 4 x)
      Filter.atTop (nhds (c + d)) :=
    tendsto_const_nhds.add hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hlog_pos] with x hx
    have hfl : c * Real.logb 4 x + (l x : ℝ) - 1 <
        (Nat.floor (c * Real.logb 4 x + (l x : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hne : Real.logb 4 x ≠ 0 := ne_of_gt hx
    have hrew : c + (l x : ℝ) / Real.logb 4 x - 1 / Real.logb 4 x =
        (c * Real.logb 4 x + (l x : ℝ) - 1) / Real.logb 4 x := by
      field_simp
    rw [hrew, div_le_div_iff_of_pos_right hx]
    linarith
  · filter_upwards [hlog_pos] with x hx
    have hfl : (Nat.floor (c * Real.logb 4 x + (l x : ℝ)) : ℝ) ≤
        c * Real.logb 4 x + (l x : ℝ) :=
      Nat.floor_le (by positivity)
    have hne : Real.logb 4 x ≠ 0 := ne_of_gt hx
    have hrew : c + (l x : ℝ) / Real.logb 4 x =
        (c * Real.logb 4 x + (l x : ℝ)) / Real.logb 4 x := by
      field_simp
    rw [hrew, div_le_div_iff_of_pos_right hx]
    linarith

private lemma tendsto_logb_two_succ_div_logb_two {b : ℝ} (hb : 0 < b) {n : ℝ → ℕ}
    (hn : Filter.Tendsto (fun x : ℝ ↦ (n x : ℝ) / Real.logb 4 x) Filter.atTop (nhds b)) :
    Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x)
      Filter.atTop (nhds 0) := by
  have hlog2_atTop : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop :=
    Real.tendsto_logb_atTop (by norm_num)
  have hlog_div : Filter.Tendsto (fun u : ℝ ↦ Real.logb 2 u / u) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).div_const (Real.log 2)
    simp only [pow_one, one_mul, add_zero, zero_div] at h
    refine h.congr fun u ↦ ?_
    rw [Real.logb]
    ring
  have hscaled : Filter.Tendsto
      (fun x : ℝ ↦ (b + 1) * (Real.logb 2 ((b + 1) * Real.logb 2 x) / ((b + 1) * Real.logb 2 x)))
      Filter.atTop (nhds 0) := by
    have hcomp := hlog_div.comp (hlog2_atTop.const_mul_atTop (show 0 < b + 1 by linarith))
    simpa using hcomp.const_mul (b + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlogx : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
    have hlogn : 0 ≤ Real.logb 2 ((n x : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (n x : ℝ) by positivity])
    exact div_nonneg hlogn hlogx
  · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      hn.eventually (eventually_lt_nhds (by linarith : b < b + 1 / 2))] with x hx hlt
    have hlog4_pos : 0 < Real.logb 4 x := Real.logb_pos (by norm_num) (by linarith)
    have hlog2_pos : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) (by linarith)
    have hn_le : (n x : ℝ) ≤ (b + 1 / 2) * Real.logb 4 x := by
      have := (div_lt_iff₀ hlog4_pos).mp hlt
      linarith
    have h1_le : (1 : ℝ) ≤ (1 / 2) * Real.logb 4 x := by
      have h2_le : (2 : ℝ) ≤ Real.logb 4 x := by
        rw [show (2 : ℝ) = Real.logb 4 16 by
          rw [Real.logb, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.log_pow]
          push_cast
          field_simp]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
      linarith
    have hn1_le : (n x : ℝ) + 1 ≤ (b + 1) * Real.logb 2 x := by
      rw [logb_two_eq_two_mul_logb_four]
      linarith
    have hlog_le : Real.logb 2 ((n x : ℝ) + 1) ≤ Real.logb 2 ((b + 1) * Real.logb 2 x) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hn1_le
    calc Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x
        ≤ Real.logb 2 ((b + 1) * Real.logb 2 x) / Real.logb 2 x :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
      _ = (b + 1) * (Real.logb 2 ((b + 1) * Real.logb 2 x) / ((b + 1) * Real.logb 2 x)) := by
          have hb1 : b + 1 ≠ 0 := by linarith
          field_simp

private lemma eventually_one_le_of_tendsto_div_logb_four {a : ℝ} (ha : 0 < a) {l : ℝ → ℕ}
    (hl : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / Real.logb 4 x) Filter.atTop (nhds a)) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ l x := by
  refine ((hl.eventually (eventually_gt_nhds (by linarith : a / 2 < a))).and
    (tendsto_logb_four_atTop.eventually_ge_atTop (2 / a))).mono fun x ⟨hl_gt, hlog_ge⟩ ↦ ?_
  have hlog_pos : 0 < Real.logb 4 x := lt_of_lt_of_le (by positivity) hlog_ge
  have hmul : (a / 2) * Real.logb 4 x < (l x : ℝ) := (lt_div_iff₀ hlog_pos).mp hl_gt
  have h2 : (a / 2) * (2 / a) ≤ (a / 2) * Real.logb 4 x :=
    mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have h3 : (a / 2) * (2 / a) = 1 := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp
  have h1 : (1 : ℝ) < (l x : ℝ) := lt_of_le_of_lt (h3 ▸ h2) hmul
  exact Nat.one_le_cast.mp (le_of_lt h1)

private lemma eventually_rpow_le_two_pow_mul_choose
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    {l n : ℝ → ℕ}
    (hl : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / Real.logb 4 x) Filter.atTop (nhds a))
    (hn : Filter.Tendsto (fun x : ℝ ↦ (n x : ℝ) / Real.logb 4 x) Filter.atTop (nhds b)) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ ((1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)) - ε) ≤
        ((2 ^ (l x - 1) * (n x).choose (l x) : ℕ) : ℝ) := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hlog4_atTop := tendsto_logb_four_atTop
  have hratio : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / (n x : ℝ)) Filter.atTop (nhds (a / b)) := by
    have hdiv := hl.div hn (ne_of_gt hb_pos)
    refine hdiv.congr' ?_
    filter_upwards [hlog4_atTop.eventually_gt_atTop 0] with x hx
    exact div_div_div_cancel_right₀ (ne_of_gt hx) _ _
  have hent_lim : Filter.Tendsto
      (fun x : ℝ ↦ paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)))
      Filter.atTop (nhds (paperBinaryEntropy (a / b))) :=
    paperBinaryEntropy_continuous.continuousAt.tendsto.comp hratio
  have hn_div2 : Filter.Tendsto (fun x : ℝ ↦ (n x : ℝ) / Real.logb 2 x)
      Filter.atTop (nhds ((1 / 2 : ℝ) * b)) := by
    have h := hn.const_mul (1 / 2 : ℝ)
    refine h.congr fun x ↦ ?_
    rw [logb_two_eq_two_mul_logb_four]
    ring
  have hl_div2 : Filter.Tendsto (fun x : ℝ ↦ ((l x : ℝ) - 1) / Real.logb 2 x)
      Filter.atTop (nhds ((1 / 2 : ℝ) * a)) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / Real.logb 2 x)
        Filter.atTop (nhds ((1 / 2 : ℝ) * a)) := by
      have h := hl.const_mul (1 / 2 : ℝ)
      refine h.congr fun x ↦ ?_
      rw [logb_two_eq_two_mul_logb_four]
      ring
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.logb 2 x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_logb_atTop (by norm_num))
    simpa [sub_div] using h1.sub h2
  have hmain_lim : Filter.Tendsto
      (fun x : ℝ ↦ ((n x : ℝ) / Real.logb 2 x) * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
        Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x)
      Filter.atTop (nhds ((1 / 2 : ℝ) * (b * paperBinaryEntropy (a / b)))) := by
    have h := (hn_div2.mul hent_lim).sub (tendsto_logb_two_succ_div_logb_two hb_pos hn)
    simpa [mul_assoc, sub_zero] using h
  have hmain_lim2 : Filter.Tendsto
      (fun x : ℝ ↦ ((l x : ℝ) - 1) / Real.logb 2 x +
        (((n x : ℝ) / Real.logb 2 x) * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
          Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)))) := by
    have h := hl_div2.add hmain_lim
    simpa [mul_add, add_assoc] using h
  have hthr2 :
      (1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)) - ε <
        (1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)) := by linarith
  have hev_common : ∀ᶠ x : ℝ in Filter.atTop,
      (2 : ℝ) ≤ x ∧ 1 ≤ l x ∧ l x ≤ n x ∧
      (1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)) - ε <
        ((l x : ℝ) - 1) / Real.logb 2 x +
          (((n x : ℝ) / Real.logb 2 x) * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
            Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x) := by
    refine (Filter.eventually_ge_atTop (2 : ℝ)).and
      ((eventually_one_le_of_tendsto_div_logb_four ha hl).and
        (((hn.sub hl).eventually (eventually_gt_nhds (by linarith : (0 : ℝ) < b - a))).and
          (hmain_lim2.eventually (eventually_gt_nhds hthr2)))) |>.mono fun x hx ↦ ?_
    rcases hx with ⟨hx2, hl_nat, hdiff_gt, hm2⟩
    have hlog4_pos : 0 < Real.logb 4 x := Real.logb_pos (by norm_num) (by linarith)
    have hln_real : (l x : ℝ) ≤ (n x : ℝ) := by
      have hsub : 0 < ((n x : ℝ) - (l x : ℝ)) / Real.logb 4 x := by
        simpa [sub_div] using hdiff_gt
      have := (div_pos_iff_of_pos_right hlog4_pos).mp hsub
      linarith
    have hln_nat : l x ≤ n x := Nat.cast_le.mp hln_real
    exact ⟨hx2, hl_nat, hln_nat, hm2⟩
  refine hev_common.mono fun x ⟨hx2, hl1, hln_nat, hm2⟩ ↦ ?_
  have hlog2_pos : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) (by linarith)
  have hn_pos : 0 < n x := lt_of_lt_of_le (by omega : 0 < 1) (le_trans hl1 hln_nat)
  have hch_pos : 1 ≤ (n x).choose (l x) := Nat.choose_pos hln_nat
  have hprod_pos : 1 ≤ 2 ^ (l x - 1) * (n x).choose (l x) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) hch_pos
  have hbin := (abs_logb_two_choose_sub_mul_paperBinaryEntropy_le hn_pos hln_nat).2
  refine rpow_le_natCast_of_logb_le (by linarith) hprod_pos ?_
  have hlin : (((l x : ℝ) - 1) / Real.logb 2 x +
      ((n x : ℝ) / Real.logb 2 x * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
        Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x)) * Real.logb 2 x =
      ((l x : ℝ) - 1) +
        ((n x : ℝ) * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
          Real.logb 2 ((n x : ℝ) + 1)) := by
    have hne : Real.logb 2 x ≠ 0 := ne_of_gt hlog2_pos
    field_simp
  have hmul : ((1 / 2 : ℝ) * (a + b * paperBinaryEntropy (a / b)) - ε) * Real.logb 2 x <
      (((l x : ℝ) - 1) / Real.logb 2 x +
        ((n x : ℝ) / Real.logb 2 x * paperBinaryEntropy ((l x : ℝ) / (n x : ℝ)) -
          Real.logb 2 ((n x : ℝ) + 1) / Real.logb 2 x)) * Real.logb 2 x :=
    mul_lt_mul_of_pos_right hm2 hlog2_pos
  have hlog_prod :
      Real.logb 2 ((2 ^ (l x - 1) * (n x).choose (l x) : ℕ) : ℝ) =
        ((l x : ℝ) - 1) + Real.logb 2 ((n x).choose (l x) : ℝ) := by
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hl1, Nat.cast_one]
  rw [hlog_prod]
  linarith

/-- **Repaired Asymptotic Main Theorem (parametric ratio)**: for every $t > 0$ with
$t < \frac{1}{3} + \frac{t}{3}\log_4 3$ and every $\varepsilon > 0$,
$\pi(x) \ge x^{\mathrm{repairedExponentOfRatio}(t) - \varepsilon}$ for all sufficiently
large $x$. -/
theorem main_theorem_repaired_of_ratio {t ε : ℝ} (ht : 0 < t)
    (ht_lt : t < (1 / 3 : ℝ) + (t / 3) * Real.logb 4 3) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (repairedExponentOfRatio t - ε) ≤ (collatzCount x : ℝ) := by
  let l : ℝ → ℕ := fun x ↦ Nat.floor (t * Real.logb 4 x)
  let n : ℝ → ℕ := fun x ↦
    Nat.floor ((1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3)
  have hl_lim : Filter.Tendsto (fun x : ℝ ↦ (l x : ℝ) / Real.logb 4 x) Filter.atTop (nhds t) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ (((0 : ℕ) : ℝ) / Real.logb 4 x))
        Filter.atTop (nhds 0) := by
      simp
    have h := tendsto_floor_linear_div_logb_four (d := 0) (le_of_lt ht) (fun _ : ℝ ↦ (0 : ℕ)) h0
    simpa [l] using h
  have hn_lim : Filter.Tendsto (fun x : ℝ ↦ (n x : ℝ) / Real.logb 4 x)
      Filter.atTop (nhds ((1 / 3 : ℝ) + (t / 3) * Real.logb 4 3)) := by
    have hlog_pos := tendsto_logb_four_atTop.eventually_gt_atTop 0
    have hdiv_zero : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.logb 4 x)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_logb_four_atTop
    have hsum : Filter.Tendsto
        (fun x : ℝ ↦ (1 / 3 : ℝ) + ((l x : ℝ) / Real.logb 4 x) * ((1 / 3 : ℝ) * Real.logb 4 3))
        Filter.atTop (nhds ((1 / 3 : ℝ) + (t / 3) * Real.logb 4 3)) := by
      convert tendsto_const_nhds.add (hl_lim.mul_const ((1 / 3 : ℝ) * Real.logb 4 3)) using 2
      ring
    have hsum_sub : Filter.Tendsto
        (fun x : ℝ ↦
          ((1 / 3 : ℝ) + ((l x : ℝ) / Real.logb 4 x) * ((1 / 3 : ℝ) * Real.logb 4 3)) -
            1 / Real.logb 4 x)
        Filter.atTop (nhds ((1 / 3 : ℝ) + (t / 3) * Real.logb 4 3)) := by
      simpa using hsum.sub hdiv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum_sub hsum ?_ ?_
    · filter_upwards [hlog_pos] with x hx
      have hfl := Nat.sub_one_lt_floor
        ((1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3)
      have hne : Real.logb 4 x ≠ 0 := ne_of_gt hx
      have hrew : ((1 / 3 : ℝ) + ((l x : ℝ) / Real.logb 4 x) * ((1 / 3 : ℝ) * Real.logb 4 3)) -
          1 / Real.logb 4 x =
          ((1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3 - 1) / Real.logb 4 x := by
        field_simp
      rw [hrew, div_le_div_iff_of_pos_right hx]
      linarith
    · filter_upwards [hlog_pos] with x hx
      have hlog43_nonneg : 0 ≤ Real.logb 4 3 := Real.logb_nonneg (by norm_num) (by norm_num)
      have hfl := Nat.floor_le
        (show 0 ≤ (1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3 by positivity)
      have hne : Real.logb 4 x ≠ 0 := ne_of_gt hx
      have hrew : (1 / 3 : ℝ) + ((l x : ℝ) / Real.logb 4 x) * ((1 / 3 : ℝ) * Real.logb 4 3) =
          ((1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3) / Real.logb 4 x := by
        field_simp
      rw [hrew, div_le_div_iff_of_pos_right hx]
      linarith
  have hasymp := eventually_rpow_le_two_pow_mul_choose ht ht_lt hε hl_lim hn_lim
  refine (Filter.eventually_ge_atTop (1 : ℝ)).and
    ((eventually_one_le_of_tendsto_div_logb_four ht hl_lim).and hasymp) |>.mono
      fun x ⟨hx1, hl_pos, hrpow⟩ ↦ ?_
  have hlog4_nonneg : 0 ≤ Real.logb 4 x := Real.logb_nonneg (by norm_num) hx1
  have hlog43_nonneg : 0 ≤ Real.logb 4 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hy_nonneg : 0 ≤ (1 / 3 : ℝ) * Real.logb 4 x + (l x : ℝ) / 3 * Real.logb 4 3 := by
    positivity
  have hpb := collatzLevelCount_ge_repaired_partition_bound hx1 hl_pos
  rw [orderedPartitionCount_eq_choose hy_nonneg hl_pos] at hpb
  have htot := le_trans hpb (collatzLevelCount_le_collatzCount x (l x))
  have htot_r : ((2 ^ (l x - 1) * (n x).choose (l x) : ℕ) : ℝ) ≤ (collatzCount x : ℝ) := by
    exact_mod_cast htot
  exact le_trans hrpow htot_r

/-- **Sample Repaired Bound (`t = 414 / 1000`)**: for every $\varepsilon > 0$,
$\pi(x) \ge x^{\mathrm{paperRepairedExponent} - \varepsilon}$ as $x \to +\infty$. -/
theorem main_theorem_repaired {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (paperRepairedExponent - ε) ≤ (collatzCount x : ℝ) := by
  obtain ⟨hl43_gt, _⟩ := logb_four_three_bounds
  exact main_theorem_repaired_of_ratio (by norm_num) (by linarith) hε

/-- **Sample Explicit Numerical Bound (`t = 414 / 1000`)**: $\pi(x) \ge x^{0.2816}$ for all
sufficiently large $x$. -/
theorem main_theorem_repaired_numeric :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (0.2816 : ℝ) ≤ (collatzCount x : ℝ) := by
  have hexp := paperRepairedExponent_gt
  have hε : 0 < paperRepairedExponent - (0.2816 : ℝ) := sub_pos.mpr hexp
  refine (Filter.eventually_ge_atTop (1 : ℝ)).and (main_theorem_repaired hε) |>.mono fun x hx ↦ ?_
  have hsub : paperRepairedExponent - (paperRepairedExponent - (0.2816 : ℝ)) = (0.2816 : ℝ) := by
    ring
  rw [hsub] at hx
  exact hx.2

/-- **Optimal Repaired Main Theorem (`t = 307 / 1000`)**: for every $\varepsilon > 0$,
$\pi(x) \ge x^{\mathrm{optimalRepairedExponent} - \varepsilon}$ for all sufficiently large $x$. -/
theorem main_theorem_optimal {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (optimalRepairedExponent - ε) ≤ (collatzCount x : ℝ) := by
  obtain ⟨hl43_gt, _⟩ := logb_four_three_bounds
  exact main_theorem_repaired_of_ratio (by norm_num) (by linarith) hε

/-- **Stronger Constant-Multiple Form of Theorem `\ref{main}`**: for every $c : \mathbb{R}$,
$c \cdot x^{\mathrm{paperClaimedExponent}} \le \pi(x)$ for all sufficiently large $x$. -/
theorem main_theorem_const_mul (c : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      c * x ^ paperClaimedExponent ≤ (collatzCount x : ℝ) := by
  have hlt := paperClaimedExponent_lt_optimalRepairedExponent
  set ε : ℝ := (optimalRepairedExponent - paperClaimedExponent) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set δ : ℝ := (optimalRepairedExponent - ε) - paperClaimedExponent
  have hδ : 0 < δ := by dsimp [δ, ε]; linarith
  have hrpow : ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (optimalRepairedExponent - ε) ≤ (collatzCount x : ℝ) :=
    main_theorem_optimal hε
  have hgrow : ∀ᶠ x : ℝ in Filter.atTop, c ≤ x ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop c
  refine (Filter.eventually_ge_atTop (1 : ℝ)).and (hrpow.and hgrow) |>.mono
    fun x ⟨hx1, hopt, hc⟩ ↦ ?_
  have hx_pos : 0 < x := by linarith
  have hmul : c * x ^ paperClaimedExponent ≤ x ^ δ * x ^ paperClaimedExponent :=
    mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
  have hsum : δ + paperClaimedExponent = optimalRepairedExponent - ε := by
    dsimp [δ]; ring
  rw [← Real.rpow_add hx_pos, hsum] at hmul
  exact le_trans hmul hopt

/-- **Little-$o$ Perturbation Form of Theorem `\ref{main}`**: for every $f(x) = o(1)$ as
$x \to +\infty$, $(1 + f(x)) x^{\mathrm{paperClaimedExponent}} \le \pi(x)$ for all sufficiently
large $x$. -/
theorem main_theorem_littleo {f : ℝ → ℝ}
    (hf : f =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (1 + f x) * x ^ paperClaimedExponent ≤ (collatzCount x : ℝ) := by
  have hbound : ∀ᶠ x : ℝ in Filter.atTop, 1 + f x ≤ (2 : ℝ) := by
    have hnorm : ∀ᶠ x : ℝ in Filter.atTop, ‖f x‖ ≤ 1 * ‖(1 : ℝ)‖ :=
      hf.bound (by norm_num)
    filter_upwards [hnorm] with x hx
    rw [Real.norm_eq_abs, norm_one, mul_one] at hx
    linarith [le_abs_self (f x)]
  refine (Filter.eventually_ge_atTop (1 : ℝ)).and
      (hbound.and (main_theorem_const_mul 2)) |>.mono fun x ⟨hx1, hf2, hc2⟩ ↦ ?_
  have hpow : 0 ≤ x ^ paperClaimedExponent := Real.rpow_nonneg (by linarith) _
  exact le_trans (mul_le_mul_of_nonneg_right hf2 hpow) hc2

/-- **Main Theorem (`\label{main}`, Theorem 1.5)**:
$\pi(x) \ge (1 + o(1)) x^{\frac{1}{3} H_2(\frac{1}{2 + \frac{2}{3}\log_4 3})}$ as $x \to +\infty$,
and in particular $\pi(x) \ge x^{0.3227}$ as $x \to +\infty$. Proved unconditionally under
standard Lean axioms via `collatzLevelCount_ge_repaired_partition_bound` at $t = 307 / 1000$. -/
theorem main_theorem :
    (∃ f : ℝ → ℝ, f =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        (1 + f x) * x ^ paperClaimedExponent ≤ (collatzCount x : ℝ)) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      x ^ (0.3227 : ℝ) ≤ (collatzCount x : ℝ)) := by
  have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Filter.Eventually.of_forall fun _ ↦ by simpa [norm_zero, norm_one, mul_one] using hc.le
  refine ⟨⟨fun _ ↦ 0, hzero, main_theorem_littleo hzero⟩, ?_⟩
  have hlt := paperClaimedExponent_gt
  refine (Filter.eventually_ge_atTop (1 : ℝ)).and (main_theorem_const_mul 1) |>.mono
    fun x ⟨hx1, h1⟩ ↦ ?_
  have hrpow : x ^ (0.3227 : ℝ) ≤ x ^ paperClaimedExponent :=
    Real.rpow_le_rpow_of_exponent_le hx1 hlt.le
  rw [one_mul] at h1
  exact le_trans hrpow h1

/-- **Explicit Numerical Form of Theorem `\ref{main}`**: $\pi(x) \ge x^{0.3227}$ for all
sufficiently large $x$. -/
theorem main_theorem_numeric :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (0.3227 : ℝ) ≤ (collatzCount x : ℝ) :=
  main_theorem.2

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete Collatz number witness: `5` is odd, `S(5) = 1`, `collatzLevel 5 = 1`, and
`1 ≤ collatzCount 5`. -/
theorem collatzNumber_witness_five :
    IsCollatzNumber 5 ∧ collatzLevel 5 = 1 ∧ 1 ≤ collatzCount 5 := by
  have h5_odd : Odd 5 := by decide
  have h5_col : IsCollatzNumber 5 := ⟨h5_odd, 1, Nat.collatzSyracuseStep_five⟩
  have h5_lvl : collatzLevel 5 = 1 := by
    rw [collatzLevel_eq_iff_pred_ne_one h5_col le_rfl]
    exact ⟨Nat.collatzSyracuseStep_five, by simp⟩
  have hcnt : 1 ≤ collatzCount 5 := by
    have h := card_le_collatzCount (x := 5) (by norm_num) (s := {5}) (fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      subst hn
      exact ⟨by norm_num, h5_col⟩)
    simpa using h
  exact ⟨h5_col, h5_lvl, hcnt⟩

/-- Concrete level-2 congruence decoding witness: for `l = 2`, `u = ![1, 1]`, `ε = ![false]`,
`branchSol u ε` decodes to a Collatz number `n > 1` coprime to `3` of level `2`. -/
theorem collatzNumber_witness_level_two :
    let u : Fin 2 → ℕ := fun _ ↦ 1
    let ε : Fin 1 → Bool := fun _ ↦ false
    let n := primaryCongruenceB (branchSol u ε)
    1 < n ∧ IsCollatzNumber n ∧ Nat.Coprime n 3 ∧ collatzLevel n = 2 := by
  dsimp only
  have hu : ∀ j : Fin 2, 1 ≤ (1 : ℕ) := fun _ ↦ le_rfl
  have hsol := isPrimaryCongruenceSol_branchSol (by omega : 1 ≤ 2) hu (fun _ ↦ false)
  have hv0 := two_lt_branchSol_zero (by omega : 1 ≤ 2) (fun _ ↦ 1) (fun _ ↦ false)
  obtain ⟨hn1, hcol, hcop, hlvl, _⟩ :=
    collatzNumber_of_isPrimaryCongruenceSol (by omega : 1 ≤ 2) _ hsol hv0
  exact ⟨hn1, hcol, hcop, hlvl⟩

/-- Concrete non-vacuity witness for the partition counters at `(x, l) = (22, 1)`:
`1 ≤ orderedPartitionCount y 1` (with `0 < y`) and `1 ≤ collatzLevelCount 22 1`. -/
theorem partition_bound_witness :
    let y : ℝ := (1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3
    0 < y ∧ 1 ≤ orderedPartitionCount y 1 ∧ orderedPartitionCount y 1 ≤ collatzLevelCount 22 1 := by
  dsimp only
  have hlog : (3 : ℝ) < Real.logb 4 22 + Real.logb 4 3 := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    calc (3 : ℝ)
        = Real.logb 4 ((4 : ℝ) ^ (3 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4),
              Nat.cast_ofNat, mul_one]
      _ < Real.logb 4 (22 * 3) := by
            norm_num only
            exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hy1 : (1 : ℝ) < (1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3 := by linarith
  have hy_pos : 0 < (1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3 := by linarith
  have homega : 1 ≤ orderedPartitionCount
      ((1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3) 1 := by
    rw [orderedPartitionCount_eq_choose hy_pos.le le_rfl]
    have hfl : 1 ≤ Nat.floor ((1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3) :=
      (Nat.le_floor_iff hy_pos.le).mpr (by simpa using hy1.le)
    simpa using hfl
  have hbound : orderedPartitionCount
      ((1 / 3 : ℝ) * Real.logb 4 22 + (1 : ℝ) / 3 * Real.logb 4 3) 1 ≤
      collatzLevelCount 22 1 := by
    simpa using
      collatzLevelCount_ge_repaired_partition_bound (x := 22) (by norm_num) (l := 1) le_rfl
  exact ⟨hy_pos, homega, hbound⟩

end Papers.arxiv_2512_13760
