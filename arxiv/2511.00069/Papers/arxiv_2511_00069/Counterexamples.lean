module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Volkov, Nataliia Voinalovych, "On
   a power series distribution with mean parameterization", arXiv:2511.00069 (v2),
   https://arxiv.org/abs/2511.00069, DOI: https://doi.org/10.24144/2616-7700.2025.47(2).22-27.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization
public import Papers.arxiv_2511_00069.Series

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Source Discrepancy Counterexamples for Volkov and Voinalovych

Formal counterexamples in Lean with standard axioms for four formula discrepancies in
`Volkov-Voinalovych.tex` (`arXiv:2511.00069v2`).

## Main declarations

- **Geometric generating function sign**: `printedExample3GenFun`, `printedExample3GenFun_def`,
  `printedExample3GenFun_neg`, `hasFPowerSeriesOnBall_printedExample3GenFun`.
- **Maclaurin coefficients of $(1 + \sqrt{1 - y})^{-1/2}$**: `printedVolkovCoeff`,
  `printedVolkovCoeff_def`, `printedVolkovCoeff_eq_factorial_mul`, `printedVolkovCoeff_one`,
  `volkovCoeff_one`, `printedVolkovCoeff_one_ne`, `volkovCoeff_lt_printedVolkovCoeff`,
  `not_summable_printedVolkovSeries`, `radius_ofScalars_printedVolkovCoeff`,
  `exists_volkovGenFun_lt_printedVolkovPartialSum`, `printedVolkovSeries_ne_volkovGenFun`.
- **Mean-parameterized probability formula**: `printedVolkovPMF`, `printedVolkovPMF_def`,
  `printedVolkovPMF_zero`, `printedVolkovPMF_one_pos`, `one_lt_printedVolkovPMF_zero_add_one`.
- **Central moment differential recurrence**: `printedCentralMomentRecurrenceRHS`,
  `printedCentralMomentRecurrenceRHS_def`, `printedCentralMomentRecurrenceRHS_one_eq_one`,
  `centralMoment_two_ne_printedRecurrence_at_one`.

## Source correspondence

Formalizes counterexamples to four printed formulas in
`Volkov-Voinalovych.tex` (`arXiv:2511.00069v2`):
- Line 100 (third generating-function example): `printedExample3GenFun`.
- Lines 45, 115, 118, and 199 (power series coefficients of $(1 + \sqrt{1 - y})^{-1/2}$):
  `printedVolkovCoeff`.
- Lines 46, 131, and 200 (mean-parameterized probability formula $p(k, x)$):
  `printedVolkovPMF`.
- Lines 47, 158, and 202 (central moment recurrence):
  `printedCentralMomentRecurrenceRHS`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_00069

/-! ### Discrepancy 1: Generating function in the third example -/

section Example3GenFun

/-- Generating function $w(y) = (y - 1)^{-1}$ printed in the third example of Volkov and
Voinalovych. -/
noncomputable def printedExample3GenFun (y : ℝ) : ℝ :=
  (y - 1)⁻¹

/-- Definitional unfolding of `printedExample3GenFun`. -/
theorem printedExample3GenFun_def (y : ℝ) :
    printedExample3GenFun y = (y - 1)⁻¹ :=
  rfl

/-- For every $y < 1$ (in particular on $(0, 1)$), `printedExample3GenFun y` is strictly negative,
contradicting nonnegativity of a generating function with nonnegative power series coefficients. -/
theorem printedExample3GenFun_neg {y : ℝ} (hy : y < 1) :
    printedExample3GenFun y < 0 := by
  rw [printedExample3GenFun_def]
  exact inv_lt_zero.mpr (sub_neg.mpr hy)

/-- Every Maclaurin coefficient of `printedExample3GenFun` around $0$ equals $-1 < 0$. -/
theorem hasFPowerSeriesOnBall_printedExample3GenFun :
    HasFPowerSeriesOnBall printedExample3GenFun
      (FormalMultilinearSeries.ofScalars ℝ fun _ ↦ (-1 : ℝ)) 0 1 := by
  let a : ℕ → ℝ := fun _ ↦ -1
  have hw_rad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦
      (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable_norm ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    simpa [a, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg r.coe_nonneg] using
      summable_geometric_of_lt_one r.coe_nonneg hr1
  refine ⟨hw_rad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    exact_mod_cast (by simpa [eNorm_eq_nnNorm] using hy : ‖y‖₊ < 1)
  have hs := (hasSum_geometric_of_norm_lt_one hy1).neg
  have h1y : 1 - y ≠ 0 := by
    rw [Real.norm_eq_abs, abs_lt] at hy1
    linarith
  have heq : printedExample3GenFun (0 + y) = -(1 - y)⁻¹ := by
    rw [zero_add, printedExample3GenFun_def]
    have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h1y).symm
    field_simp
    ring
  rw [heq]
  refine hs.congr_fun fun k ↦ ?_
  simp

end Example3GenFun

/-! ### Discrepancy 2: Power series coefficients of $(1 + \sqrt{1 - y})^{-1/2}$ -/

section VolkovCoeffDiscrepancy

/-- Power series coefficient formula printed in Volkov and Voinalovych, with $(2m)!$ rather
than $((2m)!)^2$ in the denominator. -/
noncomputable def printedVolkovCoeff (m : ℕ) : ℝ :=
  ((4 * m).factorial : ℝ) /
    (((2 * m).factorial : ℝ) * (2 * m + 1 : ℝ) * 16 ^ m * Real.sqrt 2)

/-- Definitional unfolding of `printedVolkovCoeff`. -/
theorem printedVolkovCoeff_def (m : ℕ) :
    printedVolkovCoeff m =
      ((4 * m).factorial : ℝ) /
        (((2 * m).factorial : ℝ) * (2 * m + 1 : ℝ) * 16 ^ m * Real.sqrt 2) :=
  rfl

/-- `printedVolkovCoeff m` exceeds `volkovCoeff m` by a factor of $(2m)!$. -/
theorem printedVolkovCoeff_eq_factorial_mul (m : ℕ) :
    printedVolkovCoeff m = ((2 * m).factorial : ℝ) * volkovCoeff m := by
  rw [printedVolkovCoeff_def, volkovCoeff_def]
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Evaluation of `printedVolkovCoeff 1` as $1 / (4\sqrt{2})$. -/
theorem printedVolkovCoeff_one :
    printedVolkovCoeff 1 = 1 / (4 * Real.sqrt 2) := by
  rw [printedVolkovCoeff_def]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  norm_num

/-- Evaluation of `volkovCoeff 1` as $1 / (8\sqrt{2})$. -/
theorem volkovCoeff_one :
    volkovCoeff 1 = 1 / (8 * Real.sqrt 2) := by
  rw [volkovCoeff_def]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  norm_num

/-- At $m = 1$, `printedVolkovCoeff 1` disagrees with `volkovCoeff 1`. -/
theorem printedVolkovCoeff_one_ne :
    printedVolkovCoeff 1 ≠ volkovCoeff 1 := by
  rw [printedVolkovCoeff_one, volkovCoeff_one]
  intro h
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp at h
  norm_num at h

/-- For every $m \ge 1$, `volkovCoeff m < printedVolkovCoeff m`. -/
theorem volkovCoeff_lt_printedVolkovCoeff {m : ℕ} (hm : 1 ≤ m) :
    volkovCoeff m < printedVolkovCoeff m := by
  rw [printedVolkovCoeff_eq_factorial_mul]
  have hfact_nat : 1 < (2 * m).factorial := by
    have hle : 2 ≤ (2 * m).factorial := by
      simpa using Nat.factorial_le (by omega : 2 ≤ 2 * m)
    omega
  have hfact : (1 : ℝ) < ((2 * m).factorial : ℝ) := by exact_mod_cast hfact_nat
  exact lt_mul_of_one_lt_left (volkovCoeff_pos m) hfact

private lemma printedVolkovCoeff_pos (m : ℕ) : 0 < printedVolkovCoeff m := by
  rw [printedVolkovCoeff_def]
  positivity

private lemma mul_printedVolkovCoeff_le_succ (m : ℕ) :
    (m : ℝ) * printedVolkovCoeff m ≤ printedVolkovCoeff (m + 1) := by
  have hsucc :
      printedVolkovCoeff (m + 1) =
        printedVolkovCoeff m *
          (((2 * m + 1 : ℝ) * (4 * m + 1 : ℝ) * (4 * m + 3 : ℝ)) /
            (4 * (2 * m + 3 : ℝ))) := by
    simp only [printedVolkovCoeff_def, show 4 * (m + 1) = 4 * m + 4 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, pow_succ]
    have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hsucc, mul_comm (m : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (printedVolkovCoeff_pos m).le
  rw [le_div_iff₀ (by positivity), ← sub_nonneg]
  have hpoly :
      (2 * (m : ℝ) + 1) * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) -
          (m : ℝ) * (4 * (2 * (m : ℝ) + 3)) =
        32 * (m : ℝ) ^ 3 + 40 * (m : ℝ) ^ 2 + 10 * (m : ℝ) + 3 := by
    ring
  rw [hpoly]
  positivity

private lemma exists_tail_lower_bound_printedVolkov {y : ℝ} (hy0 : 0 < y) :
    ∃ M : ℕ, ∀ k : ℕ,
      printedVolkovCoeff M * y ^ M ≤ printedVolkovCoeff (M + k) * y ^ (M + k) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / y)
  refine ⟨M, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hMk1 : (1 : ℝ) ≤ ((M + k : ℕ) : ℝ) * y := by
      have hle : 1 / y ≤ ((M + k : ℕ) : ℝ) := by
        exact hM.trans (by exact_mod_cast Nat.le_add_right M k)
      rw [div_le_iff₀ hy0] at hle
      exact hle
    have hstep :
        printedVolkovCoeff (M + k) * y ^ (M + k) ≤
          printedVolkovCoeff (M + (k + 1)) * y ^ (M + (k + 1)) := by
      calc
        printedVolkovCoeff (M + k) * y ^ (M + k)
            ≤ (((M + k : ℕ) : ℝ) * y) * (printedVolkovCoeff (M + k) * y ^ (M + k)) := by
              exact le_mul_of_one_le_left
                (mul_nonneg (printedVolkovCoeff_pos _).le (pow_nonneg hy0.le _)) hMk1
        _ = (((M + k : ℕ) : ℝ) * printedVolkovCoeff (M + k)) * y ^ (M + k + 1) := by
              rw [pow_succ]
              ring
        _ ≤ printedVolkovCoeff (M + (k + 1)) * y ^ (M + (k + 1)) := by
              rw [show M + (k + 1) = M + k + 1 by omega]
              exact mul_le_mul_of_nonneg_right (mul_printedVolkovCoeff_le_succ (M + k))
                (pow_nonneg hy0.le _)
    exact ih.trans hstep

/-- For every $y > 0$, the printed power series $\sum_{m=0}^\infty \tilde{a}_m y^m$ diverges
because its terms are eventually bounded below by a strictly positive constant. -/
theorem not_summable_printedVolkovSeries {y : ℝ} (hy0 : 0 < y) :
    ¬ Summable (fun m : ℕ ↦ printedVolkovCoeff m * y ^ m) := by
  intro hsum
  obtain ⟨M, hM⟩ := exists_tail_lower_bound_printedVolkov hy0
  have htend : Tendsto (fun k : ℕ ↦ printedVolkovCoeff (M + k) * y ^ (M + k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat M)
  have hle : printedVolkovCoeff M * y ^ M ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hM
  have hpos : 0 < printedVolkovCoeff M * y ^ M :=
    mul_pos (printedVolkovCoeff_pos M) (pow_pos hy0 M)
  linarith

/-- The formal power series with coefficients `printedVolkovCoeff` has radius of convergence
zero. -/
theorem radius_ofScalars_printedVolkovCoeff :
    (FormalMultilinearSeries.ofScalars ℝ printedVolkovCoeff).radius = 0 := by
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ printedVolkovCoeff).radius :=
    pos_iff_ne_zero.mpr hne
  obtain ⟨r, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hsum :=
    (FormalMultilinearSeries.ofScalars ℝ printedVolkovCoeff).summable_norm_mul_pow hr_lt
  refine not_summable_printedVolkovSeries hr_pos (hsum.congr fun m ↦ ?_)
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (printedVolkovCoeff_pos m).le]

/-- For every $y > 0$ (in particular on $(0, 1)$), finite partial sums of
`printedVolkovCoeff m * y ^ m` eventually exceed `volkovGenFun y`. -/
theorem exists_volkovGenFun_lt_printedVolkovPartialSum {y : ℝ} (hy0 : 0 < y) :
    ∃ N : ℕ, volkovGenFun y < ∑ m ∈ Finset.range N, printedVolkovCoeff m * y ^ m := by
  obtain ⟨M, hM⟩ := exists_tail_lower_bound_printedVolkov hy0
  set c : ℝ := printedVolkovCoeff M * y ^ M
  have hc_pos : 0 < c := mul_pos (printedVolkovCoeff_pos M) (pow_pos hy0 M)
  obtain ⟨K, hK⟩ := exists_nat_gt (volkovGenFun y / c)
  refine ⟨M + K, ?_⟩
  have h1 : volkovGenFun y < (K : ℝ) * c := (div_lt_iff₀ hc_pos).mp hK
  have h2 : (K : ℝ) * c ≤ ∑ k ∈ Finset.range K, printedVolkovCoeff (M + k) * y ^ (M + k) := by
    calc
      (K : ℝ) * c = ∑ _k ∈ Finset.range K, c := by simp
      _ ≤ ∑ k ∈ Finset.range K, printedVolkovCoeff (M + k) * y ^ (M + k) :=
          Finset.sum_le_sum fun k _ ↦ hM k
  have h3 :
      ∑ k ∈ Finset.range K, printedVolkovCoeff (M + k) * y ^ (M + k) ≤
        ∑ m ∈ Finset.range (M + K), printedVolkovCoeff m * y ^ m := by
    have hsplit := Finset.sum_range_add (fun m : ℕ ↦ printedVolkovCoeff m * y ^ m) M K
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range M, printedVolkovCoeff m * y ^ m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (printedVolkovCoeff_pos m).le (pow_nonneg hy0.le m)
    linarith
  linarith

/-- For every $y > 0$ (in particular on $(0, 1)$), the printed power series fails to converge
and its `tsum` disagrees with `volkovGenFun y`. -/
theorem printedVolkovSeries_ne_volkovGenFun {y : ℝ} (hy0 : 0 < y) :
    ¬ Summable (fun m : ℕ ↦ printedVolkovCoeff m * y ^ m) ∧
      ∑' m : ℕ, printedVolkovCoeff m * y ^ m ≠ volkovGenFun y := by
  have hns : ¬ Summable (fun m : ℕ ↦ printedVolkovCoeff m * y ^ m) :=
    not_summable_printedVolkovSeries hy0
  refine ⟨hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns]
  exact (volkovGenFun_pos y).ne

end VolkovCoeffDiscrepancy

/-! ### Discrepancy 3: Mean-parameterized probability formula -/

section VolkovPMFDiscrepancy

/-- Mean-parameterized probability expression printed in Volkov and Voinalovych, with $k$
substituted for $x$ in $(2x + 1)^{k + 1/2} (4x + 1)^{-2k - 1/2}$. -/
noncomputable def printedVolkovPMF (k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose (4 * k + 1) (2 * k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * x ^ k *
    (2 * (k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) * (4 * (k : ℝ) + 1) ^ (-2 * (k : ℝ) - 3 / 2)

/-- Definitional unfolding of `printedVolkovPMF`. -/
theorem printedVolkovPMF_def (k : ℕ) (x : ℝ) :
    printedVolkovPMF k x =
      (Nat.choose (4 * k + 1) (2 * k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * x ^ k *
        (2 * (k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) * (4 * (k : ℝ) + 1) ^ (-2 * (k : ℝ) - 3 / 2) :=
  rfl

/-- At $k = 0$, `printedVolkovPMF 0 x` equals $1$ for every $x \in \mathbb{R}$. -/
theorem printedVolkovPMF_zero (x : ℝ) : printedVolkovPMF 0 x = 1 := by
  simp [printedVolkovPMF_def]

/-- At $k = 1$, `printedVolkovPMF 1 x` is strictly positive for every $x > 0$. -/
theorem printedVolkovPMF_one_pos {x : ℝ} (hx : 0 < x) : 0 < printedVolkovPMF 1 x := by
  rw [printedVolkovPMF_def]
  have hchoose : (0 : ℝ) < (Nat.choose (4 * 1 + 1) (2 * 1) : ℝ) := by
    exact_mod_cast (by decide : 0 < Nat.choose (4 * 1 + 1) (2 * 1))
  positivity

/-- For every $x > 0$, `printedVolkovPMF 0 x + printedVolkovPMF 1 x > 1`, showing that
`printedVolkovPMF · x` cannot sum to $1$ and does not define a probability distribution. -/
theorem one_lt_printedVolkovPMF_zero_add_one {x : ℝ} (hx : 0 < x) :
    1 < printedVolkovPMF 0 x + printedVolkovPMF 1 x := by
  rw [printedVolkovPMF_zero]
  linarith [printedVolkovPMF_one_pos hx]

end VolkovPMFDiscrepancy

/-! ### Discrepancy 4: Central moment differential recurrence -/

section CentralMomentRecurrenceDiscrepancy

/-- Right-hand side $m \mu_{m-1} + v(x) \frac{d\mu_m}{dx}$ of the central moment recurrence
printed in Volkov and Voinalovych, omitting the factor $v(x)$ on $m \mu_{m-1}$. -/
noncomputable def printedCentralMomentRecurrenceRHS
    (v : ℝ → ℝ) (μ0 : ℝ) (μ1 : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) * μ0 + v x * deriv μ1 x

/-- Definitional unfolding of `printedCentralMomentRecurrenceRHS`. -/
theorem printedCentralMomentRecurrenceRHS_def
    (v : ℝ → ℝ) (μ0 : ℝ) (μ1 : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    printedCentralMomentRecurrenceRHS v μ0 μ1 m x = (m : ℝ) * μ0 + v x * deriv μ1 x :=
  rfl

/-- Evaluating `printedCentralMomentRecurrenceRHS` at $m = 1$ with $\mu_0 = 1$ and $\mu_1 = 0$
yields $1$ for any variance function $v$ and mean $x$. -/
theorem printedCentralMomentRecurrenceRHS_one_eq_one (v : ℝ → ℝ) (x : ℝ) :
    printedCentralMomentRecurrenceRHS v 1 (fun _ ↦ (0 : ℝ)) 1 x = 1 := by
  simp [printedCentralMomentRecurrenceRHS_def]

private lemma powerSeriesMean_volkovGenFun_eq {y : ℝ} (hy1 : y < 1) :
    ProbabilityTheory.powerSeriesMean volkovGenFun y =
      (4 * Real.sqrt (1 - y))⁻¹ - 1 / 4 := by
  rw [ProbabilityTheory.powerSeriesMean_def, deriv_volkovGenFun_eq hy1, volkovGenFun_def]
  set s : ℝ := Real.sqrt (1 - y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hy1)
  have h1s_pos : 0 < 1 + s := by positivity
  have hs_sq : s ^ 2 = 1 - y := Real.sq_sqrt (sub_pos.mpr hy1).le
  have hy_eq : y = (1 - s) * (1 + s) := by
    calc
      y = 1 - (1 - y) := by ring
      _ = 1 - s ^ 2 := by rw [hs_sq]
      _ = (1 - s) * (1 + s) := by ring
  have hrpow_neg : (1 + s) ^ (-(1 / 2 : ℝ)) = ((1 + s) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg h1s_pos.le (1 / 2 : ℝ)
  have hrpow_three_halves : (1 + s) ^ (3 / 2 : ℝ) = (1 + s) * (1 + s) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1s_pos, Real.rpow_one]
  rw [hrpow_neg, hrpow_three_halves, hy_eq]
  have hrpow_ne : (1 + s) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma deriv_powerSeriesMean_volkovGenFun_eq {y : ℝ} (hy1 : y < 1) :
    deriv (ProbabilityTheory.powerSeriesMean volkovGenFun) y =
      1 / (8 * Real.sqrt (1 - y) ^ 3) := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
    (hasDerivAt_id y).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - y))) y :=
    hsub.sqrt h1y_pos.ne'
  have hmul : HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt (1 - t))
      (4 * (-1 / (2 * Real.sqrt (1 - y)))) y :=
    hsqrt.const_mul (4 : ℝ)
  have h4s_ne : 4 * Real.sqrt (1 - y) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ (4 * Real.sqrt (1 - t))⁻¹)
      (-(4 * (-1 / (2 * Real.sqrt (1 - y)))) / (4 * Real.sqrt (1 - y)) ^ 2) y :=
    hmul.inv h4s_ne
  have hsub_const : HasDerivAt (fun t : ℝ ↦ (4 * Real.sqrt (1 - t))⁻¹ - 1 / 4)
      (-(4 * (-1 / (2 * Real.sqrt (1 - y)))) / (4 * Real.sqrt (1 - y)) ^ 2) y :=
    hinv.sub_const (1 / 4 : ℝ)
  have hev : ProbabilityTheory.powerSeriesMean volkovGenFun =ᶠ[𝓝 y]
      fun t : ℝ ↦ (4 * Real.sqrt (1 - t))⁻¹ - 1 / 4 := by
    filter_upwards [Iio_mem_nhds hy1] with t ht
    exact powerSeriesMean_volkovGenFun_eq ht
  rw [hev.deriv_eq, hsub_const.deriv]
  have hs_ne : Real.sqrt (1 - y) ≠ 0 := by positivity
  field_simp
  ring

private lemma sqrt_one_sub_twentyFour_div_twentyFive :
    Real.sqrt (1 - 24 / 25 : ℝ) = 1 / 5 := by
  rw [show (1 - 24 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma twentyFour_div_twentyFive_mem_natDomain :
    (24 / 25 : ℝ) ∈ ProbabilityTheory.natDomain 1 := by
  rw [ProbabilityTheory.mem_natDomain]
  exact ⟨by norm_num, ENNReal.ofReal_lt_one.mpr (by norm_num)⟩

private lemma powerSeriesMean_volkovGenFun_at_twentyFour_div_twentyFive :
    ProbabilityTheory.powerSeriesMean volkovGenFun (24 / 25) = 1 := by
  rw [powerSeriesMean_volkovGenFun_eq (by norm_num : (24 / 25 : ℝ) < 1),
    sqrt_one_sub_twentyFour_div_twentyFive]
  norm_num

private lemma mem_meanDomain_volkovGenFun_one :
    (1 : ℝ) ∈ ProbabilityTheory.meanDomain volkovGenFun 1 := by
  rw [ProbabilityTheory.meanDomain_def]
  exact ⟨24 / 25, twentyFour_div_twentyFive_mem_natDomain,
    powerSeriesMean_volkovGenFun_at_twentyFour_div_twentyFive⟩

private lemma powerSeriesMeanInv_volkovGenFun_one :
    ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 1 = 24 / 25 := by
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < volkovCoeff j ∧ 0 < volkovCoeff k :=
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩
  rw [← powerSeriesMean_volkovGenFun_at_twentyFour_div_twentyFive]
  exact ProbabilityTheory.powerSeriesMeanInv_powerSeriesMean
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg hnd
    twentyFour_div_twentyFive_mem_natDomain

private lemma powerSeriesVarianceFun_volkovGenFun_one :
    ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1 1 = 15 := by
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < volkovCoeff j ∧ 0 < volkovCoeff k :=
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩
  rw [ProbabilityTheory.powerSeriesVarianceFun_eq_mul_deriv
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg hnd mem_meanDomain_volkovGenFun_one,
    powerSeriesMeanInv_volkovGenFun_one,
    deriv_powerSeriesMean_volkovGenFun_eq (by norm_num : (24 / 25 : ℝ) < 1),
    sqrt_one_sub_twentyFour_div_twentyFive]
  norm_num

/-- At mean $x = 1$, the second central moment of the mean-parameterized Volkov–Voinalovych
distribution equals $15$, whereas the printed central moment recurrence evaluates to $1 \ne 15$. -/
theorem centralMoment_two_ne_printedRecurrence_at_one :
    let ν :=
      ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff
        (ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 1)
    ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) 2 ν = 15 ∧
      printedCentralMomentRecurrenceRHS
        (ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1)
        1 (fun _ ↦ (0 : ℝ)) 1 1 = 1 ∧
      ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) 2 ν ≠
        printedCentralMomentRecurrenceRHS
          (ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1)
          1 (fun _ ↦ (0 : ℝ)) 1 1 := by
  intro ν
  have hnd : ∃ j k : ℕ, j ≠ k ∧ 0 < volkovCoeff j ∧ 0 < volkovCoeff k :=
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩
  have hcm : ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) 2 ν = 15 := by
    dsimp only [ν]
    rw [ProbabilityTheory.centralMoment_natCast_meanParam_two
      hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg hnd mem_meanDomain_volkovGenFun_one,
      powerSeriesVarianceFun_volkovGenFun_one]
  have hrhs :
      printedCentralMomentRecurrenceRHS
        (ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1)
        1 (fun _ ↦ (0 : ℝ)) 1 1 = 1 :=
    printedCentralMomentRecurrenceRHS_one_eq_one _ 1
  refine ⟨hcm, hrhs, ?_⟩
  rw [hcm, hrhs]
  norm_num

end CentralMomentRecurrenceDiscrepancy

end Papers.arxiv_2511_00069
