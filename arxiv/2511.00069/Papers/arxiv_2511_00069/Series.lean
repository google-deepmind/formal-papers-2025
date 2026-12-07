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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generating Function and Power Series Expansion

Formalization of the generating function $w(y) = (1 + \sqrt{1 - y})^{-1/2}$, its radical
decomposition, its Maclaurin series expansion on $(-1, 1)$, and its derivative formula.

## Main declarations

- `volkovGenFun`, `volkovGenFun_def`, `volkovGenFun_zero`, `volkovGenFun_pos`,
  `volkovGenFun_eq_one_div_sqrt`: definition and basic properties of $w(y)$.
- `volkovCoeff`, `volkovCoeff_def`, `volkovCoeff_zero`, `volkovCoeff_pos`,
  `volkovCoeff_nonneg`, `volkovCoeff_eq_choose`, `two_mul_ringChoose_half_odd`:
  power series coefficients $a_m$ and their binomial identities.
- `one_sub_sqrt_div_eq_sq`, `volkovGenFun_eq_sqrt_diff`: radical transformation identity
  for $0 < y \le 1$.
- `analyticOnNhd_volkovGenFun`, `radius_ofScalars_volkovCoeff`,
  `hasFPowerSeriesOnBall_volkovGenFun`, `hasSum_volkovCoeff_mul_pow`,
  `volkovGenFun_eq_tsum`: power series representation on $(-1, 1)$.
- `hasDerivAt_volkovGenFun`, `deriv_volkovGenFun_eq`: derivative formula for $y < 1$.

## Source correspondence

Formalized from `Volkov-Voinalovych.tex` (`arXiv:2511.00069v2`,
lines 45 and 103–120).

## Formalization Notes

In `arXiv:2511.00069v2` (Abstract, line 45; Main result, lines 115 and 118; Ukrainian abstract,
line 199), the coefficient of $y^m$ in the Maclaurin expansion of $(1 + \sqrt{1 - y})^{-1/2}$ is
written with $(2m)!$ rather than $((2m)!)^2$ in the denominator:
$$
\frac{2}{(2m+1)!} \binom{1/2}{2m+1} (2m+1)! \cdot \frac{1}{\sqrt{2}}
  = \frac{(4m)!}{((2m)!)^2 (2m+1) 16^m \sqrt{2}}.
$$
For $m = 1$, $2 \binom{1/2}{3} = 1/8$, matching $\frac{4!}{(2!)^2 \cdot 3 \cdot 16} = 1/8$ rather
than $\frac{4!}{2! \cdot 3 \cdot 16} = 1/4$. Note that the mean-parameterized probability
formula later in the paper (line 131) uses $\binom{4k+1}{2k} / (4k+1)$, which agrees with the
repaired $((2m)!)^2$ denominator.
-/

@[expose] public section

open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_00069

/-- Generating function $w(y) = (1 + \sqrt{1 - y})^{-1/2}$ studied by Volkov and Voinalovych. -/
noncomputable def volkovGenFun (y : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - y)) ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `volkovGenFun`. -/
theorem volkovGenFun_def (y : ℝ) :
    volkovGenFun y = (1 + Real.sqrt (1 - y)) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Reciprocal square-root representation of `volkovGenFun`. -/
theorem volkovGenFun_eq_one_div_sqrt (y : ℝ) :
    volkovGenFun y = (Real.sqrt (1 + Real.sqrt (1 - y)))⁻¹ := by
  rw [volkovGenFun_def, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- Value of `volkovGenFun` at $y = 0$. -/
@[simp]
theorem volkovGenFun_zero : volkovGenFun 0 = (Real.sqrt 2)⁻¹ := by
  rw [volkovGenFun_eq_one_div_sqrt 0]
  norm_num

/-- Global strict positivity of `volkovGenFun` on $\mathbb{R}$. -/
theorem volkovGenFun_pos (y : ℝ) : 0 < volkovGenFun y := by
  rw [volkovGenFun_eq_one_div_sqrt y]
  positivity

/-- Power series coefficients of `volkovGenFun` around $y = 0$:
$a_m = \frac{(4m)!}{((2m)!)^2 (2m+1) 16^m \sqrt{2}}$. -/
noncomputable def volkovCoeff (m : ℕ) : ℝ :=
  ((4 * m).factorial : ℝ) / (((2 * m).factorial : ℝ) ^ 2 * (2 * m + 1 : ℝ) * 16 ^ m * Real.sqrt 2)

/-- Unfolding lemma for `volkovCoeff`. -/
theorem volkovCoeff_def (m : ℕ) :
    volkovCoeff m =
      ((4 * m).factorial : ℝ) /
        (((2 * m).factorial : ℝ) ^ 2 * (2 * m + 1 : ℝ) * 16 ^ m * Real.sqrt 2) :=
  rfl

/-- Leading power series coefficient at $m = 0$. -/
@[simp]
theorem volkovCoeff_zero : volkovCoeff 0 = (Real.sqrt 2)⁻¹ := by
  simp [volkovCoeff_def]

/-- Strict positivity of every power series coefficient `volkovCoeff m`. -/
theorem volkovCoeff_pos (m : ℕ) : 0 < volkovCoeff m := by
  rw [volkovCoeff_def]
  positivity

/-- Non-negativity of every power series coefficient `volkovCoeff m`. -/
theorem volkovCoeff_nonneg (m : ℕ) : 0 ≤ volkovCoeff m :=
  (volkovCoeff_pos m).le

/-- Central-binomial expression for `volkovCoeff m`. -/
theorem volkovCoeff_eq_choose (m : ℕ) :
    volkovCoeff m =
      (Nat.choose (4 * m + 1) (2 * m) : ℝ) / ((4 * m + 1 : ℝ) * 16 ^ m * Real.sqrt 2) := by
  rw [volkovCoeff_def]
  have hchoose_nat : Nat.choose (4 * m + 1) (2 * m) * (2 * m)! * (2 * m + 1)! = (4 * m + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * m ≤ 4 * m + 1)
    rwa [show 4 * m + 1 - 2 * m = 2 * m + 1 by omega] at h
  have hchoose :
      (Nat.choose (4 * m + 1) (2 * m) : ℝ) * ((2 * m).factorial : ℝ) ^ 2 * (2 * m + 1 : ℝ) =
        (4 * m + 1 : ℝ) * ((4 * m).factorial : ℝ) := by
    have hcast :
        ((Nat.choose (4 * m + 1) (2 * m) * (2 * m)! * (2 * m + 1)! : ℕ) : ℝ) =
          (((4 * m + 1)! : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    push_cast [Nat.factorial_succ] at hcast
    linear_combination hcast
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1 : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  have h4m1 : (4 * m + 1 : ℝ) ≠ 0 := by positivity
  have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination -hchoose

private lemma ringChoose_half_succ (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) (n + 1) =
      Ring.choose (1 / 2 : ℝ) n * (1 / 2 - (n : ℝ)) / ((n : ℝ) + 1) := by
  have h0 :
      (n.factorial : ℝ) * Ring.choose (1 / 2 : ℝ) n =
        (descPochhammer ℤ n).smeval (1 / 2 : ℝ) := by
    simpa [nsmul_eq_mul] using (Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) n).symm
  have h1 :
      ((n + 1).factorial : ℝ) * Ring.choose (1 / 2 : ℝ) (n + 1) =
        (descPochhammer ℤ (n + 1)).smeval (1 / 2 : ℝ) := by
    simpa [nsmul_eq_mul] using
      (Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) (n + 1)).symm
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, ← h0] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one,
    npow_zero, nsmul_one] at h1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hnfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 :
      Ring.choose (1 / 2 : ℝ) (n + 1) * ((n : ℝ) + 1) =
        Ring.choose (1 / 2 : ℝ) n * (1 / 2 - (n : ℝ)) :=
    mul_left_cancel₀ hnfact (by linear_combination h1)
  exact eq_div_of_mul_eq hn1 h2

/-- Odd generalized binomial identity
$2 \binom{1/2}{2m+1} = \frac{(4m)!}{((2m)!)^2 (2m+1) 16^m}$. -/
theorem two_mul_ringChoose_half_odd (m : ℕ) :
    2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) =
      ((4 * m).factorial : ℝ) / (((2 * m).factorial : ℝ) ^ 2 * (2 * m + 1 : ℝ) * 16 ^ m) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have hstep1 := ringChoose_half_succ (2 * m + 1)
    have hstep2 := ringChoose_half_succ (2 * m + 2)
    have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
    have hd1 : ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : ((2 * m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, hstep2, hstep1]
    have hcomb :
        2 * (Ring.choose (1 / 2 : ℝ) (2 * m + 1) * (1 / 2 - ((2 * m + 1 : ℕ) : ℝ)) /
          (((2 * m + 1 : ℕ) : ℝ) + 1) * (1 / 2 - ((2 * m + 2 : ℕ) : ℝ)) /
          (((2 * m + 2 : ℕ) : ℝ) + 1)) =
          (2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1)) *
            ((1 / 2 - ((2 * m + 1 : ℕ) : ℝ)) * (1 / 2 - ((2 * m + 2 : ℕ) : ℝ))) /
            ((((2 * m + 1 : ℕ) : ℝ) + 1) * (((2 * m + 2 : ℕ) : ℝ) + 1)) := by
      field_simp
    rw [hcomb, ih]
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      pow_succ]
    field_simp
    ring

/-- Radical square identity $\frac{1 - \sqrt{1 - y}}{y} =
\left(\sqrt{\frac{1 + \sqrt{y}}{2y}} - \sqrt{\frac{1 - \sqrt{y}}{2y}}\right)^2$
for $0 < y \le 1$. -/
theorem one_sub_sqrt_div_eq_sq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (1 - Real.sqrt (1 - y)) / y =
      (Real.sqrt ((1 + Real.sqrt y) / (2 * y)) - Real.sqrt ((1 - Real.sqrt y) / (2 * y))) ^ 2 := by
  have hsqrt_le : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1
  have hA : 0 ≤ (1 + Real.sqrt y) / (2 * y) := by positivity
  have hB : 0 ≤ (1 - Real.sqrt y) / (2 * y) := div_nonneg (sub_nonneg.mpr hsqrt_le) (by positivity)
  have hsq :
      (Real.sqrt ((1 + Real.sqrt y) / (2 * y)) - Real.sqrt ((1 - Real.sqrt y) / (2 * y))) ^ 2 =
        (1 + Real.sqrt y) / (2 * y) + (1 - Real.sqrt y) / (2 * y) -
          2 * Real.sqrt (((1 + Real.sqrt y) / (2 * y)) * ((1 - Real.sqrt y) / (2 * y))) := by
    rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_mul hA]
    ring
  have hprod :
      ((1 + Real.sqrt y) / (2 * y)) * ((1 - Real.sqrt y) / (2 * y)) = (1 - y) / (2 * y) ^ 2 := by
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    calc
      ((1 + Real.sqrt y) / (2 * y)) * ((1 - Real.sqrt y) / (2 * y))
          = (1 - Real.sqrt y ^ 2) / (2 * y) ^ 2 := by ring
      _ = (1 - y) / (2 * y) ^ 2 := by rw [hsqy]
  have hsqrt_prod :
      Real.sqrt (((1 + Real.sqrt y) / (2 * y)) * ((1 - Real.sqrt y) / (2 * y))) =
        Real.sqrt (1 - y) / (2 * y) := by
    rw [hprod, Real.sqrt_div (sub_nonneg.mpr hy1), Real.sqrt_sq (by positivity)]
  rw [hsq, hsqrt_prod]
  field_simp
  ring

/-- Nested-radical difference identity for `volkovGenFun` on $(0, 1]$. -/
theorem volkovGenFun_eq_sqrt_diff {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    volkovGenFun y =
      Real.sqrt ((1 + Real.sqrt y) / (2 * y)) - Real.sqrt ((1 - Real.sqrt y) / (2 * y)) := by
  have hB_le_A : (1 - Real.sqrt y) / (2 * y) ≤ (1 + Real.sqrt y) / (2 * y) := by
    have hsqy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    gcongr
    linarith
  have hdiff_nonneg :
      0 ≤ Real.sqrt ((1 + Real.sqrt y) / (2 * y)) - Real.sqrt ((1 - Real.sqrt y) / (2 * y)) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hB_le_A)
  have hinv : (1 + Real.sqrt (1 - y))⁻¹ = (1 - Real.sqrt (1 - y)) / y := by
    have hsq1y : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt (sub_nonneg.mpr hy1)
    have hpos1 : 1 + Real.sqrt (1 - y) ≠ 0 := by positivity
    rw [inv_eq_one_div, div_eq_div_iff hpos1 hy0.ne']
    calc
      (1 : ℝ) * y = 1 - (1 - y) := by ring
      _ = 1 - Real.sqrt (1 - y) ^ 2 := by rw [hsq1y]
      _ = (1 - Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) := by ring
  rw [volkovGenFun_eq_one_div_sqrt y, ← Real.sqrt_inv, hinv, one_sub_sqrt_div_eq_sq hy0 hy1,
    Real.sqrt_sq hdiff_nonneg]

private lemma hasSum_volkovCoeff_mul_pow_Ioo {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun m : ℕ ↦ volkovCoeff m * y ^ m) (volkovGenFun y) := by
  set t : ℝ := Real.sqrt y
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hy0
  have ht_lt : t < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hy0.le hy1
  have ht_mem : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos ht_pos]
    exact ht_lt
  have hnt_mem : -t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_neg, abs_of_pos ht_pos]
    exact ht_lt
  have hplus :
      HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * t ^ k) (Real.sqrt (1 + t)) := by
    have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum ht_mem
    rw [zero_add, ← Real.sqrt_eq_rpow] at hs
    simpa only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] using hs
  have hminus :
      HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * (-t) ^ k) (Real.sqrt (1 - t)) := by
    have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hnt_mem
    rw [zero_add, ← sub_eq_add_neg, ← Real.sqrt_eq_rpow] at hs
    simpa only [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] using hs
  have hsub := hplus.sub hminus
  have hf_inj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
    intro m n h
    dsimp only at h
    omega
  have heven :
      ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1) →
        Ring.choose (1 / 2 : ℝ) k * t ^ k - Ring.choose (1 / 2 : ℝ) k * (-t) ^ k = 0 := by
    intro k hk
    have hmod : k % 2 = 0 := by
      by_contra hne
      refine hk ⟨k / 2, ?_⟩
      dsimp only
      omega
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [pow_mul, pow_mul, neg_sq, sub_self]
  have hodd :
      HasSum
        (fun m : ℕ ↦
          2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) * t ^ (2 * m + 1))
        (Real.sqrt (1 + t) - Real.sqrt (1 - t)) := by
    have hs := (hf_inj.hasSum_iff heven).mpr hsub
    refine hs.congr_fun fun m ↦ ?_
    have hneg : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ t
    rw [Function.comp_apply, hneg]
    ring
  have hdiv := hodd.mul_right (Real.sqrt (2 * y))⁻¹
  have hsqrt2y : Real.sqrt (2 * y) = Real.sqrt 2 * t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm :
      (fun m : ℕ ↦
        2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) * t ^ (2 * m + 1) * (Real.sqrt (2 * y))⁻¹) =
        fun m : ℕ ↦ volkovCoeff m * y ^ m := by
    ext m
    have htp : t ^ (2 * m + 1) = y ^ m * t := by
      rw [pow_add, pow_one, pow_mul, Real.sq_sqrt hy0.le]
    rw [two_mul_ringChoose_half_odd, hsqrt2y, htp, volkovCoeff_def]
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hrhs :
      (Real.sqrt (1 + t) - Real.sqrt (1 - t)) * (Real.sqrt (2 * y))⁻¹ = volkovGenFun y := by
    rw [volkovGenFun_eq_sqrt_diff hy0 hy1.le,
      Real.sqrt_div (by positivity : 0 ≤ 1 + t),
      Real.sqrt_div (sub_nonneg.mpr ht_lt.le)]
    ring
  rwa [hterm, hrhs] at hdiv

private lemma analyticAt_rpow_const {c : ℝ} (hc : 0 < c) (a : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ x ^ a) c := by
  let g : ℝ → ℝ := fun x ↦ c ^ a * (1 + (x - c) / c) ^ a
  have hg : AnalyticAt ℝ g c := by
    have hid : AnalyticAt ℝ (fun x : ℝ ↦ x) c := analyticAt_id
    have hsub : AnalyticAt ℝ (fun x : ℝ ↦ x - c) c := by
      simpa only [Pi.sub_def] using hid.sub (analyticAt_const (v := c))
    have hlin : AnalyticAt ℝ (fun x : ℝ ↦ (x - c) / c) c := by
      simpa only [Pi.mul_def, smul_eq_mul, inv_mul_eq_div] using
        (analyticAt_const (v := c⁻¹)).smul hsub
    have h0 : AnalyticAt ℝ (fun z : ℝ ↦ (1 + z) ^ a) 0 := by
      simpa using (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).analyticAt
    exact analyticAt_const.mul (h0.comp_of_eq hlin (by simp))
  refine hg.congr ?_
  filter_upwards [Metric.ball_mem_nhds c hc] with x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  have hx_pos : 0 < x := by linarith
  have h1xc : 1 + (x - c) / c = x / c := by
    field_simp
    ring
  dsimp only [g]
  rw [h1xc, ← Real.mul_rpow hc.le (by positivity), mul_div_cancel₀ x hc.ne']

private lemma analyticAt_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c :=
  (analyticAt_rpow_const hc (1 / 2 : ℝ)).congr
    (Filter.Eventually.of_forall fun x ↦ (Real.sqrt_eq_rpow x).symm)

/-- Real-analyticity of `volkovGenFun` on the open unit interval $(-1, 1)$. -/
theorem analyticOnNhd_volkovGenFun : AnalyticOnNhd ℝ volkovGenFun (Set.Ioo (-1) 1) := by
  intro y hy
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hsqrt : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt (1 - t)) y :=
    (analyticAt_sqrt hy1).comp_of_eq ((analyticAt_const (v := (1 : ℝ))).sub analyticAt_id) rfl
  have hinner : AnalyticAt ℝ (fun t : ℝ ↦ 1 + Real.sqrt (1 - t)) y :=
    analyticAt_const.add hsqrt
  have hpos : 0 < 1 + Real.sqrt (1 - y) := by positivity
  exact (analyticAt_rpow_const hpos (-(1 / 2 : ℝ))).comp_of_eq hinner rfl

private lemma volkovCoeff_succ (m : ℕ) :
    volkovCoeff (m + 1) =
      volkovCoeff m * (((4 * m + 1 : ℝ) * (4 * m + 3 : ℝ)) /
        (4 * (2 * m + 2 : ℝ) * (2 * m + 3 : ℝ))) := by
  simp only [volkovCoeff_def, show 4 * (m + 1) = 4 * m + 4 by omega,
    show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_succ]
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma volkovCoeff_le_one (m : ℕ) : volkovCoeff m ≤ 1 := by
  induction m with
  | zero =>
    rw [volkovCoeff_zero, inv_le_one_iff₀]
    right
    exact Real.one_le_sqrt.mpr (by norm_num)
  | succ m ih =>
    rw [volkovCoeff_succ]
    have hratio :
        ((4 * m + 1 : ℝ) * (4 * m + 3 : ℝ)) / (4 * (2 * m + 2 : ℝ) * (2 * m + 3 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact (mul_le_mul ih hratio (by positivity) zero_le_one).trans_eq (mul_one 1)

/-- Lower bound $1 \le R$ on the radius of convergence of the scalar series for `volkovCoeff`. -/
theorem radius_ofScalars_volkovCoeff :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ volkovCoeff).radius := by
  have h := (FormalMultilinearSeries.ofScalars ℝ volkovCoeff).le_radius_of_bound (1 : ℝ)
    (r := (1 : ℝ≥0)) fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (volkovCoeff_nonneg m),
        NNReal.coe_one, one_pow, mul_one]
      exact volkovCoeff_le_one m
  simpa using h

/-- Formal power series expansion of `volkovGenFun` on the unit ball around $0$. -/
theorem hasFPowerSeriesOnBall_volkovGenFun :
    HasFPowerSeriesOnBall volkovGenFun (FormalMultilinearSeries.ofScalars ℝ volkovCoeff) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℝ volkovCoeff
  have hr_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one radius_ofScalars_volkovCoeff
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall hr_pos).mono zero_lt_one radius_ofScalars_volkovCoeff
  have heball : Metric.eball (0 : ℝ) 1 = Set.Ioo (-1) 1 := by
    ext y
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_lt, Set.mem_Ioo]
  have hp_an : AnalyticOnNhd ℝ p.sum (Set.Ioo (-1) 1) := by
    rw [← heball]
    exact hp_ball.analyticOnNhd
  have hfreq : ∃ᶠ y in 𝓝[≠] (1 / 2 : ℝ), volkovGenFun y = p.sum y := by
    refine Filter.Eventually.frequently ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with y hy _
    have hsum := hasSum_volkovCoeff_mul_pow_Ioo hy.1 hy.2
    have hpsum : p.sum y = ∑' m : ℕ, volkovCoeff m * y ^ m :=
      tsum_congr fun m ↦ by
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [hpsum]
    exact hsum.tsum_eq.symm
  have heq : Set.EqOn volkovGenFun p.sum (Set.Ioo (-1) 1) :=
    analyticOnNhd_volkovGenFun.eqOn_of_preconnected_of_frequently_eq hp_an isPreconnected_Ioo
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1) hfreq
  refine hp_ball.congr fun y hy ↦ ?_
  rw [heball] at hy
  exact (heq hy).symm

/-- Maclaurin series summability of `volkovCoeff m * y ^ m` to `volkovGenFun y` for $|y| < 1$. -/
theorem hasSum_volkovCoeff_mul_pow {y : ℝ} (hy : |y| < 1) :
    HasSum (fun m : ℕ ↦ volkovCoeff m * y ^ m) (volkovGenFun y) := by
  have hy_mem : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hy
  have hs := hasFPowerSeriesOnBall_volkovGenFun.hasSum hy_mem
  rw [zero_add] at hs
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- Maclaurin series identity `volkovGenFun y = ∑' m : ℕ, volkovCoeff m * y ^ m` for $|y| < 1$. -/
theorem volkovGenFun_eq_tsum {y : ℝ} (hy : |y| < 1) :
    volkovGenFun y = ∑' m : ℕ, volkovCoeff m * y ^ m :=
  (hasSum_volkovCoeff_mul_pow hy).tsum_eq.symm

/-- Differentiability and explicit derivative of `volkovGenFun` for $y < 1$. -/
theorem hasDerivAt_volkovGenFun {y : ℝ} (hy : y < 1) :
    HasDerivAt volkovGenFun
      (1 / (4 * (1 + Real.sqrt (1 - y)) ^ (3 / 2 : ℝ) * Real.sqrt (1 - y))) y := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
    (hasDerivAt_id y).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - y))) y :=
    hsub.sqrt h1y_pos.ne'
  have hadd :
      HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - y))) y :=
    hsqrt.const_add (1 : ℝ)
  have hinner_pos : 0 < 1 + Real.sqrt (1 - y) := by positivity
  have hrpow :
      HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (1 + Real.sqrt (1 - y)) ^ (-(1 / 2 : ℝ) - 1))
        (1 + Real.sqrt (1 - y)) :=
    Real.hasDerivAt_rpow_const (Or.inl hinner_pos.ne')
  have hcomp := hrpow.comp y hadd
  have hderiv_eq :
      ((-(1 / 2 : ℝ)) * (1 + Real.sqrt (1 - y)) ^ (-(1 / 2 : ℝ) - 1)) *
          (-1 / (2 * Real.sqrt (1 - y))) =
        1 / (4 * (1 + Real.sqrt (1 - y)) ^ (3 / 2 : ℝ) * Real.sqrt (1 - y)) := by
    rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hinner_pos.le]
    ring
  rw [hderiv_eq] at hcomp
  exact hcomp

/-- Derivative formula for `volkovGenFun` on $(-\infty, 1)$. -/
theorem deriv_volkovGenFun_eq {y : ℝ} (hy : y < 1) :
    deriv volkovGenFun y = 1 / (4 * (1 + Real.sqrt (1 - y)) ^ (3 / 2 : ℝ) * Real.sqrt (1 - y)) :=
  (hasDerivAt_volkovGenFun hy).deriv

end Papers.arxiv_2511_00069
