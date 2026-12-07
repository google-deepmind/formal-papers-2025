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

public import PaperLib.Probability.Distributions.PowerSeriesDistribution.ClassicalFamilies
public import PaperLib.Probability.Distributions.PowerSeriesDistribution.MeanParameterization
public import Papers.arxiv_2511_00069.Series

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mean Parameterization, Variance Function, and Distribution

Formalization of the natural-parameter Volkov–Voinalovych power series distribution associated
with $w(y) = (1 + \sqrt{1 - y})^{-1/2}$, its mean map $x = \frac{1 - \sqrt{1 - y}}{4\sqrt{1 - y}}$
and inverse $y(x) = \frac{8x(2x+1)}{(4x+1)^2}$ between $(0, 1)$ and $(0, \infty)$, its variance
function $v(x) = x(2x+1)(4x+1)$, the repaired mean-parameterized probability mass function, and
the three classical variance-function examples (Bernoulli, Poisson, geometric).

## Main declarations

- `volkovNaturalPMF`, `volkovNaturalPMF_def`, `volkovNaturalMeasure`,
  `volkovNaturalMeasure_def`, `isProbabilityMeasure_volkovNaturalMeasure`,
  `volkovNaturalPMF_apply`, `volkovNaturalMeasure_real_singleton`: natural-parameter power series
  distribution on $\mathbb{N}$ for $0 \le y < 1$.
- `powerSeriesMean_volkovGenFun_eq`, `integral_natCast_volkovNaturalMeasure`,
  `variance_natCast_volkovNaturalMeasure`, `meanDomain_volkovGenFun_eq`, `volkovMeanInv`,
  `volkovMeanInv_def`, `volkovMeanInv_pos`, `volkovMeanInv_lt_one`, `one_sub_volkovMeanInv_eq`,
  `sqrt_one_sub_volkovMeanInv_eq`, `powerSeriesMeanInv_volkovGenFun_eq`,
  `volkovGenFun_volkovMeanInv_eq`: mean parameterization bijection $(0, 1) \leftrightarrow
  (0, \infty)$ and evaluation of $w(y(x))$.
- `volkovVarianceFun`, `volkovVarianceFun_def`, `volkovVarianceFun_pos`,
  `hasDerivAt_volkovMeanInv`, `powerSeriesVarianceFun_volkovGenFun_eq`, `volkovPMF`,
  `volkovPMF_def`, `volkovMeasure`, `volkovMeasure_def`, `isProbabilityMeasure_volkovMeasure`,
  `volkovPMF_apply_factorial`, `volkovPMF_apply`, `volkovMeasure_real_singleton`,
  `tsum_volkovMeasure_real_singleton`, `integral_natCast_volkovMeasure`,
  `variance_natCast_volkovMeasure`: variance function $v(x) = x(2x+1)(4x+1)$, repaired
  mean-parameterized PMF, normalization, expectation $x$, and variance $v(x)$.
- `bernoulliExample_varianceFun`, `poissonExample_varianceFun`, `geometricExample_varianceFun`:
  variance functions of the Bernoulli, Poisson, and geometric families.
- `geometricExample_source_sign_counterexample`, `volkovPMF_source_formula_counterexample`:
  explicit counterexamples for the two source discrepancies.

## Source correspondence

Formalized from `Volkov-Voinalovych.tex` (`arXiv:2511.00069v2`,
lines 45–46, 85–101, and 122–132).
-/

@[expose] public section

open PaperLib
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2511_00069

/-! ### Natural-parameter distribution -/

/-- Natural-parameter power series probability mass function on $\mathbb{N}$ associated with
`volkovCoeff` and natural parameter $y \in \mathbb{R}$ (Definition 1,
`Volkov-Voinalovych.tex:L64-69`). -/
noncomputable def volkovNaturalPMF (y : ℝ) : PMF ℕ :=
  ProbabilityTheory.powerSeriesPMF volkovCoeff y

/-- Unfolding lemma for `volkovNaturalPMF`. -/
theorem volkovNaturalPMF_def (y : ℝ) :
    volkovNaturalPMF y = ProbabilityTheory.powerSeriesPMF volkovCoeff y :=
  rfl

/-- Natural-parameter power series probability measure on $\mathbb{N}$ associated with
`volkovCoeff` and natural parameter $y \in \mathbb{R}$ (Definition 1,
`Volkov-Voinalovych.tex:L64-69`). -/
noncomputable def volkovNaturalMeasure (y : ℝ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff y

/-- Unfolding lemma for `volkovNaturalMeasure`. -/
theorem volkovNaturalMeasure_def (y : ℝ) :
    volkovNaturalMeasure y = ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff y :=
  rfl

/-- `volkovNaturalMeasure y` is a probability measure on $\mathbb{N}$ for every
$y \in \mathbb{R}$. -/
scoped instance isProbabilityMeasure_volkovNaturalMeasure (y : ℝ) :
    MeasureTheory.IsProbabilityMeasure (volkovNaturalMeasure y) :=
  ProbabilityTheory.isProbabilityMeasure_scalarPowerSeriesMeasure volkovCoeff y

/-- Pointwise evaluation of `volkovNaturalPMF` for $0 \le y < 1$ (Definition 1,
`Volkov-Voinalovych.tex:L64-69`). -/
theorem volkovNaturalPMF_apply {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) :
    volkovNaturalPMF y k = ENNReal.ofReal (volkovCoeff k * y ^ k / volkovGenFun y) := by
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy1⟩
  have hsum := hasSum_volkovCoeff_mul_pow hy_abs
  have hpow : ProbabilityTheory.powerSeriesSum volkovCoeff y = volkovGenFun y := hsum.tsum_eq
  rw [volkovNaturalPMF_def, ProbabilityTheory.powerSeriesPMF_apply volkovCoeff_nonneg hy0
    hsum.summable (hpow ▸ volkovGenFun_pos y), hpow]

/-- Real-valued singleton mass of `volkovNaturalMeasure` for $0 \le y < 1$ (Definition 1,
`Volkov-Voinalovych.tex:L64-69`). -/
theorem volkovNaturalMeasure_real_singleton {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) :
    (volkovNaturalMeasure y).real {k} = volkovCoeff k * y ^ k / volkovGenFun y := by
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy1⟩
  have hsum := hasSum_volkovCoeff_mul_pow hy_abs
  have hpow : ProbabilityTheory.powerSeriesSum volkovCoeff y = volkovGenFun y := hsum.tsum_eq
  rw [volkovNaturalMeasure_def, ProbabilityTheory.scalarPowerSeriesMeasure_real_singleton
    volkovCoeff_nonneg hy0 hsum.summable (hpow ▸ volkovGenFun_pos y) k, hpow]

/-! ### Mean map and inverse $(0, 1) \leftrightarrow (0, \infty)$ -/

/-- Closed-form expression for the power series mean function of `volkovGenFun` on $(-\infty, 1)$:
$\mu(y) = \frac{y w'(y)}{w(y)} = \frac{1 - \sqrt{1 - y}}{4\sqrt{1 - y}}$. -/
theorem powerSeriesMean_volkovGenFun_eq {y : ℝ} (hy : y < 1) :
    ProbabilityTheory.powerSeriesMean volkovGenFun y =
      (1 - Real.sqrt (1 - y)) / (4 * Real.sqrt (1 - y)) := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy
  have hs_pos : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr h1y_pos
  have hu_pos : 0 < 1 + Real.sqrt (1 - y) := by positivity
  have hsq : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1y_pos.le
  have hrpow32 :
      (1 + Real.sqrt (1 - y)) ^ (3 / 2 : ℝ) =
        (1 + Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hu_pos,
      Real.rpow_one]
  have hrpow_neg :
      (1 + Real.sqrt (1 - y)) ^ (-(1 / 2 : ℝ)) =
        ((1 + Real.sqrt (1 - y)) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hu_pos.le (1 / 2 : ℝ)
  have hy_eq : y = (1 - Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) := by
    calc
      y = 1 - (1 - y) := by ring
      _ = 1 - Real.sqrt (1 - y) ^ 2 := by rw [hsq]
      _ = (1 - Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) := by ring
  rw [ProbabilityTheory.powerSeriesMean_def, (hasDerivAt_volkovGenFun hy).deriv,
    volkovGenFun_def, hrpow32, hrpow_neg]
  conv_lhs =>
    lhs
    lhs
    rw [hy_eq]
  have hu12 : (1 + Real.sqrt (1 - y)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Expectation of the natural-valued random variable under `volkovNaturalMeasure y` for
$0 < y < 1$. -/
theorem integral_natCast_volkovNaturalMeasure {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∫ k : ℕ, (k : ℝ) ∂(volkovNaturalMeasure y) =
      (1 - Real.sqrt (1 - y)) / (4 * Real.sqrt (1 - y)) := by
  rw [volkovNaturalMeasure_def, ProbabilityTheory.integral_natCast_scalarPowerSeriesMeasure_eq
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg hy0 (ENNReal.ofReal_lt_one.mpr hy1)
    (volkovGenFun_pos y), ← ProbabilityTheory.powerSeriesMean_def]
  exact powerSeriesMean_volkovGenFun_eq hy1

/-- Variance of the natural-valued random variable under `volkovNaturalMeasure y` for
$0 < y < 1$: $\mathrm{Var}_y(\xi) = y \frac{d}{dy}\bigl(\mu(y)\bigr)$. -/
theorem variance_natCast_volkovNaturalMeasure {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) (volkovNaturalMeasure y) =
      y * deriv (ProbabilityTheory.powerSeriesMean volkovGenFun) y := by
  rw [volkovNaturalMeasure_def, ProbabilityTheory.variance_natCast_scalarPowerSeriesMeasure_eq
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg hy0 (ENNReal.ofReal_lt_one.mpr hy1)
    (volkovGenFun_pos y)]
  simp_rw [← ProbabilityTheory.powerSeriesMean_def]

private lemma volkovMeanInv_spec {x : ℝ} (hx : 0 < x) :
    let y : ℝ := 8 * x * (2 * x + 1) / (4 * x + 1) ^ 2
    0 < y ∧ 1 - y = 1 / (4 * x + 1) ^ 2 ∧ y < 1 ∧
      Real.sqrt (1 - y) = 1 / (4 * x + 1) ∧
      ProbabilityTheory.powerSeriesMean volkovGenFun y = x := by
  intro y
  have hy0 : 0 < y := by
    dsimp [y]
    positivity
  have h4x : 4 * x + 1 ≠ 0 := by positivity
  have h1y : 1 - y = 1 / (4 * x + 1) ^ 2 := by
    dsimp [y]
    field_simp
    ring
  have hy1 : y < 1 := by
    rw [← sub_pos, h1y]
    positivity
  have hsqrt : Real.sqrt (1 - y) = 1 / (4 * x + 1) := by
    rw [h1y, one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
  have hmean : ProbabilityTheory.powerSeriesMean volkovGenFun y = x := by
    rw [powerSeriesMean_volkovGenFun_eq hy1, hsqrt]
    field_simp
    ring
  exact ⟨hy0, h1y, hy1, hsqrt, hmean⟩

/-- The mean parameter domain of `volkovGenFun` on $(0, 1)$ is $(0, \infty)$. -/
theorem meanDomain_volkovGenFun_eq :
    ProbabilityTheory.meanDomain volkovGenFun 1 = Set.Ioi 0 := by
  rw [ProbabilityTheory.meanDomain_def]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, hy, rfl⟩
    rw [ProbabilityTheory.mem_natDomain, ENNReal.ofReal_lt_one] at hy
    rw [powerSeriesMean_volkovGenFun_eq hy.2]
    have hsqrt : Real.sqrt (1 - y) < 1 := by
      calc
        Real.sqrt (1 - y) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith [hy.1])
        _ = 1 := Real.sqrt_one
    exact div_pos (sub_pos.mpr hsqrt) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hy.2)))
  · intro x hx
    obtain ⟨hy0, -, hy1, -, hmean⟩ := volkovMeanInv_spec hx
    exact ⟨_, ProbabilityTheory.mem_natDomain.mpr ⟨hy0, ENNReal.ofReal_lt_one.mpr hy1⟩, hmean⟩

/-- Explicit inverse mean map $y(x) = \frac{8x(2x+1)}{(4x+1)^2}$ mapping $(0, \infty)$ onto
$(0, 1)$. -/
noncomputable def volkovMeanInv (x : ℝ) : ℝ :=
  8 * x * (2 * x + 1) / (4 * x + 1) ^ 2

/-- Unfolding lemma for `volkovMeanInv`. -/
theorem volkovMeanInv_def (x : ℝ) :
    volkovMeanInv x = 8 * x * (2 * x + 1) / (4 * x + 1) ^ 2 :=
  rfl

/-- Strict positivity of `volkovMeanInv x` for $x > 0$. -/
theorem volkovMeanInv_pos {x : ℝ} (hx : 0 < x) : 0 < volkovMeanInv x :=
  (volkovMeanInv_spec hx).1

/-- Complement identity $1 - y(x) = \frac{1}{(4x + 1)^2}$ for $x > 0$. -/
theorem one_sub_volkovMeanInv_eq {x : ℝ} (hx : 0 < x) :
    1 - volkovMeanInv x = 1 / (4 * x + 1) ^ 2 :=
  (volkovMeanInv_spec hx).2.1

/-- Strict upper bound `volkovMeanInv x < 1` for $x > 0$. -/
theorem volkovMeanInv_lt_one {x : ℝ} (hx : 0 < x) : volkovMeanInv x < 1 :=
  (volkovMeanInv_spec hx).2.2.1

/-- Square-root complement identity $\sqrt{1 - y(x)} = \frac{1}{4x + 1}$ for $x > 0$. -/
theorem sqrt_one_sub_volkovMeanInv_eq {x : ℝ} (hx : 0 < x) :
    Real.sqrt (1 - volkovMeanInv x) = 1 / (4 * x + 1) :=
  (volkovMeanInv_spec hx).2.2.2.1

/-- Identification of `ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1` with `volkovMeanInv`
on $(0, \infty)$. -/
theorem powerSeriesMeanInv_volkovGenFun_eq {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 x = volkovMeanInv x := by
  obtain ⟨hy0, -, hy1, -, hmean⟩ := volkovMeanInv_spec hx
  have hy_mem : volkovMeanInv x ∈ ProbabilityTheory.natDomain 1 :=
    ProbabilityTheory.mem_natDomain.mpr ⟨hy0, ENNReal.ofReal_lt_one.mpr hy1⟩
  have h := ProbabilityTheory.powerSeriesMeanInv_powerSeriesMean
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩ hy_mem
  rwa [volkovMeanInv_def x, hmean] at h

/-- Closed-form evaluation $w(y(x)) = \frac{\sqrt{4x + 1}}{\sqrt{2(2x + 1)}}$ for $x > 0$. -/
theorem volkovGenFun_volkovMeanInv_eq {x : ℝ} (hx : 0 < x) :
    volkovGenFun (volkovMeanInv x) =
      Real.sqrt (4 * x + 1) / Real.sqrt (2 * (2 * x + 1)) := by
  rw [volkovGenFun_eq_one_div_sqrt (volkovMeanInv x), sqrt_one_sub_volkovMeanInv_eq hx]
  have h4x : 4 * x + 1 ≠ 0 := by positivity
  have hsum_eq : 1 + 1 / (4 * x + 1) = (2 * (2 * x + 1)) / (4 * x + 1) := by
    field_simp
    ring
  rw [hsum_eq, Real.sqrt_div (by positivity : 0 ≤ 2 * (2 * x + 1)) (4 * x + 1), inv_div]

/-! ### Variance function and mean-parameterized distribution -/

/-- Variance function $v(x) = x(2x + 1)(4x + 1)$ of the Volkov–Voinalovych distribution for
mean parameter $x > 0$. -/
def volkovVarianceFun (x : ℝ) : ℝ :=
  x * (2 * x + 1) * (4 * x + 1)

/-- Unfolding lemma for `volkovVarianceFun`. -/
theorem volkovVarianceFun_def (x : ℝ) :
    volkovVarianceFun x = x * (2 * x + 1) * (4 * x + 1) :=
  rfl

/-- Strict positivity of `volkovVarianceFun x` for $x > 0$. -/
theorem volkovVarianceFun_pos {x : ℝ} (hx : 0 < x) : 0 < volkovVarianceFun x := by
  rw [volkovVarianceFun_def]
  positivity

/-- Explicit derivative $y'(x) = \frac{8}{(4x + 1)^3}$ of `volkovMeanInv` for $x > 0$. -/
theorem hasDerivAt_volkovMeanInv {x : ℝ} (hx : 0 < x) :
    HasDerivAt volkovMeanInv (8 / (4 * x + 1) ^ 3) x := by
  have hnum : HasDerivAt (fun u : ℝ ↦ 8 * u * (2 * u + 1))
      (8 * (2 * x + 1) + 8 * x * 2) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 x := by
      simpa using (hasDerivAt_id' x).const_mul (8 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u + 1) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact h1.mul h2
  have hden : HasDerivAt (fun u : ℝ ↦ (4 * u + 1) ^ 2)
      ((2 : ℕ) * (4 * x + 1) ^ (2 - 1) * 4) x := by
    have h4 : HasDerivAt (fun u : ℝ ↦ 4 * u + 1) 4 x := by
      simpa using ((hasDerivAt_id' x).const_mul (4 : ℝ)).add_const (1 : ℝ)
    exact h4.pow 2
  have h4x : (4 * x + 1) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun u : ℝ ↦ 8 * u * (2 * u + 1) / (4 * u + 1) ^ 2)
      (8 / (4 * x + 1) ^ 3) x := by
    refine (hnum.div hden h4x).congr_deriv ?_
    field_simp
    ring
  have heq : (fun u : ℝ ↦ 8 * u * (2 * u + 1) / (4 * u + 1) ^ 2) = volkovMeanInv := by
    ext u
    exact (volkovMeanInv_def u).symm
  rwa [heq] at hdiv

/-- Identification of `ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1` with
`volkovVarianceFun` on $(0, \infty)$. -/
theorem powerSeriesVarianceFun_volkovGenFun_eq {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1 x = volkovVarianceFun x := by
  have hev : ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 =ᶠ[𝓝 x] volkovMeanInv :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx)
      fun _ hu ↦ powerSeriesMeanInv_volkovGenFun_eq hu
  rw [ProbabilityTheory.powerSeriesVarianceFun_def, powerSeriesMeanInv_volkovGenFun_eq hx,
    hev.deriv_eq, (hasDerivAt_volkovMeanInv hx).deriv, volkovMeanInv_def, volkovVarianceFun_def]
  have h4x : 4 * x + 1 ≠ 0 := by positivity
  field_simp

/-- Mean-parameterized Volkov–Voinalovych probability mass function on $\mathbb{N}$ for mean
parameter $x \in \mathbb{R}$. -/
noncomputable def volkovPMF (x : ℝ) : PMF ℕ :=
  ProbabilityTheory.powerSeriesPMF volkovCoeff (volkovMeanInv x)

/-- Unfolding lemma for `volkovPMF`. -/
theorem volkovPMF_def (x : ℝ) :
    volkovPMF x = ProbabilityTheory.powerSeriesPMF volkovCoeff (volkovMeanInv x) :=
  rfl

/-- Mean-parameterized Volkov–Voinalovych probability measure on $\mathbb{N}$ for mean
parameter $x \in \mathbb{R}$. -/
noncomputable def volkovMeasure (x : ℝ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff (volkovMeanInv x)

/-- Unfolding lemma for `volkovMeasure`. -/
theorem volkovMeasure_def (x : ℝ) :
    volkovMeasure x = ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff (volkovMeanInv x) :=
  rfl

/-- `volkovMeasure x` is a probability measure on $\mathbb{N}$ for every $x \in \mathbb{R}$. -/
scoped instance isProbabilityMeasure_volkovMeasure (x : ℝ) :
    MeasureTheory.IsProbabilityMeasure (volkovMeasure x) :=
  ProbabilityTheory.isProbabilityMeasure_scalarPowerSeriesMeasure volkovCoeff (volkovMeanInv x)

/-- Factorial form of the mean-parameterized probability mass function `volkovPMF x k` for
$x > 0$ and $k \in \mathbb{N}$. -/
theorem volkovPMF_apply_factorial {x : ℝ} (hx : 0 < x) (k : ℕ) :
    volkovPMF x k =
      ENNReal.ofReal
        (((4 * k).factorial : ℝ) / (((2 * k).factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ)) *
          (2 : ℝ) ^ (-(k : ℤ)) * x ^ k * (2 * x + 1) ^ ((k : ℝ) + 1 / 2) *
          (4 * x + 1) ^ (-2 * (k : ℝ) - 1 / 2)) := by
  rw [volkovPMF_def, ← volkovNaturalPMF_def,
    volkovNaturalPMF_apply (volkovMeanInv_pos hx).le (volkovMeanInv_lt_one hx) k]
  congr 1
  have h2x : 0 < 2 * x + 1 := by positivity
  have h4x : 0 < 4 * x + 1 := by positivity
  have hpow_mean :
      (volkovMeanInv x) ^ k =
        (8 : ℝ) ^ k * x ^ k * (2 * x + 1) ^ k / (4 * x + 1) ^ (2 * k) := by
    rw [volkovMeanInv_def, div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 k]
  have hsqrt2x : Real.sqrt (2 * (2 * x + 1)) = Real.sqrt 2 * Real.sqrt (2 * x + 1) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * x + 1)
  have hzpow2 : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hrpow2x :
      (2 * x + 1) ^ ((k : ℝ) + 1 / 2) = (2 * x + 1) ^ k * Real.sqrt (2 * x + 1) := by
    rw [Real.rpow_add h2x, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hrpow4x :
      (4 * x + 1) ^ (-2 * (k : ℝ) - 1 / 2) =
        ((4 * x + 1) ^ (2 * k) * Real.sqrt (4 * x + 1))⁻¹ := by
    have h2k_cast : (2 * (k : ℝ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [show (-2 * (k : ℝ) - 1 / 2 : ℝ) = -(2 * (k : ℝ) + 1 / 2) by ring,
      Real.rpow_neg h4x.le, Real.rpow_add h4x, h2k_cast,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h16 : (16 : ℝ) ^ k = (8 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [volkovCoeff_def, hpow_mean, volkovGenFun_volkovMeanInv_eq hx, hsqrt2x, hzpow2, hrpow2x,
    hrpow4x, h16]
  have h2k : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  have h8k : (8 : ℝ) ^ k ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have h4xk : (4 * x + 1) ^ (2 * k) ≠ 0 := by positivity
  have hsq4x : Real.sqrt (4 * x + 1) ≠ 0 := by positivity
  field_simp

private lemma factorial_div_eq_choose_div (k : ℕ) :
    ((4 * k).factorial : ℝ) / (((2 * k).factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ)) =
      (Nat.choose (4 * k + 1) (2 * k) : ℝ) / (4 * k + 1 : ℝ) := by
  have h1 := volkovCoeff_def k
  have h2 := volkovCoeff_eq_choose k
  have h16 : (16 : ℝ) ^ k ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2k : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  have h4k1 : (4 * k + 1 : ℝ) ≠ 0 := by positivity
  rw [h1] at h2
  field_simp at h2 ⊢
  linear_combination h2

/-- Repaired central-binomial formula for `volkovPMF x k` for $x > 0$ and $k \in \mathbb{N}$:
$\Pr(\xi = k) = \frac{\binom{4k+1}{2k}}{4k+1} 2^{-k} x^k (2x+1)^{k+1/2} (4x+1)^{-2k-1/2}$. -/
theorem volkovPMF_apply {x : ℝ} (hx : 0 < x) (k : ℕ) :
    volkovPMF x k =
      ENNReal.ofReal
        ((Nat.choose (4 * k + 1) (2 * k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * x ^ k *
          (2 * x + 1) ^ ((k : ℝ) + 1 / 2) * (4 * x + 1) ^ (-2 * (k : ℝ) - 1 / 2) /
          (4 * k + 1 : ℝ)) := by
  rw [volkovPMF_apply_factorial hx k, factorial_div_eq_choose_div k]
  congr 1
  ring

/-- Real-valued singleton mass of `volkovMeasure x` for $x > 0$ and $k \in \mathbb{N}$. -/
theorem volkovMeasure_real_singleton {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (volkovMeasure x).real {k} =
      (Nat.choose (4 * k + 1) (2 * k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * x ^ k *
        (2 * x + 1) ^ ((k : ℝ) + 1 / 2) * (4 * x + 1) ^ (-2 * (k : ℝ) - 1 / 2) /
        (4 * k + 1 : ℝ) := by
  rw [volkovMeasure_def, ProbabilityTheory.scalarPowerSeriesMeasure_def,
    MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  change (volkovPMF x k).toReal = _
  rw [volkovPMF_apply hx k, ENNReal.toReal_ofReal (by positivity)]

/-- Total probability identity $\sum_{k=0}^\infty (volkovMeasure\,x).real\,\{k\} = 1$ for
$x > 0$. -/
theorem tsum_volkovMeasure_real_singleton {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, (volkovMeasure x).real {k} = 1 := by
  have hy0 : 0 < volkovMeanInv x := volkovMeanInv_pos hx
  have hy1 : volkovMeanInv x < 1 := volkovMeanInv_lt_one hx
  have hy_abs : |volkovMeanInv x| < 1 := abs_lt.mpr ⟨by linarith, hy1⟩
  have hterm :
      (fun k : ℕ ↦ (volkovMeasure x).real {k}) =
        fun k : ℕ ↦ volkovCoeff k * (volkovMeanInv x) ^ k / volkovGenFun (volkovMeanInv x) := by
    ext k
    rw [volkovMeasure_def, ← volkovNaturalMeasure_def]
    exact volkovNaturalMeasure_real_singleton hy0.le hy1 k
  rw [hterm, tsum_div_const, (hasSum_volkovCoeff_mul_pow hy_abs).tsum_eq,
    div_self (volkovGenFun_pos (volkovMeanInv x)).ne']

/-- Mean identity $\int k \, d(\mathrm{volkovMeasure}\,x)(k) = x$ for $x > 0$. -/
theorem integral_natCast_volkovMeasure {x : ℝ} (hx : 0 < x) :
    ∫ k : ℕ, (k : ℝ) ∂(volkovMeasure x) = x := by
  have hx_dom : x ∈ ProbabilityTheory.meanDomain volkovGenFun 1 := by
    rw [meanDomain_volkovGenFun_eq]
    exact hx
  have h := ProbabilityTheory.integral_natCast_meanParam_eq
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩ hx_dom
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, ← volkovMeasure_def] at h

/-- Variance identity $\mathrm{Var}(\mathrm{Nat.cast};\,\mathrm{volkovMeasure}\,x) =
\mathrm{volkovVarianceFun}\,x$ for $x > 0$. -/
theorem variance_natCast_volkovMeasure {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) (volkovMeasure x) = volkovVarianceFun x := by
  have hx_dom : x ∈ ProbabilityTheory.meanDomain volkovGenFun 1 := by
    rw [meanDomain_volkovGenFun_eq]
    exact hx
  have h := ProbabilityTheory.variance_natCast_meanParam_eq
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg
    ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩ hx_dom
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    ← volkovMeasure_def] at h

/-! ### Classical examples -/

/-- Variance function $v(x) = x(1 - x)$ of the Bernoulli family $w(y) = 1 + y$ for
$x \in (0, 1)$. -/
theorem bernoulliExample_varianceFun {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.powerSeriesVarianceFun (fun y : ℝ ↦ 1 + y) ⊤ x = x * (1 - x) :=
  ProbabilityTheory.bernoulliVarianceFun_eq hx

/-- Variance function $v(x) = x$ of the Poisson family $w(y) = e^y$ for $x > 0$. -/
theorem poissonExample_varianceFun {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.powerSeriesVarianceFun Real.exp ⊤ x = x :=
  ProbabilityTheory.poissonVarianceFun_eq hx

/-- Variance function $v(x) = x(1 + x)$ of the geometric family $w(y) = (1 - y)^{-1}$ for
$x > 0$. -/
theorem geometricExample_varianceFun {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.powerSeriesVarianceFun (fun y : ℝ ↦ (1 - y)⁻¹) 1 x = x * (1 + x) :=
  ProbabilityTheory.geometricVarianceFun_eq hx

/-! ### Source discrepancy counterexamples -/

/-- Counterexample for the Example 3 generating-function sign discrepancy in `arXiv:2511.00069v2`
(line 100): $w_{\mathrm{src}}(y) = (y - 1)^{-1}$ has Maclaurin series
$\sum_{k=0}^\infty (-1) y^k$ on $(-1, 1)$ with negative coefficients $a_k = -1 < 0$ and takes
negative values on $(0, 1)$, whereas $w(y) = (1 - y)^{-1}$ has $a_k = 1 \ge 0$ and variance
function $v(x) = x(1 + x)$ (`geometricExample_varianceFun`). -/
theorem geometricExample_source_sign_counterexample :
    (∀ y : ℝ, |y| < 1 → HasSum (fun k : ℕ ↦ (-1 : ℝ) * y ^ k) ((y - 1)⁻¹)) ∧
      (∀ y : ℝ, 0 < y → y < 1 → (y - 1)⁻¹ < 0) := by
  refine ⟨fun y hy ↦ ?_, fun _ _ hy1 ↦ inv_lt_zero.mpr (by linarith)⟩
  have hgeom : HasSum (fun k : ℕ ↦ y ^ k) ((1 - y)⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hy)
  have hneg := hgeom.mul_left (-1 : ℝ)
  have hrhs : (-1 : ℝ) * (1 - y)⁻¹ = (y - 1)⁻¹ := by
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hy).2.ne'
    have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hy).2.ne
    field_simp
    ring
  rwa [hrhs] at hneg

/-- Counterexample for the mean-parameterized PMF formula printed in `arXiv:2511.00069v2`
(lines 46, 131, and 200): setting $x = 1$ in
$p_{\mathrm{src}}(k, x) = \binom{4k+1}{2k} 2^{-k} x^k (2k+1)^{k+1/2} (4k+1)^{-2k-3/2}$
yields $p_{\mathrm{src}}(0, 1) = 1 \ne (\mathrm{volkovMeasure}\,1).\mathrm{real}\,\{0\}$ and
$1 < p_{\mathrm{src}}(0, 1) + p_{\mathrm{src}}(1, 1)$. -/
theorem volkovPMF_source_formula_counterexample :
    let pSrc : ℕ → ℝ → ℝ := fun k x ↦
      (Nat.choose (4 * k + 1) (2 * k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * x ^ k *
        (2 * (k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) * (4 * (k : ℝ) + 1) ^ (-2 * (k : ℝ) - 3 / 2)
    pSrc 0 1 = 1 ∧
      pSrc 0 1 ≠ (volkovMeasure 1).real {0} ∧
      1 < pSrc 0 1 + pSrc 1 1 := by
  intro pSrc
  have hp0 : pSrc 0 1 = 1 := by
    dsimp [pSrc]
    norm_num
  have hmeas0 : (volkovMeasure 1).real {0} < 1 := by
    rw [volkovMeasure_real_singleton zero_lt_one 0]
    have h3 : (2 * (1 : ℝ) + 1) ^ (((0 : ℕ) : ℝ) + 1 / 2) = Real.sqrt 3 := by
      norm_num [Real.sqrt_eq_rpow]
    have h5 : (4 * (1 : ℝ) + 1) ^ (-2 * ((0 : ℕ) : ℝ) - 1 / 2) = (Real.sqrt 5)⁻¹ := by
      rw [show (-2 * ((0 : ℕ) : ℝ) - 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [h3, h5]
    have hsimp :
        (Nat.choose (4 * 0 + 1) (2 * 0) : ℝ) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ)) * (1 : ℝ) ^ 0 *
            Real.sqrt 3 * (Real.sqrt 5)⁻¹ / (4 * ((0 : ℕ) : ℝ) + 1) =
          Real.sqrt 3 / Real.sqrt 5 := by
      norm_num [div_eq_mul_inv]
    rw [hsimp, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp1_pos : 0 < pSrc 1 1 := by
    dsimp [pSrc]
    have hchoose : 0 < Nat.choose (4 * 1 + 1) (2 * 1) := by decide
    positivity
  refine ⟨hp0, ?_, by linarith⟩
  rw [hp0]
  exact hmeas0.ne'

end Papers.arxiv_2511_00069
