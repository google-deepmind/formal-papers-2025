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
public import Papers.arxiv_2511_00069.Distribution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generating Function PDEs, Moment Recurrences, and Low-Order Evaluations

Formalization of the probability-, moment-, central-moment-, and cumulant-generating functions of
the mean-parameterized Volkov–Voinalovych power series distribution on $\mathbb{N}$, their
measure-theoretic identifications and first-order partial differential equations, the differential
recurrence relations for raw moments, central moments, and cumulants, explicit low-order
evaluations through third order, and a concrete non-vacuity witness at $x = 1$.

## Main declarations

- `volkovPGF`, `volkovPGF_def`, `volkovMGF`, `volkovMGF_def`, `volkovMGF_eq_volkovPGF_exp`,
  `volkovCentralMGF`, `volkovCentralMGF_def`, `volkovCentralMGF_eq_exp_mul_volkovMGF`, `volkovCGF`,
  `volkovCGF_def`, `volkovCGF_eq_log_volkovMGF`, `volkovPGF_eq_closed_form`,
  `pgf_id_volkovMeasure_eq`, `mgf_natCast_volkovMeasure_eq`, `mgf_sub_volkovMeasure_eq`,
  `cgf_natCast_volkovMeasure_eq`: generating functions and bridges to `TauCeti.Probability.pgf`,
  `ProbabilityTheory.mgf`, and `ProbabilityTheory.cgf`.
- `volkovPGF_pde`, `volkovMGF_pde`, `volkovCentralMGF_pde`, `volkovCGF_pde`: first-order partial
  differential equations for the four generating functions.
- `volkovRawMoment`, `volkovRawMoment_def`, `volkovCentralMoment`, `volkovCentralMoment_def`,
  `volkovCumulant`, `volkovCumulant_def`, `volkovRawMoment_zero`, `volkovRawMoment_one`,
  `volkovRawMoment_succ`, `volkovCentralMoment_zero`, `volkovCentralMoment_one`,
  `volkovCentralMoment_succ`, `volkovCumulant_one`, `volkovCumulant_succ`: raw moments, central
  moments, cumulants, base cases, and differential recurrence relations.
- `hasDerivAt_volkovVarianceFun`, `deriv_volkovVarianceFun_eq`, `volkovRawMoment_two`,
  `volkovRawMoment_three`, `volkovRawMoment_three_poly`, `volkovCumulant_two`,
  `volkovCumulant_three`, `volkovCentralMoment_two`, `volkovCentralMoment_three`: explicit
  order-2 and order-3 evaluations.
- `exists_volkovMeasure_nonvacuity_witness`: intended-domain non-vacuity witness at $x = 1$.

## Source correspondence

Formalized from `Volkov-Voinalovych.tex` (`arXiv:2511.00069v2`,
lines 47, 71–83, and 133–172).

## Formalization Notes

- **Central moment differential recurrence** (`arXiv:2511.00069v2`, Abstract, line 47; Equation (6),
  line 158; Ukrainian abstract, line 202): The printed recurrence
  $\mu_{m+1} = m\mu_{m-1} + v(x)\frac{d\mu_m}{dx}$ omits the variance factor $v(x)$ on
  $m\mu_{m-1}$. Differentiating the central moment generating function PDE
  $v(x)(\frac{\partial C}{\partial x} + zC) - \frac{\partial C}{\partial z} = 0$ $m$ times with
  respect to $z$ at $z = 0$ yields
  $\mu_{m+1}(x) = m v(x)\mu_{m-1}(x) + v(x)\frac{d\mu_m}{dx}$ (`volkovCentralMoment_succ`),
  which at $m = 1$ gives $\mu_2(x) = v(x)$ (`volkovCentralMoment_two`).
-/

@[expose] public section

open PaperLib
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_00069

private lemma volkovNondegenerate :
    ∃ j k : ℕ, j ≠ k ∧ 0 < volkovCoeff j ∧ 0 < volkovCoeff k :=
  ⟨0, 1, Nat.zero_ne_one, volkovCoeff_pos 0, volkovCoeff_pos 1⟩

private lemma mem_meanDomain_volkovGenFun {x : ℝ} (hx : 0 < x) :
    x ∈ ProbabilityTheory.meanDomain volkovGenFun 1 :=
  meanDomain_volkovGenFun_eq ▸ hx

private lemma enorm_volkovMeanInv_mul_lt_one {x z : ℝ} (hx : 0 < x)
    (hxz : |volkovMeanInv x * z| < 1) :
    ‖ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 x * z‖ₑ < (1 : ℝ≥0∞) := by
  rw [powerSeriesMeanInv_volkovGenFun_eq hx, ← ENNReal.ofReal_one, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact hxz

private lemma ofReal_volkovMeanInv_mul_exp_lt_one {x z : ℝ} (hx : 0 < x)
    (hxz : volkovMeanInv x * Real.exp z < 1) :
    ENNReal.ofReal (ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 x * Real.exp z) <
      (1 : ℝ≥0∞) := by
  rw [powerSeriesMeanInv_volkovGenFun_eq hx, ENNReal.ofReal_lt_one]
  exact hxz

/-! ### Generating functions and measure-theoretic bridges -/

/-- Mean-parameterized probability-generating function
$P(x, z) = w(y(x) z) / w(y(x))$ of the Volkov–Voinalovych distribution. -/
noncomputable def volkovPGF (x z : ℝ) : ℝ :=
  ProbabilityTheory.powerSeriesPGF volkovGenFun 1 x z

/-- Definitional unfolding of `volkovPGF`. -/
theorem volkovPGF_def (x z : ℝ) :
    volkovPGF x z = ProbabilityTheory.powerSeriesPGF volkovGenFun 1 x z :=
  rfl

/-- Mean-parameterized moment-generating function
$A(x, z) = w(y(x) e^z) / w(y(x))$ of the Volkov–Voinalovych distribution. -/
noncomputable def volkovMGF (x z : ℝ) : ℝ :=
  ProbabilityTheory.powerSeriesMGF volkovGenFun 1 x z

/-- Definitional unfolding of `volkovMGF`. -/
theorem volkovMGF_def (x z : ℝ) :
    volkovMGF x z = ProbabilityTheory.powerSeriesMGF volkovGenFun 1 x z :=
  rfl

/-- Composition relation $A(x, z) = P(x, e^z)$ expressing `volkovMGF` via `volkovPGF`. -/
theorem volkovMGF_eq_volkovPGF_exp (x z : ℝ) :
    volkovMGF x z = volkovPGF x (Real.exp z) := by
  rw [volkovMGF_def, volkovPGF_def, ProbabilityTheory.powerSeriesMGF_def,
    ProbabilityTheory.powerSeriesPGF_def]

/-- Mean-parameterized central moment-generating function
$C(x, z) = e^{-x z} A(x, z)$ of the Volkov–Voinalovych distribution. -/
noncomputable def volkovCentralMGF (x z : ℝ) : ℝ :=
  ProbabilityTheory.powerSeriesCentralMGF volkovGenFun 1 x z

/-- Definitional unfolding of `volkovCentralMGF`. -/
theorem volkovCentralMGF_def (x z : ℝ) :
    volkovCentralMGF x z = ProbabilityTheory.powerSeriesCentralMGF volkovGenFun 1 x z :=
  rfl

/-- Exponential-shift relation $C(x, z) = e^{-x z} A(x, z)$ for `volkovCentralMGF`. -/
theorem volkovCentralMGF_eq_exp_mul_volkovMGF (x z : ℝ) :
    volkovCentralMGF x z = Real.exp (-x * z) * volkovMGF x z := by
  rw [volkovCentralMGF_def, ProbabilityTheory.powerSeriesCentralMGF_def, volkovMGF_def]

/-- Mean-parameterized cumulant-generating function
$K(x, z) = \log A(x, z)$ of the Volkov–Voinalovych distribution. -/
noncomputable def volkovCGF (x z : ℝ) : ℝ :=
  ProbabilityTheory.powerSeriesCGF volkovGenFun 1 x z

/-- Definitional unfolding of `volkovCGF`. -/
theorem volkovCGF_def (x z : ℝ) :
    volkovCGF x z = ProbabilityTheory.powerSeriesCGF volkovGenFun 1 x z :=
  rfl

/-- Logarithmic relation $K(x, z) = \log A(x, z)$ expressing `volkovCGF` via `volkovMGF`. -/
theorem volkovCGF_eq_log_volkovMGF (x z : ℝ) :
    volkovCGF x z = Real.log (volkovMGF x z) := by
  rw [volkovCGF_def, ProbabilityTheory.powerSeriesCGF_def, volkovMGF_def]

/-- Explicit closed-form formula
$P(x, z) = \frac{\sqrt{2(2x+1)}}{\sqrt{4x+1}} \bigl(1 + \sqrt{1 - y(x) z}\bigr)^{-1/2}$
for $x > 0$ and $z \in \mathbb{R}$. -/
theorem volkovPGF_eq_closed_form {x : ℝ} (hx : 0 < x) (z : ℝ) :
    volkovPGF x z =
      Real.sqrt (2 * (2 * x + 1)) / Real.sqrt (4 * x + 1) *
        (1 + Real.sqrt (1 - volkovMeanInv x * z)) ^ (-(1 / 2 : ℝ)) := by
  rw [volkovPGF_def, ProbabilityTheory.powerSeriesPGF_def,
    powerSeriesMeanInv_volkovGenFun_eq hx, volkovGenFun_volkovMeanInv_eq hx,
    volkovGenFun_eq_one_div_sqrt (volkovMeanInv x * z),
    Real.sqrt_eq_rpow (1 + Real.sqrt (1 - volkovMeanInv x * z)),
    ← Real.rpow_neg (by positivity), div_div_eq_mul_div, mul_comm, mul_div_right_comm]

/-- Identification of the probability-generating function `TauCeti.Probability.pgf id` of
`volkovMeasure x` with `volkovPGF x z` for $x > 0$ and $|y(x) z| < 1$. -/
theorem pgf_id_volkovMeasure_eq {x z : ℝ} (hx : 0 < x) (hxz : |volkovMeanInv x * z| < 1) :
    TauCeti.Probability.pgf id (volkovMeasure x) z = volkovPGF x z := by
  rw [volkovMeasure_def, ← powerSeriesMeanInv_volkovGenFun_eq hx, volkovPGF_def]
  exact ProbabilityTheory.pgf_id_meanParam_eq hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (enorm_volkovMeanInv_mul_lt_one hx hxz)

/-- Identification of the moment-generating function `ProbabilityTheory.mgf Nat.cast` of
`volkovMeasure x` with `volkovMGF x z` for $x > 0$ and $y(x) e^z < 1$. -/
theorem mgf_natCast_volkovMeasure_eq {x z : ℝ} (hx : 0 < x)
    (hxz : volkovMeanInv x * Real.exp z < 1) :
    ProbabilityTheory.mgf (Nat.cast : ℕ → ℝ) (volkovMeasure x) z = volkovMGF x z := by
  rw [volkovMeasure_def, ← powerSeriesMeanInv_volkovGenFun_eq hx, volkovMGF_def]
  exact ProbabilityTheory.mgf_natCast_meanParam_eq hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)

/-- Identification of the centered moment-generating function of `volkovMeasure x` with
`volkovCentralMGF x z` for $x > 0$ and $y(x) e^z < 1$. -/
theorem mgf_sub_volkovMeasure_eq {x z : ℝ} (hx : 0 < x)
    (hxz : volkovMeanInv x * Real.exp z < 1) :
    ProbabilityTheory.mgf (fun k : ℕ ↦ (k : ℝ) - x) (volkovMeasure x) z =
      volkovCentralMGF x z := by
  rw [volkovMeasure_def, ← powerSeriesMeanInv_volkovGenFun_eq hx, volkovCentralMGF_def]
  exact ProbabilityTheory.mgf_sub_meanParam_eq hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)

/-- Identification of the cumulant-generating function `ProbabilityTheory.cgf Nat.cast` of
`volkovMeasure x` with `volkovCGF x z` for $x > 0$ and $y(x) e^z < 1$. -/
theorem cgf_natCast_volkovMeasure_eq {x z : ℝ} (hx : 0 < x)
    (hxz : volkovMeanInv x * Real.exp z < 1) :
    ProbabilityTheory.cgf (Nat.cast : ℕ → ℝ) (volkovMeasure x) z = volkovCGF x z := by
  rw [volkovMeasure_def, ← powerSeriesMeanInv_volkovGenFun_eq hx, volkovCGF_def]
  exact ProbabilityTheory.cgf_natCast_meanParam_eq hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)

/-! ### Generating-function partial differential equations -/

/-- First-order partial differential equation satisfied by `volkovPGF` for $x > 0$ and
$|y(x) z| < 1$:
$v(x) \frac{\partial P}{\partial x}(x, z) - z \frac{\partial P}{\partial z}(x, z) + x P(x, z) = 0$
and $P(x, 1) = 1$. -/
theorem volkovPGF_pde {x z : ℝ} (hx : 0 < x) (hxz : |volkovMeanInv x * z| < 1) :
    (volkovVarianceFun x * deriv (fun u ↦ volkovPGF u z) x -
      z * deriv (fun ζ ↦ volkovPGF x ζ) z + x * volkovPGF x z = 0) ∧
      volkovPGF x 1 = 1 := by
  have hpde := ProbabilityTheory.powerSeriesPGF_pde hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (enorm_volkovMeanInv_mul_lt_one hx hxz)
  simpa only [volkovPGF_def, powerSeriesVarianceFun_volkovGenFun_eq hx] using hpde

/-- First-order partial differential equation satisfied by `volkovMGF` for $x > 0$ and
$y(x) e^z < 1$:
$v(x) \frac{\partial A}{\partial x}(x, z) - \frac{\partial A}{\partial z}(x, z) + x A(x, z) = 0$
and $A(x, 0) = 1$. -/
theorem volkovMGF_pde {x z : ℝ} (hx : 0 < x) (hxz : volkovMeanInv x * Real.exp z < 1) :
    (volkovVarianceFun x * deriv (fun u ↦ volkovMGF u z) x -
      deriv (fun ζ ↦ volkovMGF x ζ) z + x * volkovMGF x z = 0) ∧
      volkovMGF x 0 = 1 := by
  have hpde := ProbabilityTheory.powerSeriesMGF_pde hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)
  simpa only [volkovMGF_def, powerSeriesVarianceFun_volkovGenFun_eq hx] using hpde

/-- First-order partial differential equation satisfied by `volkovCentralMGF` for $x > 0$ and
$y(x) e^z < 1$:
$v(x) \bigl(\frac{\partial C}{\partial x}(x, z) + z C(x, z)\bigr) -
\frac{\partial C}{\partial z}(x, z) = 0$ and $C(x, 0) = 1$. -/
theorem volkovCentralMGF_pde {x z : ℝ} (hx : 0 < x) (hxz : volkovMeanInv x * Real.exp z < 1) :
    (volkovVarianceFun x *
        (deriv (fun u ↦ volkovCentralMGF u z) x + z * volkovCentralMGF x z) -
      deriv (fun ζ ↦ volkovCentralMGF x ζ) z = 0) ∧
      volkovCentralMGF x 0 = 1 := by
  have hpde := ProbabilityTheory.powerSeriesCentralMGF_pde hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)
  simpa only [volkovCentralMGF_def, powerSeriesVarianceFun_volkovGenFun_eq hx] using hpde

/-- First-order partial differential equation satisfied by `volkovCGF` for $x > 0$ and
$y(x) e^z < 1$:
$v(x) \frac{\partial K}{\partial x}(x, z) - \frac{\partial K}{\partial z}(x, z) + x = 0$
and $K(x, 0) = 0$. -/
theorem volkovCGF_pde {x z : ℝ} (hx : 0 < x) (hxz : volkovMeanInv x * Real.exp z < 1) :
    (volkovVarianceFun x * deriv (fun u ↦ volkovCGF u z) x -
      deriv (fun ζ ↦ volkovCGF x ζ) z + x = 0) ∧
      volkovCGF x 0 = 0 := by
  have hpde := ProbabilityTheory.powerSeriesCGF_pde hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
    (ofReal_volkovMeanInv_mul_exp_lt_one hx hxz)
  simpa only [volkovCGF_def, powerSeriesVarianceFun_volkovGenFun_eq hx] using hpde

/-! ### Differential recurrence relations for moments and cumulants -/

/-- The $m$-th raw moment $\alpha_m(x) = \mathbb{E}_x[\xi^m]$ of `volkovMeasure x`. -/
noncomputable def volkovRawMoment (m : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.moment (Nat.cast : ℕ → ℝ) m (volkovMeasure x)

/-- Definitional unfolding of `volkovRawMoment`. -/
theorem volkovRawMoment_def (m : ℕ) (x : ℝ) :
    volkovRawMoment m x = ProbabilityTheory.moment (Nat.cast : ℕ → ℝ) m (volkovMeasure x) :=
  rfl

/-- The $m$-th central moment $\mu_m(x) = \mathbb{E}_x[(\xi - \mathbb{E}_x[\xi])^m]$ of
`volkovMeasure x`. -/
noncomputable def volkovCentralMoment (m : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) m (volkovMeasure x)

/-- Definitional unfolding of `volkovCentralMoment`. -/
theorem volkovCentralMoment_def (m : ℕ) (x : ℝ) :
    volkovCentralMoment m x =
      ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) m (volkovMeasure x) :=
  rfl

/-- The $m$-th classical cumulant $\chi_m(x)$ of `volkovMeasure x`. -/
noncomputable def volkovCumulant (m : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cumulant (Nat.cast : ℕ → ℝ) m (volkovMeasure x)

/-- Definitional unfolding of `volkovCumulant`. -/
theorem volkovCumulant_def (m : ℕ) (x : ℝ) :
    volkovCumulant m x = ProbabilityTheory.cumulant (Nat.cast : ℕ → ℝ) m (volkovMeasure x) :=
  rfl

/-- Zeroth raw moment $\alpha_0(x) = 1$ (Theorem 1). -/
@[simp]
theorem volkovRawMoment_zero (x : ℝ) : volkovRawMoment 0 x = 1 := by
  rw [volkovRawMoment_def]
  simp

/-- First raw moment $\alpha_1(x) = x$ for $x > 0$ (Theorem 1). -/
theorem volkovRawMoment_one {x : ℝ} (hx : 0 < x) : volkovRawMoment 1 x = x := by
  rw [volkovRawMoment_def, ProbabilityTheory.moment_one, integral_natCast_volkovMeasure hx]

/-- Differential recurrence $\alpha_{m+1}(x) = x \alpha_m(x) + v(x) \alpha_m'(x)$ for raw moments
of `volkovMeasure x` ($x > 0$, $m \in \mathbb{N}$; Theorem 1). -/
theorem volkovRawMoment_succ {x : ℝ} (hx : 0 < x) (m : ℕ) :
    volkovRawMoment (m + 1) x =
      x * volkovRawMoment m x + volkovVarianceFun x * deriv (volkovRawMoment m) x := by
  have hrec := ProbabilityTheory.moment_natCast_meanParam_succ hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx) m
  have hev : (fun u ↦ ProbabilityTheory.moment (Nat.cast : ℕ → ℝ) m
      (ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff
        (ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 u))) =ᶠ[𝓝 x]
      volkovRawMoment m :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun u hu ↦ by
      dsimp only
      rw [volkovRawMoment_def, volkovMeasure_def, powerSeriesMeanInv_volkovGenFun_eq hu]
  rwa [hev.deriv_eq, powerSeriesVarianceFun_volkovGenFun_eq hx,
    powerSeriesMeanInv_volkovGenFun_eq hx, ← volkovMeasure_def,
    ← volkovRawMoment_def m x, ← volkovRawMoment_def (m + 1) x] at hrec

/-- Zeroth central moment $\mu_0(x) = 1$ (Theorem 1). -/
@[simp]
theorem volkovCentralMoment_zero (x : ℝ) : volkovCentralMoment 0 x = 1 := by
  rw [volkovCentralMoment_def]
  simp

/-- First central moment $\mu_1(x) = 0$ (Theorem 1). -/
@[simp]
theorem volkovCentralMoment_one (x : ℝ) : volkovCentralMoment 1 x = 0 := by
  rw [volkovCentralMoment_def, ProbabilityTheory.centralMoment_one]

/-- Repaired differential recurrence $\mu_{m+1}(x) = m v(x) \mu_{m-1}(x) + v(x) \mu_m'(x)$ for
central moments of `volkovMeasure x` ($x > 0$, $m \ge 1$; Theorem 1). -/
theorem volkovCentralMoment_succ {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    volkovCentralMoment (m + 1) x =
      (m : ℝ) * volkovVarianceFun x * volkovCentralMoment (m - 1) x +
        volkovVarianceFun x * deriv (volkovCentralMoment m) x := by
  have hrec := ProbabilityTheory.centralMoment_natCast_meanParam_succ
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg volkovNondegenerate
    (mem_meanDomain_volkovGenFun hx) hm
  have hev : (fun u ↦ ProbabilityTheory.centralMoment (Nat.cast : ℕ → ℝ) m
      (ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff
        (ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 u))) =ᶠ[𝓝 x]
      volkovCentralMoment m :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun u hu ↦ by
      dsimp only
      rw [volkovCentralMoment_def, volkovMeasure_def, powerSeriesMeanInv_volkovGenFun_eq hu]
  rwa [hev.deriv_eq, powerSeriesVarianceFun_volkovGenFun_eq hx,
    powerSeriesMeanInv_volkovGenFun_eq hx, ← volkovMeasure_def,
    ← volkovCentralMoment_def (m - 1) x, ← volkovCentralMoment_def (m + 1) x] at hrec

/-- First cumulant $\chi_1(x) = x$ for $x > 0$ (Theorem 1). -/
theorem volkovCumulant_one {x : ℝ} (hx : 0 < x) : volkovCumulant 1 x = x := by
  have h1 := ProbabilityTheory.cumulant_natCast_meanParam_one hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, ← volkovMeasure_def, ← volkovCumulant_def] at h1

/-- Differential recurrence $\chi_{m+1}(x) = v(x) \chi_m'(x)$ for cumulants of
`volkovMeasure x` ($x > 0$, $m \ge 1$; Theorem 1). -/
theorem volkovCumulant_succ {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    volkovCumulant (m + 1) x = volkovVarianceFun x * deriv (volkovCumulant m) x := by
  have hrec := ProbabilityTheory.cumulant_natCast_meanParam_succ
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg volkovNondegenerate
    (mem_meanDomain_volkovGenFun hx) hm
  have hev : (fun u ↦ ProbabilityTheory.cumulant (Nat.cast : ℕ → ℝ) m
      (ProbabilityTheory.scalarPowerSeriesMeasure volkovCoeff
        (ProbabilityTheory.powerSeriesMeanInv volkovGenFun 1 u))) =ᶠ[𝓝 x]
      volkovCumulant m :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun u hu ↦ by
      dsimp only
      rw [volkovCumulant_def, volkovMeasure_def, powerSeriesMeanInv_volkovGenFun_eq hu]
  rwa [hev.deriv_eq, powerSeriesVarianceFun_volkovGenFun_eq hx,
    powerSeriesMeanInv_volkovGenFun_eq hx, ← volkovMeasure_def,
    ← volkovCumulant_def (m + 1) x] at hrec

/-! ### Explicit low-order evaluations -/

/-- Derivative of the variance function $v(x) = x(2x + 1)(4x + 1)$:
$v'(x) = 24x^2 + 12x + 1$. -/
theorem hasDerivAt_volkovVarianceFun (x : ℝ) :
    HasDerivAt volkovVarianceFun (24 * x ^ 2 + 12 * x + 1) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
  have h3 : HasDerivAt (fun u : ℝ ↦ 4 * u + 1) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const (1 : ℝ)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

/-- Explicit derivative formula $v'(x) = 24x^2 + 12x + 1$ for `volkovVarianceFun`. -/
theorem deriv_volkovVarianceFun_eq (x : ℝ) :
    deriv volkovVarianceFun x = 24 * x ^ 2 + 12 * x + 1 :=
  (hasDerivAt_volkovVarianceFun x).deriv

private lemma deriv_powerSeriesVarianceFun_volkovGenFun_eq {x : ℝ} (hx : 0 < x) :
    deriv (ProbabilityTheory.powerSeriesVarianceFun volkovGenFun 1) x =
      deriv volkovVarianceFun x :=
  Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx)
      fun _ hu ↦ powerSeriesVarianceFun_volkovGenFun_eq hu)

/-- Second raw moment $\alpha_2(x) = x^2 + x(2x + 1)(4x + 1)$ for $x > 0$. -/
theorem volkovRawMoment_two {x : ℝ} (hx : 0 < x) :
    volkovRawMoment 2 x = x ^ 2 + x * (2 * x + 1) * (4 * x + 1) := by
  have h2 := ProbabilityTheory.moment_natCast_meanParam_two hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
  rw [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    ← volkovMeasure_def, ← volkovRawMoment_def, volkovVarianceFun_def] at h2
  exact h2

/-- Third raw moment $\alpha_3(x) = x^3 + 3x^2(2x + 1)(4x + 1) + v(x) v'(x)$ for $x > 0$. -/
theorem volkovRawMoment_three {x : ℝ} (hx : 0 < x) :
    volkovRawMoment 3 x =
      x ^ 3 + 3 * x ^ 2 * (2 * x + 1) * (4 * x + 1) +
        volkovVarianceFun x * deriv volkovVarianceFun x := by
  have h3 := ProbabilityTheory.moment_natCast_meanParam_three hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
  rw [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    deriv_powerSeriesVarianceFun_volkovGenFun_eq hx, ← volkovMeasure_def, ← volkovRawMoment_def,
    volkovVarianceFun_def] at h3
  rw [h3, volkovVarianceFun_def]
  ring

/-- Polynomial form of the third raw moment:
$\alpha_3(x) = x^3 + 3x^2(2x + 1)(4x + 1) + x(2x + 1)(4x + 1)(24x^2 + 12x + 1)$ for $x > 0$. -/
theorem volkovRawMoment_three_poly {x : ℝ} (hx : 0 < x) :
    volkovRawMoment 3 x =
      x ^ 3 + 3 * x ^ 2 * (2 * x + 1) * (4 * x + 1) +
        x * (2 * x + 1) * (4 * x + 1) * (24 * x ^ 2 + 12 * x + 1) := by
  rw [volkovRawMoment_three hx, deriv_volkovVarianceFun_eq x, volkovVarianceFun_def]

/-- Second cumulant $\chi_2(x) = v(x)$ for $x > 0$. -/
theorem volkovCumulant_two {x : ℝ} (hx : 0 < x) :
    volkovCumulant 2 x = volkovVarianceFun x := by
  have h2 := ProbabilityTheory.cumulant_natCast_meanParam_two hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    ← volkovMeasure_def, ← volkovCumulant_def] at h2

/-- Third cumulant $\chi_3(x) = v(x) v'(x)$ for $x > 0$. -/
theorem volkovCumulant_three {x : ℝ} (hx : 0 < x) :
    volkovCumulant 3 x = volkovVarianceFun x * deriv volkovVarianceFun x := by
  have h3 := ProbabilityTheory.cumulant_natCast_meanParam_three hasFPowerSeriesOnBall_volkovGenFun
    volkovCoeff_nonneg volkovNondegenerate (mem_meanDomain_volkovGenFun hx)
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    deriv_powerSeriesVarianceFun_volkovGenFun_eq hx, ← volkovMeasure_def,
    ← volkovCumulant_def] at h3

/-- Second central moment $\mu_2(x) = v(x)$ for $x > 0$. -/
theorem volkovCentralMoment_two {x : ℝ} (hx : 0 < x) :
    volkovCentralMoment 2 x = volkovVarianceFun x := by
  have h2 := ProbabilityTheory.centralMoment_natCast_meanParam_two
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg volkovNondegenerate
    (mem_meanDomain_volkovGenFun hx)
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    ← volkovMeasure_def, ← volkovCentralMoment_def] at h2

/-- Third central moment $\mu_3(x) = v(x) v'(x)$ for $x > 0$. -/
theorem volkovCentralMoment_three {x : ℝ} (hx : 0 < x) :
    volkovCentralMoment 3 x = volkovVarianceFun x * deriv volkovVarianceFun x := by
  have h3 := ProbabilityTheory.centralMoment_natCast_meanParam_three
    hasFPowerSeriesOnBall_volkovGenFun volkovCoeff_nonneg volkovNondegenerate
    (mem_meanDomain_volkovGenFun hx)
  rwa [powerSeriesMeanInv_volkovGenFun_eq hx, powerSeriesVarianceFun_volkovGenFun_eq hx,
    deriv_powerSeriesVarianceFun_volkovGenFun_eq hx, ← volkovMeasure_def,
    ← volkovCentralMoment_def] at h3

/-! ### Intended-domain non-vacuity witness -/

/-- Intended-domain non-vacuity witness at $x = 1$: `volkovMeasure 1` is a probability measure on
$\mathbb{N}$ with zero-mass probability $\sqrt{3} / \sqrt{5}$, mean $\alpha_1(1) = 1$, variance
$v(1) = \chi_2(1) = 15$, second raw moment $\alpha_2(1) = 16$, third cumulant $\chi_3(1) = 555$,
and third raw moment $\alpha_3(1) = 601$. -/
theorem exists_volkovMeasure_nonvacuity_witness :
    MeasureTheory.IsProbabilityMeasure (volkovMeasure 1) ∧
      (volkovMeasure 1).real {0} = Real.sqrt 3 / Real.sqrt 5 ∧
      volkovRawMoment 1 1 = 1 ∧
      volkovVarianceFun 1 = 15 ∧
      volkovRawMoment 2 1 = 16 ∧
      volkovCumulant 2 1 = 15 ∧
      volkovCumulant 3 1 = 555 ∧
      volkovRawMoment 3 1 = 601 := by
  have hprob : MeasureTheory.IsProbabilityMeasure (volkovMeasure 1) :=
    isProbabilityMeasure_volkovMeasure 1
  have h0 : (volkovMeasure 1).real {0} = Real.sqrt 3 / Real.sqrt 5 := by
    rw [volkovMeasure_real_singleton zero_lt_one 0]
    have h3 : (2 * (1 : ℝ) + 1) ^ (((0 : ℕ) : ℝ) + 1 / 2) = Real.sqrt 3 := by
      norm_num [Real.sqrt_eq_rpow]
    have h5 : (4 * (1 : ℝ) + 1) ^ (-2 * ((0 : ℕ) : ℝ) - 1 / 2) = (Real.sqrt 5)⁻¹ := by
      rw [show (-2 * ((0 : ℕ) : ℝ) - 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [h3, h5]
    norm_num [div_eq_mul_inv]
  have hm1 : volkovRawMoment 1 1 = 1 := volkovRawMoment_one zero_lt_one
  have hv : volkovVarianceFun 1 = 15 := by
    rw [volkovVarianceFun_def]
    norm_num
  have hm2 : volkovRawMoment 2 1 = 16 := by
    rw [volkovRawMoment_two zero_lt_one]
    norm_num
  have hk2 : volkovCumulant 2 1 = 15 := by
    rw [volkovCumulant_two zero_lt_one, hv]
  have hk3 : volkovCumulant 3 1 = 555 := by
    rw [volkovCumulant_three zero_lt_one, hv, deriv_volkovVarianceFun_eq]
    norm_num
  have hm3 : volkovRawMoment 3 1 = 601 := by
    rw [volkovRawMoment_three_poly zero_lt_one]
    norm_num
  exact ⟨hprob, h0, hm1, hv, hm2, hk2, hk3, hm3⟩

end Papers.arxiv_2511_00069
