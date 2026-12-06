module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Integrability in a
   Time-Dependent Nonlinear Oscillator", arXiv:2511.13740, https://arxiv.org/abs/2511.13740.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13740.Perturbation

import Papers.arxiv_2511_13740.QuadraticInvariant
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6: Analytical Approximation of the Quadratic Invariant `I(z, p, t)`

Formalization of Section 6 of `arXiv:2511.13740v1` (`ω = 1`, `C₁ = ε`, `C₂ = 0`) under standard
Lean axioms:

1. **Volterra elimination of `α₂''(t)`** (`alpha2_second_deriv_volterra`,
   `alpha2_plus_half_second_deriv_volterra`) and third-order consistency of `pertYOrder3` with the
   Volterra elimination formula (`pertYOrder3_volterra_second_deriv_bound`).
2. **Repaired and printed Section 6 coefficient functions (`A₁`–`A₆`)** (`approxA1`, `approxA2`,
   `approxA31`, `approxA32`, `approxA3`, `approxA4`, `approxA5`, `approxA6`, `approxInvariant`)
   together with exact matches to `harmonicAlpha1`, `pertYOrder3`, and `alpha2Coupling`, and uniform
   `O(ε⁴)` bounds comparing `approxA31`, `approxA3`, `approxA4`, and `approxInvariant` against
   `systemInvariant 1 ε 0 (pertYOrder3 y₀ ε)`.
3. **Asymptotic `O(ε⁴)` conservation** of `approxInvariant` along trajectories of
   `z'' + z + α₂(t)^(-5/2) z² = 0` (`systemInvariant_pertYOrder3_hasDerivAt`,
   `approxInvariant_variation_bound`), plus local trajectory existence for Section 6 initial data
   (`exists_local_approxInvariant_trajectory`).
4. **Counterexamples for the four transcription typos in Section 6**:
   `approxA1_printed_68_counterexample` (wrong sign in Eq. (6.8)),
   `approxA31_printed_611_counterexample` (missing `-(5/48) ε² y₀^(-6) t sin(2t)` in Eq. (6.11)),
   `approxA4_printed_613_counterexample` (wrong sign on the `O(ε)` term in Eq. (6.13)), and
   `approxA6_printed_615_counterexample` (`y₀` vs `y₀^(-3/2)` in Eq. (6.15)).

## Source correspondence

- Source: `paper.tex` (`arXiv:2511.13740v1`), Section 6.
- Eqs. (6.1)–(6.6): `alpha2_second_deriv_volterra`, `alpha2_plus_half_second_deriv_volterra`,
  `pertYOrder3_volterra_second_deriv_bound`.
- Eqs. (6.7)–(6.15): `approxA1`–`approxA6`, `approxInvariant`, `approxA31_error_bound`,
  `approxA4_error_bound`, `approxInvariant_sub_systemInvariant_bound`,
  `approxInvariant_variation_bound`.
- Source discrepancies in Eqs. (6.8), (6.11), (6.13), (6.15): `approxA1_printed_68_counterexample`,
  `approxA31_printed_611_counterexample`, `approxA4_printed_613_counterexample`,
  `approxA6_printed_615_counterexample`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_13740

open MeasureTheory Set

/-! ### 1. Coefficient Functions of the Third-Order Approximate Invariant -/

/-- Repaired linear-in-`z` coefficient `A₁(t) = -α₁'(t) = (1/2) ε sin t` (`ω = 1, C₁ = ε, C₂ = 0`).
The printed Eq. (6.8) writes `-(1/2) ε sin t` with the opposite sign. -/
noncomputable def approxA1 (ε t : ℝ) : ℝ := (1 / 2 : ℝ) * ε * Real.sin t
/-- Defining equality for `approxA1`. -/
theorem approxA1_def : approxA1 = fun ε t ↦ (1 / 2 : ℝ) * ε * Real.sin t := by rfl
@[simp] theorem approxA1_apply (ε t : ℝ) :
    approxA1 ε t = (1 / 2 : ℝ) * ε * Real.sin t := by rfl

/-- Printed `A₁` from Eq. (6.8): `-(1/2) ε sin t`. -/
noncomputable def approxA1Printed (ε t : ℝ) : ℝ := -(1 / 2 : ℝ) * ε * Real.sin t
/-- Defining equality for `approxA1Printed`. -/
theorem approxA1_printed_def :
    approxA1Printed = fun ε t ↦ -(1 / 2 : ℝ) * ε * Real.sin t := by rfl
@[simp] theorem approxA1_printed_apply (ε t : ℝ) :
    approxA1Printed ε t = -(1 / 2 : ℝ) * ε * Real.sin t := by rfl

/-- Linear-in-`p` coefficient `A₂(t) = α₁(t) = (1/2) ε cos t` from Eq. (6.9). -/
noncomputable def approxA2 (ε t : ℝ) : ℝ := (1 / 2 : ℝ) * ε * Real.cos t
/-- Defining equality for `approxA2`. -/
theorem approxA2_def : approxA2 = fun ε t ↦ (1 / 2 : ℝ) * ε * Real.cos t := by rfl
@[simp] theorem approxA2_apply (ε t : ℝ) :
    approxA2 ε t = (1 / 2 : ℝ) * ε * Real.cos t := by rfl

/-- Exponential argument `A₃₂(t) = ε ρ₁(t) + ε² ρ₂(t) + ε³ ρ₃(t)` from Eq. (6.12). -/
noncomputable def approxA32 (y₀ ε t : ℝ) : ℝ :=
  ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t
/-- Defining equality for `approxA32`. -/
theorem approxA32_def : approxA32 = fun y₀ ε t ↦
    ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t := by rfl
@[simp] theorem approxA32_apply (y₀ ε t : ℝ) : approxA32 y₀ ε t =
    ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t := by rfl

/-- Printed `A₃₁(t)` from Eq. (6.11), missing the `O(ε²)` term `-(15/144) ε² y₀^(-6) t sin(2t)`. -/
noncomputable def approxA31Printed (y₀ ε t : ℝ) : ℝ :=
  ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
    531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
    135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
  ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) + 5 * Real.cos t) +
  ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t)
/-- Defining equality for `approxA31Printed`. -/
theorem approxA31_printed_def : approxA31Printed = fun y₀ ε t ↦
    ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
      531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
      135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
    ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) +
      5 * Real.cos t) +
    ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t) := by rfl
@[simp] theorem approxA31_printed_apply (y₀ ε t : ℝ) : approxA31Printed y₀ ε t =
    ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
      531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
      135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
    ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) +
      5 * Real.cos t) +
    ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t) := by rfl

/-- Repaired `A₃₁(t) = (1/2) α₂''(t) + O(ε⁴)` including `-15 t sin(2t)` in the `O(ε²)` bracket. -/
noncomputable def approxA31 (y₀ ε t : ℝ) : ℝ :=
  ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
    531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
    135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
  ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) +
    5 * Real.cos t - 15 * t * Real.sin (2 * t)) +
  ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t)
/-- Defining equality for `approxA31`. -/
theorem approxA31_def : approxA31 = fun y₀ ε t ↦
    ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
      531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
      135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
    ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) +
      5 * Real.cos t - 15 * t * Real.sin (2 * t)) +
    ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t) := by rfl
@[simp] theorem approxA31_apply (y₀ ε t : ℝ) : approxA31 y₀ ε t =
    ε ^ 3 / (6912 * y₀ ^ (19 / 2 : ℝ)) * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) -
      531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
      135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) +
    ε ^ 2 / (144 * y₀ ^ (6 : ℝ)) * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) +
      5 * Real.cos t - 15 * t * Real.sin (2 * t)) +
    ε / (6 * y₀ ^ (5 / 2 : ℝ)) * (2 * Real.sin (2 * t) - Real.sin t) := by rfl

/-- Repaired coefficient `A₃(t) = A₃₁(t) + y₀ exp(A₃₂(t))` of `z²` in Eq. (6.10). -/
noncomputable def approxA3 (y₀ ε t : ℝ) : ℝ :=
  approxA31 y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t)
/-- Defining equality for `approxA3`. -/
theorem approxA3_def :
    approxA3 = fun y₀ ε t ↦ approxA31 y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t) := by rfl
@[simp] theorem approxA3_apply (y₀ ε t : ℝ) :
    approxA3 y₀ ε t = approxA31 y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t) := by rfl

/-- Printed `A₃(t)` using `approxA31Printed`. -/
noncomputable def approxA3Printed (y₀ ε t : ℝ) : ℝ :=
  approxA31Printed y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t)
/-- Defining equality for `approxA3Printed`. -/
theorem approxA3_printed_def : approxA3Printed =
    fun y₀ ε t ↦ approxA31Printed y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t) := by rfl
@[simp] theorem approxA3_printed_apply (y₀ ε t : ℝ) :
    approxA3Printed y₀ ε t = approxA31Printed y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t) := by rfl

/-- Printed `A₄(t)` from Eq. (6.13), with `+ (ε / (3 y₀^(5/2))) (cos t - cos 2t)` at `O(ε)`. -/
noncomputable def approxA4Printed (y₀ ε t : ℝ) : ℝ :=
  -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
    192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
    45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
  ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
    20 * Real.sin t + 30 * t * Real.cos (2 * t)) +
  ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t))
/-- Defining equality for `approxA4Printed`. -/
theorem approxA4_printed_def : approxA4Printed = fun y₀ ε t ↦
    -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
      192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
      45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
    ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
      20 * Real.sin t + 30 * t * Real.cos (2 * t)) +
    ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t)) := by rfl
@[simp] theorem approxA4_printed_apply (y₀ ε t : ℝ) : approxA4Printed y₀ ε t =
    -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
      192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
      45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
    ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
      20 * Real.sin t + 30 * t * Real.cos (2 * t)) +
    ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t)) := by rfl

/-- Repaired `A₄(t) = -α₂'(t) + O(ε⁴)` with `-(ε / (3 y₀^(5/2))) (cos t - cos 2t)` at `O(ε)`. -/
noncomputable def approxA4 (y₀ ε t : ℝ) : ℝ :=
  -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
    192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
    45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
  ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
    20 * Real.sin t + 30 * t * Real.cos (2 * t)) -
  ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t))
/-- Defining equality for `approxA4`. -/
theorem approxA4_def : approxA4 = fun y₀ ε t ↦
    -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
      192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
      45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
    ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
      20 * Real.sin t + 30 * t * Real.cos (2 * t)) -
    ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t)) := by rfl
@[simp] theorem approxA4_apply (y₀ ε t : ℝ) : approxA4 y₀ ε t =
    -(ε ^ 3 / (3456 * y₀ ^ (19 / 2 : ℝ))) * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) +
      192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
      45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) -
    ε ^ 2 / (288 * y₀ ^ (6 : ℝ)) * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) +
      20 * Real.sin t + 30 * t * Real.cos (2 * t)) -
    ε / (3 * y₀ ^ (5 / 2 : ℝ)) * (Real.cos t - Real.cos (2 * t)) := by rfl

/-- Coefficient `A₅(t) = α₂(t) = y₀ exp(A₃₂(t))` of `p²` from Eq. (6.14). -/
noncomputable def approxA5 (y₀ ε t : ℝ) : ℝ := y₀ * Real.exp (approxA32 y₀ ε t)
/-- Defining equality for `approxA5`. -/
theorem approxA5_def : approxA5 = fun y₀ ε t ↦ y₀ * Real.exp (approxA32 y₀ ε t) := by rfl
@[simp] theorem approxA5_apply (y₀ ε t : ℝ) :
    approxA5 y₀ ε t = y₀ * Real.exp (approxA32 y₀ ε t) := by rfl

/-- Printed `A₆(t)` from Eq. (6.15): `(2/3) y₀ exp(-(3/2) A₃₂(t))` (missing `y₀^(-3/2)`). -/
noncomputable def approxA6Printed (y₀ ε t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * y₀ * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t)
/-- Defining equality for `approxA6Printed`. -/
theorem approxA6_printed_def : approxA6Printed =
    fun y₀ ε t ↦ (2 / 3 : ℝ) * y₀ * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t) := by rfl
@[simp] theorem approxA6_printed_apply (y₀ ε t : ℝ) : approxA6Printed y₀ ε t =
    (2 / 3 : ℝ) * y₀ * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t) := by rfl

/-- Repaired `A₆(t) = (2/3) α₂(t)^(-3/2) = (2/3) y₀^(-3/2) exp(-(3/2) A₃₂(t))`. -/
noncomputable def approxA6 (y₀ ε t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * y₀ ^ (-3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t)
/-- Defining equality for `approxA6`. -/
theorem approxA6_def : approxA6 = fun y₀ ε t ↦
    (2 / 3 : ℝ) * y₀ ^ (-3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t) := by rfl
@[simp] theorem approxA6_apply (y₀ ε t : ℝ) : approxA6 y₀ ε t =
    (2 / 3 : ℝ) * y₀ ^ (-3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * approxA32 y₀ ε t) := by rfl

/-- Repaired third-order analytical approximation of the invariant `I(z, p, t)` in Eq. (6.7). -/
noncomputable def approxInvariant (y₀ ε z p t : ℝ) : ℝ :=
  approxA1 ε t * z + approxA2 ε t * p + approxA3 y₀ ε t * z ^ 2 +
    approxA4 y₀ ε t * z * p + approxA5 y₀ ε t * p ^ 2 + approxA6 y₀ ε t * z ^ 3
/-- Defining equality for `approxInvariant`. -/
theorem approxInvariant_def : approxInvariant = fun y₀ ε z p t ↦
    approxA1 ε t * z + approxA2 ε t * p + approxA3 y₀ ε t * z ^ 2 +
      approxA4 y₀ ε t * z * p + approxA5 y₀ ε t * p ^ 2 + approxA6 y₀ ε t * z ^ 3 := by rfl
@[simp] theorem approxInvariant_apply (y₀ ε z p t : ℝ) : approxInvariant y₀ ε z p t =
    approxA1 ε t * z + approxA2 ε t * p + approxA3 y₀ ε t * z ^ 2 +
      approxA4 y₀ ε t * z * p + approxA5 y₀ ε t * p ^ 2 + approxA6 y₀ ε t * z ^ 3 := by rfl

/-! ### 2. Exact Coefficient Identifications and Volterra Elimination (Eqs. (6.6)–(6.15)) -/

/-- Volterra elimination of `α₂''(t)` (Eq. (6.6)): for any `y` solving
`y''' + 4 y' = ε cos τ · y^(-5/2)` with `y(0) = y₀` and `y''(0) = 0`,
`y''(t) = 4(y₀ - y(t)) + ε ∫₀^t y(s)^(-5/2) cos s ds`. -/
theorem alpha2_second_deriv_volterra {ε y₀ : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hsol : IsSimplifiedYSol ε y) (hy₀ : y 0 = y₀) (hy₀'' : deriv (deriv y) 0 = 0) (t : ℝ) :
    deriv (deriv y) t =
      4 * (y₀ - y t) + ε * ∫ s in (0 : ℝ)..t, (y s) ^ (-5 / 2 : ℝ) * Real.cos s := by
  have hv := ((isSimplifiedYSol_iff_volterra ε hy y₀ 0 hy₀ hy₀'').mp hsol t).2
  linarith

/-- Volterra form of the `z²` coefficient `y(t) + (1/2) y''(t)` used to obtain `A₃(t)`. -/
theorem alpha2_plus_half_second_deriv_volterra {ε y₀ : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y)
    (hsol : IsSimplifiedYSol ε y) (hy₀ : y 0 = y₀) (hy₀'' : deriv (deriv y) 0 = 0) (t : ℝ) :
    y t + (1 / 2 : ℝ) * deriv (deriv y) t =
      2 * y₀ - y t + (ε / 2) * ∫ s in (0 : ℝ)..t, (y s) ^ (-5 / 2 : ℝ) * Real.cos s := by
  linarith [alpha2_second_deriv_volterra hy hsol hy₀ hy₀'' t]

/-- Exact match `approxA1 ε t = -α₁'(t)` for `α₁ = harmonicAlpha1 1 ε 0`. -/
theorem approxA1_eq_neg_deriv_harmonicAlpha1 (ε t : ℝ) :
    approxA1 ε t = -deriv (harmonicAlpha1 1 ε 0) t := by
  have hd : HasDerivAt (harmonicAlpha1 1 ε 0) (-(1 / 2 * ε * Real.sin t)) t := by
    rw [harmonicAlpha1_def,
      show (fun t ↦ 1 / 2 * ε * Real.cos (1 * t) + 1 / 2 * 0 * Real.sin (1 * t)) =
        fun t ↦ 1 / 2 * ε * Real.cos t from funext fun s ↦ by simp]
    exact ((Real.hasDerivAt_cos t).const_mul (1 / 2 * ε)).congr_deriv (by ring)
  rw [hd.deriv, approxA1_apply]; ring

/-- Exact match `approxA2 ε t = α₁(t)` for `α₁ = harmonicAlpha1 1 ε 0`. -/
theorem approxA2_eq_harmonicAlpha1 (ε t : ℝ) :
    approxA2 ε t = harmonicAlpha1 1 ε 0 t := by
  simp [approxA2_apply, harmonicAlpha1_apply]

/-- Exact match `approxA5 y₀ ε t = pertYOrder3 y₀ ε t` (Eq. (6.14)). -/
theorem approxA5_eq_pertYOrder3 (y₀ ε t : ℝ) : approxA5 y₀ ε t = pertYOrder3 y₀ ε t := by
  rw [approxA5_apply, pertYOrder3_apply, approxA32_apply]

/-- Exact match `approxA6 y₀ ε t = (2/3) α₂(t) g(t)` for `α₂ = pertYOrder3 y₀ ε` and `y₀ > 0`. -/
theorem approxA6_eq_pertYOrder3 {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) :
    approxA6 y₀ ε t =
      (2 / 3 : ℝ) * pertYOrder3 y₀ ε t * alpha2Coupling (pertYOrder3 y₀ ε) t := by
  simp only [approxA6_apply, alpha2Coupling_apply, pertYOrder3_apply, approxA32_apply]
  rw [Real.mul_rpow hy₀.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hrp1 : y₀ * (y₀ ^ (-5 / 2 : ℝ)) = y₀ ^ (-3 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one y₀]
    rw [← Real.rpow_add hy₀]; norm_num
  have hrp2 : Real.exp (ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t) *
      Real.exp ((ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t) *
        (-5 / 2 : ℝ)) =
      Real.exp (-(3 / 2 : ℝ) * (ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t +
        ε ^ 3 * pertRho3 y₀ t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 / 3 : ℝ) * y₀ ^ (-3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) *
          (ε * pertRho1 y₀ t + ε ^ 2 * pertRho2 y₀ t + ε ^ 3 * pertRho3 y₀ t))
      = (2 / 3 : ℝ) * (y₀ * y₀ ^ (-5 / 2 : ℝ)) * (Real.exp _ * Real.exp _) := by rw [hrp1, hrp2]
    _ = _ := by ring

/-! ### 3. Private Trig/Polynomial Identities and Uniform `O(ε⁴)` Error Bounds -/

private lemma sin_three (τ : ℝ) : Real.sin (3 * τ) = (4 * Real.cos τ ^ 2 - 1) * Real.sin τ := by
  rw [show 3 * τ = 2 * τ + τ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
private lemma cos_three (τ : ℝ) : Real.cos (3 * τ) = 4 * Real.cos τ ^ 3 - 3 * Real.cos τ := by
  rw [show 3 * τ = 2 * τ + τ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos τ * Real.sin_sq_add_cos_sq τ
private lemma sin_four (τ : ℝ) : Real.sin (4 * τ) =
    (8 * Real.cos τ ^ 3 - 4 * Real.cos τ) * Real.sin τ := by
  rw [show 4 * τ = 2 * (2 * τ) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring
private lemma cos_four (τ : ℝ) : Real.cos (4 * τ) = 8 * Real.cos τ ^ 4 - 8 * Real.cos τ ^ 2 + 1 :=
  by rw [show 4 * τ = 2 * (2 * τ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
private lemma sin_five (τ : ℝ) : Real.sin (5 * τ) =
    (16 * Real.cos τ ^ 4 - 12 * Real.cos τ ^ 2 + 1) * Real.sin τ := by
  rw [show 5 * τ = 4 * τ + τ by ring, Real.sin_add, sin_four, cos_four]; ring
private lemma cos_five (τ : ℝ) : Real.cos (5 * τ) =
    16 * Real.cos τ ^ 5 - 20 * Real.cos τ ^ 3 + 5 * Real.cos τ := by
  rw [show 5 * τ = 4 * τ + τ by ring, Real.cos_add, cos_four, sin_four]
  have hs := Real.sin_sq τ; ring_nf; simp only [hs]; ring
private lemma sin_six (τ : ℝ) : Real.sin (6 * τ) =
    (32 * Real.cos τ ^ 5 - 32 * Real.cos τ ^ 3 + 6 * Real.cos τ) * Real.sin τ := by
  rw [show 6 * τ = 2 * (3 * τ) by ring, Real.sin_two_mul, sin_three, cos_three]; ring
private lemma cos_six (τ : ℝ) : Real.cos (6 * τ) =
    32 * Real.cos τ ^ 6 - 48 * Real.cos τ ^ 4 + 18 * Real.cos τ ^ 2 - 1 := by
  rw [show 6 * τ = 2 * (3 * τ) by ring, Real.cos_two_mul, cos_three]; ring

private lemma hdCmId (c τ : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c τ := by
  simpa using (hasDerivAt_id τ).const_mul c
private lemma hdCos (c a τ : ℝ) :
    HasDerivAt (fun t ↦ c * Real.cos (a * t)) (-c * a * Real.sin (a * τ)) τ :=
  (((Real.hasDerivAt_cos (a * τ)).comp τ (hdCmId a τ)).const_mul c).congr_deriv (by ring)
private lemma hdSin (c a τ : ℝ) :
    HasDerivAt (fun t ↦ c * Real.sin (a * t)) (c * a * Real.cos (a * τ)) τ :=
  (((Real.hasDerivAt_sin (a * τ)).comp τ (hdCmId a τ)).const_mul c).congr_deriv (by ring)
private lemma hdCos1 (c τ : ℝ) : HasDerivAt (fun t ↦ c * Real.cos t) (-c * Real.sin τ) τ :=
  ((Real.hasDerivAt_cos τ).const_mul c).congr_deriv (by ring)
private lemma hdSin1 (c τ : ℝ) : HasDerivAt (fun t ↦ c * Real.sin t) (c * Real.cos τ) τ :=
  ((Real.hasDerivAt_sin τ).const_mul c).congr_deriv (by ring)
private lemma hdTCos1 (c τ : ℝ) :
    HasDerivAt (fun t ↦ c * t * Real.cos t) (c * Real.cos τ - c * τ * Real.sin τ) τ :=
  ((hdCmId c τ).mul (Real.hasDerivAt_cos τ)).congr_deriv (by ring)
private lemma hdTSin1 (c τ : ℝ) :
    HasDerivAt (fun t ↦ c * t * Real.sin t) (c * Real.sin τ + c * τ * Real.cos τ) τ :=
  ((hdCmId c τ).mul (Real.hasDerivAt_sin τ)).congr_deriv (by ring)
private lemma hdTCos (c a τ : ℝ) : HasDerivAt (fun t ↦ c * t * Real.cos (a * t))
    (c * Real.cos (a * τ) - c * a * τ * Real.sin (a * τ)) τ :=
  ((hdCmId c τ).mul ((Real.hasDerivAt_cos (a * τ)).comp τ (hdCmId a τ))).congr_deriv
    (by dsimp [Function.comp]; ring)
private lemma hdTSin (c a τ : ℝ) : HasDerivAt (fun t ↦ c * t * Real.sin (a * t))
    (c * Real.sin (a * τ) + c * a * τ * Real.cos (a * τ)) τ :=
  ((hdCmId c τ).mul ((Real.hasDerivAt_sin (a * τ)).comp τ (hdCmId a τ))).congr_deriv
    (by dsimp [Function.comp]; ring)

private noncomputable def r1B (τ : ℝ) : ℝ := 1 / 3 * Real.sin τ - 1 / 6 * Real.sin (2 * τ)
private noncomputable def r1D1 (τ : ℝ) : ℝ := 1 / 3 * Real.cos τ - 1 / 3 * Real.cos (2 * τ)
private noncomputable def r1D2 (τ : ℝ) : ℝ := -(1 / 3) * Real.sin τ + 2 / 3 * Real.sin (2 * τ)
private noncomputable def r2B (τ : ℝ) : ℝ := -5 / 288 - 1 / 24 * Real.cos τ +
  19 / 288 * Real.cos (2 * τ) - 1 / 72 * Real.cos (3 * τ) + 1 / 144 * Real.cos (4 * τ) +
  5 / 96 * τ * Real.sin (2 * τ)
private noncomputable def r2D1 (τ : ℝ) : ℝ := 1 / 24 * Real.sin τ -
  23 / 288 * Real.sin (2 * τ) + 1 / 24 * Real.sin (3 * τ) - 1 / 36 * Real.sin (4 * τ) +
  5 / 48 * τ * Real.cos (2 * τ)
private noncomputable def r2D2 (τ : ℝ) : ℝ := 1 / 24 * Real.cos τ - 1 / 18 * Real.cos (2 * τ) +
  1 / 8 * Real.cos (3 * τ) - 1 / 9 * Real.cos (4 * τ) - 5 / 24 * τ * Real.sin (2 * τ)
private noncomputable def r3B (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-45 / 4 * τ +
  135 / 4 * τ * Real.cos τ - 45 / 2 * τ * Real.cos (2 * τ) + 45 / 4 * τ * Real.cos (3 * τ) -
  45 / 4 * τ * Real.cos (4 * τ) + 159 / 2 * Real.sin τ - 327 / 4 * Real.sin (2 * τ) +
  73 / 4 * Real.sin (3 * τ) + 69 / 8 * Real.sin (4 * τ) - 9 / 4 * Real.sin (5 * τ) +
  Real.sin (6 * τ))
private noncomputable def r3D1 (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-45 / 4 + 453 / 4 * Real.cos τ -
  186 * Real.cos (2 * τ) + 66 * Real.cos (3 * τ) + 93 / 4 * Real.cos (4 * τ) -
  45 / 4 * Real.cos (5 * τ) + 6 * Real.cos (6 * τ) - 135 / 4 * τ * Real.sin τ +
  45 * τ * Real.sin (2 * τ) - 135 / 4 * τ * Real.sin (3 * τ) + 45 * τ * Real.sin (4 * τ))
private noncomputable def r3D2 (τ : ℝ) : ℝ := (1 / 2592 : ℝ) * (-147 * Real.sin τ +
  417 * Real.sin (2 * τ) - 927 / 4 * Real.sin (3 * τ) - 48 * Real.sin (4 * τ) +
  225 / 4 * Real.sin (5 * τ) - 36 * Real.sin (6 * τ) - 135 / 4 * τ * Real.cos τ +
  90 * τ * Real.cos (2 * τ) - 405 / 4 * τ * Real.cos (3 * τ) + 180 * τ * Real.cos (4 * τ))

private lemma hd_r1B (τ : ℝ) : HasDerivAt r1B (r1D1 τ) τ :=
  ((hdSin1 (1 / 3) τ).sub (hdSin (1 / 6) 2 τ)).congr_deriv (by simp only [r1D1]; ring)
private lemma hd_r1D1 (τ : ℝ) : HasDerivAt r1D1 (r1D2 τ) τ :=
  ((hdCos1 (1 / 3) τ).sub (hdCos (1 / 3) 2 τ)).congr_deriv (by simp only [r1D2]; ring)
private lemma hd_r2B (τ : ℝ) : HasDerivAt r2B (r2D1 τ) τ :=
  ((((((hasDerivAt_const τ (-5 / 288)).sub (hdCos1 (1 / 24) τ)).add (hdCos (19 / 288) 2 τ)).sub
    (hdCos (1 / 72) 3 τ)).add (hdCos (1 / 144) 4 τ)).add (hdTSin (5 / 96) 2 τ)).congr_deriv
    (by simp only [r2D1]; ring)
private lemma hd_r2D1 (τ : ℝ) : HasDerivAt r2D1 (r2D2 τ) τ :=
  (((((hdSin1 (1 / 24) τ).sub (hdSin (23 / 288) 2 τ)).add (hdSin (1 / 24) 3 τ)).sub
    (hdSin (1 / 36) 4 τ)).add (hdTCos (5 / 48) 2 τ)).congr_deriv (by simp only [r2D2]; ring)
private lemma hd_r3B (τ : ℝ) : HasDerivAt r3B (r3D1 τ) τ :=
  ((((((((((((hdCmId (-45 / 4) τ).add (hdTCos1 (135 / 4) τ)).sub (hdTCos (45 / 2) 2 τ)).add
    (hdTCos (45 / 4) 3 τ)).sub (hdTCos (45 / 4) 4 τ)).add (hdSin1 (159 / 2) τ)).sub
    (hdSin (327 / 4) 2 τ)).add (hdSin (73 / 4) 3 τ)).add (hdSin (69 / 8) 4 τ)).sub
    (hdSin (9 / 4) 5 τ)).add ((Real.hasDerivAt_sin (6 * τ)).comp τ (hdCmId 6 τ))).const_mul
    (1 / 2592)).congr_deriv (by simp only [r3D1]; ring)
private lemma hd_r3D1 (τ : ℝ) : HasDerivAt r3D1 (r3D2 τ) τ :=
  ((((((((((((hasDerivAt_const τ (-45 / 4)).add (hdCos1 (453 / 4) τ)).sub (hdCos 186 2 τ)).add
    (hdCos 66 3 τ)).add (hdCos (93 / 4) 4 τ)).sub (hdCos (45 / 4) 5 τ)).add (hdCos 6 6 τ)).sub
    (hdTSin1 (135 / 4) τ)).add (hdTSin 45 2 τ)).sub (hdTSin (135 / 4) 3 τ)).add (hdTSin 45 4
    τ)).const_mul (1 / 2592)).congr_deriv (by simp only [r3D2]; ring)

private noncomputable def a31_1B (t : ℝ) : ℝ := 1 / 6 * (2 * Real.sin (2 * t) - Real.sin t)
private noncomputable def a31_2B (t : ℝ) : ℝ := 1 / 144 * (-9 * Real.cos (3 * t) +
  4 * Real.cos (2 * t) + 5 * Real.cos t - 15 * t * Real.sin (2 * t))
private noncomputable def a31_3B (t : ℝ) : ℝ := 1 / 6912 * (-25 * Real.sin (5 * t) +
  120 * Real.sin (4 * t) - 531 * Real.sin (3 * t) + 644 * Real.sin (2 * t) - 230 * Real.sin t +
  135 * t * Real.cos (3 * t) + 120 * t * Real.cos (2 * t) - 75 * t * Real.cos t)
private noncomputable def a4_1B (t : ℝ) : ℝ := -(1 / 3) * (Real.cos t - Real.cos (2 * t))
private noncomputable def a4_2B (t : ℝ) : ℝ := -(1 / 288) * (-12 * Real.sin (3 * t) -
  7 * Real.sin (2 * t) + 20 * Real.sin t + 30 * t * Real.cos (2 * t))
private noncomputable def a4_3B (t : ℝ) : ℝ := -(1 / 3456) * (5 * Real.cos (5 * t) -
  30 * Real.cos (4 * t) + 192 * Real.cos (3 * t) - 292 * Real.cos (2 * t) + 155 * Real.cos t +
  45 * t * Real.sin (3 * t) + 60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30)

private lemma a31_1B_eq (t : ℝ) : a31_1B t = 1 / 2 * r1D2 t := by
  simp only [a31_1B, r1D2]; ring
private lemma a31_2B_eq (t : ℝ) :
    a31_2B t = 1 / 2 * (r2D2 t + r1D1 t ^ 2 + r1B t * r1D2 t) := by
  simp only [a31_2B, r2D2, r1D1, r1D2, r1B, Real.sin_two_mul, Real.cos_two_mul, cos_three, cos_four]
  have hs2 := Real.sin_sq t
  ring_nf; simp only [hs2]; ring
private lemma a31_3B_eq (t : ℝ) :
    a31_3B t = 1 / 2 * (r3D2 t + 2 * r1D1 t * r2D1 t + r1B t * (r2D2 t + r1D1 t ^ 2) +
      (r2B t + 1 / 2 * r1B t ^ 2) * r1D2 t) := by
  simp only [a31_3B, r3D2, r2D2, r2D1, r2B, r1D2, r1D1, r1B, Real.sin_two_mul, Real.cos_two_mul,
    sin_three, cos_three, sin_four, cos_four, sin_five, sin_six]
  have hs2 := Real.sin_sq t
  have hs3 : Real.sin t ^ 3 = (1 - Real.cos t ^ 2) * Real.sin t := by rw [pow_succ, hs2]
  ring_nf; simp only [hs2, hs3]; ring

private lemma a4_1B_eq (t : ℝ) : a4_1B t = -r1D1 t := by simp only [a4_1B, r1D1]; ring
private lemma a4_2B_eq (t : ℝ) : a4_2B t = -(r2D1 t + r1B t * r1D1 t) := by
  simp only [a4_2B, r2D1, r1B, r1D1, Real.sin_two_mul, Real.cos_two_mul, sin_three, sin_four]
  ring_nf
private lemma a4_3B_eq (t : ℝ) :
    a4_3B t = -(r3D1 t + r1B t * r2D1 t + r2B t * r1D1 t + 1 / 2 * r1B t ^ 2 * r1D1 t) := by
  simp only [a4_3B, r3D1, r2D1, r2B, r1D1, r1B, Real.sin_two_mul, Real.cos_two_mul,
    sin_three, cos_three, sin_four, cos_four, cos_five, cos_six]
  have hs2 := Real.sin_sq t
  ring_nf; simp only [hs2]; ring

private lemma rpow_m52_mul {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ * y₀ ^ (-7 / 2 : ℝ) = y₀ ^ (-5 / 2 : ℝ) := by
  conv_lhs => arg 1; rw [← Real.rpow_one y₀]
  rw [← Real.rpow_add hy₀]; norm_num
private lemma rpow_m6_mul {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ * (y₀ ^ (-7 / 2 : ℝ)) ^ 2 = y₀ ^ (-6 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy₀.le]
  conv_lhs => arg 1; rw [← Real.rpow_one y₀]
  rw [← Real.rpow_add hy₀]; norm_num
private lemma rpow_m192_mul {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ * (y₀ ^ (-7 / 2 : ℝ)) ^ 3 = y₀ ^ (-19 / 2 : ℝ) := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy₀.le]
  conv_lhs => arg 1; rw [← Real.rpow_one y₀]
  rw [← Real.rpow_add hy₀]; norm_num
private lemma approxA31_one_eq (ε t : ℝ) :
    approxA31 1 ε t = ε * a31_1B t + ε ^ 2 * a31_2B t + ε ^ 3 * a31_3B t := by
  simp only [approxA31_apply, a31_1B, a31_2B, a31_3B, Real.one_rpow, mul_one]; ring
private lemma approxA4_one_eq (ε t : ℝ) :
    approxA4 1 ε t = ε * a4_1B t + ε ^ 2 * a4_2B t + ε ^ 3 * a4_3B t := by
  simp only [approxA4_apply, a4_1B, a4_2B, a4_3B, Real.one_rpow, mul_one]; ring

private lemma approxA31_scaling {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) :
    approxA31 y₀ ε t = y₀ * approxA31 1 (effectiveEpsilon ε y₀) t := by
  rw [approxA31_one_eq, effectiveEpsilon_apply, approxA31_apply]
  have h1 := rpow_m52_mul hy₀; have h2 := rpow_m6_mul hy₀; have h3 := rpow_m192_mul hy₀
  rw [show y₀ ^ (-5 / 2 : ℝ) = (y₀ ^ (5 / 2 : ℝ))⁻¹ by
    rw [show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, Real.rpow_neg hy₀.le]] at h1
  rw [show y₀ ^ (-6 : ℝ) = (y₀ ^ (6 : ℝ))⁻¹ by
    rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg hy₀.le]] at h2
  rw [show y₀ ^ (-19 / 2 : ℝ) = (y₀ ^ (19 / 2 : ℝ))⁻¹ by
    rw [show (-19 / 2 : ℝ) = -(19 / 2) by norm_num, Real.rpow_neg hy₀.le]] at h3
  simp only [a31_1B, a31_2B, a31_3B, div_eq_mul_inv, mul_inv] at h1 h2 h3 ⊢
  linear_combination -(1 / 6 * (2 * Real.sin (2 * t) - Real.sin t) * ε) * h1 -
    (1 / 144 * (-9 * Real.cos (3 * t) + 4 * Real.cos (2 * t) + 5 * Real.cos t -
      15 * t * Real.sin (2 * t)) * ε ^ 2) * h2 -
    (1 / 6912 * (-25 * Real.sin (5 * t) + 120 * Real.sin (4 * t) - 531 * Real.sin (3 * t) +
      644 * Real.sin (2 * t) - 230 * Real.sin t + 135 * t * Real.cos (3 * t) +
      120 * t * Real.cos (2 * t) - 75 * t * Real.cos t) * ε ^ 3) * h3

private lemma approxA4_scaling {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) :
    approxA4 y₀ ε t = y₀ * approxA4 1 (effectiveEpsilon ε y₀) t := by
  rw [approxA4_one_eq, effectiveEpsilon_apply, approxA4_apply]
  have h1 := rpow_m52_mul hy₀; have h2 := rpow_m6_mul hy₀; have h3 := rpow_m192_mul hy₀
  rw [show y₀ ^ (-5 / 2 : ℝ) = (y₀ ^ (5 / 2 : ℝ))⁻¹ by
    rw [show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, Real.rpow_neg hy₀.le]] at h1
  rw [show y₀ ^ (-6 : ℝ) = (y₀ ^ (6 : ℝ))⁻¹ by
    rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg hy₀.le]] at h2
  rw [show y₀ ^ (-19 / 2 : ℝ) = (y₀ ^ (19 / 2 : ℝ))⁻¹ by
    rw [show (-19 / 2 : ℝ) = -(19 / 2) by norm_num, Real.rpow_neg hy₀.le]] at h3
  simp only [a4_1B, a4_2B, a4_3B, div_eq_mul_inv, mul_inv] at h1 h2 h3 ⊢
  linear_combination (1 / 3 * (Real.cos t - Real.cos (2 * t)) * ε) * h1 +
    (1 / 288 * (-12 * Real.sin (3 * t) - 7 * Real.sin (2 * t) + 20 * Real.sin t +
      30 * t * Real.cos (2 * t)) * ε ^ 2) * h2 +
    (1 / 3456 * (5 * Real.cos (5 * t) - 30 * Real.cos (4 * t) + 192 * Real.cos (3 * t) -
      292 * Real.cos (2 * t) + 155 * Real.cos t + 45 * t * Real.sin (3 * t) +
      60 * t * Real.sin (2 * t) - 75 * t * Real.sin t - 30) * ε ^ 3) * h3

private lemma compact_box_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ∃ B ≥ (0 : ℝ), ∀ ε : ℝ, |ε| ≤ M → ∀ t ∈ Icc (-T) T, |f ε t| ≤ B := by
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨neg_nonpos.mpr hM, hM⟩, ⟨neg_nonpos.mpr hT, hT⟩⟩ hf.abs.continuousOn
  exact ⟨|f p.1 p.2|, abs_nonneg _, fun ε hε t ht ↦
    hp (show (ε, t) ∈ Icc (-M) M ×ˢ Icc (-T) T from ⟨abs_le.mp hε, ht⟩)⟩

private lemma abs_exp_sub_quad_le {M x : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ max 1 (Real.exp M + 1 + M + M ^ 2 / 2) * |x| ^ 3 := by
  by_cases h1 : |x| ≤ 1
  · have hb := Real.exp_bound h1 (n := 3) (by decide)
    rw [show ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial]] at hb
    refine (hb.trans (mul_le_mul_of_nonneg_left (by norm_num : ((3 : ℕ).succ : ℝ) /
      ((3 : ℕ).factorial * 3 : ℝ) ≤ 1) (pow_nonneg (abs_nonneg x) 3))).trans ?_
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left 1 _) (pow_nonneg (abs_nonneg x) 3)
  · push Not at h1; have hM : 0 ≤ M := (abs_nonneg x).trans hx
    have hexp := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
    have h1x : |1 + x + x ^ 2 / 2| ≤ 1 + M + M ^ 2 / 2 := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le 1 x).trans (by rw [abs_one]; linarith))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]; gcongr))
    have hsub := abs_sub (Real.exp x) (1 + x + x ^ 2 / 2); rw [abs_of_pos (Real.exp_pos x)] at hsub
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1.le)).trans' (by linarith)
      |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma pertYOrder3_one_deriv12 (ε t : ℝ) :
    let δ := ε * r1B t + ε ^ 2 * r2B t + ε ^ 3 * r3B t
    let δ₁ := ε * r1D1 t + ε ^ 2 * r2D1 t + ε ^ 3 * r3D1 t
    let δ₂ := ε * r1D2 t + ε ^ 2 * r2D2 t + ε ^ 3 * r3D2 t
    deriv (pertYOrder3 1 ε) t = Real.exp δ * δ₁ ∧
      deriv (deriv (pertYOrder3 1 ε)) t = Real.exp δ * (δ₂ + δ₁ ^ 2) := by
  let δfn s := ε * r1B s + ε ^ 2 * r2B s + ε ^ 3 * r3B s
  let f1 s := ε * r1D1 s + ε ^ 2 * r2D1 s + ε ^ 3 * r3D1 s
  let f2 s := ε * r1D2 s + ε ^ 2 * r2D2 s + ε ^ 3 * r3D2 s
  have hδfn s : HasDerivAt δfn (f1 s) s :=
    (((hd_r1B s).const_mul ε).add ((hd_r2B s).const_mul (ε ^ 2))).add
      ((hd_r3B s).const_mul (ε ^ 3))
  have hf1 s : HasDerivAt f1 (f2 s) s :=
    (((hd_r1D1 s).const_mul ε).add ((hd_r2D1 s).const_mul (ε ^ 2))).add
      ((hd_r3D1 s).const_mul (ε ^ 3))
  have hd1 s : HasDerivAt (pertYOrder3 1 ε) (Real.exp (δfn s) * f1 s) s := by
    rw [show pertYOrder3 1 ε = fun u ↦ Real.exp (δfn u) by
      ext u; simp [pertYOrder3_apply, pertRho1_apply, pertRho2_apply, pertRho3_apply,
        δfn, r1B, r2B, r3B]]
    exact ((Real.hasDerivAt_exp _).comp s (hδfn s)).congr_deriv (by dsimp [δfn, f1])
  have hd2 s : HasDerivAt (deriv (pertYOrder3 1 ε))
      (Real.exp (δfn s) * (f2 s + f1 s ^ 2)) s := by
    rw [show deriv (pertYOrder3 1 ε) = fun u ↦ Real.exp (δfn u) * f1 u from
      funext fun u ↦ (hd1 u).deriv]
    exact (((Real.hasDerivAt_exp _).comp s (hδfn s)).mul (hf1 s)).congr_deriv
      (by dsimp [Function.comp, δfn, f1, f2]; ring)
  exact ⟨(hd1 t).deriv, (hd2 t).deriv⟩

private lemma deriv2_pertYOrder3_zero {y₀ : ℝ} (hy₀ : 0 < y₀) (ε : ℝ) :
    deriv (deriv (pertYOrder3 y₀ ε)) 0 = 0 := by
  rw [show pertYOrder3 y₀ ε = fun t ↦ y₀ * pertYOrder3 1 (effectiveEpsilon ε y₀) t from
    funext (pertYOrder3_scaling hy₀ ε)]
  have hd1 : deriv (fun t ↦ y₀ * pertYOrder3 1 (effectiveEpsilon ε y₀) t) =
      fun t ↦ y₀ * deriv (pertYOrder3 1 (effectiveEpsilon ε y₀)) t :=
    funext fun _ ↦ deriv_const_mul_field y₀
  rw [hd1, deriv_const_mul_field y₀]
  have h12 := (pertYOrder3_one_deriv12 (effectiveEpsilon ε y₀) 0).2
  have hr1d : r1D1 0 = 0 := by simp [r1D1]
  have hr2d : r2D1 0 = 0 := by simp [r2D1]
  have hr3d : r3D1 0 = 0 := by simp [r3D1]; norm_num
  have hr1dd : r1D2 0 = 0 := by simp [r1D2]
  have hr2dd : r2D2 0 = 0 := by simp [r2D2]; norm_num
  have hr3dd : r3D2 0 = 0 := by simp [r3D2]
  simp only [hr1d, hr2d, hr3d, hr1dd, hr2dd, hr3dd, mul_zero, add_zero] at h12
  rw [h12]; norm_num

private lemma deriv_cmul_at {y₀ : ℝ} (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ y₀ * f s) t = y₀ * deriv f t := deriv_const_mul_field y₀

private lemma deriv2_cmul_at {y₀ : ℝ} (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ y₀ * f s)) t = y₀ * deriv (deriv f) t := by
  have hd : deriv (fun s ↦ y₀ * f s) = fun s ↦ y₀ * deriv f s :=
    funext fun _ ↦ deriv_const_mul_field y₀
  rw [hd, deriv_const_mul_field y₀]

/-- Uniform `O(ε⁴)` accuracy of `approxA4` as an approximation to `-α₂'(t)`
(`α₂ = pertYOrder3 y₀ ε`) on any compact interval `[-T, T]` (`y₀ > 0`, `|ε| ≤ 1`). -/
theorem approxA4_error_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc (-T) T,
      |approxA4 y₀ ε t - (-deriv (pertYOrder3 y₀ ε) t)| ≤ C * |ε| ^ 4 := by
  let M := y₀ ^ (-7 / 2 : ℝ); have hM : 0 < M := Real.rpow_pos_of_pos hy₀ _
  let DF : ℝ → ℝ → ℝ := fun ε t ↦ r1B t + ε * r2B t + ε ^ 2 * r3B t
  let D1F : ℝ → ℝ → ℝ := fun ε t ↦ r1D1 t + ε * r2D1 t + ε ^ 2 * r3D1 t
  obtain ⟨Bδ, hBδ, hbδ⟩ := compact_box_bound hM.le hT (f := DF)
    (by simp only [DF, r1B, r2B, r3B]; fun_prop)
  obtain ⟨B₁, hB₁, hb₁⟩ := compact_box_bound hM.le hT (f := D1F)
    (by simp only [D1F, r1D1, r2D1, r3D1]; fun_prop)
  let P4 : ℝ → ℝ → ℝ := fun ε t ↦
    r1B t * r3D1 t + r2B t * r2D1 t + r3B t * r1D1 t +
      ε * (r2B t * r3D1 t + r3B t * r2D1 t) + ε ^ 2 * (r3B t * r3D1 t) +
      1 / 2 * (r1B t ^ 2 * r2D1 t + 2 * r1B t * r2B t * r1D1 t +
        ε * (r1B t ^ 2 * r3D1 t + 2 * r1B t * r2B t * r2D1 t +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * r1D1 t) +
        ε ^ 2 * (2 * r1B t * r2B t * r3D1 t + (r2B t ^ 2 + 2 * r1B t * r3B t) * r2D1 t +
          2 * r2B t * r3B t * r1D1 t) +
        ε ^ 3 * ((r2B t ^ 2 + 2 * r1B t * r3B t) * r3D1 t + 2 * r2B t * r3B t * r2D1 t +
          r3B t ^ 2 * r1D1 t) +
        ε ^ 4 * (2 * r2B t * r3B t * r3D1 t + r3B t ^ 2 * r2D1 t) +
        ε ^ 5 * (r3B t ^ 2 * r3D1 t))
  obtain ⟨BP, _, hbP⟩ := compact_box_bound hM.le hT (f := P4)
    (by simp only [P4, r1B, r2B, r3B, r1D1, r2D1, r3D1]; fun_prop)
  let D := M * Bδ
  let Kexp := max 1 (Real.exp D + 1 + D + D ^ 2 / 2)
  let C₁ := Kexp * Bδ ^ 3 * B₁ + BP
  refine ⟨y₀ * C₁ * M ^ 4 + 1, by positivity, fun ε hε t ht ↦ ?_⟩
  let ε₁ := effectiveEpsilon ε y₀
  have hεa : |ε₁| = M * |ε| := by
    dsimp [ε₁]; rw [effectiveEpsilon_apply, abs_mul, abs_of_pos hM, mul_comm]
  have hε₁ : |ε₁| ≤ M := by rw [hεa]; simpa using mul_le_mul_of_nonneg_left hε hM.le
  let δ := ε₁ * r1B t + ε₁ ^ 2 * r2B t + ε₁ ^ 3 * r3B t
  let δ₁ := ε₁ * r1D1 t + ε₁ ^ 2 * r2D1 t + ε₁ ^ 3 * r3D1 t
  have hδ : |δ| ≤ Bδ * |ε₁| := by
    rw [show δ = ε₁ * DF ε₁ t by simp [δ, DF]; ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbδ ε₁ hε₁ t ht) (abs_nonneg _)
  have hδM : |δ| ≤ D := hδ.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hε₁ hBδ)
  have hδ₁ : |δ₁| ≤ B₁ * |ε₁| := by
    rw [show δ₁ = ε₁ * D1F ε₁ t by simp [δ₁, D1F]; ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb₁ ε₁ hε₁ t ht) (abs_nonneg _)
  have hexp : |Real.exp δ - (1 + δ + δ ^ 2 / 2)| * |δ₁| ≤ Kexp * Bδ ^ 3 * B₁ * |ε₁| ^ 4 := by
    have hb := (abs_exp_sub_quad_le hδM).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) hδ 3).trans_eq (mul_pow Bδ |ε₁| 3)) (by positivity))
    exact (mul_le_mul hb hδ₁ (abs_nonneg _) (by positivity)).trans_eq (by dsimp [Kexp]; ring)
  have hpoly : |(1 + δ + δ ^ 2 / 2) * δ₁ + approxA4 1 ε₁ t| ≤ BP * |ε₁| ^ 4 := by
    rw [show (1 + δ + δ ^ 2 / 2) * δ₁ + approxA4 1 ε₁ t = ε₁ ^ 4 * P4 ε₁ t by
      rw [approxA4_one_eq]
      linear_combination ε₁ * a4_1B_eq t + ε₁ ^ 2 * a4_2B_eq t + ε₁ ^ 3 * a4_3B_eq t,
      abs_mul, abs_pow, mul_comm BP]
    exact mul_le_mul_of_nonneg_left (hbP ε₁ hε₁ t ht) (by positivity)
  have h1 : |approxA4 1 ε₁ t - (-deriv (pertYOrder3 1 ε₁) t)| ≤ C₁ * |ε₁| ^ 4 := by
    rw [(pertYOrder3_one_deriv12 ε₁ t).1]
    rw [show approxA4 1 ε₁ t - -(Real.exp δ * δ₁) =
        (Real.exp δ - (1 + δ + δ ^ 2 / 2)) * δ₁ + ((1 + δ + δ ^ 2 / 2) * δ₁ + approxA4 1 ε₁ t) by
      dsimp [δ, δ₁]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hexp hpoly).trans_eq (by dsimp [C₁]; ring)
  rw [approxA4_scaling hy₀, show pertYOrder3 y₀ ε = fun s ↦ y₀ * pertYOrder3 1 ε₁ s from
    funext (pertYOrder3_scaling hy₀ ε), deriv_cmul_at,
    show y₀ * approxA4 1 ε₁ t - -(y₀ * deriv (pertYOrder3 1 ε₁) t) =
      y₀ * (approxA4 1 ε₁ t - (-deriv (pertYOrder3 1 ε₁) t)) by ring, abs_mul, abs_of_pos hy₀]
  have hpow : |ε₁| ^ 4 = M ^ 4 * |ε| ^ 4 := by rw [hεa, mul_pow]
  have hbound := mul_le_mul_of_nonneg_left h1 hy₀.le
  rw [hpow] at hbound
  exact hbound.trans (by nlinarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity])

/-- Uniform `O(ε⁴)` accuracy of `approxA31` as an approximation to `(1/2) α₂''(t)` for
`α₂ = pertYOrder3 y₀ ε` on any compact interval `[-T, T]` (`y₀ > 0`, `|ε| ≤ 1`). -/
theorem approxA31_error_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc (-T) T,
      |approxA31 y₀ ε t - (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 y₀ ε)) t| ≤ C * |ε| ^ 4 := by
  let M := y₀ ^ (-7 / 2 : ℝ); have hM : 0 < M := Real.rpow_pos_of_pos hy₀ _
  let DF : ℝ → ℝ → ℝ := fun ε t ↦ r1B t + ε * r2B t + ε ^ 2 * r3B t
  let D1F : ℝ → ℝ → ℝ := fun ε t ↦ r1D1 t + ε * r2D1 t + ε ^ 2 * r3D1 t
  let D2F : ℝ → ℝ → ℝ := fun ε t ↦ r1D2 t + ε * r2D2 t + ε ^ 2 * r3D2 t
  let D2Q : ℝ → ℝ → ℝ := fun ε t ↦ D2F ε t + ε * D1F ε t ^ 2
  let P31 : ℝ → ℝ → ℝ := fun ε t ↦
    -(1 / 2 : ℝ) * (r1B t * (r3D2 t + 2 * r1D1 t * r2D1 t) +
      r2B t * (r2D2 t + r1D1 t ^ 2) + r3B t * r1D2 t +
      ε * (r1B t * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
        r2B t * (r3D2 t + 2 * r1D1 t * r2D1 t) +
        r3B t * (r2D2 t + r1D1 t ^ 2)) +
      ε ^ 2 * (r1B t * (2 * r2D1 t * r3D1 t) +
        r2B t * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
        r3B t * (r3D2 t + 2 * r1D1 t * r2D1 t)) +
      ε ^ 3 * (r1B t * r3D1 t ^ 2 + r2B t * (2 * r2D1 t * r3D1 t) +
        r3B t * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t)) +
      ε ^ 4 * (r2B t * r3D1 t ^ 2 + r3B t * (2 * r2D1 t * r3D1 t)) +
      ε ^ 5 * (r3B t * r3D1 t ^ 2) +
      (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t + ε * (2 * r2D1 t * r3D1 t) + ε ^ 2 * r3D1 t ^ 2) +
      1 / 2 * (r1B t ^ 2 * (r2D2 t + r1D1 t ^ 2) + 2 * r1B t * r2B t * r1D2 t +
        ε * (r1B t ^ 2 * (r3D2 t + 2 * r1D1 t * r2D1 t) +
          2 * r1B t * r2B t * (r2D2 t + r1D1 t ^ 2) +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * r1D2 t) +
        ε ^ 2 * (r1B t ^ 2 * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
          2 * r1B t * r2B t * (r3D2 t + 2 * r1D1 t * r2D1 t) +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * (r2D2 t + r1D1 t ^ 2) +
          2 * r2B t * r3B t * r1D2 t) +
        ε ^ 3 * (r1B t ^ 2 * (2 * r2D1 t * r3D1 t) +
          2 * r1B t * r2B t * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * (r3D2 t + 2 * r1D1 t * r2D1 t) +
          2 * r2B t * r3B t * (r2D2 t + r1D1 t ^ 2) + r3B t ^ 2 * r1D2 t) +
        ε ^ 4 * (r1B t ^ 2 * r3D1 t ^ 2 +
          2 * r1B t * r2B t * (2 * r2D1 t * r3D1 t) +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
          2 * r2B t * r3B t * (r3D2 t + 2 * r1D1 t * r2D1 t) +
          r3B t ^ 2 * (r2D2 t + r1D1 t ^ 2)) +
        ε ^ 5 * (2 * r1B t * r2B t * r3D1 t ^ 2 +
          (r2B t ^ 2 + 2 * r1B t * r3B t) * (2 * r2D1 t * r3D1 t) +
          2 * r2B t * r3B t * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t) +
          r3B t ^ 2 * (r3D2 t + 2 * r1D1 t * r2D1 t)) +
        ε ^ 6 * ((r2B t ^ 2 + 2 * r1B t * r3B t) * r3D1 t ^ 2 +
          2 * r2B t * r3B t * (2 * r2D1 t * r3D1 t) +
          r3B t ^ 2 * (r2D1 t ^ 2 + 2 * r1D1 t * r3D1 t)) +
        ε ^ 7 * (2 * r2B t * r3B t * r3D1 t ^ 2 + r3B t ^ 2 * (2 * r2D1 t * r3D1 t)) +
        ε ^ 8 * (r3B t ^ 2 * r3D1 t ^ 2)))
  obtain ⟨Bδ, hBδ, hbδ⟩ := compact_box_bound hM.le hT (f := DF)
    (by simp only [DF, r1B, r2B, r3B]; fun_prop)
  obtain ⟨B₂, hB₂, hb₂⟩ := compact_box_bound hM.le hT (f := D2Q)
    (by simp only [D2Q, D2F, D1F, r1D1, r2D1, r3D1, r1D2, r2D2, r3D2]; fun_prop)
  obtain ⟨BP, _, hbP⟩ := compact_box_bound hM.le hT (f := P31)
    (by simp only [P31, r1B, r2B, r3B, r1D1, r2D1, r3D1, r1D2, r2D2, r3D2]; fun_prop)
  let D := M * Bδ
  let Kexp := max 1 (Real.exp D + 1 + D + D ^ 2 / 2)
  let C₁ := 1 / 2 * Kexp * Bδ ^ 3 * B₂ + BP
  refine ⟨y₀ * C₁ * M ^ 4 + 1, by positivity, fun ε hε t ht ↦ ?_⟩
  let ε₁ := effectiveEpsilon ε y₀
  have hεa : |ε₁| = M * |ε| := by
    dsimp [ε₁]; rw [effectiveEpsilon_apply, abs_mul, abs_of_pos hM, mul_comm]
  have hε₁ : |ε₁| ≤ M := by rw [hεa]; simpa using mul_le_mul_of_nonneg_left hε hM.le
  let δ := ε₁ * r1B t + ε₁ ^ 2 * r2B t + ε₁ ^ 3 * r3B t
  let δ₁ := ε₁ * r1D1 t + ε₁ ^ 2 * r2D1 t + ε₁ ^ 3 * r3D1 t
  let δ₂ := ε₁ * r1D2 t + ε₁ ^ 2 * r2D2 t + ε₁ ^ 3 * r3D2 t
  have hδ : |δ| ≤ Bδ * |ε₁| := by
    rw [show δ = ε₁ * DF ε₁ t by simp [δ, DF]; ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbδ ε₁ hε₁ t ht) (abs_nonneg _)
  have hδM : |δ| ≤ D := hδ.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hε₁ hBδ)
  have hδ₂ : |δ₂ + δ₁ ^ 2| ≤ B₂ * |ε₁| := by
    rw [show δ₂ + δ₁ ^ 2 = ε₁ * D2Q ε₁ t by simp [δ₂, δ₁, D2Q, D2F, D1F]; ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb₂ ε₁ hε₁ t ht) (abs_nonneg _)
  have hexp : (1 / 2 : ℝ) * |Real.exp δ - (1 + δ + δ ^ 2 / 2)| * |δ₂ + δ₁ ^ 2| ≤
      (1 / 2 : ℝ) * Kexp * Bδ ^ 3 * B₂ * |ε₁| ^ 4 := by
    have hb := (abs_exp_sub_quad_le hδM).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) hδ 3).trans_eq (mul_pow Bδ |ε₁| 3)) (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hδ₂ (abs_nonneg _)
      (by positivity)).trans_eq (by dsimp [Kexp]; ring)
  have hpoly : |approxA31 1 ε₁ t - (1 / 2 : ℝ) * (1 + δ + δ ^ 2 / 2) * (δ₂ + δ₁ ^ 2)| ≤
      BP * |ε₁| ^ 4 := by
    rw [show approxA31 1 ε₁ t - (1 / 2 : ℝ) * (1 + δ + δ ^ 2 / 2) * (δ₂ + δ₁ ^ 2) =
        ε₁ ^ 4 * P31 ε₁ t by
      rw [approxA31_one_eq]
      linear_combination ε₁ * a31_1B_eq t + ε₁ ^ 2 * a31_2B_eq t + ε₁ ^ 3 * a31_3B_eq t,
      abs_mul, abs_pow, mul_comm BP]
    exact mul_le_mul_of_nonneg_left (hbP ε₁ hε₁ t ht) (by positivity)
  have h1 : |approxA31 1 ε₁ t - (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 1 ε₁)) t| ≤
      C₁ * |ε₁| ^ 4 := by
    rw [(pertYOrder3_one_deriv12 ε₁ t).2]
    rw [show approxA31 1 ε₁ t - (1 / 2 : ℝ) * (Real.exp δ * (δ₂ + δ₁ ^ 2)) =
        (-(1 / 2 : ℝ) * ((Real.exp δ - (1 + δ + δ ^ 2 / 2)) * (δ₂ + δ₁ ^ 2))) +
        (approxA31 1 ε₁ t - (1 / 2 : ℝ) * (1 + δ + δ ^ 2 / 2) * (δ₂ + δ₁ ^ 2)) by
      dsimp [δ, δ₁, δ₂]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, ← mul_assoc]
    exact (add_le_add hexp hpoly).trans_eq (by dsimp [C₁]; ring)
  rw [approxA31_scaling hy₀, show pertYOrder3 y₀ ε = fun s ↦ y₀ * pertYOrder3 1 ε₁ s from
    funext (pertYOrder3_scaling hy₀ ε), deriv2_cmul_at,
    show y₀ * approxA31 1 ε₁ t - 1 / 2 * (y₀ * deriv (deriv (pertYOrder3 1 ε₁)) t) =
      y₀ * (approxA31 1 ε₁ t - 1 / 2 * deriv (deriv (pertYOrder3 1 ε₁)) t) by ring,
    abs_mul, abs_of_pos hy₀]
  have hpow : |ε₁| ^ 4 = M ^ 4 * |ε| ^ 4 := by rw [hεa, mul_pow]
  have hbound := mul_le_mul_of_nonneg_left h1 hy₀.le
  rw [hpow] at hbound
  exact hbound.trans (by nlinarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity])

/-- Uniform `O(ε⁴)` accuracy of `approxA3` as an approximation to `α₂(t) + (1/2) α₂''(t)` for
`α₂ = pertYOrder3 y₀ ε` on `[-T, T]`. -/
theorem approxA3_error_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc (-T) T,
      |approxA3 y₀ ε t -
        (pertYOrder3 y₀ ε t + (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 y₀ ε)) t)| ≤ C * |ε| ^ 4 := by
  obtain ⟨C, hC, hb⟩ := approxA31_error_bound hy₀ hT
  refine ⟨C, hC, fun ε hε t ht ↦ ?_⟩
  rw [approxA3_apply, show approxA31 y₀ ε t + y₀ * Real.exp (approxA32 y₀ ε t) -
      (pertYOrder3 y₀ ε t + 1 / 2 * deriv (deriv (pertYOrder3 y₀ ε)) t) =
    approxA31 y₀ ε t - 1 / 2 * deriv (deriv (pertYOrder3 y₀ ε)) t by
    rw [pertYOrder3_apply, approxA32_apply]; ring]
  exact hb ε hε t ht

/-- Uniform `O(ε⁴)` consistency between `(1/2) (pertYOrder3 y₀ ε)''(t)` and the Volterra
elimination formula `(6.6)` on `[-T, T]`. -/
theorem pertYOrder3_volterra_second_deriv_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc (-T) T,
      |(1 / 2 : ℝ) * deriv (deriv (pertYOrder3 y₀ ε)) t - (2 * (y₀ - pertYOrder3 y₀ ε t) +
        (ε / 2) * ∫ s in (0 : ℝ)..t, (pertYOrder3 y₀ ε s) ^ (-5 / 2 : ℝ) * Real.cos s)| ≤
      C * |ε| ^ 4 := by
  obtain ⟨C₀, hC₀, hres⟩ := pertYOrder3_ode_residual_bound hy₀ hT
  refine ⟨(1 / 2 : ℝ) * C₀ * T + 1, by positivity, fun ε hε t ht ↦ ?_⟩
  have hcd := pertYOrder3_contDiff y₀ ε
  let y := pertYOrder3 y₀ ε
  let F s := deriv (deriv y) s + 4 * y s
  have hF s : HasDerivAt F (deriv (deriv (deriv y)) s + 4 * deriv y s) s :=
    (((hcd.deriv' (n := 2)).deriv' (n := 1)).differentiable (by simp) s).hasDerivAt.add
      ((hcd.differentiable (by simp) s).hasDerivAt.const_mul 4)
  have hc : Continuous (fun s ↦ (y s) ^ (-5 / 2 : ℝ) * Real.cos s) :=
    (hcd.continuous.rpow_const fun s ↦ Or.inl (pertYOrder3_pos hy₀ ε s).ne').mul
      Real.continuous_cos
  have hFc : Continuous (fun s ↦ deriv (deriv (deriv y)) s + 4 * deriv y s) :=
    (((hcd.deriv' (n := 2)).deriv' (n := 1)).continuous_deriv (by simp)).add
      (continuous_const.mul (hcd.continuous_deriv (by simp)))
  have hdiff_int : F t - F 0 = ∫ s in (0 : ℝ)..t, (deriv (deriv (deriv y)) s + 4 * deriv y s) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (hFc.intervalIntegrable 0 t)).symm
  have hF0 : F 0 = 4 * y₀ := by
    dsimp only [F, y]
    rw [deriv2_pertYOrder3_zero hy₀ ε, (pertYOrder3_init y₀ ε).1]
    ring
  have hsub_int : (1 / 2 : ℝ) * deriv (deriv y) t - (2 * (y₀ - y t) +
      (ε / 2) * ∫ s in (0 : ℝ)..t, (y s) ^ (-5 / 2 : ℝ) * Real.cos s) =
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
      (deriv (deriv (deriv y)) s + 4 * deriv y s - ε * Real.cos s * (y s) ^ (-5 / 2 : ℝ)) := by
    have hcont_rhs : Continuous (fun s ↦ ε * Real.cos s * (y s) ^ (-5 / 2 : ℝ)) :=
      (continuous_const.mul Real.continuous_cos).mul
        (hcd.continuous.rpow_const fun s ↦ Or.inl (pertYOrder3_pos hy₀ ε s).ne')
    rw [intervalIntegral.integral_sub (hFc.intervalIntegrable 0 t)
      (hcont_rhs.intervalIntegrable 0 t)]
    have hmul_int : ∫ s in (0 : ℝ)..t, ε * Real.cos s * (y s) ^ (-5 / 2 : ℝ) =
        ε * ∫ s in (0 : ℝ)..t, (y s) ^ (-5 / 2 : ℝ) * Real.cos s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext s; ring
    rw [hmul_int, ← hdiff_int, hF0]
    dsimp [F]; ring
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (-T) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hT⟩ ht)
  have hbd_int : |∫ s in (0 : ℝ)..t,
      (deriv (deriv (deriv y)) s + 4 * deriv y s - ε * Real.cos s * (y s) ^ (-5 / 2 : ℝ))| ≤
      (C₀ * |ε| ^ 4) * |t - 0| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ deriv (deriv (deriv y)) s + 4 * deriv y s -
        ε * Real.cos s * (y s) ^ (-5 / 2 : ℝ))
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hres ε hε s (hsub hs))
  have ht_le : |t - 0| ≤ T := by rw [sub_zero, abs_le]; exact ht
  rw [hsub_int, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ s in (0 : ℝ)..t, _|
      ≤ (1 / 2 : ℝ) * ((C₀ * |ε| ^ 4) * |t - 0|) := mul_le_mul_of_nonneg_left hbd_int (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((C₀ * |ε| ^ 4) * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_le (by positivity)) (by norm_num)
    _ ≤ ((1 / 2 : ℝ) * C₀ * T + 1) * |ε| ^ 4 := by
        nlinarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity]

/-- Uniform `O(ε⁴)` agreement between `approxInvariant` and
`systemInvariant 1 ε 0 (pertYOrder3 y₀ ε)` on any bounded box `|z|, |p| ≤ R`, `t ∈ [-T, T]`. -/
theorem approxInvariant_sub_systemInvariant_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ z p : ℝ, |z| ≤ R → |p| ≤ R → ∀ t ∈ Icc (-T) T,
      |approxInvariant y₀ ε z p t -
        systemInvariant 1 ε 0 (pertYOrder3 y₀ ε) z p t| ≤ C * |ε| ^ 4 := by
  obtain ⟨C₃, hC₃, hA3⟩ := approxA3_error_bound hy₀ hT
  obtain ⟨C₄, hC₄, hA4⟩ := approxA4_error_bound hy₀ hT
  refine ⟨(C₃ + C₄) * R ^ 2 + 1, by positivity, fun ε hε z p hz hp t ht ↦ ?_⟩
  have hdiff : approxInvariant y₀ ε z p t - systemInvariant 1 ε 0 (pertYOrder3 y₀ ε) z p t =
      (approxA3 y₀ ε t -
        (pertYOrder3 y₀ ε t + (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 y₀ ε)) t)) * z ^ 2 +
      (approxA4 y₀ ε t - (-deriv (pertYOrder3 y₀ ε) t)) * z * p := by
    rw [approxInvariant_apply, systemInvariant_apply, quadraticInvariant_apply,
      approxA1_eq_neg_deriv_harmonicAlpha1, approxA2_eq_harmonicAlpha1, approxA5_eq_pertYOrder3,
      approxA6_eq_pertYOrder3 hy₀]
    ring
  rw [hdiff]
  have hz2 : |z ^ 2| ≤ R ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hzp : |z * p| ≤ R ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hz hp (abs_nonneg _) hR).trans_eq (sq R).symm
  have ht1 : |(approxA3 y₀ ε t -
      (pertYOrder3 y₀ ε t + 1 / 2 * deriv (deriv (pertYOrder3 y₀ ε)) t)) * z ^ 2| ≤
      C₃ * R ^ 2 * |ε| ^ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (hA3 ε hε t ht) hz2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |(approxA4 y₀ ε t - (-deriv (pertYOrder3 y₀ ε) t)) * z * p| ≤
      C₄ * R ^ 2 * |ε| ^ 4 := by
    rw [mul_assoc, abs_mul]
    exact (mul_le_mul (hA4 ε hε t ht) hzp (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
    (by nlinarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity])

/-! ### 4. Asymptotic `O(ε⁴)` Conservation and Local Section 6 Trajectory Witness -/

/-- Exact derivative of `systemInvariant 1 ε 0 (pertYOrder3 y₀ ε)` along any solution `z` of
`z'' + z + pertYOrder3(t)^(-5/2) z² = 0`, proportional to the `O(ε⁴)` ODE residual of
`pertYOrder3`. -/
theorem systemInvariant_pertYOrder3_hasDerivAt {U : Set ℝ} {y₀ : ℝ} (hy₀ : 0 < y₀) (ε : ℝ)
    {z : ℝ → ℝ} (hz : IsNonlinearOscillatorSolOn U 1 (alpha2Coupling (pertYOrder3 y₀ ε)) z)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ systemInvariant 1 ε 0 (pertYOrder3 y₀ ε) (z s) (deriv z s) s)
      ((1 / 2 : ℝ) * (deriv (deriv (deriv (pertYOrder3 y₀ ε))) t +
        4 * deriv (pertYOrder3 y₀ ε) t -
        ε * Real.cos t * (pertYOrder3 y₀ ε t) ^ (-5 / 2 : ℝ)) * z t ^ 2) t := by
  let α₁ := harmonicAlpha1 1 ε 0
  let α₂ := pertYOrder3 y₀ ε
  let g := alpha2Coupling α₂
  have hα₁_cd : ContDiffAt ℝ 2 α₁ t := by
    dsimp only [α₁]; rw [harmonicAlpha1_def]
    exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)))).contDiffAt
  have hα₂_cd : ContDiffAt ℝ 3 α₂ t := (pertYOrder3_contDiff y₀ ε).contDiffAt
  have hα₂_pos : 0 < α₂ t := pertYOrder3_pos hy₀ ε t
  have hdg : HasDerivAt g (-5 / 2 * (α₂ t) ^ (-7 / 2 : ℝ) * deriv α₂ t) t := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := (-5 / 2 : ℝ)) (Or.inl hα₂_pos.ne')).comp t
      ((hα₂_cd.differentiableAt (by simp)).hasDerivAt)
    simpa only [Function.comp_def, g, alpha2Coupling_def,
      show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num] using hcomp
  have hα₁_eq : deriv (deriv α₁) t + 1 ^ 2 * α₁ t = 0 := by
    have hd1 : deriv α₁ = fun s ↦ -(1 / 2 * ε * Real.sin s) := funext fun s ↦ by
      dsimp only [α₁]; linarith [approxA1_eq_neg_deriv_harmonicAlpha1 ε s, approxA1_apply ε s]
    have hd2 : deriv (deriv α₁) t = -(1 / 2 * ε * Real.cos t) := by
      rw [hd1]
      exact (((Real.hasDerivAt_sin t).const_mul (1 / 2 * ε)).neg).deriv
    rw [hd2]; simp only [α₁, harmonicAlpha1_apply, one_mul]; ring
  have hg_eq : 5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by
    rw [hdg.deriv, show g t = (α₂ t) ^ (-5 / 2 : ℝ) from alpha2Coupling_apply α₂ t]
    have hpow : α₂ t * (α₂ t) ^ (-7 / 2 : ℝ) = (α₂ t) ^ (-5 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (α₂ t)]
      rw [← Real.rpow_add hα₂_pos]; norm_num
    linear_combination -5 * deriv α₂ t * hpow
  have hq := hasDerivAt_quadraticAnsatz (differentiableAt_const 0) hα₁_cd hα₂_cd
    hdg.differentiableAt hz ht
  rw [show (fun s ↦ quadraticAnsatz (ansatzCoeffA0 1 (fun _ ↦ 0) α₁ α₂ g)
        (ansatzCoeffA1 α₁ α₂) (ansatzCoeffA2 α₂) (z s) (deriv z s) s) =
      fun s ↦ systemInvariant 1 ε 0 α₂ (z s) (deriv z s) s from funext fun s ↦ by
    simp only [systemInvariant_apply, quadraticInvariant_apply, quadraticAnsatz_apply,
      ansatzCoeffA0_apply, ansatzCoeffA1_apply, ansatzCoeffA2_apply]; ring] at hq
  refine hq.congr_deriv ?_
  rw [hα₁_eq, hg_eq, deriv_const t 0]
  have hcoup : 2 * α₁ t * g t = ε * Real.cos t * (α₂ t) ^ (-5 / 2 : ℝ) := by
    simp only [α₁, g, harmonicAlpha1_apply, alpha2Coupling_apply, one_mul]
    ring
  rw [hcoup]; ring

/-- Asymptotic `O(ε⁴)` conservation of the repaired third-order invariant `approxInvariant`
along trajectories of `z'' + z + pertYOrder3(t)^(-5/2) z² = 0` on `[-T, T]`. -/
theorem approxInvariant_variation_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ U : Set ℝ, Icc (-T) T ⊆ U → ∀ z : ℝ → ℝ,
      IsNonlinearOscillatorSolOn U 1 (alpha2Coupling (pertYOrder3 y₀ ε)) z →
      (∀ t ∈ Icc (-T) T, |z t| ≤ R ∧ |deriv z t| ≤ R) →
      ∀ t₁ ∈ Icc (-T) T, ∀ t₂ ∈ Icc (-T) T,
        |approxInvariant y₀ ε (z t₁) (deriv z t₁) t₁ -
          approxInvariant y₀ ε (z t₂) (deriv z t₂) t₂| ≤ C * |ε| ^ 4 := by
  obtain ⟨C_box, _, hbox⟩ := approxInvariant_sub_systemInvariant_bound hy₀ hT hR
  obtain ⟨C_res, _, hres⟩ := pertYOrder3_ode_residual_bound hy₀ hT
  refine ⟨2 * C_box + C_res * R ^ 2 * T + 1, by positivity,
    fun ε hε U hU z hz hbd t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  let I_ex s := systemInvariant 1 ε 0 (pertYOrder3 y₀ ε) (z s) (deriv z s) s
  have hder s (hs : s ∈ Icc (-T) T) :
      HasDerivAt I_ex ((1 / 2 : ℝ) * (deriv (deriv (deriv (pertYOrder3 y₀ ε))) s +
        4 * deriv (pertYOrder3 y₀ ε) s -
        ε * Real.cos s * (pertYOrder3 y₀ ε s) ^ (-5 / 2 : ℝ)) * z s ^ 2) s :=
    systemInvariant_pertYOrder3_hasDerivAt hy₀ ε hz (hU hs)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := I_ex)
    (C := (1 / 2 : ℝ) * (C_res * |ε| ^ 4) * R ^ 2)
    (fun s hs ↦ (hder s hs).differentiableAt)
    (fun s hs ↦ by
      rw [(hder s hs).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hz2 : |z s ^ 2| ≤ R ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd s hs).1 2
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hres ε hε s hs) (by norm_num))
        hz2 (abs_nonneg _) (by positivity)))
    (convex_Icc (-T) T) ht₂ ht₁
  simp only [Real.norm_eq_abs] at hmv
  have hdist : |t₁ - t₂| ≤ 2 * T := by
    rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hex_diff : |I_ex t₁ - I_ex t₂| ≤ C_res * R ^ 2 * T * |ε| ^ 4 := by
    calc |I_ex t₁ - I_ex t₂|
        ≤ (1 / 2 : ℝ) * (C_res * |ε| ^ 4) * R ^ 2 * |t₁ - t₂| := hmv
      _ ≤ (1 / 2 : ℝ) * (C_res * |ε| ^ 4) * R ^ 2 * (2 * T) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = C_res * R ^ 2 * T * |ε| ^ 4 := by ring
  have h1 := hbox ε hε (z t₁) (deriv z t₁) (hbd t₁ ht₁).1 (hbd t₁ ht₁).2 t₁ ht₁
  have h2 := hbox ε hε (z t₂) (deriv z t₂) (hbd t₂ ht₂).1 (hbd t₂ ht₂).2 t₂ ht₂
  have htri : |approxInvariant y₀ ε (z t₁) (deriv z t₁) t₁ -
      approxInvariant y₀ ε (z t₂) (deriv z t₂) t₂| ≤
      |approxInvariant y₀ ε (z t₁) (deriv z t₁) t₁ - I_ex t₁| +
      |I_ex t₁ - I_ex t₂| + |I_ex t₂ - approxInvariant y₀ ε (z t₂) (deriv z t₂) t₂| := by
    rw [show approxInvariant y₀ ε (z t₁) (deriv z t₁) t₁ -
        approxInvariant y₀ ε (z t₂) (deriv z t₂) t₂ =
      (approxInvariant y₀ ε (z t₁) (deriv z t₁) t₁ - I_ex t₁) +
      ((I_ex t₁ - I_ex t₂) + (I_ex t₂ - approxInvariant y₀ ε (z t₂) (deriv z t₂) t₂)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)) |>.trans_eq (by ring)
  rw [abs_sub_comm (I_ex t₂)] at htri
  linarith [show (0 : ℝ) ≤ |ε| ^ 4 by positivity]

/-- Existence of genuine local trajectories for the Section 6 oscillator
`z'' + z + pertYOrder3(t)^(-5/2) z² = 0` from arbitrary Cauchy data `(z₀, p₀)` (e.g. `z₀ = 1/5`,
`p₀ = 0`). -/
theorem exists_local_approxInvariant_trajectory {y₀ : ℝ} (hy₀ : 0 < y₀) (ε z₀ p₀ : ℝ) :
    ∃ δ > 0, ∃ z : ℝ → ℝ,
      IsNonlinearOscillatorSolOn (Ioo (-δ) δ) 1 (alpha2Coupling (pertYOrder3 y₀ ε)) z ∧
      z 0 = z₀ ∧ deriv z 0 = p₀ := by
  have hg : Continuous (alpha2Coupling (pertYOrder3 y₀ ε)) := by
    rw [alpha2Coupling_def]
    exact (pertYOrder3_contDiff y₀ ε).continuous.rpow_const fun t ↦
      Or.inl (pertYOrder3_pos hy₀ ε t).ne'
  simpa only [zero_sub, zero_add] using exists_local_isNonlinearOscillatorSolOn hg 1 0 z₀ p₀

/-! ### 5. Counterexamples for Section 6 Transcription Typos (Eqs. (6.8), (6.11), (6.13), (6.15)) -/

/-- Counterexample for Eq. (6.8): at `ε = 1, t = π / 2`, `approxA1Printed` evaluates to `-1/2`
whereas `-α₁'(π/2) = +1/2`. -/
theorem approxA1_printed_68_counterexample :
    approxA1Printed 1 (Real.pi / 2) ≠ -deriv (harmonicAlpha1 1 1 0) (Real.pi / 2) := by
  rw [← approxA1_eq_neg_deriv_harmonicAlpha1, approxA1_printed_apply, approxA1_apply,
    Real.sin_pi_div_two]
  norm_num

/-- Counterexample for Eq. (6.11): omitting `-(5/48) ε² y₀^(-6) t sin(2t)` prevents
`approxA31Printed` from approximating `(1/2) (pertYOrder3 1 ε)''(π/4)` even to `O(ε³)`. -/
theorem approxA31_printed_611_counterexample :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      C * |ε| ^ 3 < |approxA31Printed 1 ε (Real.pi / 4) -
        (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 1 ε)) (Real.pi / 4)| := by
  obtain ⟨C₃, hC₃, hA31⟩ := approxA31_error_bound zero_lt_one (T := Real.pi / 4) (by positivity)
  have hmem : Real.pi / 4 ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hdiff (ε : ℝ) : approxA31 1 ε (Real.pi / 4) - approxA31Printed 1 ε (Real.pi / 4) =
      -(5 * Real.pi / 192) * ε ^ 2 := by
    simp only [approxA31_apply, approxA31_printed_apply, Real.one_rpow, mul_one,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  intro C
  let K := |C| + C₃ + 1
  let ε := min (1 : ℝ) ((5 * Real.pi / 384) / K)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, hε_le1⟩
  refine ⟨ε, hε_pos, hε_le1, ?_⟩
  have hA := hA31 ε hε_abs (Real.pi / 4) hmem
  have htri : (5 * Real.pi / 192) * ε ^ 2 ≤
      |approxA31Printed 1 ε (Real.pi / 4) - (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 1 ε))
        (Real.pi / 4)| + C₃ * |ε| ^ 4 := by
    have habs : |-(5 * Real.pi / 192) * ε ^ 2| = (5 * Real.pi / 192) * ε ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg ε)]
    rw [← habs, ← hdiff ε, show approxA31 1 ε (Real.pi / 4) - approxA31Printed 1 ε (Real.pi / 4) =
        (approxA31 1 ε (Real.pi / 4) -
          (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 1 ε)) (Real.pi / 4)) -
        (approxA31Printed 1 ε (Real.pi / 4) -
          (1 / 2 : ℝ) * deriv (deriv (pertYOrder3 1 ε)) (Real.pi / 4)) by ring]
    exact (abs_sub _ _).trans ((add_le_add hA le_rfl).trans_eq (add_comm _ _))
  have hεK : K * ε ≤ 5 * Real.pi / 384 := by
    have h1 : ε ≤ (5 * Real.pi / 384) / K := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hC4 : C₃ * |ε| ^ 4 ≤ C₃ * ε ^ 3 := by
    rw [abs_of_pos hε_pos]
    have h43 : ε ^ 4 ≤ ε ^ 3 := by
      nlinarith [pow_pos hε_pos 3]
    exact mul_le_mul_of_nonneg_left h43 hC₃.le
  have hC3 : C * |ε| ^ 3 ≤ |C| * ε ^ 3 := by
    rw [abs_of_pos hε_pos]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hε_pos.le 3)
  have hstrict : (|C| + C₃) * ε ^ 3 < (5 * Real.pi / 192) * ε ^ 2 := by
    have hlt : (|C| + C₃) * ε < 5 * Real.pi / 192 := by
      have hK_lt : (|C| + C₃) * ε < K * ε := by
        have : |C| + C₃ < K := by dsimp [K]; linarith
        exact mul_lt_mul_of_pos_right this hε_pos
      linarith [Real.pi_pos]
    calc (|C| + C₃) * ε ^ 3 = ((|C| + C₃) * ε) * ε ^ 2 := by ring
      _ < (5 * Real.pi / 192) * ε ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hε_pos)
  linarith

/-- Counterexample for Eq. (6.13): the wrong sign on `(ε / 3) (cos t - cos 2t)` prevents
`approxA4Printed` from approximating `-(pertYOrder3 1 ε)'(π/2)` even to `O(ε²)`. -/
theorem approxA4_printed_613_counterexample :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C * |ε| ^ 2 <
      |approxA4Printed 1 ε (Real.pi / 2) - (-deriv (pertYOrder3 1 ε) (Real.pi / 2))| := by
  obtain ⟨C₄, hC₄, hA4⟩ := approxA4_error_bound zero_lt_one (T := Real.pi / 2) (by positivity)
  have hmem : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hdiff (ε : ℝ) : approxA4Printed 1 ε (Real.pi / 2) - approxA4 1 ε (Real.pi / 2) =
      (2 / 3 : ℝ) * ε := by
    simp only [approxA4_printed_apply, approxA4_apply, Real.one_rpow, mul_one,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi_div_two, Real.cos_pi]
    ring
  intro C
  let K := |C| + C₄ + 1
  let ε := min (1 : ℝ) ((1 / 3 : ℝ) / K)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by norm_num) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, hε_le1⟩
  refine ⟨ε, hε_pos, hε_le1, ?_⟩
  have hA := hA4 ε hε_abs (Real.pi / 2) hmem
  have htri : (2 / 3 : ℝ) * ε ≤
      |approxA4Printed 1 ε (Real.pi / 2) - (-deriv (pertYOrder3 1 ε) (Real.pi / 2))| +
      C₄ * |ε| ^ 4 := by
    have habs : |(2 / 3 : ℝ) * ε| = (2 / 3 : ℝ) * ε := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos hε_pos]
    rw [← habs, ← hdiff ε, show approxA4Printed 1 ε (Real.pi / 2) - approxA4 1 ε (Real.pi / 2) =
        (approxA4Printed 1 ε (Real.pi / 2) - (-deriv (pertYOrder3 1 ε) (Real.pi / 2))) -
        (approxA4 1 ε (Real.pi / 2) - (-deriv (pertYOrder3 1 ε) (Real.pi / 2))) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl hA)
  have hεK : K * ε ≤ 1 / 3 := by
    have h1 : ε ≤ (1 / 3 : ℝ) / K := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hC4 : C₄ * |ε| ^ 4 ≤ C₄ * ε ^ 2 := by
    rw [abs_of_pos hε_pos]
    have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
    have h42 : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_pos_of_pos hε_pos, hsq1]
    exact mul_le_mul_of_nonneg_left h42 hC₄.le
  have hC2 : C * |ε| ^ 2 ≤ |C| * ε ^ 2 := by
    rw [abs_of_pos hε_pos]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
  have hstrict : (|C| + C₄) * ε ^ 2 < (2 / 3 : ℝ) * ε := by
    have hlt : (|C| + C₄) * ε < 2 / 3 := by
      have hK_lt : (|C| + C₄) * ε < K * ε := by
        have : |C| + C₄ < K := by dsimp [K]; linarith
        exact mul_lt_mul_of_pos_right this hε_pos
      linarith
    calc (|C| + C₄) * ε ^ 2 = ((|C| + C₄) * ε) * ε := by ring
      _ < (2 / 3 : ℝ) * ε := mul_lt_mul_of_pos_right hlt hε_pos
  linarith

/-- Counterexample for Eq. (6.15): at `y₀ = 2, ε = 0, t = 0`, `approxA6Printed` gives `4/3`
instead of `(2/3) 2^(-3/2)`. -/
theorem approxA6_printed_615_counterexample :
    approxA6Printed 2 0 0 ≠
      (2 / 3 : ℝ) * pertYOrder3 2 0 0 * alpha2Coupling (pertYOrder3 2 0) 0 := by
  rw [← approxA6_eq_pertYOrder3 (by norm_num : (0 : ℝ) < 2)]
  simp only [approxA6_printed_apply, approxA6_apply, approxA32_apply, zero_mul]
  norm_num
  have hlt : (2 : ℝ) ^ (-3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2511_13740
