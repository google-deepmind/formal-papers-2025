module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2510_07263.PainleveGullstrand

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charged Kiselev Black Hole in the Dust-Dominated Sector (`arXiv:2510.07263v2`)

Formalization of Subsection 2.2 (*"The dust case"*, barotropic index `ω = 0`) of Bijan Bagchi
and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`,
https://arxiv.org/abs/2510.07263).

## Main declarations

- **Dust Kiselev lapse (`f(r)`)**: `kiselevDustLapse`, `kiselevDustLapse_def`,
  `kiselevLapse_zero_eq_dustLapse` (agreement with `kiselevLapse` at `ω = 0`),
  `kiselevDustLapse_zero_alpha` (Reissner–Nordström limit `α = 0`),
  `kiselevDustLapse_zero_charge_zero_alpha` (Schwarzschild limit),
  `kiselevDustLapse_eq_general_zero_omega`, `kiselevDustLapse_eq_general_zero_rpow`,
  `mul_sq_kiselevDustLapse`, `kiselevDustLapse_eq_div`.
- **Conventional & modified Painlevé–Gullstrand shift velocities and metric recovery**:
  `kiselevDustShiftSq`, `kiselevDustShift`, `kiselevDustShiftSq_zero_alpha`,
  `kiselevDustShift_zero_alpha`, `one_sub_kiselevDustShiftSq`,
  `kiselevDustShiftSq_eq_one_sub_lapse`, `kiselevDustShift_sq`, `one_sub_kiselevDustShift_sq`,
  `kiselevDustModShiftSq`, `kiselevDustModShift`, `kiselevDustModShiftSq_zero`,
  `kiselevDustModShift_zero`, `kiselevDustModShiftSq_zero_alpha`,
  `kiselevDustModShift_zero_alpha`, `kiselevDustModShift_sq`, `kiselevDustModShiftSq_eq_shiftSq`,
  `kiselevDustModShiftSq_eq_lapse`, `lapse_sub_kiselevDustModShiftSq_div`,
  `lapse_sub_kiselevDustModShift_sq_div`, `pgTimeShift_kiselevDustModShift_eq_staticSphereMetric`,
  `det_pgMetric_kiselevDustModShift`.
- **Inner and outer dust horizons & discriminant domain**:
  `kiselevDustOuterHorizon`, `kiselevDustInnerHorizon`,
  `kiselevDustOuterHorizon_zero_alpha`, `kiselevDustInnerHorizon_zero_alpha`,
  `sq_sub_mul_add_sq_eq_mul_horizons`, `kiselevDustLapse_eq_zero_iff`,
  `kiselevDustLapse_pos_of_disc_neg`, `kiselevDustLapse_outerHorizon`,
  `kiselevDustLapse_innerHorizon`, `exists_kiselevDustLapse_eq_zero_iff`,
  `exists_pos_kiselevDustLapse_eq_zero_iff`,
  `kiselevDustHorizons_nonpos_of_le_neg_two_mul_add_abs`,
  `kiselevDustInnerHorizon_le_outer`, `kiselevDustInnerHorizon_lt_outer`,
  `kiselevDustInnerHorizon_lt_outer_iff`, `kiselevDustInnerHorizon_lt_outer_alpha_iff`,
  `kiselevDustOuterHorizon_eq_inner_of_eq`,
  `kiselevDustInnerHorizon_pos`, `kiselevDustOuterHorizon_pos`.
- **Vieta identities, horizon gap monotonicity & statement discrepancies**:
  `kiselevDustOuterHorizon_add_inner`, `kiselevDustOuterHorizon_mul_inner`,
  `kiselevDustHorizonRatio`, `kiselevDustOuterHorizon_sub_inner`,
  `kiselevDustHorizonGap_strictMono`, `kiselevDustHorizonGap_strictMonoOn`,
  `kiselevDustHorizonSum_eq_source_claim_iff`, `kiselevDustHorizonVieta_source_claim_iff`,
  `kiselevDustHorizonRatio_eq_source_claim_iff`,
  `kiselevDustHorizonSum_counterexample`, `kiselevDustHorizonRatio_counterexample`.
- **Extremum radius `r₀`, global extrema, `λ`-domain, and benchmarks**:
  `kiselevDustExtremumRadius`, `kiselevDustExtremumRadius_zero_alpha`,
  `kiselevDustExtremumRadius_pos`, `kiselevDustHorizonRatio_eq_half_extremumRadius`,
  `kiselevDustLapse_eq_min_add_sq`, `kiselevDustLapse_eq_min_add_sq_radius`,
  `kiselevDustLapse_at_extremumRadius`, `kiselevDustLapse_ge_min`, `kiselevDustLapse_eq_min_iff`,
  `isMinOn_kiselevDustLapse`, `isLeast_kiselevDustLapse_image`,
  `kiselevDustInnerHorizon_lt_extremumRadius_lt_outer`,
  `kiselevDustExtremumRadius_eq_horizons_of_eq`, `kiselevDustModShiftSq_peak`,
  `kiselevDustModShiftSq_peak_radius`, `kiselevDustModShift_peak`,
  `kiselevDustModShift_peak_radius`, `kiselevDustModShiftSq_le_peak`,
  `kiselevDustModShift_le_peak`, `isMaxOn_kiselevDustModShift`,
  `isGreatest_kiselevDustModShift_image`, `kiselevDustLambdaPosSet`,
  `kiselevDustLambdaUpperBranch`, `kiselevDustLambdaNegSet`,
  `kiselevDustLambdaLowerBranch`, `kiselevDustLambdaDomain`,
  `kiselevDustModShiftSq_peak_pos_iff`, `mem_kiselevDustLambdaDomain_iff`,
  `kiselevDustModShiftSq_peak_nonneg_iff`, `kiselevDustLambdaPosSet_subset_upperBranch`,
  `kiselevDustModShift_lt_peak`, `hasDerivAt_kiselevDustModShiftSq`,
  `deriv_kiselevDustModShiftSq_extremumRadius`, `deriv_kiselevDustModShift_extremumRadius`,
  `kiselevDustModShift_peak_strictMono`, `kiselevDustModShift_strictMono_lambda`, and benchmark
  theorems at `M = 1, Q = 3 / 4` (`α ∈ {0, 1 / 2}`).

## Source correspondence

- `main.tex`, Subsection 2.2 (*"The dust case"*, lines 263–394),
  equations `\label{f_dust_equation}` through `\label{v(r)_dust}`.

## Formalization notes

Two algebraic discrepancies in `arXiv:2510.07263v2` (Subsection 2.2, lines 310 and 315–316) are
characterized in general and illustrated on the benchmark `(M, Q, α) = (1, 3 / 4, 1 / 2)`:
1. The horizon sum is `r₊ + r₋ = 2 * M + α` (equal to `2 * (M + α)` iff `α = 0`); at
   `(1, 3 / 4, 1 / 2)` it is `5 / 2 ≠ 3`.
2. Consequently `(r₊ * r₋) / (r₊ + r₋) = Q ^ 2 / (2 * M + α)`; at `(1, 3 / 4, 1 / 2)` it is
   `9 / 40 ≠ 3 / 16`.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»` under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2510_07263

/-! ### 1. Dust Kiselev Lapse Function (`ω = 0`) -/

/-- Metric lapse function `f(r) = 1 - (2M + α)/r + Q^2/r^2` for a charged Kiselev black hole
of mass `M`, charge `Q`, and dust-sector (`ω = 0`) quintessence intensity `α` at radius `r`. -/
def kiselevDustLapse (M Q α r : ℝ) : ℝ :=
  1 - (2 * M + α) / r + Q ^ 2 / r ^ 2

/-- Definitional unfolding of `kiselevDustLapse`. -/
theorem kiselevDustLapse_def (M Q α r : ℝ) :
    kiselevDustLapse M Q α r = 1 - (2 * M + α) / r + Q ^ 2 / r ^ 2 := rfl

/-- The general charged Kiselev lapse `kiselevLapse` at barotropic index `w = 0` equals
`kiselevDustLapse`. -/
@[simp, grind =]
theorem kiselevLapse_zero_eq_dustLapse (M Q α r : ℝ) :
    kiselevLapse M Q α 0 r = kiselevDustLapse M Q α r := by
  rw [kiselevLapse_zero, kiselevDustLapse_def]

/-- At vanishing quintessence intensity (`α = 0`), `kiselevDustLapse` reduces to the
Reissner–Nordström metric function `1 - 2M/r + Q^2/r^2`. -/
@[simp, grind =]
theorem kiselevDustLapse_zero_alpha (M Q r : ℝ) :
    kiselevDustLapse M Q 0 r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by
  simp [kiselevDustLapse_def]

/-- At vanishing charge and quintessence (`Q = 0`, `α = 0`), `kiselevDustLapse` reduces to the
Schwarzschild metric function `1 - 2M/r`. -/
theorem kiselevDustLapse_zero_charge_zero_alpha (M r : ℝ) :
    kiselevDustLapse M 0 0 r = 1 - 2 * M / r := by
  simp [kiselevDustLapse_def]

/-- Specialization of the general charged Kiselev lapse `1 - 2M/r + Q^2/r^2 - α/r^(3ω + 1)` to the
dust equation of state `ω = 0`. -/
theorem kiselevDustLapse_eq_general_zero_omega (M Q α r : ℝ) :
    1 - 2 * M / r + Q ^ 2 / r ^ 2 - α / r ^ (3 * 0 + 1) = kiselevDustLapse M Q α r := by
  rw [kiselevDustLapse_def]; ring

/-- Real-power specialization of the general charged Kiselev lapse to `ω = 0`. -/
theorem kiselevDustLapse_eq_general_zero_rpow (M Q α r : ℝ) :
    1 - 2 * M / r + Q ^ 2 / r ^ 2 - α / r ^ ((3 : ℝ) * 0 + 1) = kiselevDustLapse M Q α r := by
  have hexp : (3 : ℝ) * 0 + 1 = 1 := by norm_num
  have hrpow : r ^ ((3 : ℝ) * 0 + 1) = r := by rw [hexp, Real.rpow_one]
  rw [hrpow, kiselevDustLapse_def]; ring

/-- Cleared-denominator quadratic form `r^2 * f(r) = r^2 - (2M + α)r + Q^2` for `r ≠ 0`. -/
theorem mul_sq_kiselevDustLapse {M Q α r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * kiselevDustLapse M Q α r = r ^ 2 - (2 * M + α) * r + Q ^ 2 := by
  rw [kiselevDustLapse_def]; field_simp

/-- Single-fraction representation `f(r) = (r^2 - (2M + α)r + Q^2) / r^2` for `r ≠ 0`. -/
theorem kiselevDustLapse_eq_div {M Q α r : ℝ} (hr : r ≠ 0) :
    kiselevDustLapse M Q α r = (r ^ 2 - (2 * M + α) * r + Q ^ 2) / r ^ 2 := by
  rw [kiselevDustLapse_def]; field_simp

/-! ### 2. Conventional and Modified Painlevé–Gullstrand Shift Velocities -/

/-- Squared radial shift velocity `v^2(r) = (2M + α)/r - Q^2/r^2` in conventional
Painlevé–Gullstrand coordinates (`𝒩 = 1`) for the dust-dominated Kiselev black hole. -/
def kiselevDustShiftSq (M Q α r : ℝ) : ℝ :=
  (2 * M + α) / r - Q ^ 2 / r ^ 2

/-- Definitional unfolding of `kiselevDustShiftSq`. -/
theorem kiselevDustShiftSq_def (M Q α r : ℝ) :
    kiselevDustShiftSq M Q α r = (2 * M + α) / r - Q ^ 2 / r ^ 2 := rfl

/-- At `α = 0`, `kiselevDustShiftSq` reduces to the Reissner–Nordström shift squared. -/
@[simp, grind =]
theorem kiselevDustShiftSq_zero_alpha (M Q r : ℝ) :
    kiselevDustShiftSq M Q 0 r = 2 * M / r - Q ^ 2 / r ^ 2 := by
  simp [kiselevDustShiftSq_def]

/-- Radial shift velocity `v(r) = √((2M + α)/r - Q^2/r^2)` in conventional
Painlevé–Gullstrand coordinates (`𝒩 = 1`) for the dust-dominated Kiselev black hole. -/
def kiselevDustShift (M Q α r : ℝ) : ℝ :=
  Real.sqrt (kiselevDustShiftSq M Q α r)

/-- Definitional unfolding of `kiselevDustShift`. -/
theorem kiselevDustShift_def (M Q α r : ℝ) :
    kiselevDustShift M Q α r = Real.sqrt (kiselevDustShiftSq M Q α r) := rfl

/-- At `α = 0`, `kiselevDustShift` reduces to the Reissner–Nordström shift velocity. -/
@[simp, grind =]
theorem kiselevDustShift_zero_alpha (M Q r : ℝ) :
    kiselevDustShift M Q 0 r = Real.sqrt (2 * M / r - Q ^ 2 / r ^ 2) := by
  simp [kiselevDustShift_def]

/-- Conventional Painlevé–Gullstrand relation `1 - v^2(r) = f(r)`. -/
@[simp, grind =]
theorem one_sub_kiselevDustShiftSq (M Q α r : ℝ) :
    1 - kiselevDustShiftSq M Q α r = kiselevDustLapse M Q α r := by
  rw [kiselevDustShiftSq_def, kiselevDustLapse_def]; ring

/-- Conventional shift squared expressed in terms of the lapse: `v^2(r) = 1 - f(r)`. -/
theorem kiselevDustShiftSq_eq_one_sub_lapse (M Q α r : ℝ) :
    kiselevDustShiftSq M Q α r = 1 - kiselevDustLapse M Q α r := by
  rw [kiselevDustShiftSq_def, kiselevDustLapse_def]; ring

/-- Square of `kiselevDustShift` on its nonnegative radicand domain. -/
@[simp, grind =]
theorem kiselevDustShift_sq {M Q α r : ℝ} (h : 0 ≤ kiselevDustShiftSq M Q α r) :
    kiselevDustShift M Q α r ^ 2 = kiselevDustShiftSq M Q α r := by
  rw [kiselevDustShift_def, Real.sq_sqrt h]

/-- When `0 ≤ v^2(r)`, the conventional Painlevé–Gullstrand velocity satisfies
`1 - v(r)^2 = f(r)`. -/
theorem one_sub_kiselevDustShift_sq {M Q α r : ℝ} (hv : 0 ≤ kiselevDustShiftSq M Q α r) :
    1 - kiselevDustShift M Q α r ^ 2 = kiselevDustLapse M Q α r := by
  rw [kiselevDustShift_sq hv, one_sub_kiselevDustShiftSq]

/-- Squared radial shift velocity `v^2(r) = (1 + λ)((2M + α)/r - Q^2/r^2 + λ)` in modified
Painlevé–Gullstrand coordinates (`𝒩^2 = 1 + λ`) for the dust-dominated Kiselev black hole. -/
def kiselevDustModShiftSq (M Q α lam r : ℝ) : ℝ :=
  (1 + lam) * ((2 * M + α) / r - Q ^ 2 / r ^ 2 + lam)

/-- Definitional unfolding of `kiselevDustModShiftSq`. -/
theorem kiselevDustModShiftSq_def (M Q α lam r : ℝ) :
    kiselevDustModShiftSq M Q α lam r = (1 + lam) * ((2 * M + α) / r - Q ^ 2 / r ^ 2 + lam) := rfl

/-- Radial shift velocity `v(r) = √((1 + λ)((2M + α)/r - Q^2/r^2 + λ))` in modified
Painlevé–Gullstrand coordinates (`𝒩^2 = 1 + λ`) for the dust-dominated Kiselev black hole. -/
def kiselevDustModShift (M Q α lam r : ℝ) : ℝ :=
  Real.sqrt (kiselevDustModShiftSq M Q α lam r)

/-- Definitional unfolding of `kiselevDustModShift`. -/
theorem kiselevDustModShift_def (M Q α lam r : ℝ) :
    kiselevDustModShift M Q α lam r = Real.sqrt (kiselevDustModShiftSq M Q α lam r) := rfl

/-- At `λ = 0` (`𝒩 = 1`), `kiselevDustModShiftSq` reduces to `kiselevDustShiftSq`. -/
@[simp, grind =]
theorem kiselevDustModShiftSq_zero (M Q α r : ℝ) :
    kiselevDustModShiftSq M Q α 0 r = kiselevDustShiftSq M Q α r := by
  simp [kiselevDustModShiftSq_def, kiselevDustShiftSq_def]

/-- At `λ = 0` (`𝒩 = 1`), `kiselevDustModShift` reduces to `kiselevDustShift`. -/
@[simp, grind =]
theorem kiselevDustModShift_zero (M Q α r : ℝ) :
    kiselevDustModShift M Q α 0 r = kiselevDustShift M Q α r := by
  simp [kiselevDustModShift_def, kiselevDustShift_def]

/-- At `α = 0`, `kiselevDustModShiftSq` reduces to the modified Reissner–Nordström shift squared. -/
@[simp, grind =]
theorem kiselevDustModShiftSq_zero_alpha (M Q lam r : ℝ) :
    kiselevDustModShiftSq M Q 0 lam r = (1 + lam) * (2 * M / r - Q ^ 2 / r ^ 2 + lam) := by
  simp [kiselevDustModShiftSq_def]

/-- At `α = 0`, `kiselevDustModShift` reduces to the modified Reissner–Nordström shift velocity. -/
@[simp, grind =]
theorem kiselevDustModShift_zero_alpha (M Q lam r : ℝ) :
    kiselevDustModShift M Q 0 lam r =
      Real.sqrt ((1 + lam) * (2 * M / r - Q ^ 2 / r ^ 2 + lam)) := by
  simp [kiselevDustModShift_def]

/-- Square of `kiselevDustModShift` on its nonnegative radicand domain. -/
@[simp, grind =]
theorem kiselevDustModShift_sq {M Q α lam r : ℝ} (h : 0 ≤ kiselevDustModShiftSq M Q α lam r) :
    kiselevDustModShift M Q α lam r ^ 2 = kiselevDustModShiftSq M Q α lam r := by
  rw [kiselevDustModShift_def, Real.sq_sqrt h]

/-- Expresses `kiselevDustModShiftSq` in terms of the conventional shift squared `v₀^2(r)`:
`v^2(r) = (1 + λ)(v₀^2(r) + λ)`. -/
theorem kiselevDustModShiftSq_eq_shiftSq (M Q α lam r : ℝ) :
    kiselevDustModShiftSq M Q α lam r = (1 + lam) * (kiselevDustShiftSq M Q α r + lam) := by
  rw [kiselevDustModShiftSq_def, kiselevDustShiftSq_def]

/-- Expresses `kiselevDustModShiftSq` in terms of the dust lapse `f(r)`:
`v^2(r) = (1 + λ)(1 + λ - f(r))`. -/
theorem kiselevDustModShiftSq_eq_lapse (M Q α lam r : ℝ) :
    kiselevDustModShiftSq M Q α lam r = (1 + lam) * (1 + lam - kiselevDustLapse M Q α r) := by
  rw [kiselevDustModShiftSq_def, kiselevDustLapse_def]; ring

/-- ADM static metric reconstruction `𝒩^2 - v^2(r)/𝒩^2 = f(r)` with `𝒩^2 = 1 + λ ≠ 0`. -/
theorem lapse_sub_kiselevDustModShiftSq_div {M Q α lam r : ℝ} (hlam : 1 + lam ≠ 0) :
    (1 + lam) - kiselevDustModShiftSq M Q α lam r / (1 + lam) = kiselevDustLapse M Q α r := by
  rw [kiselevDustModShiftSq_def, kiselevDustLapse_def, mul_div_cancel_left₀ _ hlam]; ring

/-- Static lapse recovery `(1 + λ) - v(r)^2 / (1 + λ) = f(r)` on the nonnegative radicand domain
when `1 + λ ≠ 0`. -/
theorem lapse_sub_kiselevDustModShift_sq_div {M Q α lam r : ℝ} (hlam : 1 + lam ≠ 0)
    (hv : 0 ≤ kiselevDustModShiftSq M Q α lam r) :
    (1 + lam) - kiselevDustModShift M Q α lam r ^ 2 / (1 + lam) =
      kiselevDustLapse M Q α r := by
  rw [kiselevDustModShift_sq hv, lapse_sub_kiselevDustModShiftSq_div hlam]

/-- Static diagonal metric recovery for the dust-dominated Kiselev black hole in modified
Painlevé–Gullstrand coordinates (`N = √(1 + λ)`, `v = kiselevDustModShift M Q α lam r`): away
from horizons (`kiselevDustLapse M Q α r ≠ 0`), pulling back `pgMetric` by
`pgTimeShiftMatrix (v / ((1 + λ)^2 - v^2))` yields
`staticSphereMetric (kiselevDustLapse M Q α r) r θ`. -/
theorem pgTimeShift_kiselevDustModShift_eq_staticSphereMetric {M Q α lam r θ : ℝ}
    (hlam : -1 < lam) (hv : 0 ≤ kiselevDustModShiftSq M Q α lam r)
    (hf : kiselevDustLapse M Q α r ≠ 0) :
    (pgTimeShiftMatrix
        (kiselevDustModShift M Q α lam r /
          ((1 + lam) ^ 2 - kiselevDustModShift M Q α lam r ^ 2)))ᵀ *
      pgMetric (Real.sqrt (1 + lam)) (kiselevDustModShift M Q α lam r) r θ *
      pgTimeShiftMatrix
        (kiselevDustModShift M Q α lam r /
          ((1 + lam) ^ 2 - kiselevDustModShift M Q α lam r ^ 2)) =
      staticSphereMetric (kiselevDustLapse M Q α r) r θ := by
  have h1lam : 0 < 1 + lam := by linarith
  have hN : Real.sqrt (1 + lam) ≠ 0 := (Real.sqrt_pos.mpr h1lam).ne'
  have hN2 : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt h1lam.le
  have hN4 : Real.sqrt (1 + lam) ^ 4 = (1 + lam) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hN2]
  have hlapse :
      Real.sqrt (1 + lam) ^ 2 -
          kiselevDustModShift M Q α lam r ^ 2 / Real.sqrt (1 + lam) ^ 2 =
        kiselevDustLapse M Q α r := by
    rw [hN2, lapse_sub_kiselevDustModShift_sq_div h1lam.ne' hv]
  have hf' :
      Real.sqrt (1 + lam) ^ 2 -
          kiselevDustModShift M Q α lam r ^ 2 / Real.sqrt (1 + lam) ^ 2 ≠ 0 :=
    hlapse.symm ▸ hf
  have h := pgTimeShift_pgMetric_eq_staticSphereMetric
    (v := kiselevDustModShift M Q α lam r) (r := r) (θ := θ) hN hf'
  rwa [hN4, hlapse] at h

/-- Horizon-regular determinant of the dust-dominated Kiselev modified Painlevé–Gullstrand
metric: for `-1 < lam`, `det(g_PG) = -(r^4 sin^2 θ)`, finite and nonvanishing across the
inner and outer dust horizons away from `r = 0` and `sin θ = 0`. -/
theorem det_pgMetric_kiselevDustModShift {M Q α lam r θ : ℝ} (hlam : -1 < lam) :
    (pgMetric (Real.sqrt (1 + lam)) (kiselevDustModShift M Q α lam r) r θ).det =
      -(r ^ 4 * Real.sin θ ^ 2) :=
  det_pgMetric (Real.sqrt_pos.mpr (by linarith)).ne' (kiselevDustModShift M Q α lam r) r θ

/-! ### 3. Inner and Outer Dust Horizons, Discriminant Constraint, and Vieta Relations -/

/-- Outer horizon radius `r₊ = ((2M + α) + √((2M + α)^2 - 4Q^2)) / 2` of the
dust-dominated Kiselev black hole. -/
def kiselevDustOuterHorizon (M Q α : ℝ) : ℝ :=
  ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) / 2

/-- Definitional unfolding of `kiselevDustOuterHorizon`. -/
theorem kiselevDustOuterHorizon_def (M Q α : ℝ) :
    kiselevDustOuterHorizon M Q α =
      ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) / 2 :=
  rfl

/-- Inner horizon radius `r₋ = ((2M + α) - √((2M + α)^2 - 4Q^2)) / 2` of the
dust-dominated Kiselev black hole. -/
def kiselevDustInnerHorizon (M Q α : ℝ) : ℝ :=
  ((2 * M + α) - Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) / 2

/-- Definitional unfolding of `kiselevDustInnerHorizon`. -/
theorem kiselevDustInnerHorizon_def (M Q α : ℝ) :
    kiselevDustInnerHorizon M Q α =
      ((2 * M + α) - Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) / 2 :=
  rfl

/-- At `α = 0`, `kiselevDustOuterHorizon` reduces to the Reissner–Nordström outer horizon
`M + √(M^2 - Q^2)`. -/
@[simp, grind =]
theorem kiselevDustOuterHorizon_zero_alpha (M Q : ℝ) :
    kiselevDustOuterHorizon M Q 0 = M + Real.sqrt (M ^ 2 - Q ^ 2) := by
  rw [kiselevDustOuterHorizon_def]
  have h4 : (2 * M + 0) ^ 2 - 4 * Q ^ 2 = 4 * (M ^ 2 - Q ^ 2) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (4 * (M ^ 2 - Q ^ 2)) = 2 * Real.sqrt (M ^ 2 - Q ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), hsqrt4]
  rw [h4, hsqrt]
  ring

/-- At `α = 0`, `kiselevDustInnerHorizon` reduces to the Reissner–Nordström inner horizon
`M - √(M^2 - Q^2)`. -/
@[simp, grind =]
theorem kiselevDustInnerHorizon_zero_alpha (M Q : ℝ) :
    kiselevDustInnerHorizon M Q 0 = M - Real.sqrt (M ^ 2 - Q ^ 2) := by
  rw [kiselevDustInnerHorizon_def]
  have h4 : (2 * M + 0) ^ 2 - 4 * Q ^ 2 = 4 * (M ^ 2 - Q ^ 2) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (4 * (M ^ 2 - Q ^ 2)) = 2 * Real.sqrt (M ^ 2 - Q ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), hsqrt4]
  rw [h4, hsqrt]
  ring

/-- Quadratic factorization `r^2 - (2M + α)r + Q^2 = (r - r₊)(r - r₋)` whenever the
discriminant `(2M + α)^2 - 4Q^2` is nonnegative. -/
theorem sq_sub_mul_add_sq_eq_mul_horizons {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (r : ℝ) :
    r ^ 2 - (2 * M + α) * r + Q ^ 2 =
      (r - kiselevDustOuterHorizon M Q α) * (r - kiselevDustInnerHorizon M Q α) := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  have hsq : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ^ 2 = (2 * M + α) ^ 2 - 4 * Q ^ 2 :=
    Real.sq_sqrt hΔ
  nlinarith

/-- Exact horizon root characterization: for `r ≠ 0` and nonnegative discriminant
`0 ≤ (2M + α)^2 - 4Q^2`, `kiselevDustLapse M Q α r = 0` iff `r = r₊` or `r = r₋`. -/
theorem kiselevDustLapse_eq_zero_iff {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevDustLapse M Q α r = 0 ↔
      r = kiselevDustOuterHorizon M Q α ∨ r = kiselevDustInnerHorizon M Q α := by
  rw [kiselevDustLapse_eq_div hr, div_eq_zero_iff, sq_sub_mul_add_sq_eq_mul_horizons hΔ]
  simp [pow_ne_zero 2 hr, sub_eq_zero]

/-- In the super-extremal regime `(2M + α)^2 < 4Q^2`, `kiselevDustLapse` is strictly positive
for all `r ≠ 0`, so no horizons exist. -/
theorem kiselevDustLapse_pos_of_disc_neg {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : (2 * M + α) ^ 2 < 4 * Q ^ 2) :
    0 < kiselevDustLapse M Q α r := by
  rw [kiselevDustLapse_eq_div hr]
  have hsq : r ^ 2 - (2 * M + α) * r + Q ^ 2 =
      (r - (2 * M + α) / 2) ^ 2 + (4 * Q ^ 2 - (2 * M + α) ^ 2) / 4 := by
    ring
  have hnonneg : 0 ≤ (r - (2 * M + α) / 2) ^ 2 := sq_nonneg _
  have hnum : 0 < r ^ 2 - (2 * M + α) * r + Q ^ 2 := by linarith
  exact div_pos hnum (sq_pos_of_ne_zero hr)

/-- The outer horizon is a root of `kiselevDustLapse` whenever `0 ≤ (2M + α)^2 - 4Q^2` and
`r₊ ≠ 0`. -/
theorem kiselevDustLapse_outerHorizon {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hr : kiselevDustOuterHorizon M Q α ≠ 0) :
    kiselevDustLapse M Q α (kiselevDustOuterHorizon M Q α) = 0 :=
  (kiselevDustLapse_eq_zero_iff hr hΔ).mpr (Or.inl rfl)

/-- The inner horizon is a root of `kiselevDustLapse` whenever `0 ≤ (2M + α)^2 - 4Q^2` and
`r₋ ≠ 0`. -/
theorem kiselevDustLapse_innerHorizon {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hr : kiselevDustInnerHorizon M Q α ≠ 0) :
    kiselevDustLapse M Q α (kiselevDustInnerHorizon M Q α) = 0 :=
  (kiselevDustLapse_eq_zero_iff hr hΔ).mpr (Or.inr rfl)

/-- Exact discriminant nonnegativity equivalence:
`0 ≤ (2M + α)^2 - 4Q^2 ↔ α ≤ -2(M + |Q|) ∨ -2(M - |Q|) ≤ α`. -/
private theorem kiselevDustDiscriminant_nonneg_iff (M Q α : ℝ) :
    0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2 ↔ α ≤ -2 * (M + |Q|) ∨ -2 * (M - |Q|) ≤ α := by
  have hsq : |Q| ^ 2 = Q ^ 2 := sq_abs Q
  have hfac : (2 * M + α) ^ 2 - 4 * Q ^ 2 =
      (α - (-2 * (M + |Q|))) * (α - (-2 * (M - |Q|))) := by
    rw [← hsq]
    ring
  rw [hfac, mul_nonneg_iff]
  have habs : (0 : ℝ) ≤ |Q| := abs_nonneg Q
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- Exact strict discriminant equivalence:
`0 < (2M + α)^2 - 4Q^2 ↔ α < -2(M + |Q|) ∨ -2(M - |Q|) < α`. -/
private theorem kiselevDustDiscriminant_pos_iff (M Q α : ℝ) :
    0 < (2 * M + α) ^ 2 - 4 * Q ^ 2 ↔ α < -2 * (M + |Q|) ∨ -2 * (M - |Q|) < α := by
  have hsq : |Q| ^ 2 = Q ^ 2 := sq_abs Q
  have hfac : (2 * M + α) ^ 2 - 4 * Q ^ 2 =
      (α - (-2 * (M + |Q|))) * (α - (-2 * (M - |Q|))) := by
    rw [← hsq]
    ring
  rw [hfac, mul_pos_iff]
  have habs : (0 : ℝ) ≤ |Q| := abs_nonneg Q
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- On the lower discriminant branch `α ≤ -2(M + |Q|)`, both horizon radii are nonpositive, so
no positive-radius horizons exist. -/
theorem kiselevDustHorizons_nonpos_of_le_neg_two_mul_add_abs {M Q α : ℝ}
    (hα : α ≤ -2 * (M + |Q|)) :
    kiselevDustOuterHorizon M Q α ≤ 0 ∧ kiselevDustInnerHorizon M Q α ≤ 0 := by
  have habs : (0 : ℝ) ≤ |Q| := abs_nonneg Q
  have hB : 2 * M + α ≤ -2 * |Q| := by linarith
  have hΔ : (2 * M + α) ^ 2 - 4 * Q ^ 2 ≤ (2 * M + α) ^ 2 := by
    have hQ2 : 0 ≤ 4 * Q ^ 2 := by positivity
    linarith
  have hs_le : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ≤ -(2 * M + α) := by
    calc Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)
        ≤ Real.sqrt ((2 * M + α) ^ 2) := Real.sqrt_le_sqrt hΔ
      _ = -(2 * M + α) := Real.sqrt_sq_eq_abs (2 * M + α) ▸ abs_of_nonpos (by linarith)
  have hs_nonneg : 0 ≤ Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) := Real.sqrt_nonneg _
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  constructor <;> linarith

/-- Exact α-interval characterization of nonzero algebraic roots of `kiselevDustLapse M Q α` when
`Q ≠ 0`: `(∃ r ≠ 0, kiselevDustLapse M Q α r = 0) ↔ α ≤ -2(M + |Q|) ∨ -2(M - |Q|) ≤ α`. -/
theorem exists_kiselevDustLapse_eq_zero_iff {M Q α : ℝ} (hQ : Q ≠ 0) :
    (∃ r ≠ 0, kiselevDustLapse M Q α r = 0) ↔ α ≤ -2 * (M + |Q|) ∨ -2 * (M - |Q|) ≤ α := by
  rw [← kiselevDustDiscriminant_nonneg_iff]
  constructor
  · rintro ⟨r, hr, h0⟩
    by_contra hneg
    have hlt : (2 * M + α) ^ 2 < 4 * Q ^ 2 := by linarith
    exact (kiselevDustLapse_pos_of_disc_neg hr hlt).ne' h0
  · intro hΔ
    have hr : kiselevDustOuterHorizon M Q α ≠ 0 := by
      intro h0
      have hsq : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ^ 2 = (2 * M + α) ^ 2 - 4 * Q ^ 2 :=
        Real.sq_sqrt hΔ
      have hprod : kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α = Q ^ 2 := by
        rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
        nlinarith
      rw [h0, zero_mul] at hprod
      exact pow_ne_zero 2 hQ hprod.symm
    exact ⟨kiselevDustOuterHorizon M Q α, hr, kiselevDustLapse_outerHorizon hΔ hr⟩

/-- Physical positive-horizon characterization for `kiselevDustLapse M Q α` when `Q ≠ 0`:
`(∃ r > 0, kiselevDustLapse M Q α r = 0) ↔ -2(M - |Q|) ≤ α` (excluding the lower branch
`α ≤ -2(M + |Q|)` where both roots are nonpositive). -/
theorem exists_pos_kiselevDustLapse_eq_zero_iff {M Q α : ℝ} (hQ : Q ≠ 0) :
    (∃ r > 0, kiselevDustLapse M Q α r = 0) ↔ -2 * (M - |Q|) ≤ α := by
  constructor
  · rintro ⟨r, hr, h0⟩
    have hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2 := by
      by_contra hneg
      exact (kiselevDustLapse_pos_of_disc_neg hr.ne' (by linarith)).ne' h0
    rcases (kiselevDustDiscriminant_nonneg_iff M Q α).mp hΔ with hlo | hhi
    · obtain ⟨hout, hin⟩ := kiselevDustHorizons_nonpos_of_le_neg_two_mul_add_abs hlo
      rcases (kiselevDustLapse_eq_zero_iff hr.ne' hΔ).mp h0 with rfl | rfl <;> linarith
    · exact hhi
  · intro hhi
    have hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2 :=
      (kiselevDustDiscriminant_nonneg_iff M Q α).mpr (Or.inr hhi)
    have hB : 0 < 2 * M + α := by linarith [abs_pos.mpr hQ]
    have hr : 0 < kiselevDustOuterHorizon M Q α := by
      rw [kiselevDustOuterHorizon_def]
      linarith [Real.sqrt_nonneg ((2 * M + α) ^ 2 - 4 * Q ^ 2)]
    exact ⟨kiselevDustOuterHorizon M Q α, hr, kiselevDustLapse_outerHorizon hΔ hr.ne'⟩

/-- Ordering `r₋ ≤ r₊` between the inner and outer dust horizons. -/
theorem kiselevDustInnerHorizon_le_outer (M Q α : ℝ) :
    kiselevDustInnerHorizon M Q α ≤ kiselevDustOuterHorizon M Q α := by
  rw [kiselevDustInnerHorizon_def, kiselevDustOuterHorizon_def]
  linarith [Real.sqrt_nonneg ((2 * M + α) ^ 2 - 4 * Q ^ 2)]

/-- Strict ordering `r₋ < r₊` in the sub-extremal regime `4Q^2 < (2M + α)^2`. -/
theorem kiselevDustInnerHorizon_lt_outer {M Q α : ℝ}
    (hΔ : 4 * Q ^ 2 < (2 * M + α) ^ 2) :
    kiselevDustInnerHorizon M Q α < kiselevDustOuterHorizon M Q α := by
  rw [kiselevDustInnerHorizon_def, kiselevDustOuterHorizon_def]
  have hs : 0 < Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hΔ)
  linarith

/-- Equivalence characterizing strict ordering `r₋ < r₊`. -/
theorem kiselevDustInnerHorizon_lt_outer_iff (M Q α : ℝ) :
    kiselevDustInnerHorizon M Q α < kiselevDustOuterHorizon M Q α ↔
      4 * Q ^ 2 < (2 * M + α) ^ 2 := by
  constructor
  · intro hlt
    rw [kiselevDustInnerHorizon_def, kiselevDustOuterHorizon_def] at hlt
    have hs : 0 < Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) := by linarith
    exact sub_pos.mp (Real.sqrt_pos.mp hs)
  · exact kiselevDustInnerHorizon_lt_outer

/-- α-interval characterization of strict horizon separation `r₋ < r₊`:
`r₋ < r₊ ↔ α < -2(M + |Q|) ∨ -2(M - |Q|) < α`. -/
theorem kiselevDustInnerHorizon_lt_outer_alpha_iff (M Q α : ℝ) :
    kiselevDustInnerHorizon M Q α < kiselevDustOuterHorizon M Q α ↔
      α < -2 * (M + |Q|) ∨ -2 * (M - |Q|) < α := by
  rw [kiselevDustInnerHorizon_lt_outer_iff, ← sub_pos, kiselevDustDiscriminant_pos_iff]

/-- In the extremal limit `(2M + α)^2 = 4Q^2`, both horizons coalesce to `(2M + α)/2`. -/
theorem kiselevDustOuterHorizon_eq_inner_of_eq {M Q α : ℝ}
    (hΔ : (2 * M + α) ^ 2 = 4 * Q ^ 2) :
    kiselevDustOuterHorizon M Q α = (2 * M + α) / 2 ∧
      kiselevDustInnerHorizon M Q α = (2 * M + α) / 2 := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  have h0 : (2 * M + α) ^ 2 - 4 * Q ^ 2 = 0 := sub_eq_zero.mpr hΔ
  rw [h0, Real.sqrt_zero]
  constructor <;> ring

/-- Positivity of the inner horizon `0 < r₋` when `0 < 2M + α`, `Q ≠ 0`, and
`4Q^2 ≤ (2M + α)^2`. -/
theorem kiselevDustInnerHorizon_pos {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    0 < kiselevDustInnerHorizon M Q α := by
  rw [kiselevDustInnerHorizon_def]
  have hQ2 : 0 < 4 * Q ^ 2 := by positivity
  have hlt : (2 * M + α) ^ 2 - 4 * Q ^ 2 < (2 * M + α) ^ 2 := by linarith
  have hs : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) < 2 * M + α := by
    calc Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)
        < Real.sqrt ((2 * M + α) ^ 2) := Real.sqrt_lt_sqrt (sub_nonneg.mpr hΔ) hlt
      _ = 2 * M + α := Real.sqrt_sq hB.le
  linarith

/-- Positivity of the outer horizon `0 < r₊` when `0 < 2M + α`. -/
theorem kiselevDustOuterHorizon_pos {M Q α : ℝ} (hB : 0 < 2 * M + α) :
    0 < kiselevDustOuterHorizon M Q α := by
  rw [kiselevDustOuterHorizon_def]
  linarith [Real.sqrt_nonneg ((2 * M + α) ^ 2 - 4 * Q ^ 2)]

/-- True Vieta sum identity for the dust horizons: `r₊ + r₋ = 2M + α`. -/
@[simp, grind =]
theorem kiselevDustOuterHorizon_add_inner (M Q α : ℝ) :
    kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α = 2 * M + α := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  ring

/-- True Vieta product identity for the dust horizons: `r₊ * r₋ = Q^2` for nonnegative
discriminant `0 ≤ (2M + α)^2 - 4Q^2`. -/
theorem kiselevDustOuterHorizon_mul_inner {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α = Q ^ 2 := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  have hsq : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ^ 2 = (2 * M + α) ^ 2 - 4 * Q ^ 2 :=
    Real.sq_sqrt hΔ
  nlinarith

/-- True horizon barrier ratio `(r₊ * r₋) / (r₊ + r₋) = Q^2 / (2M + α)` when
`0 ≤ (2M + α)^2 - 4Q^2` and `2M + α ≠ 0`. -/
theorem kiselevDustHorizonRatio {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hB : 2 * M + α ≠ 0) :
    (kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α) /
        (kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α) =
      Q ^ 2 / (2 * M + α) := by
  have hsum_ne : kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α ≠ 0 := by
    rw [kiselevDustOuterHorizon_add_inner]
    exact hB
  rw [div_eq_div_iff hsum_ne hB, kiselevDustOuterHorizon_mul_inner hΔ,
    kiselevDustOuterHorizon_add_inner]

/-- Exact formula for the horizon gap `r₊ - r₋ = √((2M + α)^2 - 4Q^2)`. -/
theorem kiselevDustOuterHorizon_sub_inner (M Q α : ℝ) :
    kiselevDustOuterHorizon M Q α - kiselevDustInnerHorizon M Q α =
      Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  ring

/-- The horizon gap `r₊ - r₋` is strictly increasing in `α` whenever `0 ≤ 2M + α₁` and
horizons exist at `α₁` (`0 ≤ (2M + α₁)^2 - 4Q^2`). -/
theorem kiselevDustHorizonGap_strictMono {M Q α₁ α₂ : ℝ}
    (hB : 0 ≤ 2 * M + α₁) (hΔ : 0 ≤ (2 * M + α₁) ^ 2 - 4 * Q ^ 2) (hα : α₁ < α₂) :
    kiselevDustOuterHorizon M Q α₁ - kiselevDustInnerHorizon M Q α₁ <
      kiselevDustOuterHorizon M Q α₂ - kiselevDustInnerHorizon M Q α₂ := by
  rw [kiselevDustOuterHorizon_sub_inner, kiselevDustOuterHorizon_sub_inner]
  have hB2 : 2 * M + α₁ < 2 * M + α₂ := by linarith
  have hsq : (2 * M + α₁) ^ 2 < (2 * M + α₂) ^ 2 := by nlinarith
  exact Real.sqrt_lt_sqrt hΔ (by linarith)

/-- Strict monotonicity of the horizon gap `r₊ - r₋` in `α` on the physical branch
`{α | -2(M - |Q|) ≤ α}`. -/
theorem kiselevDustHorizonGap_strictMonoOn (M Q : ℝ) :
    StrictMonoOn
      (fun α ↦ kiselevDustOuterHorizon M Q α - kiselevDustInnerHorizon M Q α)
      {α : ℝ | -2 * (M - |Q|) ≤ α} := by
  intro α₁ h1 α₂ _ hα
  change -2 * (M - |Q|) ≤ α₁ at h1
  have hB : 0 ≤ 2 * M + α₁ := by linarith [abs_nonneg Q]
  have hΔ : 0 ≤ (2 * M + α₁) ^ 2 - 4 * Q ^ 2 :=
    (kiselevDustDiscriminant_nonneg_iff M Q α₁).mpr (Or.inr h1)
  exact kiselevDustHorizonGap_strictMono hB hΔ hα

/-- Characterization of the printed horizon sum expression `2(M + α)`:
`r₊ + r₋ = 2(M + α)` holds if and only if `α = 0`. -/
theorem kiselevDustHorizonSum_eq_source_claim_iff (M Q α : ℝ) :
    kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α = 2 * (M + α) ↔ α = 0 := by
  rw [kiselevDustOuterHorizon_add_inner]
  constructor
  · intro h
    linarith
  · rintro rfl
    ring

/-- Joint Vieta discrepancy characterization for `0 ≤ (2M + α)^2 - 4Q^2`: the printed horizon
relations `r₊ + r₋ = 2(M + α)` and `r₊ * r₋ = Q^2` hold simultaneously iff `α = 0`. -/
theorem kiselevDustHorizonVieta_source_claim_iff {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    (kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α = 2 * (M + α) ∧
      kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α = Q ^ 2) ↔ α = 0 := by
  rw [kiselevDustOuterHorizon_add_inner, kiselevDustOuterHorizon_mul_inner hΔ]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · rintro rfl
    exact ⟨by ring, rfl⟩

/-- Characterization of the printed barrier ratio expression `Q^2 / (2(M + α))`: when
`0 ≤ (2M + α)^2 - 4Q^2`, `2M + α ≠ 0`, `M + α ≠ 0`, and `Q ≠ 0`, the true ratio
`(r₊ * r₋) / (r₊ + r₋)` equals `Q^2 / (2(M + α))` if and only if `α = 0`. -/
theorem kiselevDustHorizonRatio_eq_source_claim_iff {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hB : 2 * M + α ≠ 0)
    (hMA : M + α ≠ 0) (hQ : Q ≠ 0) :
    (kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α) /
        (kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α) =
      Q ^ 2 / (2 * (M + α)) ↔ α = 0 := by
  rw [kiselevDustHorizonRatio hΔ hB]
  have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  have h2MA : 2 * (M + α) ≠ 0 := mul_ne_zero two_ne_zero hMA
  constructor
  · intro h
    rw [div_eq_div_iff hB h2MA] at h
    have heq : 2 * (M + α) = 2 * M + α := mul_left_cancel₀ hQ2 h
    linarith
  · rintro rfl
    ring

/-- Explicit benchmark counterexample at `(M, Q, α) = (1, 3 / 4, 1 / 2)` showing that
`r₊ + r₋ = 5 / 2 ≠ 3 = 2 * (1 + 1 / 2)`. -/
theorem kiselevDustHorizonSum_counterexample :
    kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) + kiselevDustInnerHorizon 1 (3 / 4) (1 / 2) = 5 / 2 ∧
      kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) + kiselevDustInnerHorizon 1 (3 / 4) (1 / 2) ≠
        2 * (1 + 1 / 2) := by
  rw [kiselevDustOuterHorizon_add_inner]
  norm_num

/-- Explicit benchmark counterexample at `(M, Q, α) = (1, 3 / 4, 1 / 2)` showing that
`(r₊ * r₋) / (r₊ + r₋) = 9 / 40 ≠ 3 / 16 = (3 / 4)^2 / (2 * (1 + 1 / 2))`. -/
theorem kiselevDustHorizonRatio_counterexample :
    (kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) * kiselevDustInnerHorizon 1 (3 / 4) (1 / 2)) /
        (kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) + kiselevDustInnerHorizon 1 (3 / 4) (1 / 2)) =
      9 / 40 ∧
    (kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) * kiselevDustInnerHorizon 1 (3 / 4) (1 / 2)) /
        (kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) + kiselevDustInnerHorizon 1 (3 / 4) (1 / 2)) ≠
      (3 / 4) ^ 2 / (2 * (1 + 1 / 2)) := by
  have hΔ : 0 ≤ (2 * (1 : ℝ) + 1 / 2) ^ 2 - 4 * (3 / 4) ^ 2 := by norm_num
  have hB : (2 * (1 : ℝ) + 1 / 2) ≠ 0 := by norm_num
  rw [kiselevDustHorizonRatio hΔ hB]
  norm_num

/-! ### 4. Extremum Radius `r₀`, Global Extrema, `λ`-Domain, and Benchmarks -/

/-- Extremum radius `r₀ = 2Q^2 / (2M + α)` where `f(r)` attains its global minimum and `v(r)`
attains its global maximum on `(0, ∞)`. -/
def kiselevDustExtremumRadius (M Q α : ℝ) : ℝ :=
  2 * Q ^ 2 / (2 * M + α)

/-- Definitional unfolding of `kiselevDustExtremumRadius`. -/
theorem kiselevDustExtremumRadius_def (M Q α : ℝ) :
    kiselevDustExtremumRadius M Q α = 2 * Q ^ 2 / (2 * M + α) :=
  rfl

/-- At `α = 0`, `kiselevDustExtremumRadius` reduces to the Reissner–Nordström extremum radius
`Q^2 / M`. -/
@[simp, grind =]
theorem kiselevDustExtremumRadius_zero_alpha (M Q : ℝ) :
    kiselevDustExtremumRadius M Q 0 = Q ^ 2 / M := by
  rw [kiselevDustExtremumRadius_def]
  ring

/-- Positivity `0 < r₀` when `0 < 2M + α` and `Q ≠ 0`. -/
theorem kiselevDustExtremumRadius_pos {M Q α : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    0 < kiselevDustExtremumRadius M Q α := by
  rw [kiselevDustExtremumRadius_def]
  positivity

/-- The horizon barrier ratio `(r₊ * r₋) / (r₊ + r₋)` equals `r₀ / 2`. -/
theorem kiselevDustHorizonRatio_eq_half_extremumRadius {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hB : 2 * M + α ≠ 0) :
    (kiselevDustOuterHorizon M Q α * kiselevDustInnerHorizon M Q α) /
        (kiselevDustOuterHorizon M Q α + kiselevDustInnerHorizon M Q α) =
      kiselevDustExtremumRadius M Q α / 2 := by
  rw [kiselevDustHorizonRatio hΔ hB, kiselevDustExtremumRadius_def]
  ring

/-- Exact square-completion identity for `kiselevDustLapse` (`r ≠ 0`, `Q ≠ 0`):
`f(r) = (1 - (2M + α)^2 / (4Q^2)) + Q^2 (1/r - (2M + α)/(2Q^2))^2`. -/
theorem kiselevDustLapse_eq_min_add_sq {M Q α r : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustLapse M Q α r =
      (1 - (2 * M + α) ^ 2 / (4 * Q ^ 2)) +
        Q ^ 2 * (1 / r - (2 * M + α) / (2 * Q ^ 2)) ^ 2 := by
  rw [kiselevDustLapse_def]
  field_simp
  ring

/-- Square-completion identity written directly in terms of `r₀ = 2Q^2 / (2M + α)`. -/
theorem kiselevDustLapse_eq_min_add_sq_radius {M Q α r : ℝ}
    (hr : r ≠ 0) (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustLapse M Q α r =
      (1 - (2 * M + α) ^ 2 / (4 * Q ^ 2)) +
        Q ^ 2 * (1 / r - 1 / kiselevDustExtremumRadius M Q α) ^ 2 := by
  rw [kiselevDustLapse_eq_min_add_sq hr hQ, kiselevDustExtremumRadius_def]
  have hinv : 1 / (2 * Q ^ 2 / (2 * M + α)) = (2 * M + α) / (2 * Q ^ 2) := by
    field_simp
  rw [hinv]

/-- Value of `kiselevDustLapse` at `r₀`: `f(r₀) = 1 - (2M + α)^2 / (4Q^2)`. -/
theorem kiselevDustLapse_at_extremumRadius {M Q α : ℝ}
    (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustLapse M Q α (kiselevDustExtremumRadius M Q α) =
      1 - (2 * M + α) ^ 2 / (4 * Q ^ 2) := by
  have hr₀ : kiselevDustExtremumRadius M Q α ≠ 0 := by
    rw [kiselevDustExtremumRadius_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hQ)) hB
  rw [kiselevDustLapse_eq_min_add_sq_radius hr₀ hB hQ]
  simp

/-- Global lower bound `1 - (2M + α)^2 / (4Q^2) ≤ f(r)` for all `r > 0` (`Q ≠ 0`). -/
theorem kiselevDustLapse_ge_min {M Q α r : ℝ} (hr : 0 < r) (hQ : Q ≠ 0) :
    1 - (2 * M + α) ^ 2 / (4 * Q ^ 2) ≤ kiselevDustLapse M Q α r := by
  rw [kiselevDustLapse_eq_min_add_sq hr.ne' hQ]
  have hsq : 0 ≤ Q ^ 2 * (1 / r - (2 * M + α) / (2 * Q ^ 2)) ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer of `kiselevDustLapse` on `(0, ∞)` at `r₀`. -/
theorem kiselevDustLapse_eq_min_iff {M Q α r : ℝ}
    (hr : 0 < r) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    kiselevDustLapse M Q α r = 1 - (2 * M + α) ^ 2 / (4 * Q ^ 2) ↔
      r = kiselevDustExtremumRadius M Q α := by
  constructor
  · intro h
    rw [kiselevDustLapse_eq_min_add_sq hr.ne' hQ] at h
    have hsq0 : Q ^ 2 * (1 / r - (2 * M + α) / (2 * Q ^ 2)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hsq0 with hQ2 | hdiff
    · exact absurd (sq_eq_zero_iff.mp hQ2) hQ
    · have hinv : 1 / r = (2 * M + α) / (2 * Q ^ 2) := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      rw [kiselevDustExtremumRadius_def]
      have hr0 : r ≠ 0 := hr.ne'
      have hB0 : 2 * M + α ≠ 0 := hB.ne'
      field_simp at hinv ⊢
      linarith
  · rintro rfl
    exact kiselevDustLapse_at_extremumRadius hB.ne' hQ

/-- `kiselevDustLapse M Q α` attains its global minimum on `Set.Ioi 0` at `r₀`. -/
theorem isMinOn_kiselevDustLapse {M Q α : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    IsMinOn (kiselevDustLapse M Q α) (Set.Ioi 0) (kiselevDustExtremumRadius M Q α) := by
  intro r hr
  change 0 < r at hr
  rw [kiselevDustLapse_at_extremumRadius hB.ne' hQ]
  exact kiselevDustLapse_ge_min hr hQ

/-- Exact least element of `kiselevDustLapse M Q α '' Set.Ioi 0`. -/
theorem isLeast_kiselevDustLapse_image {M Q α : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    IsLeast (kiselevDustLapse M Q α '' Set.Ioi 0) (1 - (2 * M + α) ^ 2 / (4 * Q ^ 2)) := by
  refine ⟨⟨kiselevDustExtremumRadius M Q α, kiselevDustExtremumRadius_pos hB hQ,
    kiselevDustLapse_at_extremumRadius hB.ne' hQ⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  change 0 < r at hr
  exact kiselevDustLapse_ge_min hr hQ

/-- In the sub-extremal regime `(2M + α)^2 > 4Q^2 > 0`, the extremum radius `r₀` lies strictly
between the inner and outer horizons: `r₋ < r₀ < r₊`. -/
theorem kiselevDustInnerHorizon_lt_extremumRadius_lt_outer {M Q α : ℝ}
    (hQ : 0 < 4 * Q ^ 2) (hΔ : 4 * Q ^ 2 < (2 * M + α) ^ 2) :
    kiselevDustInnerHorizon M Q α < kiselevDustExtremumRadius M Q α ∧
      kiselevDustExtremumRadius M Q α < kiselevDustOuterHorizon M Q α := by
  set B : ℝ := 2 * M + α
  set s : ℝ := Real.sqrt (B ^ 2 - 4 * Q ^ 2)
  have hBne : B ≠ 0 := by
    intro h
    rw [h] at hΔ
    linarith
  have hΔpos : 0 < B ^ 2 - 4 * Q ^ 2 := sub_pos.mpr hΔ
  have hspos : 0 < s := Real.sqrt_pos.mpr hΔpos
  have hssq : s ^ 2 = B ^ 2 - 4 * Q ^ 2 := Real.sq_sqrt hΔpos.le
  have hdiff1 : kiselevDustExtremumRadius M Q α - kiselevDustInnerHorizon M Q α =
      s * (B - s) / (2 * B) := by
    rw [kiselevDustExtremumRadius_def, kiselevDustInnerHorizon_def]
    change 2 * Q ^ 2 / B - (B - s) / 2 = s * (B - s) / (2 * B)
    field_simp
    nlinarith
  have hdiff2 : kiselevDustOuterHorizon M Q α - kiselevDustExtremumRadius M Q α =
      s * (B + s) / (2 * B) := by
    rw [kiselevDustOuterHorizon_def, kiselevDustExtremumRadius_def]
    change (B + s) / 2 - 2 * Q ^ 2 / B = s * (B + s) / (2 * B)
    field_simp
    nlinarith
  have hs_sq_lt : s ^ 2 < B ^ 2 := by linarith
  rcases lt_or_gt_of_ne hBne with hBneg | hBpos
  · have hBs1 : B - s < 0 := by linarith
    have hBs2 : B + s < 0 := by nlinarith
    have h1 : 0 < s * (B - s) / (2 * B) :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hspos hBs1) (by linarith)
    have h2 : 0 < s * (B + s) / (2 * B) :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hspos hBs2) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have hBs2 : 0 < B + s := by linarith
    have hBs1 : 0 < B - s := by nlinarith
    have h1 : 0 < s * (B - s) / (2 * B) := by positivity
    have h2 : 0 < s * (B + s) / (2 * B) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- In the extremal limit `(2M + α)^2 = 4Q^2` (`2M + α ≠ 0`), `r₀ = (2M + α)/2`. -/
theorem kiselevDustExtremumRadius_eq_horizons_of_eq {M Q α : ℝ}
    (hB : 2 * M + α ≠ 0) (hΔ : (2 * M + α) ^ 2 = 4 * Q ^ 2) :
    kiselevDustExtremumRadius M Q α = (2 * M + α) / 2 := by
  rw [kiselevDustExtremumRadius_def]
  field_simp
  linarith

/-- Peak squared shift velocity at `r₀`:
`v^2(r₀) = (1 + λ)((2M + α)^2 / (4Q^2) + λ)`. -/
theorem kiselevDustModShiftSq_peak {M Q α lam : ℝ} (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) =
      (1 + lam) * ((2 * M + α) ^ 2 / (4 * Q ^ 2) + lam) := by
  rw [kiselevDustModShiftSq_eq_lapse, kiselevDustLapse_at_extremumRadius hB hQ]
  ring

/-- Peak squared shift velocity at `r₀` written in terms of `r₀`:
`v^2(r₀) = (1 + λ)((2M + α) / (2r₀) + λ)`. -/
theorem kiselevDustModShiftSq_peak_radius {M Q α lam : ℝ} (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) =
      (1 + lam) * ((2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam) := by
  rw [kiselevDustModShiftSq_peak hB hQ, kiselevDustExtremumRadius_def]
  have hfrac : (2 * M + α) / (2 * (2 * Q ^ 2 / (2 * M + α))) =
      (2 * M + α) ^ 2 / (4 * Q ^ 2) := by
    field_simp
    norm_num
  rw [hfrac]

/-- Peak shift velocity `v(r₀) = √((1 + λ)((2M + α)^2 / (4Q^2) + λ))`. -/
theorem kiselevDustModShift_peak {M Q α lam : ℝ} (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α) =
      Real.sqrt ((1 + lam) * ((2 * M + α) ^ 2 / (4 * Q ^ 2) + lam)) := by
  rw [kiselevDustModShift_def, kiselevDustModShiftSq_peak hB hQ]

/-- Peak shift velocity `v(r₀) = √((1 + λ)((2M + α) / (2r₀) + λ))`. -/
theorem kiselevDustModShift_peak_radius {M Q α lam : ℝ} (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α) =
      Real.sqrt ((1 + lam) * ((2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam)) := by
  rw [kiselevDustModShift_def, kiselevDustModShiftSq_peak_radius hB hQ]

/-- Pointwise upper bound `v^2(r) ≤ v^2(r₀)` for all `r > 0` when `-1 < λ`, `0 < 2M + α`,
and `Q ≠ 0`. -/
theorem kiselevDustModShiftSq_le_peak {M Q α lam r : ℝ}
    (hlam : -1 < lam) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hr : 0 < r) :
    kiselevDustModShiftSq M Q α lam r ≤
      kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) := by
  rw [kiselevDustModShiftSq_eq_lapse, kiselevDustModShiftSq_eq_lapse]
  have h1lam : 0 ≤ 1 + lam := by linarith
  have hmin : kiselevDustLapse M Q α (kiselevDustExtremumRadius M Q α) ≤
      kiselevDustLapse M Q α r := isMinOn_kiselevDustLapse hB hQ hr
  exact mul_le_mul_of_nonneg_left (by linarith) h1lam

/-- Pointwise upper bound `v(r) ≤ v(r₀)` for all `r > 0` when `-1 < λ`, `0 < 2M + α`,
and `Q ≠ 0`. -/
theorem kiselevDustModShift_le_peak {M Q α lam r : ℝ}
    (hlam : -1 < lam) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hr : 0 < r) :
    kiselevDustModShift M Q α lam r ≤
      kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α) := by
  rw [kiselevDustModShift_def, kiselevDustModShift_def]
  exact Real.sqrt_le_sqrt (kiselevDustModShiftSq_le_peak hlam hB hQ hr)

/-- Global maximality of `kiselevDustModShift M Q α lam` on `(0, ∞)` at `r₀` when `-1 < λ`,
`0 < 2M + α`, and `Q ≠ 0`. -/
theorem isMaxOn_kiselevDustModShift {M Q α lam : ℝ}
    (hlam : -1 < lam) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    IsMaxOn (kiselevDustModShift M Q α lam) (Set.Ioi 0) (kiselevDustExtremumRadius M Q α) := by
  intro r hr
  change 0 < r at hr
  exact kiselevDustModShift_le_peak hlam hB hQ hr

/-- Exact greatest element of `kiselevDustModShift M Q α lam '' Set.Ioi 0` when `-1 < λ`,
`0 < 2M + α`, and `Q ≠ 0`. -/
theorem isGreatest_kiselevDustModShift_image {M Q α lam : ℝ}
    (hlam : -1 < lam) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    IsGreatest (kiselevDustModShift M Q α lam '' Set.Ioi 0)
      (kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α)) := by
  refine ⟨⟨kiselevDustExtremumRadius M Q α, kiselevDustExtremumRadius_pos hB hQ, rfl⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  change 0 < r at hr
  exact kiselevDustModShift_le_peak hlam hB hQ hr

/-- Upper branch `P = {λ | λ > -1}` of the modified Painlevé–Gullstrand parameter domain. -/
def kiselevDustLambdaPosSet : Set ℝ := {lam : ℝ | -1 < lam}

theorem kiselevDustLambdaPosSet_def : kiselevDustLambdaPosSet = {lam : ℝ | -1 < lam} := rfl

@[simp, grind =]
theorem mem_kiselevDustLambdaPosSet_iff (lam : ℝ) :
    lam ∈ kiselevDustLambdaPosSet ↔ -1 < lam := Iff.rfl

/-- Upper radicand branch `Q = {λ | λ > -(2M + α) / (2r₀)}` of the parameter domain. -/
def kiselevDustLambdaUpperBranch (M Q α : ℝ) : Set ℝ :=
  {lam : ℝ | -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) < lam}

theorem kiselevDustLambdaUpperBranch_def (M Q α : ℝ) :
    kiselevDustLambdaUpperBranch M Q α =
      {lam : ℝ | -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) < lam} := rfl

@[simp, grind =]
theorem mem_kiselevDustLambdaUpperBranch_iff (M Q α lam : ℝ) :
    lam ∈ kiselevDustLambdaUpperBranch M Q α ↔
      -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) < lam := Iff.rfl

/-- Lower branch `R = {λ | λ < -1}` of the modified Painlevé–Gullstrand parameter domain. -/
def kiselevDustLambdaNegSet : Set ℝ := {lam : ℝ | lam < -1}

theorem kiselevDustLambdaNegSet_def : kiselevDustLambdaNegSet = {lam : ℝ | lam < -1} := rfl

@[simp, grind =]
theorem mem_kiselevDustLambdaNegSet_iff (lam : ℝ) :
    lam ∈ kiselevDustLambdaNegSet ↔ lam < -1 := Iff.rfl

/-- Lower radicand branch `S = {λ | λ < -(2M + α) / (2r₀)}` of the parameter domain. -/
def kiselevDustLambdaLowerBranch (M Q α : ℝ) : Set ℝ :=
  {lam : ℝ | lam < -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)}

theorem kiselevDustLambdaLowerBranch_def (M Q α : ℝ) :
    kiselevDustLambdaLowerBranch M Q α =
      {lam : ℝ | lam < -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)} := rfl

@[simp, grind =]
theorem mem_kiselevDustLambdaLowerBranch_iff (M Q α lam : ℝ) :
    lam ∈ kiselevDustLambdaLowerBranch M Q α ↔
      lam < -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) := Iff.rfl

/-- Admissible parameter domain `(P ∩ Q) ∪ (R ∩ S)` where the peak radicand
`(1 + λ)((2M + α) / (2r₀) + λ)` is strictly positive. -/
def kiselevDustLambdaDomain (M Q α : ℝ) : Set ℝ :=
  (kiselevDustLambdaPosSet ∩ kiselevDustLambdaUpperBranch M Q α) ∪
    (kiselevDustLambdaNegSet ∩ kiselevDustLambdaLowerBranch M Q α)

theorem kiselevDustLambdaDomain_def (M Q α : ℝ) :
    kiselevDustLambdaDomain M Q α =
      (kiselevDustLambdaPosSet ∩ kiselevDustLambdaUpperBranch M Q α) ∪
        (kiselevDustLambdaNegSet ∩ kiselevDustLambdaLowerBranch M Q α) := rfl

/-- Exact positivity equivalence for the peak radicand:
`(1 + λ)((2M + α)/(2r₀) + λ) > 0` iff
`(λ > -1 ∧ λ > -(2M + α)/(2r₀)) ∨ (λ < -1 ∧ λ < -(2M + α)/(2r₀))`. -/
theorem kiselevDustModShiftSq_peak_pos_iff (M Q α lam : ℝ) :
    (1 + lam) * ((2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam) > 0 ↔
      (lam > -1 ∧ lam > -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)) ∨
      (lam < -1 ∧ lam < -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)) := by
  rw [gt_iff_lt, mul_pos_iff]
  have h1p : 0 < 1 + lam ↔ lam > -1 := by constructor <;> intro h <;> linarith
  have h1n : 1 + lam < 0 ↔ lam < -1 := by constructor <;> intro h <;> linarith
  have h2p : 0 < (2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam ↔
      lam > -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) := by
    rw [neg_div]; constructor <;> intro h <;> linarith
  have h2n : (2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam < 0 ↔
      lam < -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) := by
    rw [neg_div]; constructor <;> intro h <;> linarith
  rw [h1p, h1n, h2p, h2n]

/-- Membership in `(P ∩ Q) ∪ (R ∩ S)` characterizes strict positivity of the peak radicand. -/
@[simp, grind =]
theorem mem_kiselevDustLambdaDomain_iff (M Q α lam : ℝ) :
    lam ∈ kiselevDustLambdaDomain M Q α ↔
      0 < (1 + lam) * ((2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam) := by
  rw [kiselevDustLambdaDomain_def, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_kiselevDustLambdaPosSet_iff, mem_kiselevDustLambdaUpperBranch_iff,
    mem_kiselevDustLambdaNegSet_iff, mem_kiselevDustLambdaLowerBranch_iff,
    ← gt_iff_lt, ← kiselevDustModShiftSq_peak_pos_iff]

/-- Exact nonnegativity equivalence for the peak radicand:
`0 ≤ (1 + λ)((2M + α)/(2r₀) + λ)` iff
`(-1 ≤ λ ∧ -(2M + α)/(2r₀) ≤ λ) ∨ (λ ≤ -1 ∧ λ ≤ -(2M + α)/(2r₀))`. -/
theorem kiselevDustModShiftSq_peak_nonneg_iff (M Q α lam : ℝ) :
    0 ≤ (1 + lam) * ((2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam) ↔
      (-1 ≤ lam ∧ -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) ≤ lam) ∨
      (lam ≤ -1 ∧ lam ≤ -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)) := by
  rw [mul_nonneg_iff]
  have h1p : 0 ≤ 1 + lam ↔ -1 ≤ lam := by constructor <;> intro h <;> linarith
  have h1n : 1 + lam ≤ 0 ↔ lam ≤ -1 := by constructor <;> intro h <;> linarith
  have h2p : 0 ≤ (2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam ↔
      -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) ≤ lam := by
    rw [neg_div]
    constructor <;> intro h <;> linarith
  have h2n : (2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) + lam ≤ 0 ↔
      lam ≤ -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) := by
    rw [neg_div]
    constructor <;> intro h <;> linarith
  rw [h1p, h1n, h2p, h2n]

/-- On the sub-extremal or extremal locus `4Q^2 ≤ (2M + α)^2` (`0 < 2M + α`, `Q ≠ 0`), every
`λ > -1` automatically satisfies `λ > -(2M + α) / (2r₀)`, so `P ⊆ Q`. -/
theorem kiselevDustLambdaPosSet_subset_upperBranch {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustLambdaPosSet ⊆ kiselevDustLambdaUpperBranch M Q α := by
  intro lam hlam
  rw [mem_kiselevDustLambdaPosSet_iff] at hlam
  rw [mem_kiselevDustLambdaUpperBranch_iff]
  have hQ2 : 0 < 4 * Q ^ 2 := by positivity
  have hratio : 1 ≤ (2 * M + α) ^ 2 / (4 * Q ^ 2) := (one_le_div hQ2).mpr hΔ
  have hfrac : -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) =
      -((2 * M + α) ^ 2 / (4 * Q ^ 2)) := by
    rw [kiselevDustExtremumRadius_def]
    have hB0 : 2 * M + α ≠ 0 := hB.ne'
    field_simp
    norm_num
  rw [hfrac]
  linarith

/-- Strict global maximality of `v(r)` at `r₀` on `(0, ∞)` when `λ ∈ P ∩ Q`, `0 < 2M + α`,
and `Q ≠ 0`. -/
theorem kiselevDustModShift_lt_peak {M Q α lam r : ℝ} (hlam : -1 < lam)
    (hlam_dom : -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) < lam)
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hr : 0 < r)
    (hne : r ≠ kiselevDustExtremumRadius M Q α) :
    kiselevDustModShift M Q α lam r <
      kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α) := by
  have hle : 1 - (2 * M + α) ^ 2 / (4 * Q ^ 2) ≤ kiselevDustLapse M Q α r :=
    kiselevDustLapse_ge_min hr hQ
  have hne_val : kiselevDustLapse M Q α r ≠ 1 - (2 * M + α) ^ 2 / (4 * Q ^ 2) :=
    mt (kiselevDustLapse_eq_min_iff hr hB hQ).mp hne
  have hlt_lapse : kiselevDustLapse M Q α (kiselevDustExtremumRadius M Q α) <
      kiselevDustLapse M Q α r := by
    rw [kiselevDustLapse_at_extremumRadius hB.ne' hQ]
    exact lt_of_le_of_ne hle hne_val.symm
  have h1lam : 0 < 1 + lam := by linarith
  have hlt_sq : kiselevDustModShiftSq M Q α lam r <
      kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) := by
    rw [kiselevDustModShiftSq_eq_lapse, kiselevDustModShiftSq_eq_lapse]
    exact mul_lt_mul_of_pos_left (by linarith) h1lam
  have hy : 0 < kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) := by
    rw [kiselevDustModShiftSq_peak_radius hB.ne' hQ]
    exact (kiselevDustModShiftSq_peak_pos_iff M Q α lam).mpr (Or.inl ⟨hlam, hlam_dom⟩)
  rw [kiselevDustModShift_def, kiselevDustModShift_def]
  by_cases hx : 0 ≤ kiselevDustModShiftSq M Q α lam r
  · exact Real.sqrt_lt_sqrt hx hlt_sq
  · push Not at hx
    rw [Real.sqrt_eq_zero_of_nonpos hx.le]
    exact Real.sqrt_pos.mpr hy

/-- Derivative of `kiselevDustModShiftSq M Q α lam` with respect to `r` for `r ≠ 0`. -/
theorem hasDerivAt_kiselevDustModShiftSq {M Q α lam r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevDustModShiftSq M Q α lam)
      ((1 + lam) * (2 * Q ^ 2 - (2 * M + α) * r) / r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 * M + α) * x⁻¹)
      ((2 * M + α) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul (2 * M + α)
  have h2 : HasDerivAt (fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹)
      (Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2)
  have h3 := ((h1.sub h2).add_const lam).const_mul (1 + lam)
  have hfun : (fun y ↦ (1 + lam) * (((fun x : ℝ ↦ (2 * M + α) * x⁻¹) -
      fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹) y + lam)) = kiselevDustModShiftSq M Q α lam := by
    ext x
    dsimp only [Pi.sub_apply]
    rw [kiselevDustModShiftSq_def]
    ring
  have hderiv : (1 + lam) * ((2 * M + α) * -(r ^ 2)⁻¹ -
      Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) =
      (1 + lam) * (2 * Q ^ 2 - (2 * M + α) * r) / r ^ 3 := by
    field_simp
    ring
  rw [hfun, hderiv] at h3
  exact h3

/-- The radial derivative of `kiselevDustModShiftSq` vanishes at `r₀`. -/
theorem deriv_kiselevDustModShiftSq_extremumRadius {M Q α lam : ℝ}
    (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    deriv (kiselevDustModShiftSq M Q α lam) (kiselevDustExtremumRadius M Q α) = 0 := by
  have hr₀ : kiselevDustExtremumRadius M Q α ≠ 0 := by
    rw [kiselevDustExtremumRadius_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hQ)) hB
  rw [(hasDerivAt_kiselevDustModShiftSq hr₀).deriv]
  have hnum : 2 * Q ^ 2 - (2 * M + α) * kiselevDustExtremumRadius M Q α = 0 := by
    rw [kiselevDustExtremumRadius_def]
    field_simp
    ring
  rw [hnum, mul_zero, zero_div]

/-- The radial derivative of `kiselevDustModShift` vanishes at `r₀` whenever the peak radicand is
strictly positive. -/
theorem deriv_kiselevDustModShift_extremumRadius {M Q α lam : ℝ}
    (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0)
    (hpos : 0 < kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α)) :
    deriv (kiselevDustModShift M Q α lam) (kiselevDustExtremumRadius M Q α) = 0 := by
  have hr₀ : kiselevDustExtremumRadius M Q α ≠ 0 := by
    rw [kiselevDustExtremumRadius_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hQ)) hB
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (kiselevDustModShiftSq M Q α lam x))
      (((1 + lam) * (2 * Q ^ 2 - (2 * M + α) * kiselevDustExtremumRadius M Q α) /
        kiselevDustExtremumRadius M Q α ^ 3) /
        (2 * Real.sqrt (kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α))))
      (kiselevDustExtremumRadius M Q α) :=
    (hasDerivAt_kiselevDustModShiftSq hr₀).sqrt hpos.ne'
  have hfun : (fun x ↦ Real.sqrt (kiselevDustModShiftSq M Q α lam x)) =
      kiselevDustModShift M Q α lam := by
    ext x
    exact (kiselevDustModShift_def M Q α lam x).symm
  rw [hfun] at hsqrt
  rw [hsqrt.deriv]
  have hnum : 2 * Q ^ 2 - (2 * M + α) * kiselevDustExtremumRadius M Q α = 0 := by
    rw [kiselevDustExtremumRadius_def]
    field_simp
    ring
  rw [hnum, mul_zero, zero_div, zero_div]

/-- Strict monotonicity of the peak velocity `v(r₀)` with respect to `λ` on the upper admissible
branch `-1 ≤ λ₁`, `-(2M + α)/(2r₀) ≤ λ₁`. -/
theorem kiselevDustModShift_peak_strictMono {M Q α lam₁ lam₂ : ℝ}
    (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) (h1 : -1 ≤ lam₁)
    (h2 : -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) ≤ lam₁) (hlam : lam₁ < lam₂) :
    kiselevDustModShift M Q α lam₁ (kiselevDustExtremumRadius M Q α) <
      kiselevDustModShift M Q α lam₂ (kiselevDustExtremumRadius M Q α) := by
  rw [kiselevDustModShift_peak_radius hB hQ, kiselevDustModShift_peak_radius hB hQ]
  set c : ℝ := (2 * M + α) / (2 * kiselevDustExtremumRadius M Q α)
  have hc1 : 0 ≤ c + lam₁ := by
    have hneg : -c = -(2 * M + α) / (2 * kiselevDustExtremumRadius M Q α) := by
      simp only [c, neg_div]
    linarith
  have h1p : 0 ≤ 1 + lam₁ := by linarith
  have hsq1 : 0 ≤ (1 + lam₁) * (c + lam₁) := mul_nonneg h1p hc1
  have hlt : (1 + lam₁) * (c + lam₁) < (1 + lam₂) * (c + lam₂) := by
    have hdiff : (1 + lam₂) * (c + lam₂) - (1 + lam₁) * (c + lam₁) =
        (lam₂ - lam₁) * ((1 + lam₁) + (c + lam₂)) := by ring
    have hpos : 0 < (lam₂ - lam₁) * ((1 + lam₁) + (c + lam₂)) := by nlinarith
    linarith
  exact Real.sqrt_lt_sqrt hsq1 hlt

/-- Pointwise strict monotonicity of `v(r)` with respect to `λ` whenever `-1 ≤ λ₁` and
`-kiselevDustShiftSq M Q α r ≤ λ₁`. -/
theorem kiselevDustModShift_strictMono_lambda {M Q α r lam₁ lam₂ : ℝ}
    (h1 : -1 ≤ lam₁) (h2 : -kiselevDustShiftSq M Q α r ≤ lam₁) (hlam : lam₁ < lam₂) :
    kiselevDustModShift M Q α lam₁ r < kiselevDustModShift M Q α lam₂ r := by
  rw [kiselevDustModShift_def, kiselevDustModShift_def,
    kiselevDustModShiftSq_eq_shiftSq, kiselevDustModShiftSq_eq_shiftSq]
  have hsq1 : 0 ≤ (1 + lam₁) * (kiselevDustShiftSq M Q α r + lam₁) :=
    mul_nonneg (by linarith) (by linarith)
  have hlt : (1 + lam₁) * (kiselevDustShiftSq M Q α r + lam₁) <
      (1 + lam₂) * (kiselevDustShiftSq M Q α r + lam₂) := by
    have hdiff : (1 + lam₂) * (kiselevDustShiftSq M Q α r + lam₂) -
        (1 + lam₁) * (kiselevDustShiftSq M Q α r + lam₁) =
        (lam₂ - lam₁) * ((1 + lam₁) + (kiselevDustShiftSq M Q α r + lam₂)) := by ring
    have hpos : 0 < (lam₂ - lam₁) * ((1 + lam₁) + (kiselevDustShiftSq M Q α r + lam₂)) := by
      nlinarith
    linarith
  exact Real.sqrt_lt_sqrt hsq1 hlt

/-- Benchmark evaluation of `r₀` at `M = 1, Q = 3 / 4, α = 0`: `r₀ = 9 / 16` (`0.5625`). -/
theorem kiselevDustExtremumRadius_benchmark_zero_alpha :
    kiselevDustExtremumRadius 1 (3 / 4) 0 = 9 / 16 ∧ (9 / 16 : ℝ) = 0.5625 := by
  rw [kiselevDustExtremumRadius_def]
  norm_num

/-- Benchmark evaluation of `r₀` at `M = 1, Q = 3 / 4, α = 1 / 2`: `r₀ = 9 / 20` (`0.45`). -/
theorem kiselevDustExtremumRadius_benchmark_half_alpha :
    kiselevDustExtremumRadius 1 (3 / 4) (1 / 2) = 9 / 20 ∧ (9 / 20 : ℝ) = 0.45 := by
  rw [kiselevDustExtremumRadius_def]
  norm_num

/-- Benchmark minimum lapse value at `M = 1, Q = 3 / 4, α = 0`: `f(9 / 16) = -7 / 9`. -/
theorem kiselevDustLapse_min_benchmark_zero_alpha :
    kiselevDustLapse 1 (3 / 4) 0 (kiselevDustExtremumRadius 1 (3 / 4) 0) = -7 / 9 := by
  rw [kiselevDustExtremumRadius_def, kiselevDustLapse_def]
  norm_num

/-- Benchmark minimum lapse value at `M = 1, Q = 3 / 4, α = 1 / 2`: `f(9 / 20) = -16 / 9`. -/
theorem kiselevDustLapse_min_benchmark_half_alpha :
    kiselevDustLapse 1 (3 / 4) (1 / 2) (kiselevDustExtremumRadius 1 (3 / 4) (1 / 2)) = -16 / 9 := by
  rw [kiselevDustExtremumRadius_def, kiselevDustLapse_def]
  norm_num

/-- Benchmark inner and outer horizons at `M = 1, Q = 3 / 4, α = 1 / 2`: `r₊ = 9 / 4` and
`r₋ = 1 / 4`. -/
theorem kiselevDustHorizons_benchmark_half_alpha :
    kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) = 9 / 4 ∧
      kiselevDustInnerHorizon 1 (3 / 4) (1 / 2) = 1 / 4 := by
  rw [kiselevDustOuterHorizon_def, kiselevDustInnerHorizon_def]
  have h4 : (2 * (1 : ℝ) + 1 / 2) ^ 2 - 4 * (3 / 4) ^ 2 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Sub-extremal benchmark ordering `r₋ < r₀ < r₊` at `M = 1, Q = 3 / 4, α = 1 / 2`. -/
theorem kiselevDustSubextremal_benchmark_half_alpha :
    kiselevDustInnerHorizon 1 (3 / 4) (1 / 2) < kiselevDustExtremumRadius 1 (3 / 4) (1 / 2) ∧
      kiselevDustExtremumRadius 1 (3 / 4) (1 / 2) < kiselevDustOuterHorizon 1 (3 / 4) (1 / 2) := by
  exact kiselevDustInnerHorizon_lt_extremumRadius_lt_outer (by norm_num) (by norm_num)

/-- Benchmark peak shift velocity at `M = 1, Q = 3 / 4, α = 0`:
`v(9 / 16) = √((1 + λ)(16 / 9 + λ))`. -/
theorem kiselevDustModShift_peak_benchmark_zero_alpha (lam : ℝ) :
    kiselevDustModShift 1 (3 / 4) 0 lam (9 / 16) = Real.sqrt ((1 + lam) * (16 / 9 + lam)) := by
  rw [kiselevDustModShift_def, kiselevDustModShiftSq_def]
  congr 1
  ring

/-- Benchmark peak shift velocity at `M = 1, Q = 3 / 4, α = 1 / 2`:
`v(9 / 20) = √((1 + λ)(25 / 9 + λ))`. -/
theorem kiselevDustModShift_peak_benchmark_half_alpha (lam : ℝ) :
    kiselevDustModShift 1 (3 / 4) (1 / 2) lam (9 / 20) =
      Real.sqrt ((1 + lam) * (25 / 9 + lam)) := by
  rw [kiselevDustModShift_def, kiselevDustModShiftSq_def]
  congr 1
  ring

end Papers.arxiv_2510_07263

end
