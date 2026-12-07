module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2502_09127.DiffusionObservables

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resetting Mean First-Passage Time Formulas for 1D Diffusion

Unconditional and conditional mean first-passage time formulas under stochastic resetting at rate
`r > 0` for 1D Brownian diffusion in `[0, l]`, corresponding to Section 3 (Eqs. `(17)`--`(19)`)
and the auxiliary function `F(u, l)` of Pal–Dagdug–Ghosh–Boyer–Pal (`arXiv:2502.09127v2`).

## Main declarations

* `Papers.«arxiv-2502.09127».diffResetUncondMFPT`,
  `Papers.«arxiv-2502.09127».diffF`,
  `Papers.«arxiv-2502.09127».diffResetRightMFPT`,
  `Papers.«arxiv-2502.09127».diffResetLeftMFPT`:
  unconditional and boundary-conditioned resetting MFPTs Eqs. `(17)`--`(19)` and `F(u, l)`.
* `Papers.«arxiv-2502.09127».diffResetUncondMFPT_eq_inv_cosh`,
  `Papers.«arxiv-2502.09127».hasDerivAt_log_rightRatio`,
  `Papers.«arxiv-2502.09127».diffResetUncondMFPT_add_deriv_eq_right`,
  `Papers.«arxiv-2502.09127».diffResetUncondMFPT_add_deriv_eq_left`:
  derivation of Eqs. `(17)`--`(19)` from the Laplace-transform log-derivative Eq. `(10)`.
* `Papers.«arxiv-2502.09127».diffResetUncondMFPT_pos`,
  `Papers.«arxiv-2502.09127».diffResetRightMFPT_pos_of_le_half`,
  `Papers.«arxiv-2502.09127».diffResetLeftMFPT_pos_of_half_le`,
  `Papers.«arxiv-2502.09127».tendsto_diffResetUncondMFPT_zero`,
  `Papers.«arxiv-2502.09127».tendsto_diffResetRightMFPT_zero`,
  `Papers.«arxiv-2502.09127».tendsto_diffResetLeftMFPT_zero`:
  positivity and zero-resetting-rate (`r → 0⁺`) consistency with the unreset MFPTs.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09127

open Filter
open scoped Topology

/-! ## 1. Resetting Mean First-Passage Formulas (Eqs. (17)–(19)) -/

/-- Unconditional mean first-passage time under stochastic resetting at rate `r` (Eq. `(17)`). -/
def diffResetUncondMFPT (D l u r : ℝ) : ℝ :=
  (1 / r) * (Real.cosh (Real.sqrt (r / D) * l / 2) /
    Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) - 1)

theorem diffResetUncondMFPT_def :
    diffResetUncondMFPT = fun D l u r ↦ (1 / r) * (Real.cosh (Real.sqrt (r / D) * l / 2) /
      Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) - 1) := by
  funext D l u r
  rw [diffResetUncondMFPT]

@[simp]
theorem diffResetUncondMFPT_apply (D l u r : ℝ) :
    diffResetUncondMFPT D l u r = (1 / r) * (Real.cosh (Real.sqrt (r / D) * l / 2) /
      Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) - 1) := by
  rw [diffResetUncondMFPT]

/-- Auxiliary function `F(u, l)` appearing in Eqs. `(18)`–`(19)` (Section 3). -/
def diffF (D l u r : ℝ) : ℝ :=
  let α₀ := Real.sqrt (r / D)
  l * α₀ * (Real.exp (2 * l * α₀) - Real.exp (4 * u * l * α₀) +
      (1 - 2 * u) * Real.exp (2 * u * l * α₀) * (1 - Real.exp (2 * l * α₀))) /
    (2 * (Real.exp (l * α₀) - 1) * (Real.exp (l * α₀) + Real.exp (2 * u * l * α₀)))

theorem diffF_def :
    diffF = fun D l u r ↦
      let α₀ := Real.sqrt (r / D)
      l * α₀ * (Real.exp (2 * l * α₀) - Real.exp (4 * u * l * α₀) +
          (1 - 2 * u) * Real.exp (2 * u * l * α₀) * (1 - Real.exp (2 * l * α₀))) /
        (2 * (Real.exp (l * α₀) - 1) * (Real.exp (l * α₀) + Real.exp (2 * u * l * α₀))) := by
  funext D l u r
  rw [diffF]

@[simp]
theorem diffF_apply (D l u r : ℝ) :
    diffF D l u r =
      let α₀ := Real.sqrt (r / D)
      l * α₀ * (Real.exp (2 * l * α₀) - Real.exp (4 * u * l * α₀) +
          (1 - 2 * u) * Real.exp (2 * u * l * α₀) * (1 - Real.exp (2 * l * α₀))) /
        (2 * (Real.exp (l * α₀) - 1) * (Real.exp (l * α₀) + Real.exp (2 * u * l * α₀))) := by
  rw [diffF]

/-- Conditional mean first-passage time through the right exit `x = l` under resetting
(Eq. `(18)`). -/
def diffResetRightMFPT (D l u r : ℝ) : ℝ :=
  diffResetUncondMFPT D l u r -
    (1 / r) * (1 / (Real.exp (2 * u * l * Real.sqrt (r / D)) - 1)) * diffF D l u r

theorem diffResetRightMFPT_def :
    diffResetRightMFPT = fun D l u r ↦ diffResetUncondMFPT D l u r -
      (1 / r) * (1 / (Real.exp (2 * u * l * Real.sqrt (r / D)) - 1)) * diffF D l u r := by
  funext D l u r
  rw [diffResetRightMFPT]

@[simp]
theorem diffResetRightMFPT_apply (D l u r : ℝ) :
    diffResetRightMFPT D l u r = diffResetUncondMFPT D l u r -
      (1 / r) * (1 / (Real.exp (2 * u * l * Real.sqrt (r / D)) - 1)) * diffF D l u r := by
  rw [diffResetRightMFPT]

/-- Conditional mean first-passage time through the left exit `x = 0` under resetting
(Eq. `(19)`). -/
def diffResetLeftMFPT (D l u r : ℝ) : ℝ :=
  diffResetUncondMFPT D l u r +
    (1 / r) * (Real.exp (l * Real.sqrt (r / D)) /
      (Real.exp (2 * l * Real.sqrt (r / D)) - Real.exp (2 * u * l * Real.sqrt (r / D)))) *
    diffF D l u r

theorem diffResetLeftMFPT_def :
    diffResetLeftMFPT = fun D l u r ↦ diffResetUncondMFPT D l u r +
      (1 / r) * (Real.exp (l * Real.sqrt (r / D)) /
        (Real.exp (2 * l * Real.sqrt (r / D)) - Real.exp (2 * u * l * Real.sqrt (r / D)))) *
      diffF D l u r := by
  funext D l u r
  rw [diffResetLeftMFPT]

@[simp]
theorem diffResetLeftMFPT_apply (D l u r : ℝ) :
    diffResetLeftMFPT D l u r = diffResetUncondMFPT D l u r +
      (1 / r) * (Real.exp (l * Real.sqrt (r / D)) /
        (Real.exp (2 * l * Real.sqrt (r / D)) - Real.exp (2 * u * l * Real.sqrt (r / D)))) *
      diffF D l u r := by
  rw [diffResetLeftMFPT]

/-! ## 2. Reflection Symmetries and Algebraic Identities -/

theorem diffResetUncondMFPT_one_sub (D l u r : ℝ) :
    diffResetUncondMFPT D l (1 - u) r = diffResetUncondMFPT D l u r := by
  simp only [diffResetUncondMFPT_apply]
  have harg : (1 / 2 : ℝ) * Real.sqrt (r / D) * l * (1 - 2 * (1 - u)) =
      -((1 / 2 : ℝ) * Real.sqrt (r / D) * l * (1 - 2 * u)) := by ring
  rw [harg, Real.cosh_neg]

theorem diffF_half (D l r : ℝ) : diffF D l (1 / 2) r = 0 := by
  simp only [diffF_apply]
  have h4 : 4 * (1 / 2 : ℝ) * l * Real.sqrt (r / D) = 2 * l * Real.sqrt (r / D) := by ring
  have h12 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  rw [h4, h12]
  ring

theorem diffResetRightMFPT_half (D l r : ℝ) :
    diffResetRightMFPT D l (1 / 2) r = diffResetUncondMFPT D l (1 / 2) r := by
  simp only [diffResetRightMFPT_apply, diffF_half, mul_zero, sub_zero]

theorem diffResetLeftMFPT_half (D l r : ℝ) :
    diffResetLeftMFPT D l (1 / 2) r = diffResetUncondMFPT D l (1 / 2) r := by
  simp only [diffResetLeftMFPT_apply, diffF_half, mul_zero, add_zero]

theorem diffF_one_sub {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r) :
    diffF D l (1 - u) r =
      -Real.exp ((1 - 2 * u) * l * Real.sqrt (r / D)) * diffF D l u r := by
  simp only [diffF_apply]
  set α₀ := Real.sqrt (r / D)
  set x := l * α₀
  have hx : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  set a : ℝ := Real.exp (u * x)
  set b : ℝ := Real.exp x
  have ha : 0 < a := Real.exp_pos _
  have hb : 1 < b := Real.one_lt_exp_iff.mpr hx
  have hb0 : b ≠ 0 := by linarith
  have h1 : Real.exp (2 * l * α₀) = b ^ 2 := by
    rw [show 2 * l * α₀ = ((2 : ℕ) : ℝ) * x by ring, Real.exp_nat_mul]
  have h2 : Real.exp (2 * u * l * α₀) = a ^ 2 := by
    rw [show 2 * u * l * α₀ = ((2 : ℕ) : ℝ) * (u * x) by ring, Real.exp_nat_mul]
  have h4 : Real.exp (4 * u * l * α₀) = a ^ 4 := by
    rw [show 4 * u * l * α₀ = ((4 : ℕ) : ℝ) * (u * x) by ring, Real.exp_nat_mul]
  have h2sub : Real.exp (2 * (1 - u) * l * α₀) = b ^ 2 / a ^ 2 := by
    rw [show 2 * (1 - u) * l * α₀ = 2 * l * α₀ - 2 * u * l * α₀ by ring, Real.exp_sub, h1, h2]
  have h4sub : Real.exp (4 * (1 - u) * l * α₀) = b ^ 4 / a ^ 4 := by
    rw [show 4 * (1 - u) * l * α₀ = ((2 : ℕ) : ℝ) * (2 * l * α₀) - 4 * u * l * α₀ by ring,
      Real.exp_sub, Real.exp_nat_mul, h1, h4]
    ring
  have h12u : Real.exp ((1 - 2 * u) * l * α₀) = b / a ^ 2 := by
    rw [show (1 - 2 * u) * l * α₀ = l * α₀ - 2 * u * l * α₀ by ring, Real.exp_sub, h2]
  rw [h2sub, h4sub, h1, h2, h4, h12u]
  have hden1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hden2 : b + a ^ 2 ≠ 0 := by positivity
  have hden3 : b + b ^ 2 / a ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem diffResetLeftMFPT_eq_right {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r)
    (hu : u ∈ Set.Ioo 0 1) :
    diffResetLeftMFPT D l u r = diffResetRightMFPT D l (1 - u) r := by
  simp only [diffResetLeftMFPT_apply, diffResetRightMFPT_apply, diffResetUncondMFPT_one_sub]
  rw [diffF_one_sub hD hl hr]
  set α₀ := Real.sqrt (r / D)
  set x := l * α₀
  have hx : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  set a : ℝ := Real.exp (u * x)
  set b : ℝ := Real.exp x
  have ha : 0 < a := Real.exp_pos _
  have hb : 1 < b := Real.one_lt_exp_iff.mpr hx
  have ha2_lt : a ^ 2 < b ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_lt_exp.mpr ?_
    norm_num
    nlinarith [hu.1, hu.2]
  have h1 : Real.exp (2 * l * α₀) = b ^ 2 := by
    rw [show 2 * l * α₀ = ((2 : ℕ) : ℝ) * x by ring, Real.exp_nat_mul]
  have h2 : Real.exp (2 * u * l * α₀) = a ^ 2 := by
    rw [show 2 * u * l * α₀ = ((2 : ℕ) : ℝ) * (u * x) by ring, Real.exp_nat_mul]
  have h2sub : Real.exp (2 * (1 - u) * l * α₀) = b ^ 2 / a ^ 2 := by
    rw [show 2 * (1 - u) * l * α₀ = 2 * l * α₀ - 2 * u * l * α₀ by ring, Real.exp_sub, h1, h2]
  have h12u : Real.exp ((1 - 2 * u) * l * α₀) = b / a ^ 2 := by
    rw [show (1 - 2 * u) * l * α₀ = l * α₀ - 2 * u * l * α₀ by ring, Real.exp_sub, h2]
  rw [h1, h2, h2sub, h12u]
  have hsub1 : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha2_lt.ne'
  have hsub2 : b ^ 2 / a ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt ((one_lt_div (pow_pos ha 2)).mpr ha2_lt)
  field_simp
  ring

/-! ## 3. Derivation from Hyperbolic Laplace-Transform Ratios (Eq. (10) to Eqs. (17)–(19)) -/

/-- Algebraic identity connecting the hyperbolic-sine form of `T̃₀(u, r)` to Eq. `(17)`. -/
theorem diffResetUncondMFPT_eq_inv_cosh {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r) :
    (1 / r) * (((Real.sinh (u * l * Real.sqrt (r / D)) +
        Real.sinh ((1 - u) * l * Real.sqrt (r / D))) /
      Real.sinh (l * Real.sqrt (r / D)))⁻¹ - 1) = diffResetUncondMFPT D l u r := by
  set α₀ := Real.sqrt (r / D)
  set x := l * α₀
  have hx : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hshx : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hsum : Real.sinh (u * x) + Real.sinh ((1 - u) * x) =
      2 * Real.sinh (x / 2) * Real.cosh ((1 / 2) * α₀ * l * (1 - 2 * u)) := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp ((1 - u) * x) = Real.exp x * (Real.exp (u * x))⁻¹ := by
      rw [← Real.exp_neg (u * x), ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-((1 - u) * x)) = (Real.exp x)⁻¹ * Real.exp (u * x) := by
      rw [← Real.exp_neg x, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp ((1 / 2) * α₀ * l * (1 - 2 * u)) =
        Real.exp (x / 2) * (Real.exp (u * x))⁻¹ := by
      rw [← Real.exp_neg (u * x), ← Real.exp_add]; congr 1; dsimp [x]; ring
    have h6 : Real.exp (-((1 / 2) * α₀ * l * (1 - 2 * u))) =
        (Real.exp (x / 2))⁻¹ * Real.exp (u * x) := by
      rw [← Real.exp_neg (x / 2), ← Real.exp_add]; congr 1; dsimp [x]; ring
    have hexp_ux : Real.exp (-(u * x)) = (Real.exp (u * x))⁻¹ := Real.exp_neg _
    have hexp_xh : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg _
    rw [h1, h2, hexp_ux, h5, h6, hexp_xh, ← h3]
    have hexp_xh_ne : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_ux_ne : Real.exp (u * x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  have hsh_double : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    have h := Real.sinh_two_mul (x / 2)
    rwa [show 2 * (x / 2) = x by ring] at h
  have hsh_half : Real.sinh (x / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hx)).ne'
  set C := Real.cosh ((1 / 2) * α₀ * l * (1 - 2 * u))
  have hcosh_u : C ≠ 0 := (Real.cosh_pos _).ne'
  simp only [diffResetUncondMFPT_apply]
  have hux : u * l * α₀ = u * x := by ring
  have h1ux : (1 - u) * l * α₀ = (1 - u) * x := by ring
  have hlα : α₀ * l / 2 = x / 2 := by ring
  have hC : Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) = C := rfl
  rw [hux, h1ux, hsum, hsh_double, hlα, hC]
  field_simp [hshx, hsh_half, hcosh_u]

private lemma rightRatio_eq_exp {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    (Real.sinh (u * x) + Real.sinh ((1 - u) * x)) / Real.sinh x /
        (Real.sinh (u * x) / (u * Real.sinh x)) =
      u * (Real.exp x - 1) * (Real.exp (2 * u * x) + Real.exp x) /
        (Real.exp x * (Real.exp (2 * u * x) - 1)) := by
  have hshx : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hshux : Real.sinh (u * x) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hu hx)).ne'
  have heux : Real.exp (u * x) ≠ 0 := (Real.exp_pos _).ne'
  have hex : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  have he2ux : Real.exp (2 * u * x) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by positivity)).ne'
  have hu0 : u ≠ 0 := hu.ne'
  rw [Real.sinh_eq (u * x), Real.sinh_eq ((1 - u) * x)]
  have h1 : Real.exp (-((1 - u) * x)) = (Real.exp x)⁻¹ * Real.exp (u * x) := by
    rw [← Real.exp_neg x, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((1 - u) * x) = Real.exp x * (Real.exp (u * x))⁻¹ := by
    rw [← Real.exp_neg (u * x), ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(u * x)) = (Real.exp (u * x))⁻¹ := Real.exp_neg _
  have h4 : Real.exp (2 * u * x) = Real.exp (u * x) ^ 2 := by
    rw [show 2 * u * x = ((2 : ℕ) : ℝ) * (u * x) by ring, Real.exp_nat_mul]
  rw [h1, h2, h3, h4]
  have hshux' : (Real.exp (u * x) - (Real.exp (u * x))⁻¹) / 2 ≠ 0 := by
    rw [← Real.exp_neg (u * x), ← Real.sinh_eq]
    exact hshux
  have h5 : Real.exp (u * x) ^ 2 - 1 ≠ 0 := by rwa [← h4]
  field_simp
  ring

/-- Derivative of the logarithmic Laplace-transform ratio for the right exit (Eq. `(10)` to
`(18)`). -/
theorem hasDerivAt_log_rightRatio {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hr : 0 < r) :
    HasDerivAt
      (fun ρ ↦ Real.log ((Real.sinh (u * l * Real.sqrt (ρ / D)) +
          Real.sinh ((1 - u) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh (u * l * Real.sqrt (ρ / D)) / (u * Real.sinh (l * Real.sqrt (ρ / D))))))
      (-(1 / r) * (1 / (Real.exp (2 * u * l * Real.sqrt (r / D)) - 1)) * diffF D l u r) r := by
  have hu0 : 0 < u := hu.1
  let xfn : ℝ → ℝ := fun ρ ↦ l * Real.sqrt (ρ / D)
  have h_xfn : HasDerivAt xfn (l * Real.sqrt (r / D) / (2 * r)) r := by
    have hdiv : HasDerivAt (fun ρ ↦ ρ / D) (1 / D) r := by
      simpa using (hasDerivAt_id r).div_const D
    have hsqrt : HasDerivAt (fun ρ ↦ Real.sqrt (ρ / D))
        (1 / (2 * Real.sqrt (r / D)) * (1 / D)) r :=
      (Real.hasDerivAt_sqrt (div_pos hr hD).ne').comp r hdiv
    have hmul := hsqrt.const_mul l
    have hval : l * (1 / (2 * Real.sqrt (r / D)) * (1 / D)) = l * Real.sqrt (r / D) / (2 * r) := by
      have hsq : Real.sqrt (r / D) ^ 2 = r / D := Real.sq_sqrt (div_pos hr hD).le
      have hsr : Real.sqrt (r / D) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hr hD)).ne'
      field_simp [hsr, hD.ne', hr.ne']
      rw [hsq]
      field_simp [hD.ne']
    rwa [hval] at hmul
  let g : ℝ → ℝ := fun ρ ↦
    Real.log u + Real.log (Real.exp (xfn ρ) - 1) +
      Real.log (Real.exp (2 * u * xfn ρ) + Real.exp (xfn ρ)) -
      xfn ρ - Real.log (Real.exp (2 * u * xfn ρ) - 1)
  have h_ev : (fun ρ ↦ Real.log ((Real.sinh (u * l * Real.sqrt (ρ / D)) +
      Real.sinh ((1 - u) * l * Real.sqrt (ρ / D))) /
      Real.sinh (l * Real.sqrt (ρ / D)) /
      (Real.sinh (u * l * Real.sqrt (ρ / D)) / (u * Real.sinh (l * Real.sqrt (ρ / D))))))
      =ᶠ[nhds r] g := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    have hx : 0 < xfn ρ := mul_pos hl (Real.sqrt_pos.mpr (div_pos hρ hD))
    have hmul : ∀ t : ℝ, t * l * Real.sqrt (ρ / D) = t * xfn ρ := fun t ↦ by dsimp [xfn]; ring
    rw [hmul u, hmul (1 - u), rightRatio_eq_exp hu0 hx]
    have hb1 : 0 < Real.exp (xfn ρ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    have ha2b : 0 < Real.exp (2 * u * xfn ρ) + Real.exp (xfn ρ) := by positivity
    have ha2m1 : 0 < Real.exp (2 * u * xfn ρ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hb0 : 0 < Real.exp (xfn ρ) := Real.exp_pos _
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) ha2b.ne', Real.log_mul hu0.ne' hb1.ne',
      Real.log_mul hb0.ne' ha2m1.ne', Real.log_exp]
    dsimp [g]
    ring
  have hx_r : 0 < xfn r := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hb1_r : Real.exp (xfn r) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx_r).ne'
  have ha2b_r : Real.exp (2 * u * xfn r) + Real.exp (xfn r) ≠ 0 := by positivity
  have ha2m1_r : Real.exp (2 * u * xfn r) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by positivity)).ne'
  have hexp_x : HasDerivAt (fun ρ ↦ Real.exp (xfn ρ))
      (Real.exp (xfn r) * (xfn r / (2 * r))) r :=
    h_xfn.exp
  have hexp_2ux : HasDerivAt (fun ρ ↦ Real.exp (2 * u * xfn ρ))
      (Real.exp (2 * u * xfn r) * (2 * u * (xfn r / (2 * r)))) r :=
    (h_xfn.const_mul (2 * u)).exp
  have hL1 : HasDerivAt (fun ρ ↦ Real.log (Real.exp (xfn ρ) - 1))
      ((Real.exp (xfn r) * (xfn r / (2 * r))) / (Real.exp (xfn r) - 1)) r :=
    (hexp_x.sub_const 1).log hb1_r
  have hL2 : HasDerivAt (fun ρ ↦ Real.log (Real.exp (2 * u * xfn ρ) + Real.exp (xfn ρ)))
      ((Real.exp (2 * u * xfn r) * (2 * u * (xfn r / (2 * r))) +
        Real.exp (xfn r) * (xfn r / (2 * r))) /
        (Real.exp (2 * u * xfn r) + Real.exp (xfn r))) r :=
    (hexp_2ux.add hexp_x).log ha2b_r
  have hL3 : HasDerivAt (fun ρ ↦ Real.log (Real.exp (2 * u * xfn ρ) - 1))
      ((Real.exp (2 * u * xfn r) * (2 * u * (xfn r / (2 * r)))) /
        (Real.exp (2 * u * xfn r) - 1)) r :=
    (hexp_2ux.sub_const 1).log ha2m1_r
  have hg : HasDerivAt g
      (0 + Real.exp (xfn r) * (xfn r / (2 * r)) / (Real.exp (xfn r) - 1) +
        (Real.exp (2 * u * xfn r) * (2 * u * (xfn r / (2 * r))) +
          Real.exp (xfn r) * (xfn r / (2 * r))) /
          (Real.exp (2 * u * xfn r) + Real.exp (xfn r)) -
        xfn r / (2 * r) -
        Real.exp (2 * u * xfn r) * (2 * u * (xfn r / (2 * r))) /
          (Real.exp (2 * u * xfn r) - 1)) r := by
    refine (((((hasDerivAt_const r (Real.log u)).add hL1).add hL2).sub h_xfn).sub
      hL3).congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, g]
  refine (hg.congr_of_eventuallyEq h_ev).congr_deriv ?_
  simp only [diffF_apply]
  set x := xfn r
  have hx_def : l * Real.sqrt (r / D) = x := rfl
  set b := Real.exp x
  set a := Real.exp (2 * u * x)
  have hb1 : b - 1 ≠ 0 := hb1_r
  have hab : b + a ≠ 0 := by dsimp [b, a]; positivity
  have ha1 : a - 1 ≠ 0 := ha2m1_r
  have hmul1 : 2 * l * Real.sqrt (r / D) = ((2 : ℕ) : ℝ) * x := by dsimp [x, xfn]; ring
  have hmul2 : 2 * u * l * Real.sqrt (r / D) = 2 * u * x := by dsimp [x, xfn]; ring
  have hmul4 : 4 * u * l * Real.sqrt (r / D) = ((2 : ℕ) : ℝ) * (2 * u * x) := by
    dsimp [x, xfn]; ring
  rw [hmul1, hmul2, hmul4, hx_def, Real.exp_nat_mul, Real.exp_nat_mul]
  change 0 + b * (x / (2 * r)) / (b - 1) +
      (a * (2 * u * (x / (2 * r))) + b * (x / (2 * r))) / (a + b) -
      x / (2 * r) - a * (2 * u * (x / (2 * r))) / (a - 1) =
    -(1 / r) * (1 / (a - 1)) *
      (x * (b ^ 2 - a ^ 2 + (1 - 2 * u) * a * (1 - b ^ 2)) / (2 * (b - 1) * (b + a)))
  have hab' : a + b ≠ 0 := by rw [add_comm]; exact hab
  field_simp [hr.ne', hb1, hab, hab', ha1]
  ring

/-- Recovery of Eq. `(18)` (`diffResetRightMFPT`) from Eq. `(10)`. -/
theorem diffResetUncondMFPT_add_deriv_eq_right {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hr : 0 < r) :
    diffResetUncondMFPT D l u r +
      deriv (fun ρ ↦ Real.log ((Real.sinh (u * l * Real.sqrt (ρ / D)) +
          Real.sinh ((1 - u) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh (u * l * Real.sqrt (ρ / D)) / (u * Real.sinh (l * Real.sqrt (ρ / D)))))) r =
      diffResetRightMFPT D l u r := by
  rw [(hasDerivAt_log_rightRatio hD hl hu hr).deriv, diffResetRightMFPT_apply]
  ring

/-- Recovery of Eq. `(19)` (`diffResetLeftMFPT`) from Eq. `(10)`. -/
theorem diffResetUncondMFPT_add_deriv_eq_left {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hr : 0 < r) :
    diffResetUncondMFPT D l u r +
      deriv (fun ρ ↦ Real.log ((Real.sinh (u * l * Real.sqrt (ρ / D)) +
          Real.sinh ((1 - u) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh ((1 - u) * l * Real.sqrt (ρ / D)) /
          ((1 - u) * Real.sinh (l * Real.sqrt (ρ / D)))))) r =
      diffResetLeftMFPT D l u r := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have h := diffResetUncondMFPT_add_deriv_eq_right hD hl hu' hr
  rw [← diffResetLeftMFPT_eq_right hD hl hr hu, diffResetUncondMFPT_one_sub] at h
  have hfun : (fun ρ ↦ Real.log ((Real.sinh ((1 - u) * l * Real.sqrt (ρ / D)) +
      Real.sinh ((1 - (1 - u)) * l * Real.sqrt (ρ / D))) /
      Real.sinh (l * Real.sqrt (ρ / D)) /
      (Real.sinh ((1 - u) * l * Real.sqrt (ρ / D)) /
        ((1 - u) * Real.sinh (l * Real.sqrt (ρ / D)))))) =
      (fun ρ ↦ Real.log ((Real.sinh (u * l * Real.sqrt (ρ / D)) +
        Real.sinh ((1 - u) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh ((1 - u) * l * Real.sqrt (ρ / D)) /
          ((1 - u) * Real.sinh (l * Real.sqrt (ρ / D)))))) := by
    ext ρ
    rw [sub_sub_cancel, add_comm (Real.sinh ((1 - u) * l * Real.sqrt (ρ / D)))]
  rwa [hfun] at h

/-! ## 4. Positivity and Zero-Resetting-Rate Consistency -/

private lemma cosh_sub_cosh (a b : ℝ) :
    Real.cosh a - Real.cosh b = 2 * Real.sinh ((a + b) / 2) * Real.sinh ((a - b) / 2) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((a + b) / 2)) * Real.exp (-((a - b) / 2)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-((a + b) / 2)) * Real.exp ((a - b) / 2) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← h1, ← h2, ← h3, ← h4]; ring

private lemma diffResetUncondMFPT_eq_sinh_div {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r) :
    let x := l * Real.sqrt (r / D)
    diffResetUncondMFPT D l u r = (l ^ 2 / D) *
      (2 * Real.sinh ((1 - u) * x / 2) * Real.sinh (u * x / 2) /
        (x ^ 2 * Real.cosh ((1 - 2 * u) * x / 2))) := by
  intro x
  have hx : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hr_eq : r = D * x ^ 2 / l ^ 2 := by
    dsimp [x]; rw [mul_pow, Real.sq_sqrt (div_pos hr hD).le]; field_simp [hD.ne', hl.ne']
  have hsub : Real.cosh (Real.sqrt (r / D) * l / 2) -
      Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) =
      2 * Real.sinh ((1 - u) * x / 2) * Real.sinh (u * x / 2) := by
    rw [cosh_sub_cosh,
      show (Real.sqrt (r / D) * l / 2 + (1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) / 2 =
        (1 - u) * x / 2 by dsimp [x]; ring,
      show (Real.sqrt (r / D) * l / 2 - (1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) / 2 =
        u * x / 2 by dsimp [x]; ring]
  have hcosh_ne : Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) ≠ 0 :=
    (Real.cosh_pos _).ne'
  have hsub1 : Real.cosh (Real.sqrt (r / D) * l / 2) /
      Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) - 1 =
      (Real.cosh (Real.sqrt (r / D) * l / 2) -
        Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u))) /
      Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) := by field_simp [hcosh_ne]
  have hcosh_eq : Real.cosh ((1 / 2) * Real.sqrt (r / D) * l * (1 - 2 * u)) =
      Real.cosh ((1 - 2 * u) * x / 2) := by congr 1; dsimp [x]; ring
  simp only [diffResetUncondMFPT_apply]
  rw [hsub1, hsub, hcosh_eq, hr_eq]
  field_simp [hx.ne', hD.ne', hl.ne', (Real.cosh_pos ((1 - 2 * u) * x / 2)).ne']

/-- The unconditional resetting mean first-passage time is strictly positive for `u ∈ (0, 1)` and
`r > 0`. -/
theorem diffResetUncondMFPT_pos {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hr : 0 < r) :
    0 < diffResetUncondMFPT D l u r := by
  rw [diffResetUncondMFPT_eq_sinh_div hD hl hr]
  have hx : 0 < l * Real.sqrt (r / D) := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hsh1 : 0 < Real.sinh ((1 - u) * (l * Real.sqrt (r / D)) / 2) :=
    Real.sinh_pos_iff.mpr (by nlinarith [hu.2])
  have hsh2 : 0 < Real.sinh (u * (l * Real.sqrt (r / D)) / 2) :=
    Real.sinh_pos_iff.mpr (by nlinarith [hu.1])
  have hcosh : 0 < Real.cosh ((1 - 2 * u) * (l * Real.sqrt (r / D)) / 2) := Real.cosh_pos _
  positivity

private lemma sinh_mul_le_mul_sinh {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.sinh x := by
  let g : ℝ → ℝ := fun t ↦ c * Real.sinh t - Real.sinh (c * t)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := ht.le
    have hderiv : HasDerivAt g (c * Real.cosh t - Real.cosh (c * t) * c) t := by
      have h1 := (Real.hasDerivAt_sinh t).const_mul c
      have h2 := ((hasDerivAt_id t).const_mul c).sinh
      refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [Pi.sub_apply, id_eq, g]
      · dsimp only [id_eq]; ring
    rw [hderiv.deriv]
    have hle : Real.cosh (c * t) ≤ Real.cosh t := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hc0 ht0), abs_of_nonneg ht0]
      exact mul_le_of_le_one_left ht0 hc1
    nlinarith
  have h0 : g 0 ≤ g x := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [g] at h0
  simp only [mul_zero, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma diffF_div_exp_eq_sinh {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : 0 < u) (hr : 0 < r) :
    let x := l * Real.sqrt (r / D)
    (1 / (Real.exp (2 * u * x) - 1)) * diffF D l u r =
      x * (Real.sinh ((1 - 2 * u) * x) - (1 - 2 * u) * Real.sinh x) /
        (8 * Real.sinh (x / 2) * Real.sinh (u * x) * Real.cosh ((1 - 2 * u) * x / 2)) := by
  intro x
  have hx : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  set E := Real.exp (x / 2)
  set A := Real.exp (u * x)
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 < A := Real.exp_pos _
  have hexp1 : Real.exp x = E ^ 2 := by dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp2 : Real.exp (2 * x) = E ^ 4 := by dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp2u : Real.exp (2 * u * x) = A ^ 2 := by dsimp [A]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp4u : Real.exp (4 * u * x) = A ^ 4 := by dsimp [A]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsh_half : Real.sinh (x / 2) = (E - E⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hsh_ux : Real.sinh (u * x) = (A - A⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hsh_x : Real.sinh x = (E ^ 2 - (E ^ 2)⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg, hexp1]
  have hsh_12u : Real.sinh ((1 - 2 * u) * x) = (E ^ 2 / A ^ 2 - A ^ 2 / E ^ 2) / 2 := by
    rw [Real.sinh_eq, show (1 - 2 * u) * x = x - 2 * u * x by ring, Real.exp_sub,
      show -(x - 2 * u * x) = 2 * u * x - x by ring, Real.exp_sub, hexp1, hexp2u]
  have hcosh_12u : Real.cosh ((1 - 2 * u) * x / 2) = (E / A + A / E) / 2 := by
    rw [Real.cosh_eq, show (1 - 2 * u) * x / 2 = x / 2 - u * x by ring, Real.exp_sub,
      show -(x / 2 - u * x) = u * x - x / 2 by ring, Real.exp_sub]
  simp only [diffF_apply]
  have h2ux : 2 * u * l * Real.sqrt (r / D) = 2 * u * x := by dsimp [x]; ring
  have h2x : 2 * l * Real.sqrt (r / D) = 2 * x := by dsimp [x]; ring
  have h4ux : 4 * u * l * Real.sqrt (r / D) = 4 * u * x := by dsimp [x]; ring
  rw [show l * Real.sqrt (r / D) = x from rfl, h2ux, h2x, h4ux, hexp1, hexp2, hexp2u, hexp4u,
    hsh_half, hsh_ux, hsh_x, hsh_12u, hcosh_12u]
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (half_pos hx)
  have hA1 : 1 < A := Real.one_lt_exp_iff.mpr (mul_pos hu hx)
  have hE2m1 : E ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by nlinarith)
  have hA2m1 : A ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by nlinarith)
  have hEm1 : E - E⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans (inv_lt_one_of_one_lt₀ hE1) hE1))
  have hAm1 : A - A⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans (inv_lt_one_of_one_lt₀ hA1) hA1))
  have hEA : E ^ 2 + A ^ 2 ≠ 0 := by positivity
  have hEA' : E / A + A / E ≠ 0 := by positivity
  field_simp
  ring

/-- For `u ∈ (0, 1/2]`, the conditional right-exit resetting MFPT is strictly positive. -/
theorem diffResetRightMFPT_pos_of_le_half {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) (hr : 0 < r) :
    0 < diffResetRightMFPT D l u r := by
  have hT := diffResetUncondMFPT_pos hD hl ⟨hu0, by linarith⟩ hr
  rw [diffResetRightMFPT_apply]
  have hx : 0 < l * Real.sqrt (r / D) := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hF_nonpos : (1 / (Real.exp (2 * u * (l * Real.sqrt (r / D))) - 1)) * diffF D l u r ≤ 0 := by
    rw [diffF_div_exp_eq_sinh hD hl hu0 hr]
    have hsh_le := sinh_mul_le_mul_sinh (show 0 ≤ 1 - 2 * u by linarith) (by linarith) hx.le
    have hnum := mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr hsh_le)
    have h1 : 0 < Real.sinh (l * Real.sqrt (r / D) / 2) := Real.sinh_pos_iff.mpr (half_pos hx)
    have h2 : 0 < Real.sinh (u * (l * Real.sqrt (r / D))) :=
      Real.sinh_pos_iff.mpr (mul_pos hu0 hx)
    have h3 : 0 < Real.cosh ((1 - 2 * u) * (l * Real.sqrt (r / D)) / 2) := Real.cosh_pos _
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  rw [show 2 * u * l * Real.sqrt (r / D) = 2 * u * (l * Real.sqrt (r / D)) by ring]
  nlinarith [div_pos one_pos hr]

/-- For `u ∈ [1/2, 1)`, the conditional left-exit resetting MFPT is strictly positive. -/
theorem diffResetLeftMFPT_pos_of_half_le {D l u r : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu_half : 1 / 2 ≤ u) (hu1 : u < 1) (hr : 0 < r) :
    0 < diffResetLeftMFPT D l u r := by
  rw [diffResetLeftMFPT_eq_right hD hl hr ⟨by linarith, hu1⟩]
  exact diffResetRightMFPT_pos_of_le_half hD hl (sub_pos.mpr hu1) (by linarith) hr

private lemma tendsto_mul_ne_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun y : ℝ ↦ c * y) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc0 : Continuous (fun y : ℝ ↦ c * y) := by fun_prop
    simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_ne_zero hc hy

private lemma tendsto_cosh_mul_zero (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.cosh (c * x)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun x : ℝ ↦ Real.cosh (c * x)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_sinh_div_self :
    Tendsto (fun y : ℝ ↦ Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  simpa [Real.sinh_zero, div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma tendsto_sinh_sub_self_div_cube :
    Tendsto (fun y : ℝ ↦ (Real.sinh y - y) / y ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have h1 : Tendsto (fun y : ℝ ↦ Real.sinh y / (6 * y)) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have h := tendsto_sinh_div_self.const_mul (1 / 6 : ℝ)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have h2 : Tendsto (fun y : ℝ ↦ (Real.cosh y - 1) / (3 * y ^ 2)) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f' := Real.sinh) (g' := fun y ↦ 6 * y) ?_ ?_ ?_ ?_ ?_ h1
    · exact Eventually.of_forall fun y ↦ (Real.hasDerivAt_cosh y).sub_const 1
    · exact Eventually.of_forall fun y ↦ by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 y).const_mul 3).congr_deriv (by ring)
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact mul_ne_zero (by norm_num) hy
    · have hc : Continuous (fun y : ℝ ↦ Real.cosh y - 1) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hc : Continuous (fun y : ℝ ↦ 3 * y ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun y ↦ Real.cosh y - 1) (g' := fun y ↦ 3 * y ^ 2) ?_ ?_ ?_ ?_ ?_ h2
  · exact Eventually.of_forall fun y ↦ (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
  · exact Eventually.of_forall fun y ↦ by simpa using (hasDerivAt_pow 3 y).congr_deriv (by ring)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  · have hc : Continuous (fun y : ℝ ↦ Real.sinh y - y) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hc : Continuous (fun y : ℝ ↦ y ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_alpha_x {D l : ℝ} (hD : 0 < D) (hl : 0 < l) :
    Tendsto (fun r ↦ l * Real.sqrt (r / D)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun r : ℝ ↦ l * Real.sqrt (r / D)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))).ne'

private lemma tendsto_sinh_div_self_mul {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun y : ℝ ↦ Real.sinh (c * y) / y) (𝓝[≠] 0) (𝓝 c) := by
  have h1 := (tendsto_sinh_div_self.comp (tendsto_mul_ne_zero hc)).const_mul c
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y _
  simp only [Function.comp_apply]
  field_simp [hc]

private lemma tendsto_sinh_lin_comb_div_cube (c : ℝ) :
    Tendsto (fun y : ℝ ↦ (Real.sinh (c * y) - c * Real.sinh y) / y ^ 3)
      (𝓝[≠] 0) (𝓝 ((c ^ 3 - c) / 6)) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Real.sinh_zero, sub_self, zero_div]
    rw [show ((0 : ℝ) ^ 3 - 0) / 6 = 0 by norm_num]
    exact tendsto_const_nhds
  · have hlim : Tendsto
        (fun y : ℝ ↦ c ^ 3 * ((Real.sinh (c * y) - c * y) / (c * y) ^ 3) -
          c * ((Real.sinh y - y) / y ^ 3))
        (𝓝[≠] 0) (𝓝 (c ^ 3 * (1 / 6) - c * (1 / 6))) :=
      ((tendsto_sinh_sub_self_div_cube.comp (tendsto_mul_ne_zero hc)).const_mul (c ^ 3)).sub
        (tendsto_sinh_sub_self_div_cube.const_mul c)
    rw [show c ^ 3 * (1 / 6) - c * (1 / 6) = (c ^ 3 - c) / 6 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    field_simp [hc, hy]
    ring

/-- As the resetting rate `r → 0⁺`, the unconditional resetting MFPT recovers the unreset
unconditional MFPT `diffUncondMean`. -/
theorem tendsto_diffResetUncondMFPT_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (diffResetUncondMFPT D l u) (𝓝[>] 0) (𝓝 (diffUncondMean D l u)) := by
  have hlim1 := tendsto_sinh_div_self_mul (show (1 - u) / 2 ≠ 0 by linarith [hu.2])
  have hlim2 := tendsto_sinh_div_self_mul (show u / 2 ≠ 0 by linarith [hu.1])
  have hcomb : Tendsto
      (fun x : ℝ ↦ (l ^ 2 / D) *
        (2 * (Real.sinh ((1 - u) / 2 * x) / x) * (Real.sinh (u / 2 * x) / x) /
          Real.cosh ((1 - 2 * u) / 2 * x)))
      (𝓝[≠] 0) (𝓝 (diffUncondMean D l u)) := by
    rw [show diffUncondMean D l u = (l ^ 2 / D) * (2 * ((1 - u) / 2) * (u / 2) / 1) by
      rw [diffUncondMean_apply]; ring]
    exact (((hlim1.const_mul 2).mul hlim2).div (tendsto_cosh_mul_zero _) one_ne_zero).const_mul _
  refine (hcomb.comp (tendsto_alpha_x hD hl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply]
  rw [diffResetUncondMFPT_eq_sinh_div hD hl hr]
  have hx0 : l * Real.sqrt (r / D) ≠ 0 := (mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))).ne'
  rw [show (1 - u) * (l * Real.sqrt (r / D)) / 2 = (1 - u) / 2 * (l * Real.sqrt (r / D)) by ring,
    show u * (l * Real.sqrt (r / D)) / 2 = u / 2 * (l * Real.sqrt (r / D)) by ring,
    show (1 - 2 * u) * (l * Real.sqrt (r / D)) / 2 =
      (1 - 2 * u) / 2 * (l * Real.sqrt (r / D)) by ring]
  field_simp [hx0]

/-- As the resetting rate `r → 0⁺`, the conditional right-exit resetting MFPT recovers the unreset
conditional right-exit MFPT `diffRightMean`. -/
theorem tendsto_diffResetRightMFPT_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (diffResetRightMFPT D l u) (𝓝[>] 0) (𝓝 (diffRightMean D l u)) := by
  have hden : Tendsto
      (fun x : ℝ ↦ 8 * (Real.sinh (1 / 2 * x) / x) * (Real.sinh (u * x) / x) *
        Real.cosh ((1 - 2 * u) / 2 * x))
      (𝓝[≠] 0) (𝓝 (8 * (1 / 2) * u * 1)) :=
    (((tendsto_sinh_div_self_mul (by norm_num)).const_mul 8).mul
      (tendsto_sinh_div_self_mul hu.1.ne')).mul (tendsto_cosh_mul_zero _)
  have hden0 : 8 * (1 / 2 : ℝ) * u * 1 ≠ 0 := by linarith [hu.1]
  have hF_lim : Tendsto
      (fun x : ℝ ↦ (l ^ 2 / D) *
        (((Real.sinh ((1 - 2 * u) * x) - (1 - 2 * u) * Real.sinh x) / x ^ 3) /
          (8 * (Real.sinh (1 / 2 * x) / x) * (Real.sinh (u * x) / x) *
            Real.cosh ((1 - 2 * u) / 2 * x))))
      (𝓝[≠] 0)
      (𝓝 ((l ^ 2 / D) * (((1 - 2 * u) ^ 3 - (1 - 2 * u)) / 6 / (8 * (1 / 2) * u * 1)))) :=
    ((tendsto_sinh_lin_comb_div_cube (1 - 2 * u)).div hden hden0).const_mul (l ^ 2 / D)
  have hsub := (tendsto_diffResetUncondMFPT_zero hD hl hu).sub (hF_lim.comp (tendsto_alpha_x hD hl))
  have htarget : diffUncondMean D l u -
      (l ^ 2 / D) * (((1 - 2 * u) ^ 3 - (1 - 2 * u)) / 6 / (8 * (1 / 2) * u * 1)) =
      diffRightMean D l u := by
    rw [diffUncondMean_apply, diffRightMean_apply]
    have hu0 : u ≠ 0 := hu.1.ne'
    field_simp; ring
  rw [htarget] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, diffResetRightMFPT_apply]
  rw [show 2 * u * l * Real.sqrt (r / D) = 2 * u * (l * Real.sqrt (r / D)) by ring,
    mul_assoc (1 / r), diffF_div_exp_eq_sinh hD hl hu.1 hr]
  set x := l * Real.sqrt (r / D)
  have hx_pos : 0 < x := mul_pos hl (Real.sqrt_pos.mpr (div_pos hr hD))
  have hr_eq : r = D * x ^ 2 / l ^ 2 := by
    dsimp [x]; rw [mul_pow, Real.sq_sqrt (div_pos hr hD).le]; field_simp [hD.ne', hl.ne']
  have hsh1 : Real.sinh (x / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hx_pos)).ne'
  have hsh2 : Real.sinh (u * x) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hu.1 hx_pos)).ne'
  have hcosh : Real.cosh ((1 - 2 * u) * x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hr_eq, show 1 / 2 * x = x / 2 by ring,
    show (1 - 2 * u) / 2 * x = (1 - 2 * u) * x / 2 by ring]
  field_simp [hx_pos.ne', hD.ne', hl.ne', hsh1, hsh2, hcosh]

/-- As the resetting rate `r → 0⁺`, the conditional left-exit resetting MFPT recovers the unreset
conditional left-exit MFPT `diffLeftMean`. -/
theorem tendsto_diffResetLeftMFPT_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (diffResetLeftMFPT D l u) (𝓝[>] 0) (𝓝 (diffLeftMean D l u)) := by
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have h := tendsto_diffResetRightMFPT_zero hD hl hu'
  rw [← diffLeftMean_eq_right] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (diffResetLeftMFPT_eq_right hD hl hr hu).symm

end Papers.arxiv_2502_09127
