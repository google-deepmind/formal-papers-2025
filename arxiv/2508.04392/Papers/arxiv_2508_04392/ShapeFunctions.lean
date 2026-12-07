module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shape Functions and One-Dimensional Grid Partitions

Formalization of the trigonometric and quintic shape functions `shapeS` and `shapeP` together with
the interlacing one-dimensional grid partitions from Section 2 of *Explicit Construction of
Approximate Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`).

## Main declarations

* `shapeS`: trigonometric shape function `S(z) = z - sin(2πz) / (2π)` (Eq. (2.1)), with
  smoothness, integer shift equivariance, strict monotonicity, and derivative bounds.
* `shapeP`: quintic polynomial shape function `P(z) = z³ (6z² - 15z + 10)` (Eq. (2.3)),
  with normalized integral representation `shapeP_eq_integral_div`, rational preservation
  `shapeP_rat` (Remark 2.1), strict monotonicity on `[0, 1]`, and sharp derivative bounds.
* `gridStep`, `gridGap`, `gridT`, `gridTDelta`, `gapSet`, `intervalSet`, `blockSet`: grid step
  `h = 1 / N`, gap `δ = 1 / N²`, interlacing nodes, gaps, intervals, and blocks (Eq. (2.5),
  Eq. (2.6)), plus floor characterization lemmas.

## Source correspondence

* Eq. (2.1), Eq. (2.2): `shapeS` and its value, monotonicity, and derivative lemmas.
* Eq. (2.3), Eq. (2.4), Remark 2.1 (`Rmk:PS`): `shapeP`, `shapeP_eq_integral_div`,
  `shapeP_rat`, and derivative bounds.
* Eq. (2.5), Eq. (2.6): `gridStep`, `gridGap`, `gridT`, `gridTDelta`, `gapSet`,
  `intervalSet`, `blockSet`.

## Formalization Notes

None for the shape functions and grid definitions.
-/

public section

namespace Papers.arxiv_2508_04392

open Set
open scoped ContDiff

/-! ### Trigonometric shape function `S` -/

/-- Smeared-out trigonometric shape function `S(z) = z - sin(2πz) / (2π)`. -/
@[nolint defsWithUnderscore]
noncomputable def shapeS (z : ℝ) : ℝ :=
  z - Real.sin (2 * Real.pi * z) / (2 * Real.pi)

theorem shapeS_def :
    shapeS = fun z ↦ z - Real.sin (2 * Real.pi * z) / (2 * Real.pi) := by rfl

@[simp]
theorem shapeS_apply (z : ℝ) :
    shapeS z = z - Real.sin (2 * Real.pi * z) / (2 * Real.pi) := by rfl

/-- Value of `shapeS` at `0`. -/
theorem shapeS_zero : shapeS 0 = 0 := by
  simp

/-- Value of `shapeS` at `1`. -/
theorem shapeS_one : shapeS 1 = 1 := by
  simp

/-- Value of `shapeS` at `1 / 2`. -/
theorem shapeS_half : shapeS (1 / 2) = 1 / 2 := by
  rw [shapeS_apply, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  norm_num

/-- Integer translation equivariance of `shapeS`. -/
theorem shapeS_add_int (z : ℝ) (k : ℤ) : shapeS (z + k) = shapeS z + k := by
  have hmul : 2 * Real.pi * (z + k) = 2 * Real.pi * z + (k : ℝ) * (2 * Real.pi) := by ring
  rw [shapeS_apply, shapeS_apply, hmul, Real.sin_add_int_mul_two_pi]
  ring

/-- Unit translation equivariance of `shapeS`. -/
theorem shapeS_add_one (z : ℝ) : shapeS (z + 1) = shapeS z + 1 := by
  simpa using shapeS_add_int z 1

/-- `shapeS` is smooth of arbitrary order `n`. -/
theorem shapeS_contDiff (n : ℕ∞ω) : ContDiff ℝ n shapeS := by
  rw [shapeS_def]
  exact contDiff_id.sub ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- Exact first derivative of `shapeS`. -/
theorem hasDerivAt_shapeS (z : ℝ) :
    HasDerivAt shapeS (1 - Real.cos (2 * Real.pi * z)) z := by
  rw [shapeS_def]
  have hlin : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * w) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id' z).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (2 * Real.pi * w) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * z) * (2 * Real.pi) / (2 * Real.pi)) z :=
    (hlin.sin).div_const (2 * Real.pi)
  have hcancel : Real.cos (2 * Real.pi * z) * (2 * Real.pi) / (2 * Real.pi) =
      Real.cos (2 * Real.pi * z) :=
    mul_div_cancel_right₀ _ Real.two_pi_pos.ne'
  rw [hcancel] at hsin
  exact (hasDerivAt_id' z).sub hsin

/-- Pointwise formula for `deriv shapeS`. -/
theorem deriv_shapeS (z : ℝ) : deriv shapeS z = 1 - Real.cos (2 * Real.pi * z) :=
  (hasDerivAt_shapeS z).deriv

/-- Derivative of `shapeS` vanishes at `0`. -/
theorem deriv_shapeS_zero : deriv shapeS 0 = 0 := by
  simp [deriv_shapeS]

/-- Derivative of `shapeS` vanishes at `1`. -/
theorem deriv_shapeS_one : deriv shapeS 1 = 0 := by
  simp [deriv_shapeS]

/-- Exact second derivative of `shapeS` via `HasDerivAt (deriv shapeS)`. -/
theorem hasDerivAt_deriv_shapeS (z : ℝ) :
    HasDerivAt (deriv shapeS) (2 * Real.pi * Real.sin (2 * Real.pi * z)) z := by
  have hfn : deriv shapeS = fun w ↦ 1 - Real.cos (2 * Real.pi * w) := funext deriv_shapeS
  rw [hfn]
  have hlin : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * w) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id' z).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun w : ℝ ↦ 1 - Real.cos (2 * Real.pi * w))
      (0 - (-Real.sin (2 * Real.pi * z) * (2 * Real.pi))) z :=
    (hasDerivAt_const z (1 : ℝ)).sub hlin.cos
  convert hcos using 1
  ring

/-- Pointwise formula for `iteratedDeriv 2 shapeS`. -/
theorem iteratedDeriv_two_shapeS (z : ℝ) :
    iteratedDeriv 2 shapeS z = 2 * Real.pi * Real.sin (2 * Real.pi * z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_shapeS z).deriv

/-- Second derivative of `shapeS` vanishes at `0`. -/
theorem iteratedDeriv_two_shapeS_zero : iteratedDeriv 2 shapeS 0 = 0 := by
  simp [iteratedDeriv_two_shapeS]

/-- Second derivative of `shapeS` vanishes at `1`. -/
theorem iteratedDeriv_two_shapeS_one : iteratedDeriv 2 shapeS 1 = 0 := by
  simp [iteratedDeriv_two_shapeS]

private lemma shapeS_strictMonoOn_unit_shift (k : ℤ) :
    StrictMonoOn shapeS (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (shapeS_contDiff 1).continuous.continuousOn
    fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [deriv_shapeS, sub_pos]
  refine (Real.cos_le_one _).lt_of_ne fun hcos ↦ ?_
  rcases (Real.cos_eq_one_iff _).1 hcos with ⟨m, hm⟩
  have hzm : z = m := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    exact mul_left_cancel₀ h2pi (by linarith)
  have hkm1 : k < m := by exact_mod_cast hzm ▸ hz.1
  have hmk1 : m < k + 1 := by exact_mod_cast hzm ▸ hz.2
  omega

/-- `shapeS` is strictly increasing on all of `ℝ`. -/
theorem shapeS_strictMono : StrictMono shapeS := by
  intro a b hab
  let m : ℤ := ⌊a⌋
  let k : ℤ := ⌊b⌋
  have hma : (m : ℝ) ≤ a := Int.floor_le a
  have ham : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
  have hkb : (k : ℝ) ≤ b := Int.floor_le b
  have hbk : b < (k : ℝ) + 1 := Int.lt_floor_add_one b
  have hmk : m ≤ k := Int.floor_mono hab.le
  rcases eq_or_lt_of_le hmk with hEq | hlt
  · exact shapeS_strictMonoOn_unit_shift m ⟨hma, ham.le⟩ ⟨hEq ▸ hkb, hEq ▸ hbk.le⟩ hab
  · have hstep1 : shapeS a < shapeS ((m : ℝ) + 1) :=
      shapeS_strictMonoOn_unit_shift m ⟨hma, ham.le⟩ ⟨by linarith, le_rfl⟩ ham
    have hm1 : shapeS ((m : ℝ) + 1) = (m : ℝ) + 1 := by
      have : ((m : ℝ) + 1) = 0 + ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, shapeS_add_int, shapeS_zero]
    have hk0 : shapeS (k : ℝ) = (k : ℝ) := by
      rw [← zero_add (k : ℝ), shapeS_add_int, shapeS_zero, zero_add]
    have hstep2 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hstep3 : shapeS (k : ℝ) ≤ shapeS b :=
      (shapeS_strictMonoOn_unit_shift k).monotoneOn ⟨le_rfl, by linarith⟩ ⟨hkb, hbk.le⟩ hkb
    linarith

/-- `shapeS` maps `[0, 1]` into `[0, 1]`. -/
theorem shapeS_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) : shapeS z ∈ Icc 0 1 :=
  ⟨shapeS_zero ▸ shapeS_strictMono.monotone hz.1,
    shapeS_one ▸ shapeS_strictMono.monotone hz.2⟩

/-- First derivative of `shapeS` is everywhere nonnegative. -/
theorem shapeS_deriv_nonneg (z : ℝ) : 0 ≤ deriv shapeS z := by
  rw [deriv_shapeS, sub_nonneg]
  exact Real.cos_le_one _

/-- First derivative of `shapeS` is bounded above by `2`. -/
theorem shapeS_deriv_le (z : ℝ) : deriv shapeS z ≤ 2 := by
  rw [deriv_shapeS]
  linarith [Real.neg_one_le_cos (2 * Real.pi * z)]

/-- Second derivative of `shapeS` has absolute value at most `2π`. -/
theorem abs_shapeS_deriv2_le (z : ℝ) : |iteratedDeriv 2 shapeS z| ≤ 2 * Real.pi := by
  rw [iteratedDeriv_two_shapeS, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_le_of_le_one_right Real.two_pi_pos.le (Real.abs_sin_le_one _)

/-! ### Quintic polynomial shape function `P` -/

/-- Quintic polynomial shape function `P(z) = z³ (6z² - 15z + 10)`. -/
@[nolint defsWithUnderscore]
def shapeP (z : ℝ) : ℝ :=
  z ^ 3 * (6 * z ^ 2 - 15 * z + 10)

theorem shapeP_def : shapeP = fun z ↦ z ^ 3 * (6 * z ^ 2 - 15 * z + 10) := by rfl

@[simp]
theorem shapeP_apply (z : ℝ) : shapeP z = z ^ 3 * (6 * z ^ 2 - 15 * z + 10) := by rfl

/-- Value of `shapeP` at `0`. -/
theorem shapeP_zero : shapeP 0 = 0 := by
  simp

/-- Value of `shapeP` at `1`. -/
theorem shapeP_one : shapeP 1 = 1 := by
  norm_num

/-- Value of `shapeP` at `1 / 2`. -/
theorem shapeP_half : shapeP (1 / 2) = 1 / 2 := by
  norm_num

/-- `shapeP` maps rationals to rationals. -/
theorem shapeP_rat (q : ℚ) : ∃ r : ℚ, shapeP q = r :=
  ⟨q ^ 3 * (6 * q ^ 2 - 15 * q + 10), by simp⟩

/-- `shapeP` is smooth of arbitrary order `n`. -/
theorem shapeP_contDiff (n : ℕ∞ω) : ContDiff ℝ n shapeP := by
  rw [shapeP_def]
  exact (contDiff_id.pow 3).mul
    (((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).add
      contDiff_const)

/-- Exact first derivative of `shapeP`. -/
theorem hasDerivAt_shapeP (z : ℝ) :
    HasDerivAt shapeP (30 * z ^ 2 * (1 - z) ^ 2) z := by
  rw [shapeP_def]
  have h1 := hasDerivAt_pow 3 z
  have h2 := (((hasDerivAt_pow 2 z).const_mul 6).sub ((hasDerivAt_id' z).const_mul 15)).add_const 10
  exact (h1.mul h2).congr_deriv (by dsimp; ring)

/-- Normalized integral representation of `shapeP` on `[0, z]`. -/
theorem shapeP_eq_integral_div (z : ℝ) :
    (∫ τ in (0 : ℝ)..z, τ ^ 2 * (1 - τ) ^ 2) /
      (∫ τ in (0 : ℝ)..1, τ ^ 2 * (1 - τ) ^ 2) = shapeP z := by
  have hantideriv : ∀ x : ℝ,
      HasDerivAt (fun w ↦ shapeP w / 30) (x ^ 2 * (1 - x) ^ 2) x := fun x ↦
    ((hasDerivAt_shapeP x).div_const 30).congr_deriv (by ring)
  have hint : ∀ b : ℝ, IntervalIntegrable (fun τ : ℝ ↦ τ ^ 2 * (1 - τ) ^ 2)
      MeasureTheory.volume 0 b := fun b ↦ (by fun_prop : Continuous _).intervalIntegrable 0 b
  have hiz : ∫ τ in (0 : ℝ)..z, τ ^ 2 * (1 - τ) ^ 2 = shapeP z / 30 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hantideriv x) (hint z),
      shapeP_zero, zero_div, sub_zero]
  have hi1 : ∫ τ in (0 : ℝ)..1, τ ^ 2 * (1 - τ) ^ 2 = 1 / 30 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hantideriv x) (hint 1),
      shapeP_one, shapeP_zero, zero_div, sub_zero]
  rw [hiz, hi1]
  ring

/-- Pointwise formula for `deriv shapeP`. -/
theorem deriv_shapeP (z : ℝ) : deriv shapeP z = 30 * z ^ 2 * (1 - z) ^ 2 :=
  (hasDerivAt_shapeP z).deriv

/-- Derivative of `shapeP` vanishes at `0`. -/
theorem deriv_shapeP_zero : deriv shapeP 0 = 0 := by
  simp [deriv_shapeP]

/-- Derivative of `shapeP` vanishes at `1`. -/
theorem deriv_shapeP_one : deriv shapeP 1 = 0 := by
  simp [deriv_shapeP]

/-- Exact second derivative of `shapeP` via `HasDerivAt (deriv shapeP)`. -/
theorem hasDerivAt_deriv_shapeP (z : ℝ) :
    HasDerivAt (deriv shapeP) (60 * z * (z - 1) * (2 * z - 1)) z := by
  have hfn : deriv shapeP = fun w ↦ 30 * w ^ 2 * (1 - w) ^ 2 := funext deriv_shapeP
  rw [hfn]
  have ha := (hasDerivAt_pow 2 z).const_mul 30
  have hb := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).fun_pow 2
  exact (ha.mul hb).congr_deriv (by dsimp; ring)

/-- Pointwise formula for `iteratedDeriv 2 shapeP`. -/
theorem iteratedDeriv_two_shapeP (z : ℝ) :
    iteratedDeriv 2 shapeP z = 60 * z * (z - 1) * (2 * z - 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_shapeP z).deriv

/-- Second derivative of `shapeP` vanishes at `0`. -/
theorem iteratedDeriv_two_shapeP_zero : iteratedDeriv 2 shapeP 0 = 0 := by
  simp [iteratedDeriv_two_shapeP]

/-- Second derivative of `shapeP` vanishes at `1`. -/
theorem iteratedDeriv_two_shapeP_one : iteratedDeriv 2 shapeP 1 = 0 := by
  simp [iteratedDeriv_two_shapeP]

/-- `shapeP` is strictly increasing on `[0, 1]`. -/
theorem shapeP_strictMonoOn : StrictMonoOn shapeP (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (shapeP_contDiff 1).continuous.continuousOn
    fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [deriv_shapeP]
  have hz0 : 0 < z := hz.1
  have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
  positivity

/-- `shapeP` maps `[0, 1]` into `[0, 1]`. -/
theorem shapeP_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) : shapeP z ∈ Icc 0 1 :=
  ⟨shapeP_zero ▸ shapeP_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ hz hz.1,
    shapeP_one ▸ shapeP_strictMonoOn.monotoneOn hz ⟨zero_le_one, le_rfl⟩ hz.2⟩

/-- First derivative of `shapeP` on `[0, 1]` is bounded above by `15 / 8`. -/
theorem shapeP_deriv_le {z : ℝ} (hz : z ∈ Icc 0 1) : deriv shapeP z ≤ 15 / 8 := by
  rw [deriv_shapeP]
  have h1 : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have h2 : 0 ≤ (2 * z - 1) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h2 (by linarith : 0 ≤ 1 + 4 * (z * (1 - z)))]

/-- Second derivative of `shapeP` on `[0, 1]` has absolute value at most `10 / √3`. -/
theorem abs_shapeP_deriv2_le {z : ℝ} (hz : z ∈ Icc 0 1) :
    |iteratedDeriv 2 shapeP z| ≤ 10 / Real.sqrt 3 := by
  rw [iteratedDeriv_two_shapeP]
  let t : ℝ := (2 * z - 1) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    dsimp [t]
    nlinarith [hz.1, hz.2]
  have hid : (60 * z * (z - 1) * (2 * z - 1)) ^ 2 +
      (25 / 3) * (1 - 3 * t) ^ 2 * (4 - 3 * t) = 100 / 3 := by
    dsimp [t]; ring
  have hnonneg : 0 ≤ (25 / 3 : ℝ) * (1 - 3 * t) ^ 2 * (4 - 3 * t) := by
    have h4 : 0 ≤ 4 - 3 * t := by linarith
    positivity
  have hsq : (60 * z * (z - 1) * (2 * z - 1)) ^ 2 ≤ (10 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hrhs : 0 ≤ 10 / Real.sqrt 3 := by positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hrhs)

/-! ### Grids, blocks, gaps, and intervals -/

/-- Grid step size `h = 1 / N`. -/
@[nolint defsWithUnderscore]
noncomputable def gridStep (N : ℕ) : ℝ :=
  1 / (N : ℝ)

theorem gridStep_def : gridStep = fun (N : ℕ) ↦ 1 / (N : ℝ) := by rfl

theorem gridStep_apply (N : ℕ) : gridStep N = 1 / (N : ℝ) := by rfl

/-- Grid gap size `δ = 1 / N²`. -/
@[nolint defsWithUnderscore]
noncomputable def gridGap (N : ℕ) : ℝ :=
  1 / ((N : ℝ) ^ 2)

theorem gridGap_def : gridGap = fun (N : ℕ) ↦ 1 / ((N : ℝ) ^ 2) := by rfl

theorem gridGap_apply (N : ℕ) : gridGap N = 1 / ((N : ℝ) ^ 2) := by rfl

/-- Left grid endpoint `t_j = j * h`. -/
@[nolint defsWithUnderscore]
noncomputable def gridT (N : ℕ) (j : ℤ) : ℝ :=
  (j : ℝ) * gridStep N

theorem gridT_def : gridT = fun (N : ℕ) (j : ℤ) ↦ (j : ℝ) * gridStep N := by rfl

theorem gridT_apply (N : ℕ) (j : ℤ) : gridT N j = (j : ℝ) * gridStep N := by rfl

/-- Gap right endpoint `t_j^δ = t_j + δ`. -/
@[nolint defsWithUnderscore]
noncomputable def gridTDelta (N : ℕ) (j : ℤ) : ℝ :=
  gridT N j + gridGap N

theorem gridTDelta_def : gridTDelta = fun (N : ℕ) (j : ℤ) ↦ gridT N j + gridGap N := by rfl

theorem gridTDelta_apply (N : ℕ) (j : ℤ) : gridTDelta N j = gridT N j + gridGap N := by rfl

/-- Closed gap `G^j = [t_j, t_j^δ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gapSet (N : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridT N j) (gridTDelta N j)

theorem gapSet_def : gapSet = fun (N : ℕ) (j : ℤ) ↦ Icc (gridT N j) (gridTDelta N j) := by rfl

theorem gapSet_apply (N : ℕ) (j : ℤ) : gapSet N j = Icc (gridT N j) (gridTDelta N j) := by rfl

/-- Closed sub-interval `I^j = [t_j^δ, t_{j+1}]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def intervalSet (N : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridTDelta N j) (gridT N (j + 1))

theorem intervalSet_def :
    intervalSet = fun (N : ℕ) (j : ℤ) ↦ Icc (gridTDelta N j) (gridT N (j + 1)) := by rfl

theorem intervalSet_apply (N : ℕ) (j : ℤ) :
    intervalSet N j = Icc (gridTDelta N j) (gridT N (j + 1)) := by rfl

/-- Closed block `B^j = [t_j, t_{j+1}]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockSet (N : ℕ) (j : ℤ) : Set ℝ :=
  Icc (gridT N j) (gridT N (j + 1))

theorem blockSet_def :
    blockSet = fun (N : ℕ) (j : ℤ) ↦ Icc (gridT N j) (gridT N (j + 1)) := by rfl

theorem blockSet_apply (N : ℕ) (j : ℤ) :
    blockSet N j = Icc (gridT N j) (gridT N (j + 1)) := by rfl

/-- Positivity of `gridStep N` for `1 ≤ N`. -/
theorem gridStep_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gridStep N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridStep_apply]
  positivity

/-- Positivity of `gridGap N` for `1 ≤ N`. -/
theorem gridGap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gridGap N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridGap_apply]
  positivity

/-- Strict inequality `δ < h` for `2 ≤ N`. -/
theorem gridGap_lt_gridStep {N : ℕ} (hN : 2 ≤ N) : gridGap N < gridStep N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < N := by linarith
  rw [gridGap_apply, gridStep_apply, one_div_lt_one_div (pow_pos hNpos 2) hNpos]
  nlinarith

/-- Step identity `t_{j+1} = t_j + h`. -/
theorem gridT_add_one (N : ℕ) (j : ℤ) : gridT N (j + 1) = gridT N j + gridStep N := by
  simp only [gridT_apply, Int.cast_add, Int.cast_one]
  ring

/-- Strict inequality `t_j^δ < t_{j+1}` for `2 ≤ N`. -/
theorem gridTDelta_lt_gridT_succ {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    gridTDelta N j < gridT N (j + 1) := by
  rw [gridTDelta_apply, gridT_add_one]
  linarith [gridGap_lt_gridStep hN]

/-- Strict inequality `t_j < t_j^δ` for `1 ≤ N`. -/
theorem gridT_lt_gridTDelta {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    gridT N j < gridTDelta N j := by
  rw [gridTDelta_apply]
  linarith [gridGap_pos hN]

/-- Floor bracket `t_{⌊t N⌋} ≤ t < t_{⌊t N⌋ + 1}` for `1 ≤ N`. -/
theorem gridT_floor_bounds {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    gridT N ⌊t * (N : ℝ)⌋ ≤ t ∧ t < gridT N (⌊t * (N : ℝ)⌋ + 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hN'.ne'
  refine ⟨?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right (Int.floor_le (t * (N : ℝ))) hN'.le
    rw [gridT_apply, gridStep_apply]
    field_simp [hNne] at hdiv ⊢
    exact hdiv
  · have hdiv := div_lt_div_of_pos_right (Int.lt_floor_add_one (t * (N : ℝ))) hN'
    rw [gridT_apply, gridStep_apply, Int.cast_add, Int.cast_one]
    field_simp [hNne] at hdiv ⊢
    exact hdiv

/-- Uniqueness of `⌊t N⌋ = j` for `t ∈ [t_j, t_{j+1})`. -/
theorem floor_mul_eq_of_Ico {N : ℕ} (hN : 1 ≤ N) {j : ℤ} {t : ℝ}
    (ht1 : gridT N j ≤ t) (ht2 : t < gridT N (j + 1)) : ⌊t * (N : ℝ)⌋ = j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hN'.ne'
  rw [Int.floor_eq_iff]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right ht1 hN'.le
    rw [gridT_apply, gridStep_apply] at h1
    field_simp [hNne] at h1
    linarith
  · have h2 := mul_lt_mul_of_pos_right ht2 hN'
    rw [gridT_apply, gridStep_apply, Int.cast_add, Int.cast_one] at h2
    field_simp [hNne] at h2
    linarith

end Papers.arxiv_2508_04392

end
