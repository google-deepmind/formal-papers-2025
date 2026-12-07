module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
public import Papers.arxiv_2502_06035.LightConeGeometry
public import Papers.arxiv_2502_06035.CubicElliptic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Lorentz Rotation Groups, Killing Fields, and Soliton Axis Symmetries in `𝔼₁³`

This module formalizes the one-parameter Lorentz rotation groups around the time-like, space-like,
and light-like axes in `𝔼₁³`, Lemma 2.2 on Killing vector fields in light-cone polar coordinates,
proper orthochronous Lorentz isometries and axis alignment, the universal soliton axis-curvature
conservation law (both forward and converse), Frenet curve uniqueness, and periodicity-induced
Lorentz rotations, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.timelikeRotMatrix_mul`,
  `Papers.arxiv_2502_06035.spacelikeRotMatrix_mul`,
  `Papers.arxiv_2502_06035.lightlikeRotMatrix_mul`: group laws, Lorentz isometry, determinant,
  cross-product preservation, cone preservation, fixed axes, and infinitesimal Killing generators.
* `Papers.arxiv_2502_06035.killingTimelike_lightConePolar`,
  `Papers.arxiv_2502_06035.killingSpacelike_lightConePolar`,
  `Papers.arxiv_2502_06035.killingLightlike_lightConePolar`: Lemma 2.2.
* `Papers.arxiv_2502_06035.IsProperOrthochronousLorentz`,
  `Papers.arxiv_2502_06035.exists_lorentz_align_timelike`,
  `Papers.arxiv_2502_06035.exists_lorentz_align_lightlike`,
  `Papers.arxiv_2502_06035.exists_lorentz_align_spacelike`: proper orthochronous Lorentz
  isometries, frame/soliton preservation, stabilizer classification, and axis alignment.
* `Papers.arxiv_2502_06035.soliton_axis_conservation`,
  `Papers.arxiv_2502_06035.soliton_axis_of_curvatureODE`,
  `Papers.arxiv_2502_06035.hasLightConeFrenet_unique`,
  `Papers.arxiv_2502_06035.existsUnique_lorentz_periodic`: universal soliton axis-curvature
  conservation laws, Frenet uniqueness, and periodicity-implies-Lorentz-rotation theorems.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 2
  (rotation matrices (2.7), Lemma 2.2 `lem=kf`) and Section 4 (axis alignment, soliton axis
  invariance, and periodic rotation symmetry).
-/

public section

namespace Papers.arxiv_2502_06035

open Matrix Real Set
open scoped ContDiff

/-! ### 1. One-parameter Lorentz rotation groups and Killing generators (equation (2.7)) -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Identity at parameter `0` for elliptic Lorentz rotations around `(1, 0, 0)`. -/
@[simp] theorem timelikeRotMatrix_zero : timelikeRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timelikeRotMatrix_def]

/-- Group law for elliptic Lorentz rotations around `(1, 0, 0)`. -/
theorem timelikeRotMatrix_mul (w₁ w₂ : ℝ) :
    timelikeRotMatrix w₁ * timelikeRotMatrix w₂ = timelikeRotMatrix (w₁ + w₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timelikeRotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

/-- Inverse law for elliptic Lorentz rotations around `(1, 0, 0)`. -/
@[simp] theorem timelikeRotMatrix_mul_neg (w : ℝ) :
    timelikeRotMatrix w * timelikeRotMatrix (-w) = 1 := by
  rw [timelikeRotMatrix_mul, add_neg_cancel, timelikeRotMatrix_zero]

/-- Action composition law for `timelikeRotMatrix`. -/
theorem timelikeRotMatrix_mulVec_mulVec (w₁ w₂ : ℝ) (v : Fin 3 → ℝ) :
    (timelikeRotMatrix w₁).mulVec ((timelikeRotMatrix w₂).mulVec v) =
      (timelikeRotMatrix (w₁ + w₂)).mulVec v := by
  rw [Matrix.mulVec_mulVec, timelikeRotMatrix_mul]

/-- Iterated action of `timelikeRotMatrix w` equals action at `n * w`. -/
theorem timelikeRotMatrix_mulVec_iterate (w : ℝ) (n : ℕ) (v : Fin 3 → ℝ) :
    ((timelikeRotMatrix w).mulVec)^[n] v = (timelikeRotMatrix (n * w)).mulVec v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, timelikeRotMatrix_mulVec_mulVec]
    congr 2; push_cast; ring

/-- `timelikeRotMatrix w` preserves the Lorentzian inner product `lorentzInner3`. -/
theorem lorentzInner3_timelikeRotMatrix (w : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 ((timelikeRotMatrix w).mulVec u) ((timelikeRotMatrix w).mulVec v) =
      lorentzInner3 u v := by
  simp only [timelikeRotMatrix_mulVec, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two]
  have hsc := sin_sq_add_cos_sq w
  linear_combination (u 1 * v 1 + u 2 * v 2) * hsc

/-- Determinant of `timelikeRotMatrix w` equals `1`. -/
@[simp] theorem timelikeRotMatrix_det (w : ℝ) : (timelikeRotMatrix w).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [timelikeRotMatrix_def, Matrix.of_apply]
  have hsc := sin_sq_add_cos_sq w
  linear_combination hsc

/-- `timelikeRotMatrix w` preserves `lorentzCross3`. -/
theorem timelikeRotMatrix_mulVec_cross (w : ℝ) (u v : Fin 3 → ℝ) :
    (timelikeRotMatrix w).mulVec (lorentzCross3 u v) =
      lorentzCross3 ((timelikeRotMatrix w).mulVec u) ((timelikeRotMatrix w).mulVec v) := by
  have hsc := sin_sq_add_cos_sq w
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [timelikeRotMatrix_mulVec, lorentzCross3_zero, vec3_zero, vec3_one, vec3_two]
    linear_combination -(u 2 * v 1 - u 1 * v 2) * hsc
  · simp only [timelikeRotMatrix_mulVec, lorentzCross3_one, lorentzCross3_two,
      vec3_zero, vec3_one, vec3_two]
    ring
  · simp only [timelikeRotMatrix_mulVec, lorentzCross3_one, lorentzCross3_two,
      vec3_zero, vec3_one, vec3_two]
    ring

/-- `timelikeRotMatrix w` preserves the right light-cone `LC*`. -/
theorem timelikeRotMatrix_mem_rightLightCone (w : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ rightLightCone) :
    (timelikeRotMatrix w).mulVec x ∈ rightLightCone := by
  rw [mem_rightLightCone_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simpa [timelikeRotMatrix_mulVec] using hx.1
  · rw [lorentzInner3_timelikeRotMatrix, hx.2]

/-- `timelikeRotMatrix w` fixes the time-like axis `(1, 0, 0)`. -/
theorem timelikeRotMatrix_mulVec_axis (w : ℝ) :
    (timelikeRotMatrix w).mulVec (vec3 1 0 0) = vec3 1 0 0 := by
  ext i; fin_cases i <;> simp

/-- Identity at parameter `0` for hyperbolic Lorentz boosts around `(0, 0, 1)`. -/
@[simp] theorem spacelikeRotMatrix_zero : spacelikeRotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spacelikeRotMatrix_def]

/-- Group law for hyperbolic Lorentz boosts around `(0, 0, 1)`. -/
theorem spacelikeRotMatrix_mul (w₁ w₂ : ℝ) :
    spacelikeRotMatrix w₁ * spacelikeRotMatrix w₂ = spacelikeRotMatrix (w₁ + w₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spacelikeRotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, cosh_add, sinh_add] <;> ring

/-- Inverse law for hyperbolic Lorentz boosts around `(0, 0, 1)`. -/
@[simp] theorem spacelikeRotMatrix_mul_neg (w : ℝ) :
    spacelikeRotMatrix w * spacelikeRotMatrix (-w) = 1 := by
  rw [spacelikeRotMatrix_mul, add_neg_cancel, spacelikeRotMatrix_zero]

/-- Action composition law for `spacelikeRotMatrix`. -/
theorem spacelikeRotMatrix_mulVec_mulVec (w₁ w₂ : ℝ) (v : Fin 3 → ℝ) :
    (spacelikeRotMatrix w₁).mulVec ((spacelikeRotMatrix w₂).mulVec v) =
      (spacelikeRotMatrix (w₁ + w₂)).mulVec v := by
  rw [Matrix.mulVec_mulVec, spacelikeRotMatrix_mul]

/-- Iterated action of `spacelikeRotMatrix w` equals action at `n * w`. -/
theorem spacelikeRotMatrix_mulVec_iterate (w : ℝ) (n : ℕ) (v : Fin 3 → ℝ) :
    ((spacelikeRotMatrix w).mulVec)^[n] v = (spacelikeRotMatrix (n * w)).mulVec v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, spacelikeRotMatrix_mulVec_mulVec]
    congr 2; push_cast; ring

/-- `spacelikeRotMatrix w` preserves `lorentzInner3`. -/
theorem lorentzInner3_spacelikeRotMatrix (w : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 ((spacelikeRotMatrix w).mulVec u) ((spacelikeRotMatrix w).mulVec v) =
      lorentzInner3 u v := by
  simp only [spacelikeRotMatrix_mulVec, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two]
  have hch := cosh_sq_sub_sinh_sq w
  linear_combination (-u 0 * v 0 + u 1 * v 1) * hch

/-- Determinant of `spacelikeRotMatrix w` equals `1`. -/
@[simp] theorem spacelikeRotMatrix_det (w : ℝ) : (spacelikeRotMatrix w).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [spacelikeRotMatrix_def, Matrix.of_apply]
  have hch := cosh_sq_sub_sinh_sq w
  linear_combination hch

/-- `spacelikeRotMatrix w` preserves `lorentzCross3`. -/
theorem spacelikeRotMatrix_mulVec_cross (w : ℝ) (u v : Fin 3 → ℝ) :
    (spacelikeRotMatrix w).mulVec (lorentzCross3 u v) =
      lorentzCross3 ((spacelikeRotMatrix w).mulVec u) ((spacelikeRotMatrix w).mulVec v) := by
  have hch := cosh_sq_sub_sinh_sq w
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [spacelikeRotMatrix_mulVec, lorentzCross3_zero, lorentzCross3_one,
      vec3_zero, vec3_one, vec3_two]
    ring
  · simp only [spacelikeRotMatrix_mulVec, lorentzCross3_zero, lorentzCross3_one,
      vec3_zero, vec3_one, vec3_two]
    ring
  · simp only [spacelikeRotMatrix_mulVec, lorentzCross3_two, vec3_zero, vec3_one, vec3_two]
    linear_combination -(u 0 * v 1 - u 1 * v 0) * hch

/-- `spacelikeRotMatrix w` preserves the right light-cone `LC*`. -/
theorem spacelikeRotMatrix_mem_rightLightCone (w : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ rightLightCone) :
    (spacelikeRotMatrix w).mulVec x ∈ rightLightCone := by
  rw [mem_rightLightCone_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [spacelikeRotMatrix_mulVec, vec3_zero]
    have hxsq : x 1 ^ 2 ≤ x 0 ^ 2 := by
      have h := hx.2
      rw [lorentzInner3_apply] at h
      nlinarith [sq_nonneg (x 2)]
    have habs : |x 1| ≤ x 0 := by
      rw [← abs_of_pos hx.1]
      exact sq_le_sq.mp hxsq
    have hch : |sinh w| < cosh w := by
      have h1 : sinh w ^ 2 < cosh w ^ 2 := by linarith [cosh_sq_sub_sinh_sq w]
      have h2 : |sinh w| < |cosh w| := sq_lt_sq.mp h1
      rwa [abs_of_pos (cosh_pos w)] at h2
    have hmul : |sinh w * x 1| < cosh w * x 0 := by
      rw [abs_mul]
      calc |sinh w| * |x 1| ≤ |sinh w| * x 0 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ < cosh w * x 0 := mul_lt_mul_of_pos_right hch hx.1
    linarith [(abs_lt.mp hmul).1]
  · rw [lorentzInner3_spacelikeRotMatrix, hx.2]

/-- `spacelikeRotMatrix w` fixes the space-like axis `(0, 0, 1)`. -/
theorem spacelikeRotMatrix_mulVec_axis (w : ℝ) :
    (spacelikeRotMatrix w).mulVec (vec3 0 0 1) = vec3 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- Identity at parameter `0` for parabolic Lorentz null-rotations around `(1, 1, 0)`. -/
@[simp] theorem lightlikeRotMatrix_zero : lightlikeRotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lightlikeRotMatrix_def]

/-- Group law for parabolic Lorentz null-rotations around `(1, 1, 0)`. -/
theorem lightlikeRotMatrix_mul (w₁ w₂ : ℝ) :
    lightlikeRotMatrix w₁ * lightlikeRotMatrix w₂ = lightlikeRotMatrix (w₁ + w₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lightlikeRotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Inverse law for parabolic Lorentz null-rotations around `(1, 1, 0)`. -/
@[simp] theorem lightlikeRotMatrix_mul_neg (w : ℝ) :
    lightlikeRotMatrix w * lightlikeRotMatrix (-w) = 1 := by
  rw [lightlikeRotMatrix_mul, add_neg_cancel, lightlikeRotMatrix_zero]

/-- Action composition law for `lightlikeRotMatrix`. -/
theorem lightlikeRotMatrix_mulVec_mulVec (w₁ w₂ : ℝ) (v : Fin 3 → ℝ) :
    (lightlikeRotMatrix w₁).mulVec ((lightlikeRotMatrix w₂).mulVec v) =
      (lightlikeRotMatrix (w₁ + w₂)).mulVec v := by
  rw [Matrix.mulVec_mulVec, lightlikeRotMatrix_mul]

/-- Iterated action of `lightlikeRotMatrix w` equals action at `n * w`. -/
theorem lightlikeRotMatrix_mulVec_iterate (w : ℝ) (n : ℕ) (v : Fin 3 → ℝ) :
    ((lightlikeRotMatrix w).mulVec)^[n] v = (lightlikeRotMatrix (n * w)).mulVec v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lightlikeRotMatrix_mulVec_mulVec]
    congr 2; push_cast; ring

/-- `lightlikeRotMatrix w` preserves `lorentzInner3`. -/
theorem lorentzInner3_lightlikeRotMatrix (w : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 ((lightlikeRotMatrix w).mulVec u) ((lightlikeRotMatrix w).mulVec v) =
      lorentzInner3 u v := by
  simp only [lightlikeRotMatrix_mulVec, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two]
  ring

/-- Determinant of `lightlikeRotMatrix w` equals `1`. -/
@[simp] theorem lightlikeRotMatrix_det (w : ℝ) : (lightlikeRotMatrix w).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [lightlikeRotMatrix_def, Matrix.of_apply]
  ring

/-- `lightlikeRotMatrix w` preserves `lorentzCross3`. -/
theorem lightlikeRotMatrix_mulVec_cross (w : ℝ) (u v : Fin 3 → ℝ) :
    (lightlikeRotMatrix w).mulVec (lorentzCross3 u v) =
      lorentzCross3 ((lightlikeRotMatrix w).mulVec u) ((lightlikeRotMatrix w).mulVec v) := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [lightlikeRotMatrix_mulVec, lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two,
      vec3_zero, vec3_one, vec3_two] <;> ring

/-- `lightlikeRotMatrix w` preserves the right light-cone `LC*`. -/
theorem lightlikeRotMatrix_mem_rightLightCone (w : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ rightLightCone) :
    (lightlikeRotMatrix w).mulVec x ∈ rightLightCone := by
  rw [mem_rightLightCone_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [lightlikeRotMatrix_mulVec, vec3_zero]
    have hnull := hx.2
    rw [lorentzInner3_apply] at hnull
    by_cases h01 : x 0 = x 1
    · have hx2 : x 2 = 0 := by nlinarith
      rw [h01, hx2]
      linarith [hx.1]
    · have hdiff : 0 < x 0 - x 1 := by
        have hsq : x 1 ^ 2 ≤ x 0 ^ 2 := by nlinarith [sq_nonneg (x 2)]
        have hle : x 1 ≤ x 0 := by
          have := sq_le_sq.mp hsq
          rw [abs_of_pos hx.1] at this
          linarith [(abs_le.mp this).2]
        exact lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm (sub_ne_zero.mpr h01))
      have hprod : 2 * (x 0 - x 1) * ((1 + w ^ 2 / 2) * x 0 - w ^ 2 / 2 * x 1 + w * x 2) =
          (x 0 - x 1) ^ 2 + (w * (x 0 - x 1) + x 2) ^ 2 := by
        linear_combination -hnull
      nlinarith [sq_pos_of_pos hdiff, sq_nonneg (w * (x 0 - x 1) + x 2)]
  · rw [lorentzInner3_lightlikeRotMatrix, hx.2]

/-- `lightlikeRotMatrix w` fixes the light-like axis `(1, 1, 0)`. -/
theorem lightlikeRotMatrix_mulVec_axis (w : ℝ) :
    (lightlikeRotMatrix w).mulVec (vec3 1 1 0) = vec3 1 1 0 := by
  ext i; fin_cases i <;> simp

/-- Infinitesimal generator of `timelikeRotMatrix` at `w = 0` is `killingTimelike`. -/
theorem hasDerivAt_timelikeRotMatrix_mulVec_zero (p : Fin 3 → ℝ) :
    HasDerivAt (fun w ↦ (timelikeRotMatrix w).mulVec p) (killingTimelike p) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [timelikeRotMatrix_mulVec, vec3_zero, killingTimelike_apply]
    exact hasDerivAt_const 0 (p 0)
  · simp only [timelikeRotMatrix_mulVec, vec3_one, killingTimelike_apply]
    have h := ((hasDerivAt_cos 0).mul_const (p 1)).sub ((hasDerivAt_sin 0).mul_const (p 2))
    convert h using 1; simp
  · simp only [timelikeRotMatrix_mulVec, vec3_two, killingTimelike_apply]
    have h := ((hasDerivAt_sin 0).mul_const (p 1)).add ((hasDerivAt_cos 0).mul_const (p 2))
    convert h using 1; simp

/-- Infinitesimal generator of `spacelikeRotMatrix` at `w = 0` is `killingSpacelike`. -/
theorem hasDerivAt_spacelikeRotMatrix_mulVec_zero (p : Fin 3 → ℝ) :
    HasDerivAt (fun w ↦ (spacelikeRotMatrix w).mulVec p) (killingSpacelike p) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [spacelikeRotMatrix_mulVec, vec3_zero, killingSpacelike_apply]
    have h := ((hasDerivAt_cosh 0).mul_const (p 0)).add ((hasDerivAt_sinh 0).mul_const (p 1))
    convert h using 1; simp
  · simp only [spacelikeRotMatrix_mulVec, vec3_one, killingSpacelike_apply]
    have h := ((hasDerivAt_sinh 0).mul_const (p 0)).add ((hasDerivAt_cosh 0).mul_const (p 1))
    convert h using 1; simp
  · simp only [spacelikeRotMatrix_mulVec, vec3_two, killingSpacelike_apply]
    exact hasDerivAt_const 0 (p 2)

/-- Infinitesimal generator of `lightlikeRotMatrix` at `w = 0` is `killingLightlike`. -/
theorem hasDerivAt_lightlikeRotMatrix_mulVec_zero (p : Fin 3 → ℝ) :
    HasDerivAt (fun w ↦ (lightlikeRotMatrix w).mulVec p) (killingLightlike p) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 : ℝ)
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [lightlikeRotMatrix_mulVec, vec3_zero, killingLightlike_apply]
    have h := (((hsq.const_add 1).mul_const (p 0)).sub (hsq.mul_const (p 1))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (p 2))
    convert h using 1
    ring
  · simp only [lightlikeRotMatrix_mulVec, vec3_one, killingLightlike_apply]
    have h := ((hsq.mul_const (p 0)).add ((hsq.const_sub 1).mul_const (p 1))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (p 2))
    convert h using 1
    ring
  · simp only [lightlikeRotMatrix_mulVec, vec3_two, killingLightlike_apply]
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (p 0)).sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const (p 1))).add_const (p 2)
    convert h using 1
    ring

/-- Cross-product representation `killingTimelike p = (1, 0, 0) ×_L p`. -/
theorem killingTimelike_eq_cross (p : Fin 3 → ℝ) :
    killingTimelike p = lorentzCross3 (vec3 1 0 0) p := by
  ext i; fin_cases i <;> simp

/-- Cross-product representation `killingSpacelike p = (0, 0, 1) ×_L p`. -/
theorem killingSpacelike_eq_cross (p : Fin 3 → ℝ) :
    killingSpacelike p = lorentzCross3 (vec3 0 0 1) p := by
  ext i; fin_cases i <;> simp

/-- Cross-product representation `killingLightlike p = (-1, -1, 0) ×_L p`. -/
theorem killingLightlike_eq_cross (p : Fin 3 → ℝ) :
    killingLightlike p = lorentzCross3 (vec3 (-1) (-1) 0) p := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp; ring

/-! ### 2. Lemma 2.2: Killing vector fields on `LC*` in polar coordinates -/

/-- Radial coordinate basis vector `∂_ψ (lightConePolar ψ θ) = polarCoordVec ψ θ 1 0`. -/
theorem hasDerivAt_lightConePolar_psi (ψ θ : ℝ) :
    HasDerivAt (fun t ↦ lightConePolar t θ) (polarCoordVec ψ θ 1 0) ψ := by
  rw [hasDerivAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simpa [lightConePolar_zero, polarCoordVec_apply] using hasDerivAt_id' ψ
  · simpa [lightConePolar_one, polarCoordVec_apply] using (hasDerivAt_id' ψ).mul_const (cos θ)
  · simpa [lightConePolar_two, polarCoordVec_apply] using (hasDerivAt_id' ψ).mul_const (sin θ)

/-- Angular coordinate basis vector `∂_θ (lightConePolar ψ θ) = polarCoordVec ψ θ 0 1`. -/
theorem hasDerivAt_lightConePolar_theta (ψ θ : ℝ) :
    HasDerivAt (fun t ↦ lightConePolar ψ t) (polarCoordVec ψ θ 0 1) θ := by
  rw [hasDerivAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simpa [lightConePolar_zero, polarCoordVec_apply] using hasDerivAt_const θ ψ
  · have h := (hasDerivAt_cos θ).const_mul ψ
    convert h using 1
    · ext t; exact lightConePolar_one ψ t
    · simp
  · have h := (hasDerivAt_sin θ).const_mul ψ
    convert h using 1
    · ext t; exact lightConePolar_two ψ t
    · simp

/-- Lemma 2.2, part 1: `-z ∂_y + y ∂_z = ∂_θ` on `LC*`. -/
theorem killingTimelike_lightConePolar (ψ θ : ℝ) :
    killingTimelike (lightConePolar ψ θ) = polarCoordVec ψ θ 0 1 := by
  ext i; fin_cases i <;> simp

/-- Lemma 2.2, part 2: `y ∂_x + x ∂_y = ψ cos θ ∂_ψ - sin θ ∂_θ` on `LC*`. -/
theorem killingSpacelike_lightConePolar (ψ θ : ℝ) :
    killingSpacelike (lightConePolar ψ θ) = polarCoordVec ψ θ (ψ * cos θ) (-sin θ) := by
  have hsc := sin_sq_add_cos_sq θ
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [killingSpacelike_apply, lightConePolar_one, polarCoordVec_apply, vec3_zero]
    ring
  · simp only [killingSpacelike_apply, lightConePolar_zero, polarCoordVec_apply, vec3_one]
    linear_combination -ψ * hsc
  · simp only [killingSpacelike_apply, polarCoordVec_apply, vec3_two]
    ring

/-- Lemma 2.2, part 3:
`z ∂_x + z ∂_y + (x - y) ∂_z = ψ sin θ ∂_ψ - (1 - cos θ) ∂_θ` on `LC*`. -/
theorem killingLightlike_lightConePolar (ψ θ : ℝ) :
    killingLightlike (lightConePolar ψ θ) = polarCoordVec ψ θ (ψ * sin θ) (-(1 - cos θ)) := by
  have hsc := sin_sq_add_cos_sq θ
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [killingLightlike_apply, lightConePolar_two, polarCoordVec_apply, vec3_zero]
    ring
  · simp only [killingLightlike_apply, lightConePolar_two, polarCoordVec_apply, vec3_one]
    ring
  · simp only [killingLightlike_apply, lightConePolar_zero, lightConePolar_one,
      polarCoordVec_apply, vec3_two]
    linear_combination -ψ * hsc

/-! ### 3. Proper orthochronous Lorentz isometries, frame preservation, and axis alignment -/

/-- Proper orthochronous Lorentz isometry in `𝔼₁³`: a `3 × 3` real matrix preserving the
Lorentzian inner product, the pseudo-vector product `lorentzCross3`, and the right light-cone
`LC*`. -/
structure IsProperOrthochronousLorentz (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- Preservation of `lorentzInner3`. -/
  preserves_inner : ∀ u v, lorentzInner3 (A.mulVec u) (A.mulVec v) = lorentzInner3 u v
  /-- Preservation of `lorentzCross3` (orientation). -/
  preserves_cross : ∀ u v, A.mulVec (lorentzCross3 u v) = lorentzCross3 (A.mulVec u) (A.mulVec v)
  /-- Orthochronous preservation of the right light-cone `LC*`. -/
  preserves_cone : ∀ x, x ∈ rightLightCone → A.mulVec x ∈ rightLightCone

/-- The identity matrix is a proper orthochronous Lorentz isometry. -/
theorem isProperOrthochronousLorentz_one : IsProperOrthochronousLorentz 1 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ hx ↦ by simpa using hx⟩

/-- Composition of proper orthochronous Lorentz isometries is a proper orthochronous Lorentz
isometry. -/
theorem IsProperOrthochronousLorentz.mul {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) (hB : IsProperOrthochronousLorentz B) :
    IsProperOrthochronousLorentz (A * B) :=
  ⟨fun u v ↦ by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA.preserves_inner,
      hB.preserves_inner],
   fun u v ↦ by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hB.preserves_cross, hA.preserves_cross],
   fun x hx ↦ by rw [← Matrix.mulVec_mulVec]; exact hA.preserves_cone _ (hB.preserves_cone x hx)⟩

/-- `timelikeRotMatrix w` is a proper orthochronous Lorentz isometry. -/
theorem isProperOrthochronousLorentz_timelikeRotMatrix (w : ℝ) :
    IsProperOrthochronousLorentz (timelikeRotMatrix w) :=
  ⟨lorentzInner3_timelikeRotMatrix w, timelikeRotMatrix_mulVec_cross w,
    fun _ hx ↦ timelikeRotMatrix_mem_rightLightCone w hx⟩

/-- `spacelikeRotMatrix w` is a proper orthochronous Lorentz isometry. -/
theorem isProperOrthochronousLorentz_spacelikeRotMatrix (w : ℝ) :
    IsProperOrthochronousLorentz (spacelikeRotMatrix w) :=
  ⟨lorentzInner3_spacelikeRotMatrix w, spacelikeRotMatrix_mulVec_cross w,
    fun _ hx ↦ spacelikeRotMatrix_mem_rightLightCone w hx⟩

/-- `lightlikeRotMatrix w` is a proper orthochronous Lorentz isometry. -/
theorem isProperOrthochronousLorentz_lightlikeRotMatrix (w : ℝ) :
    IsProperOrthochronousLorentz (lightlikeRotMatrix w) :=
  ⟨lorentzInner3_lightlikeRotMatrix w, lightlikeRotMatrix_mulVec_cross w,
    fun _ hx ↦ lightlikeRotMatrix_mem_rightLightCone w hx⟩

/-- Two `3 × 3` matrices agreeing on a light-cone Frenet basis `{r, T, Y}` are equal. -/
theorem matrix_eq_of_mulVec_eq_on_frame {A B : Matrix (Fin 3) (Fin 3) ℝ} {r T Y : Fin 3 → ℝ}
    (hr : lorentzInner3 r r = 0) (hT : lorentzInner3 T T = 1) (hY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1)
    (h1 : A.mulVec r = B.mulVec r) (h2 : A.mulVec T = B.mulVec T)
    (h3 : A.mulVec Y = B.mulVec Y) : A = B := by
  have hvec : ∀ v : Fin 3 → ℝ, A.mulVec v = B.mulVec v := by
    intro v
    rw [lightConeFrame_expand hr hT hY hrT hTY hrY v]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2, h3]
  ext i j
  have h := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Differentiation of a matrix-applied curve `t ↦ A.mulVec (f t)`. -/
theorem hasDerivAt_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ}
    {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ A.mulVec (f t)) (A.mulVec f') s := by
  rw [hasDerivAt_pi] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hf 0).const_mul (A i 0)).add ((hf 1).const_mul (A i 1))).add ((hf 2).const_mul (A i 2))

/-- Smoothness of a matrix-applied curve `t ↦ A.mulVec (f t)`. -/
theorem contDiff_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) {n : WithTop ℕ∞} {f : ℝ → Fin 3 → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun t ↦ A.mulVec (f t)) := by
  rw [contDiff_pi] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((contDiff_const.mul (hf 0)).add (contDiff_const.mul (hf 1))).add
    (contDiff_const.mul (hf 2)))

/-- Proper orthochronous Lorentz isometries preserve light-cone Frenet frames and curvature
`k_g`. -/
theorem IsProperOrthochronousLorentz.hasLightConeFrenet {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) :
    HasLightConeFrenet (fun s ↦ A.mulVec (r s)) (fun s ↦ A.mulVec (T s))
      (fun s ↦ A.mulVec (Y s)) kg where
  mem_rightLightCone s := hA.preserves_cone _ (hLC.mem_rightLightCone s)
  inner_T_self s := by rw [hA.preserves_inner, hLC.inner_T_self]
  inner_Y_self s := by rw [hA.preserves_inner, hLC.inner_Y_self]
  inner_r_T s := by rw [hA.preserves_inner, hLC.inner_r_T]
  inner_T_Y s := by rw [hA.preserves_inner, hLC.inner_T_Y]
  inner_r_Y s := by rw [hA.preserves_inner, hLC.inner_r_Y]
  hasDerivAt_r s := hasDerivAt_mulVec A (hLC.hasDerivAt_r s)
  hasDerivAt_T s := by
    convert hasDerivAt_mulVec A (hLC.hasDerivAt_T s) using 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  hasDerivAt_Y s := by
    convert hasDerivAt_mulVec A (hLC.hasDerivAt_Y s) using 1
    rw [Matrix.mulVec_smul]

/-- Proper orthochronous Lorentz isometries map a soliton axis `v` to `A.mulVec v`. -/
theorem IsProperOrthochronousLorentz.soliton_axis {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) {r T : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {v : Fin 3 → ℝ}
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) (s : ℝ) :
    deriv kg s • A.mulVec (r s) - kg s • A.mulVec (T s) =
      lorentzCross3 (A.mulVec v) (A.mulVec (r s)) := by
  rw [← hA.preserves_cross, ← hAxis s, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Proper orthochronous Lorentz isometries preserve `IsLightConeSolitonCurve`. -/
theorem IsProperOrthochronousLorentz.isLightConeSolitonCurve {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hSol : IsLightConeSolitonCurve r T Y kg) :
    IsLightConeSolitonCurve (fun s ↦ A.mulVec (r s)) (fun s ↦ A.mulVec (T s))
      (fun s ↦ A.mulVec (Y s)) kg where
  contDiff_r := contDiff_mulVec A hSol.contDiff_r
  contDiff_T := contDiff_mulVec A hSol.contDiff_T
  contDiff_Y := contDiff_mulVec A hSol.contDiff_Y
  contDiff_kg := hSol.contDiff_kg
  frenet := hA.hasLightConeFrenet hSol.frenet
  exists_axis := by
    rcases hSol.exists_axis with ⟨v, hv⟩
    exact ⟨A.mulVec v, hA.soliton_axis hv⟩

/-- Proper orthochronous Lorentz isometries preserve positive frame orientation. -/
theorem IsProperOrthochronousLorentz.frame_cross {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) {r T Y : Fin 3 → ℝ}
    (h1 : lorentzCross3 r T = -r) (h2 : lorentzCross3 T Y = -Y) (h3 : lorentzCross3 Y r = -T) :
    lorentzCross3 (A.mulVec r) (A.mulVec T) = -A.mulVec r ∧
      lorentzCross3 (A.mulVec T) (A.mulVec Y) = -A.mulVec Y ∧
      lorentzCross3 (A.mulVec Y) (A.mulVec r) = -A.mulVec T := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hA.preserves_cross, h1, Matrix.mulVec_neg]
  · rw [← hA.preserves_cross, h2, Matrix.mulVec_neg]
  · rw [← hA.preserves_cross, h3, Matrix.mulVec_neg]

private theorem exists_timelikeRot_plane (x y : ℝ) :
    ∃ φ : ℝ, cos φ * x - sin φ * y = √(x ^ 2 + y ^ 2) ∧ sin φ * x + cos φ * y = 0 := by
  set ρ := √(x ^ 2 + y ^ 2)
  have hρ_nn : 0 ≤ ρ := sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  by_cases hρ0 : ρ = 0
  · have hx : x = 0 := by nlinarith [hρ_sq, hρ0, sq_nonneg y]
    have hy : y = 0 := by nlinarith [hρ_sq, hρ0, sq_nonneg x]
    exact ⟨0, by simp [hx, hy, hρ0], by simp [hx, hy]⟩
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
    have hle : |x / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
      have : x ^ 2 ≤ ρ ^ 2 := by nlinarith [hρ_sq, sq_nonneg y]
      simpa [abs_of_pos hρ_pos] using sq_le_sq.mp this
    rcases abs_le.mp hle with ⟨hlo, hhi⟩
    set α := arccos (x / ρ)
    have hcos : cos α = x / ρ := cos_arccos hlo hhi
    have hsin : sin α = |y| / ρ := by
      rw [sin_arccos]
      have h1 : 1 - (x / ρ) ^ 2 = (y / ρ) ^ 2 := by
        field_simp [hρ0]; linarith [hρ_sq]
      rw [h1, sqrt_sq_eq_abs, abs_div, abs_of_pos hρ_pos]
    by_cases hy : 0 ≤ y
    · refine ⟨-α, ?_, ?_⟩
      · rw [cos_neg, sin_neg, hcos, hsin, abs_of_nonneg hy]
        field_simp [hρ0]; linarith [hρ_sq]
      · rw [cos_neg, sin_neg, hcos, hsin, abs_of_nonneg hy]
        field_simp [hρ0]; ring
    · refine ⟨α, ?_, ?_⟩
      · rw [hcos, hsin, abs_of_neg (lt_of_not_ge hy)]
        field_simp [hρ0]; linarith [hρ_sq]
      · rw [hcos, hsin, abs_of_neg (lt_of_not_ge hy)]
        field_simp [hρ0]; ring

private theorem exists_spacelikeRot_to_x0 {a b : ℝ} (hba : |b| < a) :
    ∃ w : ℝ, cosh w * a + sinh w * b = √(a ^ 2 - b ^ 2) ∧ sinh w * a + cosh w * b = 0 := by
  rcases abs_lt.mp hba with ⟨hlo, hhi⟩
  have hab : 0 < a + b := by linarith
  have hamb : 0 < a - b := by linarith
  set t := √((a - b) / (a + b))
  have ht_pos : 0 < t := sqrt_pos.mpr (div_pos hamb hab)
  have ht_sq : t ^ 2 = (a - b) / (a + b) := sq_sqrt (div_pos hamb hab).le
  have h1 : t * (a + b) = √(a ^ 2 - b ^ 2) := by
    have hsq : (t * (a + b)) ^ 2 = a ^ 2 - b ^ 2 := by
      rw [mul_pow, ht_sq]; field_simp [hab.ne']; ring
    rw [← hsq, sqrt_sq (mul_pos ht_pos hab).le]
  have h2 : t⁻¹ * (a - b) = √(a ^ 2 - b ^ 2) := by
    have hsq : (t⁻¹ * (a - b)) ^ 2 = a ^ 2 - b ^ 2 := by
      rw [mul_pow, inv_pow, ht_sq]; field_simp [hab.ne', hamb.ne']; ring
    rw [← hsq, sqrt_sq (mul_pos (inv_pos.mpr ht_pos) hamb).le]
  refine ⟨Real.log t, ?_, ?_⟩
  · rw [cosh_eq, sinh_eq, exp_log ht_pos, exp_neg, exp_log ht_pos]
    linear_combination (h1 + h2) / 2
  · rw [cosh_eq, sinh_eq, exp_log ht_pos, exp_neg, exp_log ht_pos]
    linear_combination (h1 - h2) / 2

/-- Time-like axis alignment: any time-like vector `v` in `𝔼₁³` can be mapped by a proper
orthochronous Lorentz isometry to `vec3 c 0 0` with `c = ±√(-⟨v, v⟩_L)` matching the sign of
`v 0`. -/
theorem exists_lorentz_align_timelike {v : Fin 3 → ℝ} (hv : IsTimelikeMinkowski v) :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ), IsProperOrthochronousLorentz A ∧
      c ≠ 0 ∧ c ^ 2 = -lorentzInner3 v v ∧
      (0 < v 0 → c = √(-lorentzInner3 v v)) ∧ (v 0 < 0 → c = -√(-lorentzInner3 v v)) ∧
      A.mulVec v = vec3 c 0 0 := by
  rw [isTimelikeMinkowski_iff, ← lorentzInner3_def] at hv
  have hneg_pos : 0 < -lorentzInner3 v v := neg_pos.mpr hv
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timelikeRot_plane (v 1) (v 2)
  set ρ := √(v 1 ^ 2 + v 2 ^ 2)
  have hρ_nn : 0 ≤ ρ := sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := sq_sqrt (by positivity)
  have hv0_sq : ρ ^ 2 < v 0 ^ 2 := by
    rw [lorentzInner3_apply] at hv; linarith [hρ_sq]
  have hrad : v 0 ^ 2 - ρ ^ 2 = -lorentzInner3 v v := by
    rw [lorentzInner3_apply]; linarith [hρ_sq]
  have hv0_ne : v 0 ≠ 0 := by intro h0; nlinarith [h0, hv0_sq, sq_nonneg ρ]
  rcases lt_or_gt_of_ne hv0_ne with hv0_neg | hv0_pos
  · have hba : |-ρ| < -v 0 := by
      rw [abs_neg, abs_of_nonneg hρ_nn]
      nlinarith [hv0_sq, hv0_neg, hρ_nn]
    obtain ⟨w, hw1, hw2⟩ := exists_spacelikeRot_to_x0 hba
    refine ⟨spacelikeRotMatrix w * timelikeRotMatrix φ, -√(-lorentzInner3 v v),
      (isProperOrthochronousLorentz_spacelikeRotMatrix w).mul
        (isProperOrthochronousLorentz_timelikeRotMatrix φ),
      neg_ne_zero.mpr (sqrt_pos.mpr hneg_pos).ne',
      by rw [neg_sq, sq_sqrt hneg_pos.le],
      fun h ↦ absurd h (not_lt.mpr hv0_neg.le), fun _ ↦ rfl, ?_⟩
    rw [← Matrix.mulVec_mulVec, timelikeRotMatrix_mulVec, spacelikeRotMatrix_mulVec]
    have hsq' : (-v 0) ^ 2 - (-ρ) ^ 2 = -lorentzInner3 v v := by linarith [hrad]
    rw [hsq'] at hw1
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two]
    · rw [hφ1]; linarith
    · rw [hφ1]; linarith
    · exact hφ2
  · have hba : |ρ| < v 0 := by
      rw [abs_of_nonneg hρ_nn]; nlinarith [hv0_sq, hv0_pos, hρ_nn]
    obtain ⟨w, hw1, hw2⟩ := exists_spacelikeRot_to_x0 hba
    refine ⟨spacelikeRotMatrix w * timelikeRotMatrix φ, √(-lorentzInner3 v v),
      (isProperOrthochronousLorentz_spacelikeRotMatrix w).mul
        (isProperOrthochronousLorentz_timelikeRotMatrix φ),
      (sqrt_pos.mpr hneg_pos).ne',
      sq_sqrt hneg_pos.le,
      fun _ ↦ rfl, fun h ↦ absurd h (not_lt.mpr hv0_pos.le), ?_⟩
    rw [← Matrix.mulVec_mulVec, timelikeRotMatrix_mulVec, spacelikeRotMatrix_mulVec]
    rw [hrad] at hw1
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two]
    · rw [hφ1]; exact hw1
    · rw [hφ1]; exact hw2
    · exact hφ2

/-- Light-like axis alignment: any light-like vector `v` in `𝔼₁³` can be mapped by a proper
orthochronous Lorentz isometry to `vec3 c c 0` with `c = v 0 ≠ 0`. -/
theorem exists_lorentz_align_lightlike {v : Fin 3 → ℝ} (hv : IsLightlikeMinkowski v) :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ), IsProperOrthochronousLorentz A ∧
      c ≠ 0 ∧ (0 < v 0 → 0 < c) ∧ (v 0 < 0 → c < 0) ∧ A.mulVec v = vec3 c c 0 := by
  have hv0_ne : v 0 ≠ 0 := isLightlikeMinkowski_zero_ne hv
  rw [isLightlikeMinkowski_iff, ← lorentzInner3_def, lorentzInner3_apply] at hv
  have hsum : v 1 ^ 2 + v 2 ^ 2 = v 0 ^ 2 := by linarith [hv.1]
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timelikeRot_plane (v 1) (v 2)
  rcases lt_or_gt_of_ne hv0_ne with hv0_neg | hv0_pos
  · refine ⟨timelikeRotMatrix π * timelikeRotMatrix φ, v 0,
      (isProperOrthochronousLorentz_timelikeRotMatrix π).mul
        (isProperOrthochronousLorentz_timelikeRotMatrix φ),
      hv0_ne, fun h ↦ h, fun h ↦ h, ?_⟩
    rw [← Matrix.mulVec_mulVec, timelikeRotMatrix_mulVec, timelikeRotMatrix_mulVec]
    have hρ : √(v 1 ^ 2 + v 2 ^ 2) = -v 0 := by
      rw [hsum, sqrt_sq_eq_abs, abs_of_neg hv0_neg]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [vec3_zero, vec3_one, vec3_two, hφ1, hφ2, hρ]
  · refine ⟨timelikeRotMatrix φ, v 0, isProperOrthochronousLorentz_timelikeRotMatrix φ,
      hv0_ne, fun h ↦ h, fun h ↦ h, ?_⟩
    rw [timelikeRotMatrix_mulVec]
    have hρ : √(v 1 ^ 2 + v 2 ^ 2) = v 0 := by rw [hsum, sqrt_sq hv0_pos.le]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [vec3_zero, vec3_one, vec3_two, hφ1, hφ2, hρ]

/-- Space-like axis alignment: any nonzero space-like vector `v` (`⟨v, v⟩_L > 0`) in `𝔼₁³` can be
mapped by a proper orthochronous Lorentz isometry to `vec3 0 0 √(⟨v, v⟩_L)`. -/
theorem exists_lorentz_align_spacelike {v : Fin 3 → ℝ} (hv : 0 < lorentzInner3 v v) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsProperOrthochronousLorentz A ∧
      A.mulVec v = vec3 0 0 (√(lorentzInner3 v v)) := by
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timelikeRot_plane (v 1) (v 2)
  set ρ := √(v 1 ^ 2 + v 2 ^ 2)
  have hρ_sq : ρ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := sq_sqrt (by positivity)
  have hrad : ρ ^ 2 - v 0 ^ 2 = lorentzInner3 v v := by
    rw [lorentzInner3_apply]; linarith [hρ_sq]
  have hρ_pos : 0 < ρ := by
    have : 0 < ρ ^ 2 := by nlinarith [hrad, hv, sq_nonneg (v 0)]
    exact lt_of_le_of_ne (sqrt_nonneg _) (by intro h; nlinarith [h, this])
  have hba : |v 0| < ρ := by
    have : v 0 ^ 2 < ρ ^ 2 := by linarith [hrad, hv]
    simpa [abs_of_pos hρ_pos] using sq_lt_sq.mp this
  obtain ⟨w, hw1, hw2⟩ := exists_spacelikeRot_to_x0 hba
  rw [hrad] at hw1
  refine ⟨timelikeRotMatrix (π / 2) * (spacelikeRotMatrix w * timelikeRotMatrix φ),
    (isProperOrthochronousLorentz_timelikeRotMatrix (π / 2)).mul
      ((isProperOrthochronousLorentz_spacelikeRotMatrix w).mul
        (isProperOrthochronousLorentz_timelikeRotMatrix φ)), ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, timelikeRotMatrix_mulVec,
    spacelikeRotMatrix_mulVec, timelikeRotMatrix_mulVec]
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [vec3_zero, vec3_one, vec3_two, cos_pi_div_two, sin_pi_div_two]
  · rw [hφ1]; linarith
  · rw [hφ2]; ring
  · rw [hφ1]; linarith

/-- Negative space-like axis alignment: any vector with `⟨v, v⟩_L > 0` can be mapped to
`vec3 0 0 (-√(⟨v, v⟩_L))`. -/
theorem exists_lorentz_align_spacelike_neg {v : Fin 3 → ℝ} (hv : 0 < lorentzInner3 v v) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsProperOrthochronousLorentz A ∧
      A.mulVec v = vec3 0 0 (-√(lorentzInner3 v v)) := by
  obtain ⟨A, hA, hAv⟩ := exists_lorentz_align_spacelike hv
  refine ⟨timelikeRotMatrix π * A,
    (isProperOrthochronousLorentz_timelikeRotMatrix π).mul hA, ?_⟩
  rw [← Matrix.mulVec_mulVec, hAv, timelikeRotMatrix_mulVec]
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

private theorem exists_lorentz_to_std_frame {r T Y : Fin 3 → ℝ}
    (hr : r ∈ rightLightCone) (hT : lorentzInner3 T T = 1) (hY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1)
    (hcross : lorentzCross3 r T = -r) :
    ∃ A Ainv : Matrix (Fin 3) (Fin 3) ℝ,
      IsProperOrthochronousLorentz A ∧ IsProperOrthochronousLorentz Ainv ∧
      A * Ainv = 1 ∧ Ainv * A = 1 ∧
      A.mulVec r = vec3 1 1 0 ∧ A.mulVec T = vec3 0 0 1 ∧
      A.mulVec Y = vec3 (-(1 / 2)) (1 / 2) 0 := by
  have hr0_pos : 0 < r 0 := (mem_rightLightCone_iff.mp hr).1
  have hr_null : lorentzInner3 r r = 0 := (mem_rightLightCone_iff.mp hr).2
  have hr_sq : r 1 ^ 2 + r 2 ^ 2 = r 0 ^ 2 := by
    rw [lorentzInner3_apply] at hr_null; linarith
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timelikeRot_plane (r 1) (r 2)
  have hρ : √(r 1 ^ 2 + r 2 ^ 2) = r 0 := by rw [hr_sq, sqrt_sq hr0_pos.le]
  set R₁ := timelikeRotMatrix φ
  set w := -Real.log (r 0)
  set R₂ := spacelikeRotMatrix w
  have hM : IsProperOrthochronousLorentz (R₂ * R₁) :=
    (isProperOrthochronousLorentz_spacelikeRotMatrix w).mul
      (isProperOrthochronousLorentz_timelikeRotMatrix φ)
  have hMr : (R₂ * R₁).mulVec r = vec3 1 1 0 := by
    rw [← Matrix.mulVec_mulVec, timelikeRotMatrix_mulVec, spacelikeRotMatrix_mulVec]
    have hexp : cosh w + sinh w = (r 0)⁻¹ := by
      rw [cosh_eq, sinh_eq]; ring_nf; rw [exp_neg, exp_log hr0_pos]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two]
    · rw [hφ1, hρ]; calc cosh w * r 0 + sinh w * r 0 = (cosh w + sinh w) * r 0 := by ring
        _ = 1 := by rw [hexp, inv_mul_cancel₀ hr0_pos.ne']
    · rw [hφ1, hρ]; calc sinh w * r 0 + cosh w * r 0 = (cosh w + sinh w) * r 0 := by ring
        _ = 1 := by rw [hexp, inv_mul_cancel₀ hr0_pos.ne']
    · exact hφ2
  set T' := (R₂ * R₁).mulVec T
  have hT'_orth : lorentzInner3 (vec3 1 1 0) T' = 0 := by
    rw [← hMr, hM.preserves_inner, hrT]
  have hT'_01 : T' 0 = T' 1 := by
    simp only [lorentzInner3_apply, vec3_zero, vec3_one, vec3_two] at hT'_orth; linarith
  have hT'_cross : lorentzCross3 (vec3 1 1 0) T' = -vec3 1 1 0 := by
    rw [← hMr, ← hM.preserves_cross, hcross, Matrix.mulVec_neg]
  have hT'_2 : T' 2 = 1 := by
    have h0 := congrFun hT'_cross 0
    simp only [lorentzCross3_zero, Pi.neg_apply, vec3_zero, vec3_one, vec3_two] at h0
    linarith
  set R₃ := lightlikeRotMatrix (-T' 0)
  set A := R₃ * (R₂ * R₁)
  set Ainv := timelikeRotMatrix (-φ) * (spacelikeRotMatrix (-w) * lightlikeRotMatrix (T' 0))
  have hA : IsProperOrthochronousLorentz A :=
    (isProperOrthochronousLorentz_lightlikeRotMatrix _).mul hM
  have hAinv : IsProperOrthochronousLorentz Ainv :=
    (isProperOrthochronousLorentz_timelikeRotMatrix _).mul
      ((isProperOrthochronousLorentz_spacelikeRotMatrix _).mul
        (isProperOrthochronousLorentz_lightlikeRotMatrix _))
  have hAr : A.mulVec r = vec3 1 1 0 := by
    rw [← Matrix.mulVec_mulVec, hMr, lightlikeRotMatrix_mulVec_axis]
  have hAT : A.mulVec T = vec3 0 0 1 := by
    rw [← Matrix.mulVec_mulVec]
    change R₃.mulVec T' = vec3 0 0 1
    rw [lightlikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two, hT'_01, hT'_2] <;> ring
  have hAY : A.mulVec Y = vec3 (-(1 / 2)) (1 / 2) 0 := by
    have huniq := existsUnique_lightConeNullNormal (hA.preserves_cone r hr)
      (by rw [hA.preserves_inner, hT]) (by rw [hA.preserves_inner, hrT])
    refine huniq.unique ⟨by rw [hA.preserves_inner, hY], by rw [hA.preserves_inner, hTY],
      by rw [hA.preserves_inner, hrY]⟩ ?_
    rw [hAr, hAT]
    exact ⟨by simp [lorentzInner3_apply], by simp [lorentzInner3_apply],
      by simp [lorentzInner3_apply]; norm_num⟩
  refine ⟨A, Ainv, hA, hAinv, ?_, ?_, hAr, hAT, hAY⟩
  · calc A * Ainv = R₃ * (R₂ * ((R₁ * timelikeRotMatrix (-φ)) *
            (spacelikeRotMatrix (-w) * lightlikeRotMatrix (T' 0)))) := by
            simp [A, Ainv, Matrix.mul_assoc]
      _ = R₃ * ((R₂ * spacelikeRotMatrix (-w)) * lightlikeRotMatrix (T' 0)) := by
            simp [R₁, Matrix.mul_assoc]
      _ = R₃ * lightlikeRotMatrix (T' 0) := by simp [R₂]
      _ = 1 := by rw [lightlikeRotMatrix_mul, neg_add_cancel, lightlikeRotMatrix_zero]
  · calc Ainv * A = timelikeRotMatrix (-φ) * (spacelikeRotMatrix (-w) *
            ((lightlikeRotMatrix (T' 0) * R₃) * (R₂ * R₁))) := by simp [A, Ainv, Matrix.mul_assoc]
      _ = timelikeRotMatrix (-φ) * ((spacelikeRotMatrix (-w) * R₂) * R₁) := by
            have h3 : lightlikeRotMatrix (T' 0) * R₃ = 1 := by
              rw [lightlikeRotMatrix_mul, add_neg_cancel, lightlikeRotMatrix_zero]
            simp [h3, Matrix.mul_assoc]
      _ = 1 := by
            have h2 : spacelikeRotMatrix (-w) * R₂ = 1 := by
              rw [spacelikeRotMatrix_mul, neg_add_cancel, spacelikeRotMatrix_zero]
            have h1 : timelikeRotMatrix (-φ) * R₁ = 1 := by
              rw [timelikeRotMatrix_mul, neg_add_cancel, timelikeRotMatrix_zero]
            simp [h2, h1]

/-- Existence and uniqueness of a proper orthochronous Lorentz isometry mapping one
positively-oriented light-cone frame `{r₁, T₁, Y₁}` to another `{r₂, T₂, Y₂}`. -/
theorem existsUnique_lorentz_of_frames {r₁ T₁ Y₁ r₂ T₂ Y₂ : Fin 3 → ℝ}
    (hr₁ : r₁ ∈ rightLightCone) (hT₁ : lorentzInner3 T₁ T₁ = 1) (hY₁ : lorentzInner3 Y₁ Y₁ = 0)
    (hrT₁ : lorentzInner3 r₁ T₁ = 0) (hTY₁ : lorentzInner3 T₁ Y₁ = 0)
    (hrY₁ : lorentzInner3 r₁ Y₁ = 1) (hcross₁ : lorentzCross3 r₁ T₁ = -r₁)
    (hr₂ : r₂ ∈ rightLightCone) (hT₂ : lorentzInner3 T₂ T₂ = 1) (hY₂ : lorentzInner3 Y₂ Y₂ = 0)
    (hrT₂ : lorentzInner3 r₂ T₂ = 0) (hTY₂ : lorentzInner3 T₂ Y₂ = 0)
    (hrY₂ : lorentzInner3 r₂ Y₂ = 1) (hcross₂ : lorentzCross3 r₂ T₂ = -r₂) :
    ∃! A : Matrix (Fin 3) (Fin 3) ℝ, IsProperOrthochronousLorentz A ∧
      A.mulVec r₁ = r₂ ∧ A.mulVec T₁ = T₂ ∧ A.mulVec Y₁ = Y₂ := by
  obtain ⟨A₁, _, hA₁, _, _, _, h1r, h1T, h1Y⟩ :=
    exists_lorentz_to_std_frame hr₁ hT₁ hY₁ hrT₁ hTY₁ hrY₁ hcross₁
  obtain ⟨A₂, A₂inv, _, hA₂inv, _, hA₂l, h2r, h2T, h2Y⟩ :=
    exists_lorentz_to_std_frame hr₂ hT₂ hY₂ hrT₂ hTY₂ hrY₂ hcross₂
  refine ⟨A₂inv * A₁, ⟨hA₂inv.mul hA₁, ?_, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, h1r, ← h2r, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, h1T, ← h2T, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, h1Y, ← h2Y, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]
  · rintro B ⟨_, hBr, hBT, hBY⟩
    refine matrix_eq_of_mulVec_eq_on_frame (mem_rightLightCone_iff.mp hr₁).2 hT₁ hY₁ hrT₁ hTY₁
      hrY₁ ?_ ?_ ?_
    · rw [hBr, ← Matrix.mulVec_mulVec, h1r, ← h2r, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]
    · rw [hBT, ← Matrix.mulVec_mulVec, h1T, ← h2T, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]
    · rw [hBY, ← Matrix.mulVec_mulVec, h1Y, ← h2Y, Matrix.mulVec_mulVec, hA₂l, Matrix.one_mulVec]

private theorem std_frame_props :
    vec3 1 1 0 ∈ rightLightCone ∧
      lorentzInner3 (vec3 0 0 1) (vec3 0 0 1) = 1 ∧
      lorentzInner3 (vec3 (-(1 / 2)) (1 / 2) 0) (vec3 (-(1 / 2)) (1 / 2) 0) = 0 ∧
      lorentzInner3 (vec3 1 1 0) (vec3 0 0 1) = 0 ∧
      lorentzInner3 (vec3 0 0 1) (vec3 (-(1 / 2)) (1 / 2) 0) = 0 ∧
      lorentzInner3 (vec3 1 1 0) (vec3 (-(1 / 2)) (1 / 2) 0) = 1 ∧
      lorentzCross3 (vec3 1 1 0) (vec3 0 0 1) = -vec3 1 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rightLightCone_iff]; simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]; norm_num
  · ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

/-- Every proper orthochronous Lorentz isometry has a proper orthochronous inverse. -/
theorem IsProperOrthochronousLorentz.exists_inv {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsProperOrthochronousLorentz A) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, IsProperOrthochronousLorentz B ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨hr, hT, hY, hrT, hTY, hrY, hcr⟩ := std_frame_props
  obtain ⟨B, Binv, hB, _, _, hBiB, hBr, hBT, hBY⟩ := exists_lorentz_to_std_frame
    (hA.preserves_cone _ hr) (by rw [hA.preserves_inner, hT]) (by rw [hA.preserves_inner, hY])
    (by rw [hA.preserves_inner, hrT]) (by rw [hA.preserves_inner, hTY])
    (by rw [hA.preserves_inner, hrY]) (by rw [← hA.preserves_cross, hcr, Matrix.mulVec_neg])
  have hBA : B * A = 1 := matrix_eq_of_mulVec_eq_on_frame
    (mem_rightLightCone_iff.mp hr).2 hT hY hrT hTY hrY
    (by rw [← Matrix.mulVec_mulVec, hBr, Matrix.one_mulVec])
    (by rw [← Matrix.mulVec_mulVec, hBT, Matrix.one_mulVec])
    (by rw [← Matrix.mulVec_mulVec, hBY, Matrix.one_mulVec])
  have hAeq : A = Binv := by
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (Binv * B) * A := by rw [hBiB]
      _ = Binv * (B * A) := Matrix.mul_assoc _ _ _
      _ = Binv := by rw [hBA, Matrix.mul_one]
  exact ⟨B, hB, by rw [hAeq, hBiB], hBA⟩

/-- Stabilizer of the time-like axis `(1, 0, 0)` in proper orthochronous Lorentz isometries. -/
theorem IsProperOrthochronousLorentz.eq_timelikeRotMatrix_of_fix_axis
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsProperOrthochronousLorentz A)
    (hfix : A.mulVec (vec3 1 0 0) = vec3 1 0 0) :
    ∃ w : ℝ, A = timelikeRotMatrix w := by
  set u := A.mulVec (vec3 0 1 0) with hu_def
  have hu0 : u 0 = 0 := by
    have h := hA.preserves_inner (vec3 1 0 0) (vec3 0 1 0)
    rw [hfix, ← hu_def] at h
    simp only [lorentzInner3_apply, vec3_zero, vec3_one, vec3_two] at h
    linarith
  have hu_sq : u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := hA.preserves_inner (vec3 0 1 0) (vec3 0 1 0)
    rw [← hu_def] at h
    simp only [lorentzInner3_apply, vec3_zero, vec3_one, vec3_two, hu0] at h
    linarith
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timelikeRot_plane (u 1) (u 2)
  have hρ : √(u 1 ^ 2 + u 2 ^ 2) = 1 := by rw [hu_sq, sqrt_one]
  set M := timelikeRotMatrix φ * A
  have hM : IsProperOrthochronousLorentz M :=
    (isProperOrthochronousLorentz_timelikeRotMatrix φ).mul hA
  have hM0 : M.mulVec (vec3 1 0 0) = vec3 1 0 0 := by
    rw [← Matrix.mulVec_mulVec, hfix, timelikeRotMatrix_mulVec_axis]
  have hM1 : M.mulVec (vec3 0 1 0) = vec3 0 1 0 := by
    rw [← Matrix.mulVec_mulVec, ← hu_def, timelikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [vec3_zero, vec3_one, vec3_two, hu0, hφ1, hφ2, hρ]
  have hM2 : M.mulVec (vec3 0 0 1) = vec3 0 0 1 := by
    have hcr : lorentzCross3 (vec3 1 0 0) (vec3 0 1 0) = vec3 0 0 1 := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp
    rw [← hcr, hM.preserves_cross, hM0, hM1]
  have hMone : M = 1 := by
    ext i j
    rcases fin3_cases j with rfl | rfl | rfl
    · have h := congrFun hM0 i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    · have h := congrFun hM1 i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    · have h := congrFun hM2 i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  refine ⟨-φ, ?_⟩
  calc A = 1 * A := (Matrix.one_mul A).symm
    _ = (timelikeRotMatrix (-φ) * timelikeRotMatrix φ) * A := by
          rw [timelikeRotMatrix_mul, neg_add_cancel, timelikeRotMatrix_zero]
    _ = timelikeRotMatrix (-φ) * M := Matrix.mul_assoc _ _ _
    _ = timelikeRotMatrix (-φ) := by rw [hMone, Matrix.mul_one]

/-- Stabilizer of the light-like axis `(1, 1, 0)` in proper orthochronous Lorentz isometries. -/
theorem IsProperOrthochronousLorentz.eq_lightlikeRotMatrix_of_fix_axis
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsProperOrthochronousLorentz A)
    (hfix : A.mulVec (vec3 1 1 0) = vec3 1 1 0) :
    ∃ w : ℝ, A = lightlikeRotMatrix w := by
  obtain ⟨hr, hT, hY, hrT, hTY, hrY, hcr⟩ := std_frame_props
  set T' := A.mulVec (vec3 0 0 1)
  have h01 : T' 0 = T' 1 := by
    have h := hA.preserves_inner (vec3 1 1 0) (vec3 0 0 1)
    rw [hfix, hrT] at h
    simp only [lorentzInner3_apply, vec3_zero, vec3_one, vec3_two] at h; linarith
  have h2 : T' 2 = 1 := by
    have h := hA.preserves_cross (vec3 1 1 0) (vec3 0 0 1)
    rw [hcr, Matrix.mulVec_neg, hfix] at h
    have h0 := congrFun h 0
    simp only [lorentzCross3_zero, Pi.neg_apply, vec3_zero, vec3_one, vec3_two] at h0; linarith
  have hAT : A.mulVec (vec3 0 0 1) = (lightlikeRotMatrix (T' 0)).mulVec (vec3 0 0 1) := by
    change T' = (lightlikeRotMatrix (T' 0)).mulVec (vec3 0 0 1)
    rw [lightlikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two, h01, h2] <;> ring
  have hL := isProperOrthochronousLorentz_lightlikeRotMatrix (T' 0)
  refine ⟨T' 0, matrix_eq_of_mulVec_eq_on_frame (mem_rightLightCone_iff.mp hr).2 hT hY hrT hTY hrY
    (by rw [hfix, lightlikeRotMatrix_mulVec_axis]) hAT ?_⟩
  have huniq := existsUnique_lightConeNullNormal (hA.preserves_cone _ hr)
    (by rw [hA.preserves_inner, hT]) (by rw [hA.preserves_inner, hrT])
  refine huniq.unique ⟨by rw [hA.preserves_inner, hY], by rw [hA.preserves_inner, hTY],
    by rw [hA.preserves_inner, hrY]⟩ ?_
  rw [hfix, hAT, ← lightlikeRotMatrix_mulVec_axis (T' 0)]
  exact ⟨by rw [hL.preserves_inner, hY], by rw [hL.preserves_inner, hTY],
    by rw [hL.preserves_inner, hrY]⟩

/-- Stabilizer of the space-like axis `(0, 0, 1)` in proper orthochronous Lorentz isometries. -/
theorem IsProperOrthochronousLorentz.eq_spacelikeRotMatrix_of_fix_axis
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsProperOrthochronousLorentz A)
    (hfix : A.mulVec (vec3 0 0 1) = vec3 0 0 1) :
    ∃ w : ℝ, A = spacelikeRotMatrix w := by
  obtain ⟨hr, hT, hY, hrT, hTY, hrY, hcr⟩ := std_frame_props
  set r' := A.mulVec (vec3 1 1 0)
  have hr'_cone : r' ∈ rightLightCone := hA.preserves_cone _ hr
  have hr'0_pos : 0 < r' 0 := (mem_rightLightCone_iff.mp hr'_cone).1
  have hr'2 : r' 2 = 0 := by
    have h := hA.preserves_inner (vec3 0 0 1) (vec3 1 1 0)
    rw [hfix, lorentzInner3_comm (vec3 0 0 1) (vec3 1 1 0), hrT] at h
    simp only [lorentzInner3_apply, vec3_zero, vec3_one, vec3_two] at h; linarith
  have hr'01 : r' 1 = r' 0 := by
    have h := hA.preserves_cross (vec3 1 1 0) (vec3 0 0 1)
    rw [hcr, Matrix.mulVec_neg, hfix] at h
    have h0 := congrFun h 0
    simp only [lorentzCross3_zero, Pi.neg_apply, vec3_one, vec3_two] at h0; linarith
  set w := Real.log (r' 0)
  have hexp : cosh w + sinh w = r' 0 := by
    rw [cosh_eq, sinh_eq]; ring_nf; rw [exp_log hr'0_pos]
  have hAr : A.mulVec (vec3 1 1 0) = (spacelikeRotMatrix w).mulVec (vec3 1 1 0) := by
    change r' = (spacelikeRotMatrix w).mulVec (vec3 1 1 0)
    rw [spacelikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [vec3_zero, vec3_one, vec3_two, hr'01, hr'2]
    · linarith
    · linarith
  have hAT : A.mulVec (vec3 0 0 1) = (spacelikeRotMatrix w).mulVec (vec3 0 0 1) := by
    rw [hfix, spacelikeRotMatrix_mulVec_axis]
  have hS := isProperOrthochronousLorentz_spacelikeRotMatrix w
  refine ⟨w, matrix_eq_of_mulVec_eq_on_frame (mem_rightLightCone_iff.mp hr).2 hT hY hrT hTY hrY
    hAr hAT ?_⟩
  have huniq := existsUnique_lightConeNullNormal (hA.preserves_cone _ hr)
    (by rw [hA.preserves_inner, hT]) (by rw [hA.preserves_inner, hrT])
  refine huniq.unique ⟨by rw [hA.preserves_inner, hY], by rw [hA.preserves_inner, hTY],
    by rw [hA.preserves_inner, hrY]⟩ ?_
  rw [hAr, hAT]
  exact ⟨by rw [hS.preserves_inner, hY], by rw [hS.preserves_inner, hTY],
    by rw [hS.preserves_inner, hrY]⟩

/-! ### 4. Soliton axis-curvature conservation laws, Frenet uniqueness, and periodic symmetry -/

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f s * f') s := by
  convert hf.pow 2 using 1; ring

private theorem hasDerivAt_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s P : ℝ} (hf : HasDerivAt f f' (s + P)) :
    HasDerivAt (fun t ↦ f (t + P)) f' s := by
  simpa [Function.comp_def] using hf.scomp s ((hasDerivAt_id' s).add_const P)

/-- Forward frame-projection identities for a soliton curve with Killing axis `v`:
`⟨v, r⟩_L = k_g`, `⟨v, T⟩_L = (k_g)_s`, and `⟨v, Y⟩_L = k_g² - (k_g)_{ss}`. -/
theorem soliton_axis_inner_frame {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {v : Fin 3 → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (hCD : ContDiff ℝ 2 kg)
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    (∀ s, lorentzInner3 v (r s) = kg s) ∧
      (∀ s, lorentzInner3 v (T s) = deriv kg s) ∧
      (∀ s, lorentzInner3 v (Y s) = kg s ^ 2 - deriv (deriv kg) s) := by
  have hvr_hvT : ∀ s, lorentzInner3 v (r s) = kg s ∧ lorentzInner3 v (T s) = deriv kg s := by
    intro s
    have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    have hcr := lightConeFrame_cross_right hr0 (hLC.inner_T_self s) (hLC.inner_Y_self s)
      (hLC.inner_r_T s) (hLC.inner_T_Y s) (hLC.inner_r_Y s) (hCross s).1 (hCross s).2 v
    have heq := (hAxis s).trans hcr
    have hT := congrArg (fun x ↦ lorentzInner3 x (T s)) heq
    simp only [lorentzInner3_sub_left, lorentzInner3_smul_left, hLC.inner_r_T s,
      hLC.inner_T_self s] at hT
    have hY := congrArg (fun x ↦ lorentzInner3 x (Y s)) heq
    simp only [lorentzInner3_sub_left, lorentzInner3_smul_left, hLC.inner_r_Y s,
      hLC.inner_T_Y s] at hY
    exact ⟨by linarith, by linarith⟩
  have hvr : ∀ s, lorentzInner3 v (r s) = kg s := fun s ↦ (hvr_hvT s).1
  have hvT : ∀ s, lorentzInner3 v (T s) = deriv kg s := fun s ↦ (hvr_hvT s).2
  have hdkg_diff : Differentiable ℝ (deriv kg) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hCD).2.2.differentiable (by norm_num)
  have hvY : ∀ s, lorentzInner3 v (Y s) = kg s ^ 2 - deriv (deriv kg) s := fun s ↦ by
    have h1 := hasDerivAt_lorentzInner3 (hasDerivAt_const s v) (hLC.hasDerivAt_T s)
    have h2 : HasDerivAt (fun t ↦ lorentzInner3 v (T t)) (deriv (deriv kg) s) s := by
      convert (hdkg_diff s).hasDerivAt using 1; ext t; exact hvT t
    have heq := h1.unique h2
    simp only [lorentzInner3_zero_left, zero_add, lorentzInner3_sub_right,
      lorentzInner3_smul_right, hvr s] at heq
    linarith
  exact ⟨hvr, hvT, hvY⟩

/-- Forward universal soliton axis-curvature conservation law: if a light-cone curve satisfies
`(k_g)_s r - k_g T = v ×_L r` with `C³` curvature `k_g`, then `k_g` solves the stationary KdV
soliton ODE with `μ = -⟨v, v⟩_L`. -/
theorem soliton_axis_conservation {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {v : Fin 3 → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (hCD : ContDiff ℝ 3 kg)
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    ∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam (-lorentzInner3 v v) := by
  have hCD2 : ContDiff ℝ 2 kg := hCD.of_le (by norm_num)
  obtain ⟨hvr, hvT, hvY⟩ := soliton_axis_inner_frame hLC hCD2 hCross hAxis
  have hkg_diff : Differentiable ℝ kg := hCD.differentiable (by norm_num)
  have hCD1_d : ContDiff ℝ 2 (deriv kg) := ((contDiff_succ_iff_deriv (n := 2)).mp hCD).2.2
  have hddkg_diff : Differentiable ℝ (deriv (deriv kg)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hCD1_d).2.2.differentiable (by norm_num)
  have hddd : ∀ s, deriv (deriv (deriv kg)) s = 3 * kg s * deriv kg s := fun s ↦ by
    have h1 := hasDerivAt_lorentzInner3 (hasDerivAt_const s v) (hLC.hasDerivAt_Y s)
    have h2 : HasDerivAt (fun t ↦ lorentzInner3 v (Y t))
        (2 * kg s * deriv kg s - deriv (deriv (deriv kg)) s) s := by
      convert (hasDerivAt_sq (hkg_diff s).hasDerivAt).sub (hddkg_diff s).hasDerivAt using 1
      ext t; exact hvY t
    have heq := h1.unique h2
    simp only [lorentzInner3_zero_left, zero_add, lorentzInner3_smul_right, hvT s] at heq
    linarith
  let g : ℝ → ℝ := fun s ↦ 2 * deriv (deriv kg) s - 3 * kg s ^ 2
  have hg_d : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have h1 := ((hddkg_diff s).hasDerivAt.const_mul 2).sub
      ((hasDerivAt_sq (hkg_diff s).hasDerivAt).const_mul 3)
    convert h1 using 1; linarith [hddd s]
  have hg_const : ∀ s, g s = g 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hg_d t).differentiableAt) (fun t ↦ (hg_d t).deriv) s 0
  refine ⟨-g 0, satisfiesSolitonCurvatureODE_iff.mpr ⟨hCD2, ?_, ?_⟩⟩
  · intro s; have h := hg_const s; simp only [g] at h ⊢; linarith
  · intro s
    have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    have hnorm := lightConeFrame_inner_self hr0 (hLC.inner_T_self s) (hLC.inner_Y_self s)
      (hLC.inner_r_T s) (hLC.inner_T_Y s) (hLC.inner_r_Y s) v
    rw [hvr s, hvT s, hvY s] at hnorm
    have h := hg_const s; simp only [g] at h ⊢; linear_combination -hnorm + kg s * h

/-- Forward universal soliton axis-curvature conservation law along a polar lift `HasPolarLift`,
including the polar profile identity `(-v₀ + v₁ cos θ + v₂ sin θ) ψ = k_g`. -/
theorem HasPolarLift.soliton_axis_conservation {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {v : Fin 3 → ℝ} (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    (∀ s, lorentzInner3 v (r s) = kg s) ∧
      (∀ s, (-v 0 + v 1 * cos (θ s) + v 2 * sin (θ s)) * ψ s = kg s) ∧
      (∀ s, lorentzInner3 v (T s) = deriv kg s) ∧
      (∀ s, lorentzInner3 v (Y s) = kg s ^ 2 - deriv (deriv kg) s) ∧
      ∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam (-lorentzInner3 v v) := by
  have hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s :=
    fun s ↦ ⟨(hLift.frame_cross hLC s).1, (hLift.frame_cross hLC s).2.2⟩
  obtain ⟨hvr, hvT, hvY⟩ := soliton_axis_inner_frame hLC (hCD.of_le (by norm_num)) hCross hAxis
  have hpol : ∀ s, (-v 0 + v 1 * cos (θ s) + v 2 * sin (θ s)) * ψ s = kg s := fun s ↦ by
    have h := hvr s; rw [hLift.eq_polar s] at h
    simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two]
      at h
    linarith
  exact ⟨hvr, hpol, hvT, hvY, _root_.Papers.arxiv_2502_06035.soliton_axis_conservation
    hLC hCD hCross hAxis⟩

/-- Converse universal soliton axis construction: if a positively-oriented light-cone Frenet curve
has curvature `k_g` solving `SatisfiesSolitonCurvatureODE kg lam μ`, then the constant vector
`v = k_g(0) Y(0) + (k_g)_s(0) T(0) + ((λ - k_g(0)²) / 2) r(0)` satisfies `⟨v, v⟩_L = -μ`,
`⟨v, r⟩_L = k_g`, and `(k_g)_s r - k_g T = v ×_L r`. -/
theorem soliton_axis_of_curvatureODE {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {lam μ : ℝ}
    (hLC : HasLightConeFrenet r T Y kg)
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hODE : SatisfiesSolitonCurvatureODE kg lam μ) :
    let v : Fin 3 → ℝ := kg 0 • Y 0 + deriv kg 0 • T 0 + ((lam - kg 0 ^ 2) / 2) • r 0
    (∀ s, v = kg s • Y s + deriv kg s • T s + ((lam - kg s ^ 2) / 2) • r s) ∧
      lorentzInner3 v v = -μ ∧
      (∀ s, lorentzInner3 v (r s) = kg s) ∧
      (∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) := by
  rcases satisfiesSolitonCurvatureODE_iff.mp hODE with ⟨hCD, hEq2, hEq1⟩
  have hkg_diff : Differentiable ℝ kg := hCD.differentiable (by norm_num)
  have hdkg_diff : Differentiable ℝ (deriv kg) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hCD).2.2.differentiable (by norm_num)
  let w : ℝ → Fin 3 → ℝ := fun s ↦ kg s • Y s + deriv kg s • T s + ((lam - kg s ^ 2) / 2) • r s
  have hw_d : ∀ s, HasDerivAt w 0 s := fun s ↦ by
    have h1 := (hkg_diff s).hasDerivAt.smul (hLC.hasDerivAt_Y s)
    have h2 := (hdkg_diff s).hasDerivAt.smul (hLC.hasDerivAt_T s)
    have hcoeff : HasDerivAt (fun t ↦ (lam - kg t ^ 2) / 2) (-(kg s * deriv kg s)) s := by
      convert ((hasDerivAt_sq (hkg_diff s).hasDerivAt).const_sub lam).div_const (2 : ℝ) using 1
      ring
    convert (h1.add h2).add (hcoeff.smul (hLC.hasDerivAt_r s)) using 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination -T s i * hEq2 s
  have hw_const : ∀ s, w 0 = w s := fun s ↦
    (is_const_of_deriv_eq_zero (fun t ↦ (hw_d t).differentiableAt)
      (fun t ↦ (hw_d t).deriv) s 0).symm
  have hvr : ∀ s, lorentzInner3 (w 0) (r s) = kg s := fun s ↦ by
    rw [hw_const s]
    have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    simp only [w, lorentzInner3_add_left, lorentzInner3_smul_left, lorentzInner3_comm (Y s) (r s),
      lorentzInner3_comm (T s) (r s), hLC.inner_r_Y s, hLC.inner_r_T s, hr0]; ring
  have hvT : ∀ s, lorentzInner3 (w 0) (T s) = deriv kg s := fun s ↦ by
    rw [hw_const s]
    simp only [w, lorentzInner3_add_left, lorentzInner3_smul_left, lorentzInner3_comm (Y s) (T s),
      hLC.inner_T_Y s, hLC.inner_T_self s, hLC.inner_r_T s]; ring
  have hvY : ∀ s, lorentzInner3 (w 0) (Y s) = (lam - kg s ^ 2) / 2 := fun s ↦ by
    rw [hw_const s]
    simp only [w, lorentzInner3_add_left, lorentzInner3_smul_left, hLC.inner_Y_self s,
      hLC.inner_T_Y s, hLC.inner_r_Y s]; ring
  refine ⟨hw_const, ?_, hvr, ?_⟩
  · have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)).2
    have hnorm := lightConeFrame_inner_self hr0 (hLC.inner_T_self 0) (hLC.inner_Y_self 0)
      (hLC.inner_r_T 0) (hLC.inner_T_Y 0) (hLC.inner_r_Y 0) (w 0)
    rw [hvr 0, hvT 0, hvY 0] at hnorm; linarith [hEq1 0]
  · intro s
    have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    have hcr := lightConeFrame_cross_right hr0 (hLC.inner_T_self s) (hLC.inner_Y_self s)
      (hLC.inner_r_T s) (hLC.inner_T_Y s) (hLC.inner_r_Y s) (hCross s).1 (hCross s).2 (w 0)
    rw [hvr s, hvT s] at hcr; exact hcr.symm

/-- Converse universal soliton axis construction along a polar lift `HasPolarLift`, including
`(-v₀ + v₁ cos θ + v₂ sin θ) ψ = k_g`. -/
theorem HasPolarLift.soliton_axis_of_curvatureODE {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {lam μ : ℝ} (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hODE : SatisfiesSolitonCurvatureODE kg lam μ) :
    let v : Fin 3 → ℝ := kg 0 • Y 0 + deriv kg 0 • T 0 + ((lam - kg 0 ^ 2) / 2) • r 0
    (∀ s, v = kg s • Y s + deriv kg s • T s + ((lam - kg s ^ 2) / 2) • r s) ∧
      lorentzInner3 v v = -μ ∧
      (∀ s, lorentzInner3 v (r s) = kg s) ∧
      (∀ s, (-v 0 + v 1 * cos (θ s) + v 2 * sin (θ s)) * ψ s = kg s) ∧
      (∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) := by
  have hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s :=
    fun s ↦ ⟨(hLift.frame_cross hLC s).1, (hLift.frame_cross hLC s).2.2⟩
  obtain ⟨hw, hvv, hvr, hax⟩ :=
    _root_.Papers.arxiv_2502_06035.soliton_axis_of_curvatureODE hLC hCross hODE
  refine ⟨hw, hvv, hvr, fun s ↦ ?_, hax⟩
  have h := hvr s; rw [hLift.eq_polar s] at h
  simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two] at h
  linarith

/-- Uniqueness of a light-cone Frenet curve from its initial frame `(r(s₀), T(s₀), Y(s₀))` and
continuous light-cone curvature `k_g`. -/
theorem hasLightConeFrenet_unique {r₁ T₁ Y₁ r₂ T₂ Y₂ : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {s₀ : ℝ}
    (h₁ : HasLightConeFrenet r₁ T₁ Y₁ kg) (h₂ : HasLightConeFrenet r₂ T₂ Y₂ kg)
    (hkg : Continuous kg) (hr0 : r₁ s₀ = r₂ s₀) (hT0 : T₁ s₀ = T₂ s₀) (hY0 : Y₁ s₀ = Y₂ s₀) :
    r₁ = r₂ ∧ T₁ = T₂ ∧ Y₁ = Y₂ := by
  let dr : ℝ → Fin 3 → ℝ := fun s ↦ r₁ s - r₂ s
  let dT : ℝ → Fin 3 → ℝ := fun s ↦ T₁ s - T₂ s
  let dY : ℝ → Fin 3 → ℝ := fun s ↦ Y₁ s - Y₂ s
  let E : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2)
  let E' : ℝ → ℝ := fun s ↦ ∑ i : Fin 3,
    (2 * dr s i * dT s i + 2 * dT s i * (kg s * dr s i - dY s i) + 2 * dY s i * (-kg s * dT s i))
  have hE_nonneg : ∀ s, 0 ≤ E s := fun s ↦ Finset.sum_nonneg fun i _ ↦ by positivity
  have hE0 : E s₀ = 0 := by simp [E, dr, dT, dY, hr0, hT0, hY0]
  have hE_deriv : ∀ s, HasDerivAt E (E' s) s := fun s ↦ by
    have hdr : ∀ i, HasDerivAt (fun t ↦ dr t i) (dT s i) s := fun i ↦
      (hasDerivAt_pi.mp ((h₁.hasDerivAt_r s).sub (h₂.hasDerivAt_r s))) i
    have hdT : ∀ i, HasDerivAt (fun t ↦ dT t i) (kg s * dr s i - dY s i) s := fun i ↦ by
      convert (hasDerivAt_pi.mp ((h₁.hasDerivAt_T s).sub (h₂.hasDerivAt_T s))) i using 1
      simp only [dr, dY, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdY : ∀ i, HasDerivAt (fun t ↦ dY t i) (-kg s * dT s i) s := fun i ↦ by
      convert (hasDerivAt_pi.mp ((h₁.hasDerivAt_Y s).sub (h₂.hasDerivAt_Y s))) i using 1
      simp only [dT, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_sq (hdr i)).add (hasDerivAt_sq (hdT i))).add (hasDerivAt_sq (hdY i))
  have hE_zero : ∀ s₁ : ℝ, E s₁ = 0 := fun s₁ ↦ by
    set a := min s₀ s₁
    set b := max s₀ s₁
    have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
    obtain ⟨sm, _, hsm_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
      hkg.abs.continuousOn
    set M := |kg sm|
    set C := 2 * (1 + M)
    have hbound : ∀ s ∈ Icc a b, -C * E s ≤ E' s ∧ E' s ≤ C * E s := fun s hs ↦ by
      have hkg_le : |kg s| ≤ M := hsm_max hs
      have h1M : |1 + kg s| ≤ 1 + M :=
        le_trans (abs_add_le 1 (kg s)) (by rw [abs_one]; linarith)
      have hterm : ∀ i : Fin 3,
          -C * (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2) ≤
            (2 * dr s i * dT s i + 2 * dT s i * (kg s * dr s i - dY s i) +
              2 * dY s i * (-kg s * dT s i)) ∧
          (2 * dr s i * dT s i + 2 * dT s i * (kg s * dr s i - dY s i) +
              2 * dY s i * (-kg s * dT s i)) ≤
            C * (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2) := fun i ↦ by
        have hid : 2 * dr s i * dT s i + 2 * dT s i * (kg s * dr s i - dY s i) +
            2 * dY s i * (-kg s * dT s i) =
            2 * (1 + kg s) * (dr s i * dT s i - dT s i * dY s i) := by ring
        rw [hid]
        have habs_diff : |dr s i * dT s i - dT s i * dY s i| ≤
            dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2 := by
          have hcs1 : |dr s i * dT s i| ≤ (dr s i ^ 2 + dT s i ^ 2) / 2 := by
            rw [abs_mul]; nlinarith [sq_nonneg (|dr s i| - |dT s i|), sq_abs (dr s i),
              sq_abs (dT s i)]
          have hcs2 : |dT s i * dY s i| ≤ (dT s i ^ 2 + dY s i ^ 2) / 2 := by
            rw [abs_mul]; nlinarith [sq_nonneg (|dT s i| - |dY s i|), sq_abs (dT s i),
              sq_abs (dY s i)]
          calc |dr s i * dT s i - dT s i * dY s i|
              ≤ |dr s i * dT s i| + |dT s i * dY s i| := abs_sub _ _
            _ ≤ (dr s i ^ 2 + dT s i ^ 2) / 2 + (dT s i ^ 2 + dY s i ^ 2) / 2 := by linarith
            _ ≤ dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2 := by
                nlinarith [sq_nonneg (dr s i), sq_nonneg (dY s i)]
        have h1 : |2 * (1 + kg s) * (dr s i * dT s i - dT s i * dY s i)| ≤
            C * (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |1 + kg s| * |dr s i * dT s i - dT s i * dY s i|
              ≤ 2 * (1 + M) * (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2) :=
                mul_le_mul (by linarith) habs_diff (abs_nonneg _) (by positivity)
            _ = C * (dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2) := rfl
        rcases abs_le.mp h1 with ⟨hl, hr⟩
        exact ⟨by linarith, hr⟩
      exact ⟨by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hterm i).1,
        by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩
    rcases le_total s₀ s₁ with hle | hle
    · let F : ℝ → ℝ := fun s ↦ E s * exp (-C * (s - s₀))
      have hF_d : ∀ s, HasDerivAt F ((E' s - C * E s) * exp (-C * (s - s₀))) s := fun s ↦ by
        have hl : HasDerivAt (fun t ↦ -C * (t - s₀)) (-C) s := by
          simpa using ((hasDerivAt_id' s).sub_const s₀).const_mul (-C)
        convert (hE_deriv s).mul ((hasDerivAt_exp _).comp s hl) using 1
        · funext t; simp [F]
        · simp only [Function.comp_apply]; ring
      have hanti : AntitoneOn F (Icc s₀ s₁) := antitoneOn_of_deriv_nonpos (convex_Icc s₀ s₁)
        (fun s _ ↦ (hF_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hF_d s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hF_d s).deriv]
          have hmem := interior_subset hs
          have hs' : s ∈ Icc a b := ⟨le_trans (min_le_left _ _) hmem.1,
            le_trans hmem.2 (le_max_right _ _)⟩
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hbound s hs').2]) (exp_pos _).le)
      have hFs1 : F s₁ ≤ F s₀ := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hFs0 : F s₀ = 0 := by simp [F, hE0]
      exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith : E s₁ * exp (-C * (s₁ - s₀)) ≤ 0)
        (exp_pos _)) (hE_nonneg s₁)
    · let G : ℝ → ℝ := fun s ↦ E s * exp (C * (s - s₀))
      have hG_d : ∀ s, HasDerivAt G ((E' s + C * E s) * exp (C * (s - s₀))) s := fun s ↦ by
        have hl : HasDerivAt (fun t ↦ C * (t - s₀)) C s := by
          simpa using ((hasDerivAt_id' s).sub_const s₀).const_mul C
        convert (hE_deriv s).mul ((hasDerivAt_exp _).comp s hl) using 1
        · funext t; simp [G]
        · simp only [Function.comp_apply]; ring
      have hmono : MonotoneOn G (Icc s₁ s₀) := monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₀)
        (fun s _ ↦ (hG_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hG_d s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hG_d s).deriv]
          have hmem := interior_subset hs
          have hs' : s ∈ Icc a b := ⟨le_trans (min_le_right _ _) hmem.1,
            le_trans hmem.2 (le_max_left _ _)⟩
          exact mul_nonneg (by linarith [(hbound s hs').1]) (exp_pos _).le)
      have hGs1 : G s₁ ≤ G s₀ := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hGs0 : G s₀ = 0 := by simp [G, hE0]
      exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith : E s₁ * exp (C * (s₁ - s₀)) ≤ 0)
        (exp_pos _)) (hE_nonneg s₁)
  have hcomp : ∀ s i, dr s i = 0 ∧ dT s i = 0 ∧ dY s i = 0 := fun s i ↦ by
    have hsum := hE_zero s
    have hle : dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2 ≤ E s :=
      Finset.single_le_sum (f := fun j ↦ dr s j ^ 2 + dT s j ^ 2 + dY s j ^ 2)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    have h0 : dr s i ^ 2 + dT s i ^ 2 + dY s i ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    exact ⟨by nlinarith [sq_nonneg (dT s i), sq_nonneg (dY s i)],
      by nlinarith [sq_nonneg (dr s i), sq_nonneg (dY s i)],
      by nlinarith [sq_nonneg (dr s i), sq_nonneg (dT s i)]⟩
  exact ⟨funext fun s ↦ funext fun i ↦ sub_eq_zero.mp (hcomp s i).1,
    funext fun s ↦ funext fun i ↦ sub_eq_zero.mp (hcomp s i).2.1,
    funext fun s ↦ funext fun i ↦ sub_eq_zero.mp (hcomp s i).2.2⟩

/-- If a proper orthochronous Lorentz isometry `A` maps the Frenet frame at `s₀` to the frame at
`s₀ + P` and `k_g` is continuous and `P`-periodic, then `A` shifts the entire Frenet frame by
`P`. -/
theorem hasLightConeFrenet_periodic_of_lorentz_at {A : Matrix (Fin 3) (Fin 3) ℝ}
    {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {s₀ P : ℝ}
    (hA : IsProperOrthochronousLorentz A) (hLC : HasLightConeFrenet r T Y kg)
    (hkg_cont : Continuous kg) (hkg_per : Function.Periodic kg P)
    (hr0 : A.mulVec (r s₀) = r (s₀ + P)) (hT0 : A.mulVec (T s₀) = T (s₀ + P))
    (hY0 : A.mulVec (Y s₀) = Y (s₀ + P)) :
    (∀ s, r (s + P) = A.mulVec (r s)) ∧
      (∀ s, T (s + P) = A.mulVec (T s)) ∧
      (∀ s, Y (s + P) = A.mulVec (Y s)) := by
  have hshift : HasLightConeFrenet (fun s ↦ r (s + P)) (fun s ↦ T (s + P))
      (fun s ↦ Y (s + P)) kg :=
    { mem_rightLightCone := fun s ↦ hLC.mem_rightLightCone (s + P)
      inner_T_self := fun s ↦ hLC.inner_T_self (s + P)
      inner_Y_self := fun s ↦ hLC.inner_Y_self (s + P)
      inner_r_T := fun s ↦ hLC.inner_r_T (s + P)
      inner_T_Y := fun s ↦ hLC.inner_T_Y (s + P)
      inner_r_Y := fun s ↦ hLC.inner_r_Y (s + P)
      hasDerivAt_r := fun s ↦ hasDerivAt_shift (hLC.hasDerivAt_r (s + P))
      hasDerivAt_T := fun s ↦ by
        rw [← hkg_per s]; exact hasDerivAt_shift (hLC.hasDerivAt_T (s + P))
      hasDerivAt_Y := fun s ↦ by
        rw [← hkg_per s]; exact hasDerivAt_shift (hLC.hasDerivAt_Y (s + P)) }
  obtain ⟨hr, hT, hY⟩ := hasLightConeFrenet_unique hshift (hA.hasLightConeFrenet hLC) hkg_cont
    hr0.symm hT0.symm hY0.symm
  exact ⟨fun s ↦ congrFun hr s, fun s ↦ congrFun hT s, fun s ↦ congrFun hY s⟩

private theorem periodic_deriv {f : ℝ → ℝ} {P : ℝ} (hP : Function.Periodic f P)
    (hf : Differentiable ℝ f) : Function.Periodic (deriv f) P := fun s ↦ by
  have h1 := hasDerivAt_shift (hf (s + P)).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ f (t + P)) (deriv f s) s := by
    convert (hf s).hasDerivAt using 1; funext t; exact hP t
  exact h1.unique h2

/-- Periodicity-implies-Lorentz-rotation theorem: for a soliton curve on `LC*` with polar lift,
axis `v`, and `P`-periodic `C²` curvature `k_g`, there exists a unique proper orthochronous
Lorentz isometry `A` fixing `v` such that `r(s + P) = A *ᵥ r(s)` for all `s`. -/
theorem existsUnique_lorentz_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {v : Fin 3 → ℝ} {P : ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (hLift : HasPolarLift r ψ θ) (hCD : ContDiff ℝ 2 kg)
    (hkg_per : Function.Periodic kg P)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    ∃! A : Matrix (Fin 3) (Fin 3) ℝ, IsProperOrthochronousLorentz A ∧ A.mulVec v = v ∧
      ∀ s, r (s + P) = A.mulVec (r s) := by
  have hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s :=
    fun s ↦ ⟨(hLift.frame_cross hLC s).1, (hLift.frame_cross hLC s).2.2⟩
  obtain ⟨A, ⟨hA, hAr0, hAT0, hAY0⟩, _⟩ := existsUnique_lorentz_of_frames
    (hLC.mem_rightLightCone 0) (hLC.inner_T_self 0) (hLC.inner_Y_self 0)
    (hLC.inner_r_T 0) (hLC.inner_T_Y 0) (hLC.inner_r_Y 0) (hCross 0).1
    (hLC.mem_rightLightCone P) (hLC.inner_T_self P) (hLC.inner_Y_self P)
    (hLC.inner_r_T P) (hLC.inner_T_Y P) (hLC.inner_r_Y P) (hCross P).1
  obtain ⟨hper_r, _, _⟩ := hasLightConeFrenet_periodic_of_lorentz_at (s₀ := 0) hA hLC hCD.continuous
    hkg_per (by simpa using hAr0) (by simpa using hAT0) (by simpa using hAY0)
  obtain ⟨hvr, hvT, hvY⟩ := soliton_axis_inner_frame hLC hCD hCross hAxis
  have hdkg_per : Function.Periodic (deriv kg) P :=
    periodic_deriv hkg_per (hCD.differentiable (by norm_num))
  have hddkg_per : Function.Periodic (deriv (deriv kg)) P :=
    periodic_deriv hdkg_per (((contDiff_succ_iff_deriv (n := 1)).mp hCD).2.2.differentiable
      (by norm_num))
  have hAv : A.mulVec v = v := by
    have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)).2
    have hrP := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone P)).2
    conv_lhs => rw [lightConeFrame_expand hr0 (hLC.inner_T_self 0) (hLC.inner_Y_self 0)
      (hLC.inner_r_T 0) (hLC.inner_T_Y 0) (hLC.inner_r_Y 0) v]
    conv_rhs => rw [lightConeFrame_expand hrP (hLC.inner_T_self P) (hLC.inner_Y_self P)
      (hLC.inner_r_T P) (hLC.inner_T_Y P) (hLC.inner_r_Y P) v]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAr0, hAT0, hAY0, hvr, hvT, hvY]
    have h1 : kg P = kg 0 := by simpa using hkg_per 0
    have h2 : deriv kg P = deriv kg 0 := by simpa using hdkg_per 0
    have h3 : deriv (deriv kg) P = deriv (deriv kg) 0 := by simpa using hddkg_per 0
    rw [h1, h2, h3]
  refine ⟨A, ⟨hA, hAv, hper_r⟩, ?_⟩
  rintro B ⟨_, _, hBr⟩
  have hBT : ∀ s, T (s + P) = B.mulVec (T s) := fun s ↦ by
    have h1 := hasDerivAt_shift (hLC.hasDerivAt_r (s + P))
    have h2 : HasDerivAt (fun t ↦ r (t + P)) (B.mulVec (T s)) s := by
      convert hasDerivAt_mulVec B (hLC.hasDerivAt_r s) using 1; funext t; exact hBr t
    exact h1.unique h2
  have hBY0 : B.mulVec (Y 0) = Y P := by
    have h1 := hasDerivAt_shift (hLC.hasDerivAt_T (0 + P))
    have h2 : HasDerivAt (fun t ↦ T (t + P)) (kg 0 • B.mulVec (r 0) - B.mulVec (Y 0)) 0 := by
      convert hasDerivAt_mulVec B (hLC.hasDerivAt_T 0) using 1
      · funext t; exact hBT t
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    have heq := h1.unique h2
    rw [hkg_per 0, hBr 0, zero_add] at heq
    exact (sub_right_inj.mp heq).symm
  refine matrix_eq_of_mulVec_eq_on_frame
    (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)).2 (hLC.inner_T_self 0)
    (hLC.inner_Y_self 0) (hLC.inner_r_T 0) (hLC.inner_T_Y 0) (hLC.inner_r_Y 0)
    (by rw [hAr0, ← hBr 0, zero_add]) (by rw [hAT0, ← hBT 0, zero_add]) (by rw [hAY0, hBY0])

private theorem mulVec_fix_of_smul {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} {e : Fin 3 → ℝ}
    (hc : c ≠ 0) (h : A.mulVec (c • e) = c • e) : A.mulVec e = e := by
  rw [Matrix.mulVec_smul] at h
  ext i; exact mul_left_cancel₀ hc (congrFun h i)

/-- Explicit elliptic rotation symmetry over one curvature period when the soliton axis aligns with
the time-like `x`-axis `(1, 0, 0)`. -/
theorem exists_timelikeRotMatrix_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hLC : HasLightConeFrenet r T Y kg) (hLift : HasPolarLift r ψ θ)
    (hCD : ContDiff ℝ 2 kg) (hkg_per : Function.Periodic kg P)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 1 0 0) (r s)) :
    ∃ w : ℝ, ∀ s, r (s + P) = (timelikeRotMatrix w).mulVec (r s) := by
  obtain ⟨A, ⟨hA, hAv, hper⟩, _⟩ := existsUnique_lorentz_periodic hLC hLift hCD hkg_per hAxis
  obtain ⟨w, rfl⟩ := hA.eq_timelikeRotMatrix_of_fix_axis (mulVec_fix_of_smul hc hAv)
  exact ⟨w, hper⟩

/-- Explicit hyperbolic boost symmetry over one curvature period when the soliton axis aligns with
the space-like `z`-axis `(0, 0, 1)`. -/
theorem exists_spacelikeRotMatrix_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hLC : HasLightConeFrenet r T Y kg) (hLift : HasPolarLift r ψ θ)
    (hCD : ContDiff ℝ 2 kg) (hkg_per : Function.Periodic kg P)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 0 0 1) (r s)) :
    ∃ w : ℝ, ∀ s, r (s + P) = (spacelikeRotMatrix w).mulVec (r s) := by
  obtain ⟨A, ⟨hA, hAv, hper⟩, _⟩ := existsUnique_lorentz_periodic hLC hLift hCD hkg_per hAxis
  obtain ⟨w, rfl⟩ := hA.eq_spacelikeRotMatrix_of_fix_axis (mulVec_fix_of_smul hc hAv)
  exact ⟨w, hper⟩

/-- Explicit parabolic null-rotation symmetry over one curvature period when the soliton axis
aligns with the light-like axis `(1, 1, 0)`. -/
theorem exists_lightlikeRotMatrix_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hLC : HasLightConeFrenet r T Y kg) (hLift : HasPolarLift r ψ θ)
    (hCD : ContDiff ℝ 2 kg) (hkg_per : Function.Periodic kg P)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 1 1 0) (r s)) :
    ∃ w : ℝ, ∀ s, r (s + P) = (lightlikeRotMatrix w).mulVec (r s) := by
  obtain ⟨A, ⟨hA, hAv, hper⟩, _⟩ := existsUnique_lorentz_periodic hLC hLift hCD hkg_per hAxis
  obtain ⟨w, rfl⟩ := hA.eq_lightlikeRotMatrix_of_fix_axis (mulVec_fix_of_smul hc hAv)
  exact ⟨w, hper⟩

end Papers.arxiv_2502_06035
