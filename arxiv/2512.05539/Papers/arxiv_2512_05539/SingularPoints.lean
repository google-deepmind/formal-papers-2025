module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2512_05539.PossiblePositions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Singular Boundary Points and Circle Intersections

Formalization of the singular boundary-point parametrization (Lemma 3) from
Section 3.1.2 (`prior.tex`) of Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation
of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `paperAngle`, `paperAngleSign`, `unitDir_paperAngle`, `paperAngle_eq_sign_arccos`,
  `unitDir_paperAngle_eq_unitDir_sign_arccos`, `unitDir_paperAngle_swap`: center-to-center azimuth
  `α_{ij}` and its signed `arccos` representation.
* `halfChordAngle`, `hasDerivAt_halfChordAngle`: half-chord angle `β_{ij}(r) = arccos(d / (2r))`
  and its radius derivative.
* `circleInterAnglePos`, `circleInterAngleNeg`, `circleInterPointPos`, `circleInterPointNeg`,
  `circleInterPointSigned`: two-circle intersection points `x_{ij±}` matching
  `EuclideanGeometry.circleInterPos` / `circleInterNeg`, swap identities `x_{ij+} = x_{ji-}`, and
  exact sphere-intersection classification `mem_sphere_inter_sphere_iff`.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Lemma 3 (`prior.tex:584-602`).
-/

public section

namespace Papers.arxiv_2512_05539

open Metric Set
open scoped EuclideanGeometry

/-! ### Singular boundary points (`lem:singular points`) -/

section SingularPoints

/-- Center-to-center azimuth `α_{ij} = arctan2(y₁ - x₁, y₀ - x₀) ∈ (-π, π]` from `x` to `y`. -/
noncomputable def paperAngle (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (y 1 - x 1) (y 0 - x 0)

lemma paperAngle_def (x y : EuclideanSpace ℝ (Fin 2)) :
    paperAngle x y = Real.arctan2 (y 1 - x 1) (y 0 - x 0) := by rfl

lemma paperAngle_mem_Ioc (x y : EuclideanSpace ℝ (Fin 2)) :
    paperAngle x y ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc _ _

/-- Combined sign `s_{ij} = sgn(y₁ - x₁) + (1 - sgn(y₁ - x₁)²) * sgn(y₀ - x₀)`. -/
noncomputable def paperAngleSign (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sign (y 1 - x 1) + (1 - Real.sign (y 1 - x 1) ^ 2) * Real.sign (y 0 - x 0)

lemma paperAngleSign_def (x y : EuclideanSpace ℝ (Fin 2)) :
    paperAngleSign x y =
      Real.sign (y 1 - x 1) + (1 - Real.sign (y 1 - x 1) ^ 2) * Real.sign (y 0 - x 0) := by rfl

/-- Unit direction `unitDir t` is continuous in `t`. -/
lemma continuous_unitDir : Continuous (fun t : ℝ ↦ EuclideanGeometry.unitDir t) := by
  have hfun : (fun t : ℝ ↦ EuclideanGeometry.unitDir t) =
      fun t : ℝ ↦ EuclideanGeometry.planarPoint (Real.cos t) (Real.sin t) := by
    ext t i; fin_cases i <;> rfl
  rw [hfun]
  exact EuclideanGeometry.continuous_planarPoint.comp
    (Real.continuous_cos.prodMk Real.continuous_sin)

/-- Unit direction at `paperAngle x y` equals `(dist x y)⁻¹ • (y - x)` for all `x ≠ y`. -/
theorem unitDir_paperAngle {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    EuclideanGeometry.unitDir (paperAngle x y) = (dist x y)⁻¹ • (y - x) := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hnorm : dist x y = Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_comm, EuclideanGeometry.dist_sq_eq]
  have hcos : dist x y * Real.cos (paperAngle x y) = y 0 - x 0 := by
    rw [paperAngle_def, hnorm, Real.norm_mul_cos_arctan2]
  have hsin : dist x y * Real.sin (paperAngle x y) = y 1 - x 1 := by
    rw [paperAngle_def, hnorm, Real.norm_mul_sin_arctan2]
  ext i; fin_cases i
  · simp [← hcos, inv_mul_cancel_left₀ hd.ne']
  · simp [← hsin, inv_mul_cancel_left₀ hd.ne']

lemma sub_eq_dist_smul_unitDir_paperAngle {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    y - x = dist x y • EuclideanGeometry.unitDir (paperAngle x y) := by
  rw [unitDir_paperAngle hne, smul_smul, mul_inv_cancel₀ (dist_pos.mpr hne).ne', one_smul]

/-- Signed arccosine representation `α_{ij} = s_{ij} * arccos ((y₀ - x₀) / dist x y)` on
`(-π, π)` (Lemma 3). -/
theorem paperAngle_eq_sign_arccos {x y : EuclideanSpace ℝ (Fin 2)}
    (hbranch : y 1 ≠ x 1 ∨ x 0 < y 0) :
    paperAngle x y = paperAngleSign x y * Real.arccos ((y 0 - x 0) / dist x y) := by
  have hne : x ≠ y := by rintro rfl; rcases hbranch with h | h <;> simp at h
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hnorm : dist x y = Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_comm, EuclideanGeometry.dist_sq_eq]
  have hcos : (y 0 - x 0) / dist x y = Real.cos (paperAngle x y) := by
    have hmul : dist x y * Real.cos (paperAngle x y) = y 0 - x 0 := by
      rw [paperAngle_def, hnorm, Real.norm_mul_cos_arctan2]
    rw [← hmul, mul_div_cancel_left₀ _ hd.ne']
  rcases lt_trichotomy (y 1 - x 1) 0 with hneg | hzero | hpos
  · have hsign : paperAngleSign x y = -1 := by
      rw [paperAngleSign_def, Real.sign_of_neg hneg]; ring
    have hα_lt : paperAngle x y < 0 := by
      rw [← not_le, paperAngle_def, Real.arctan2_nonneg_iff]; linarith
    have harc : Real.arccos ((y 0 - x 0) / dist x y) = -paperAngle x y := by
      rw [hcos, ← Real.cos_neg, Real.arccos_cos (by linarith)
        (by linarith [(paperAngle_mem_Ioc x y).1])]
    rw [hsign, harc]; ring
  · have hdx : 0 < y 0 - x 0 :=
      sub_pos.mpr (hbranch.resolve_left (not_not.mpr (sub_eq_zero.mp hzero)))
    have hsign : paperAngleSign x y = 1 := by
      rw [paperAngleSign_def, hzero, Real.sign_zero, Real.sign_of_pos hdx]; norm_num
    have hα : paperAngle x y = 0 := by
      rw [paperAngle_def, Real.arctan2_eq_zero_iff]; exact ⟨hdx.le, hzero⟩
    rw [hsign, hcos, hα, Real.cos_zero, Real.arccos_one, mul_zero]
  · have hsign : paperAngleSign x y = 1 := by
      rw [paperAngleSign_def, Real.sign_of_pos hpos]; ring
    have hα_ge : 0 ≤ paperAngle x y := by
      rw [paperAngle_def, Real.arctan2_nonneg_iff]; exact hpos.le
    rw [hsign, hcos, Real.arccos_cos hα_ge (Real.arctan2_le_pi _ _), one_mul]

/-- Unit direction agreement for `paperAngle x y` and `s_{ij} * arccos (...)` for all `x ≠ y`. -/
theorem unitDir_paperAngle_eq_unitDir_sign_arccos {x y : EuclideanSpace ℝ (Fin 2)}
    (hne : x ≠ y) :
    EuclideanGeometry.unitDir (paperAngle x y) = EuclideanGeometry.unitDir
      (paperAngleSign x y * Real.arccos ((y 0 - x 0) / dist x y)) := by
  by_cases hbranch : y 1 ≠ x 1 ∨ x 0 < y 0
  · rw [paperAngle_eq_sign_arccos hbranch]
  · push Not at hbranch
    have h0 : y 0 < x 0 := lt_of_le_of_ne hbranch.2 fun heq ↦
      hne (by ext i; fin_cases i <;> simp [heq, hbranch.1])
    have hdx : y 0 - x 0 < 0 := sub_neg.mpr h0
    have hdy : y 1 - x 1 = 0 := sub_eq_zero.mpr hbranch.1
    have hd : dist x y = -(y 0 - x 0) := by
      rw [← Real.sqrt_sq dist_nonneg, dist_comm, EuclideanGeometry.dist_sq_eq, hdy,
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hdx]
    have hdiv : (y 0 - x 0) / dist x y = -1 := by rw [hd, div_neg, div_self hdx.ne]
    have hsign : paperAngleSign x y = -1 := by
      rw [paperAngleSign_def, hdy, Real.sign_zero, Real.sign_of_neg hdx]; norm_num
    have hα : paperAngle x y = Real.pi := by
      rw [paperAngle_def, Real.arctan2_eq_pi_iff]; exact ⟨hdx, hdy⟩
    rw [hα, hsign, hdiv, Real.arccos_neg_one, neg_one_mul, EuclideanGeometry.unitDir_neg_pi]

/-- Swapping centers rotates the unit direction by `π`: `unitDir (paperAngle y x) =
unitDir (paperAngle x y - π)`. -/
theorem unitDir_paperAngle_swap {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    EuclideanGeometry.unitDir (paperAngle y x) =
      EuclideanGeometry.unitDir (paperAngle x y - Real.pi) := by
  have hswap : EuclideanGeometry.unitDir (paperAngle y x) =
      -EuclideanGeometry.unitDir (paperAngle x y) := by
    rw [unitDir_paperAngle hne.symm, unitDir_paperAngle hne, dist_comm y x, ← neg_sub y x,
      smul_neg]
  rw [hswap]; ext i; fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

/-- Half-chord offset angle `β_{ij}(r) = arccos (dist x y / (2 * r))` (Lemma 3). -/
noncomputable def halfChordAngle (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  Real.arccos (dist x y / (2 * r))

lemma halfChordAngle_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    halfChordAngle x y r = Real.arccos (dist x y / (2 * r)) := by rfl

theorem halfChordAngle_symm (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    halfChordAngle y x r = halfChordAngle x y r := by
  rw [halfChordAngle_def, halfChordAngle_def, dist_comm]

lemma halfChordAngle_mem_Icc (x y : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    halfChordAngle x y r ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (div_nonneg dist_nonneg (by linarith))⟩

lemma halfChordAngle_mem_Ioo {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) {r : ℝ} (hr : 0 < r)
    (hlt : dist x y < 2 * r) : halfChordAngle x y r ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arccos_pos.mpr ((div_lt_one (by linarith)).mpr hlt),
    Real.arccos_lt_pi_div_two.mpr (div_pos (dist_pos.mpr hne) (by linarith))⟩

lemma continuousOn_halfChordAngle (x y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun r ↦ halfChordAngle x y r) (Set.Ioi 0) :=
  ContinuousOn.arccos (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    fun _ hr ↦ (mul_pos two_pos hr).ne')

/-- Derivative of `halfChordAngle x y` with respect to `r` for `0 < r` and `dist x y < 2 * r`. -/
theorem hasDerivAt_halfChordAngle {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) {r : ℝ}
    (hr : 0 < r) (hlt : dist x y < 2 * r) :
    HasDerivAt (fun t ↦ halfChordAngle x y t)
      (dist x y / (r * Real.sqrt (4 * r ^ 2 - dist x y ^ 2))) r := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hu_pos : 0 < dist x y / (2 * r) := div_pos hd (by linarith)
  have hu_lt : dist x y / (2 * r) < 1 := (div_lt_one (by linarith)).mpr hlt
  have harc := Real.hasDerivAt_arccos (by linarith) hu_lt.ne
  have hinv : HasDerivAt (fun t : ℝ ↦ dist x y / (2 * t)) (-(dist x y / 2) / r ^ 2) r := by
    have h : HasDerivAt (fun t : ℝ ↦ (dist x y / 2) * t⁻¹)
        ((dist x y / 2) * (-1 / r ^ 2)) r := ((hasDerivAt_id r).inv hr.ne').const_mul _
    convert h using 1 <;> [ext t; skip] <;> ring
  have hid : (2 * r) ^ 2 * (1 - (dist x y / (2 * r)) ^ 2) = 4 * r ^ 2 - dist x y ^ 2 := by
    field_simp [hr.ne']; ring
  have hsqrt : 2 * r * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) =
      Real.sqrt (4 * r ^ 2 - dist x y ^ 2) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * r)]
    rw [← Real.sqrt_mul (sq_nonneg _), hid]
  have hden : Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hderiv : -(1 / Real.sqrt (1 - (dist x y / (2 * r)) ^ 2)) * (-(dist x y / 2) / r ^ 2) =
      dist x y / (r * Real.sqrt (4 * r ^ 2 - dist x y ^ 2)) := by
    rw [← hsqrt]; field_simp [hr.ne', hden]
  simpa only [halfChordAngle_def, Function.comp_def, hderiv] using harc.comp r hinv

/-- Positive intersection angle `t_{ij+} = α_{ij} + β_{ij}(r)` around `x`. -/
noncomputable def circleInterAnglePos (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  paperAngle x y + halfChordAngle x y r

/-- Negative intersection angle `t_{ij-} = α_{ij} - β_{ij}(r)` around `x`. -/
noncomputable def circleInterAngleNeg (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  paperAngle x y - halfChordAngle x y r

lemma circleInterAnglePos_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleInterAnglePos x y r = paperAngle x y + halfChordAngle x y r := by rfl

lemma circleInterAngleNeg_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleInterAngleNeg x y r = paperAngle x y - halfChordAngle x y r := by rfl

/-- Positive intersection point `x_{ij+} = x + r • unitDir (t_{ij+})`. -/
noncomputable def circleInterPointPos (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) := arcPoint x r (circleInterAnglePos x y r)

/-- Negative intersection point `x_{ij-} = x + r • unitDir (t_{ij-})`. -/
noncomputable def circleInterPointNeg (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) := arcPoint x r (circleInterAngleNeg x y r)

lemma circleInterPointPos_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleInterPointPos x y r = arcPoint x r (circleInterAnglePos x y r) := by rfl

lemma circleInterPointNeg_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleInterPointNeg x y r = arcPoint x r (circleInterAngleNeg x y r) := by rfl

/-- Signed intersection point `x_{ij±}` parameterized by `isPos : Bool`. -/
noncomputable def circleInterPointSigned (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (isPos : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if isPos then circleInterPointPos x y r else circleInterPointNeg x y r

lemma circleInterPointSigned_def (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (isPos : Bool) :
    circleInterPointSigned x y r isPos =
      if isPos then circleInterPointPos x y r else circleInterPointNeg x y r := by rfl

lemma continuousOn_circleInterPointPos (x y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun r ↦ circleInterPointPos x y r) (Set.Ioi 0) := by
  simp_rw [circleInterPointPos_def, arcPoint_def]
  exact continuousOn_const.add (continuousOn_id.smul (continuous_unitDir.comp_continuousOn
    (continuousOn_const.add (continuousOn_halfChordAngle x y))))

lemma continuousOn_circleInterPointNeg (x y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun r ↦ circleInterPointNeg x y r) (Set.Ioi 0) := by
  simp_rw [circleInterPointNeg_def, arcPoint_def]
  exact continuousOn_const.add (continuousOn_id.smul (continuous_unitDir.comp_continuousOn
    (continuousOn_const.sub (continuousOn_halfChordAngle x y))))

lemma continuousOn_circleInterPointSigned (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    ContinuousOn (fun r ↦ circleInterPointSigned x y r isPos) (Set.Ioi 0) := by
  cases isPos <;> simp [circleInterPointSigned, continuousOn_circleInterPointNeg,
    continuousOn_circleInterPointPos]

private lemma circleInterPoint_eq_aux {x y : EuclideanSpace ℝ (Fin 2)} {r sgn : ℝ}
    (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r) (hsgn : sgn = 1 ∨ sgn = -1) :
    arcPoint x r (paperAngle x y + sgn * halfChordAngle x y r) =
      x + ((dist x y ^ 2 + r ^ 2 - r ^ 2) / (2 * dist x y)) • ((dist x y)⁻¹ • (y - x)) +
        (sgn * Real.sqrt
          (max 0 (r ^ 2 - ((dist x y ^ 2 + r ^ 2 - r ^ 2) / (2 * dist x y)) ^ 2))) •
          EuclideanGeometry.rot90 ((dist x y)⁻¹ • (y - x)) := by
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hcos_β : Real.cos (halfChordAngle x y r) = dist x y / (2 * r) := Real.cos_arccos
    (by linarith [div_nonneg (dist_nonneg (x := x) (y := y)) (by linarith : 0 ≤ 2 * r)])
    ((div_le_one (by linarith)).mpr hle)
  have hsin_β : Real.sin (halfChordAngle x y r) = Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) :=
    Real.sin_arccos _
  have hsimp : (dist x y ^ 2 + r ^ 2 - r ^ 2) / (2 * dist x y) = dist x y / 2 := by
    field_simp [hd.ne']; ring
  have hrad : r ^ 2 * (1 - (dist x y / (2 * r)) ^ 2) = r ^ 2 - (dist x y / 2) ^ 2 := by
    field_simp [hr.ne']
  have hmax : Real.sqrt
      (max 0 (r ^ 2 - ((dist x y ^ 2 + r ^ 2 - r ^ 2) / (2 * dist x y)) ^ 2)) =
      r * Real.sin (halfChordAngle x y r) := by
    rw [hsimp, max_eq_right (by nlinarith), hsin_β]
    conv_rhs => lhs; rw [← Real.sqrt_sq hr.le]
    rw [← Real.sqrt_mul (sq_nonneg _), hrad]
  have hrcos : (dist x y ^ 2 + r ^ 2 - r ^ 2) / (2 * dist x y) =
      r * Real.cos (halfChordAngle x y r) := by rw [hcos_β]; field_simp [hd.ne', hr.ne']; ring
  rw [hmax, hrcos, (unitDir_paperAngle hne).symm, arcPoint_def]
  have hcos_sgn : Real.cos (sgn * halfChordAngle x y r) = Real.cos (halfChordAngle x y r) := by
    rcases hsgn with rfl | rfl <;> simp
  have hsin_sgn : Real.sin (sgn * halfChordAngle x y r) =
      sgn * Real.sin (halfChordAngle x y r) := by rcases hsgn with rfl | rfl <;> simp
  ext i; fin_cases i <;>
    simp [EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one, Real.cos_add,
      Real.sin_add, hcos_sgn, hsin_sgn] <;> ring

theorem circleInterPointPos_eq_circleInterPos {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    circleInterPointPos x y r = EuclideanGeometry.circleInterPos x y r r := by
  rw [circleInterPointPos_def, circleInterAnglePos_def, EuclideanGeometry.circleInterPos_def]
  simpa using circleInterPoint_eq_aux hne hr hle (Or.inl rfl)

theorem circleInterPointNeg_eq_circleInterNeg {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    circleInterPointNeg x y r = EuclideanGeometry.circleInterNeg x y r r := by
  have hadd : paperAngle x y - halfChordAngle x y r =
      paperAngle x y + (-1) * halfChordAngle x y r := by ring
  rw [circleInterPointNeg_def, circleInterAngleNeg_def, EuclideanGeometry.circleInterNeg_def,
    hadd, circleInterPoint_eq_aux hne hr hle (Or.inr rfl), neg_one_mul, neg_smul, ← sub_eq_add_neg]

theorem dist_circleInterPointPos_left {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) : dist (circleInterPointPos x y r) x = r := by
  rw [circleInterPointPos_eq_circleInterPos hne hr hle]
  exact EuclideanGeometry.dist_circleInterPos_left hne hr.le hr.le (by simp) (by linarith)

theorem dist_circleInterPointPos_right {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) : dist (circleInterPointPos x y r) y = r := by
  rw [circleInterPointPos_eq_circleInterPos hne hr hle]
  exact EuclideanGeometry.dist_circleInterPos_right hne hr.le hr.le (by simp) (by linarith)

theorem dist_circleInterPointNeg_left {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) : dist (circleInterPointNeg x y r) x = r := by
  rw [circleInterPointNeg_eq_circleInterNeg hne hr hle]
  exact EuclideanGeometry.dist_circleInterNeg_left hne hr.le hr.le (by simp) (by linarith)

theorem dist_circleInterPointNeg_right {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) : dist (circleInterPointNeg x y r) y = r := by
  rw [circleInterPointNeg_eq_circleInterNeg hne hr hle]
  exact EuclideanGeometry.dist_circleInterNeg_right hne hr.le hr.le (by simp) (by linarith)

lemma dist_circleInterPointSigned_left {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (isPos : Bool) (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    dist (circleInterPointSigned x y r isPos) x = r := by
  cases isPos <;> simp [circleInterPointSigned, dist_circleInterPointNeg_left hne hr hle,
    dist_circleInterPointPos_left hne hr hle]

lemma dist_circleInterPointSigned_right {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (isPos : Bool) (hne : x ≠ y) (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    dist (circleInterPointSigned x y r isPos) y = r := by
  cases isPos <;> simp [circleInterPointSigned, dist_circleInterPointNeg_right hne hr hle,
    dist_circleInterPointPos_right hne hr hle]

/-- Symmetry identity `x_{ij+} = x_{ji-}` (Lemma 3). -/
theorem circleInterPointPos_swap {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    circleInterPointPos x y r = circleInterPointNeg y x r := by
  rw [circleInterPointPos_eq_circleInterPos hne hr hle,
    circleInterPointNeg_eq_circleInterNeg hne.symm hr (by rwa [dist_comm])]
  have h1 := EuclideanGeometry.dist_circleInterPos_right hne hr.le hr.le (by simp) (by linarith)
  have h2 := EuclideanGeometry.dist_circleInterPos_left hne hr.le hr.le (by simp) (by linarith)
  have hpos := EuclideanGeometry.planarCross_circleInterPos_nonneg hne r r
  have hcross : EuclideanGeometry.planarCross (x - y)
      (EuclideanGeometry.circleInterPos x y r r - y) ≤ 0 := by
    have heq : EuclideanGeometry.planarCross (x - y)
        (EuclideanGeometry.circleInterPos x y r r - y) =
        -EuclideanGeometry.planarCross (y - x) (EuclideanGeometry.circleInterPos x y r r - x) := by
      simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
    linarith
  exact EuclideanGeometry.eq_circleInterNeg_of_dist_eq hne.symm h1 h2 hcross

/-- Symmetry identity `x_{ij-} = x_{ji+}` (Lemma 3). -/
theorem circleInterPointNeg_swap {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    circleInterPointNeg x y r = circleInterPointPos y x r :=
  (circleInterPointPos_swap hne.symm hr (by rwa [dist_comm])).symm

/-- Signed swap identity `circleInterPointSigned x y r b = circleInterPointSigned y x r (!b)`. -/
theorem circleInterPointSigned_swap {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) (b : Bool) :
    circleInterPointSigned x y r b = circleInterPointSigned y x r (!b) := by
  cases b
  · simpa [circleInterPointSigned] using circleInterPointNeg_swap hne hr hle
  · simpa [circleInterPointSigned] using circleInterPointPos_swap hne hr hle

/-- Exact classification of `Metric.sphere x r ∩ Metric.sphere y r` (`x ≠ y`, `0 < r`,
`dist x y ≤ 2 * r`). -/
theorem mem_sphere_inter_sphere_iff {x y p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hne : x ≠ y)
    (hr : 0 < r) (hle : dist x y ≤ 2 * r) :
    p ∈ Metric.sphere x r ∩ Metric.sphere y r ↔
      p = circleInterPointPos x y r ∨ p = circleInterPointNeg x y r := by
  constructor
  · rintro ⟨hx, hy⟩; rw [Metric.mem_sphere] at hx hy
    rw [circleInterPointPos_eq_circleInterPos hne hr hle,
      circleInterPointNeg_eq_circleInterNeg hne hr hle]
    exact EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hne hx hy
  · rintro (rfl | rfl)
    · exact ⟨Metric.mem_sphere.mpr (dist_circleInterPointPos_left hne hr hle),
        Metric.mem_sphere.mpr (dist_circleInterPointPos_right hne hr hle)⟩
    · exact ⟨Metric.mem_sphere.mpr (dist_circleInterPointNeg_left hne hr hle),
        Metric.mem_sphere.mpr (dist_circleInterPointNeg_right hne hr hle)⟩

lemma sphere_inter_sphere_eq_empty_of_lt {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hlt : 2 * r < dist x y) : Metric.sphere x r ∩ Metric.sphere y r = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hy; have htri := dist_triangle x p y; rw [dist_comm x p, hx, hy] at htri; linarith

end SingularPoints

end Papers.arxiv_2512_05539
