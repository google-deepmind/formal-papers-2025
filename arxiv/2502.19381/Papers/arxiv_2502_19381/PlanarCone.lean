module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2502_19381.Hyperangle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Planar Cone Geometry, Enlarged Sector, and Stationarity Reduction

Formalization under standard Lean axioms of the two-dimensional coordinate framework and
stationarity reduction for a planar cone $K \subseteq E$ spanned by two linearly independent
vectors $e_0, e_1$ in an abstract two-dimensional real inner product space $E$:

1. **Canonical bisector and enlarged sector**: the unit angle bisector `planarBisector`, the
   orthogonal unit vector `planarOrthBisector`, the critical half-angle `planarSectorHalfAngle`,
   and the enlarged closed sector `planarEnlargedCone` with strict inclusion $K \subset T$ when
   $\alpha = \angle(e_0, e_1) < \pi / 2$.
2. **Orthonormal and unit-ray coordinates**: coordinate expansions in the `(planarBisector,
   planarOrthBisector)` frame, `planarUnitRayCoord`, and coordinate characterizations of $K$,
   $\mathrm{int}(K)$, $K^{*,\circ}$, $T$, $\mathrm{int}(T)$, and $\partial T$.
3. **Stationarity reduction and volume derivative**: the ratio function `planarRatioFn`, the
   parameterized admissible normal `planarAdmissibleVec`, reduction of `IsStationaryHyperplane`
   to $X > 0$ and $Y / X = f_\alpha(r)$, exact rational formula for $V_K(b_A(r))^2$, and
   factorization of its derivative via $X f_\alpha(r) - Y$.

## Main declarations

* `planarBisector`, `planarOrthBisector`, `planarSectorHalfAngle`, `planarEnlargedCone`,
  `hyperangleCone_ssubset_planarEnlargedCone`, `planarUnitRayCoord`, `planarRatioFn`,
  `planarAdmissibleVec`, `planarAdmissibleVec_mem_admissibleVectors_iff`,
  `eq_planarAdmissibleVec_of_mem_admissibleVectors`, `coneSectionVolume_finrank_two_eq_dist`,
  `coneSectionVolume_sq_planarAdmissibleVec`,
  `isStationaryHyperplane_finrank_two_iff_planarRatioFn`,
  `isStationaryHyperplane_planarAdmissibleVec`, `hasDerivAt_volumeSq_planarAdmissibleVec`.

## Source correspondence

* Section 2 (`cone.tex`, lines 265–287, `arXiv:2502.19381v2`):
  planar sector geometry and stationarity reduction for $n = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Canonical bisector, orthogonal frame, and enlarged planar sector -/

section PlanarGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def unitVec (x : E) : E := ‖x‖⁻¹ • x

private lemma norm_unitVec {x : E} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma linearIndependent_unitPair (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ unitVec (e i)) :=
  hli.units_smul fun i ↦ Units.mk0 ‖e i‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr (hli.ne_zero i)))

private lemma unitPair_add_ne_zero (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    unitVec (e 0) + unitVec (e 1) ≠ 0 := by
  intro h0
  have hsum : (∑ i : Fin 2, (1 : ℝ) • unitVec (e i)) = 0 := by simpa [Fin.sum_univ_two] using h0
  have h1 : (1 : ℝ) = 0 :=
    Fintype.linearIndependent_iff.mp (linearIndependent_unitPair e hli) _ hsum 0
  norm_num at h1

private lemma unitPair_sub_ne_zero (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    unitVec (e 0) - unitVec (e 1) ≠ 0 := by
  intro h0
  have hsum : (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) • unitVec (e i)) = 0 := by
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using h0
  have h1 := Fintype.linearIndependent_iff.mp (linearIndependent_unitPair e hli) _ hsum 0
  norm_num at h1

/-- Two linearly independent vectors in `E` form a strictly positive angle. -/
lemma angle_pos_of_linearIndependent (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    0 < InnerProductGeometry.angle (e 0) (e 1) := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_
  obtain ⟨_, r, _, hrel⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
  have hsum : (∑ i : Fin 2, (if i = 0 then r else -1) • e i) = 0 := by
    simp [Fin.sum_univ_two, ← hrel]
  have h1 := Fintype.linearIndependent_iff.mp hli _ hsum 1; norm_num at h1

/-- Two linearly independent vectors in `E` form an angle strictly less than `π`. -/
lemma angle_lt_pi_of_linearIndependent (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    InnerProductGeometry.angle (e 0) (e 1) < Real.pi := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_
  obtain ⟨_, r, _, hrel⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
  have hsum : (∑ i : Fin 2, (if i = 0 then -r else 1) • e i) = 0 := by
    simp [Fin.sum_univ_two, ← hrel]
  have h1 := Fintype.linearIndependent_iff.mp hli _ hsum 1; norm_num at h1

/-- `Real.sin (angle (e 0) (e 1) / 2)` is strictly positive for linearly independent `e`. -/
lemma sin_half_angle_pos (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    0 < Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos (angle_pos_of_linearIndependent e hli))
    ((half_lt_self (angle_pos_of_linearIndependent e hli)).trans
      (angle_lt_pi_of_linearIndependent e hli))

/-- `Real.cos (angle (e 0) (e 1) / 2)` is strictly positive for linearly independent `e`. -/
lemma cos_half_angle_pos (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    0 < Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [angle_pos_of_linearIndependent e hli, Real.pi_pos],
     by linarith [angle_lt_pi_of_linearIndependent e hli, Real.pi_pos]⟩

private lemma inner_unitPair_eq_cos_angle (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ⟪unitVec (e 0), unitVec (e 1)⟫ = Real.cos (InnerProductGeometry.angle (e 0) (e 1)) := by
  rw [unitVec, unitVec, real_inner_smul_left, real_inner_smul_right,
    InnerProductGeometry.cos_angle]
  field_simp [norm_ne_zero_iff.mpr (hli.ne_zero 0), norm_ne_zero_iff.mpr (hli.ne_zero 1)]

private lemma norm_unitPair_add (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖unitVec (e 0) + unitVec (e 1)‖ =
      2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) := by
  have hc := cos_half_angle_pos e hli
  have hcos : Real.cos (InnerProductGeometry.angle (e 0) (e 1)) =
      2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_add_sq_real, norm_unitVec (hli.ne_zero 0), norm_unitVec (hli.ne_zero 1),
    inner_unitPair_eq_cos_angle e hli, hcos]; ring

private lemma norm_unitPair_sub (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖unitVec (e 0) - unitVec (e 1)‖ =
      2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) := by
  have hs := sin_half_angle_pos e hli
  have hcos : Real.cos (InnerProductGeometry.angle (e 0) (e 1)) =
      1 - 2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 := by
    conv_lhs =>
      rw [show InnerProductGeometry.angle (e 0) (e 1) =
        2 * (InnerProductGeometry.angle (e 0) (e 1) / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle (e 0) (e 1) / 2)]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sub_sq_real, norm_unitVec (hli.ne_zero 0), norm_unitVec (hli.ne_zero 1),
    inner_unitPair_eq_cos_angle e hli, hcos]; ring

/-- Canonical unit angle bisector of two linearly independent vectors `e 0, e 1 : E`, defined as
`(‖u₀ + u₁‖)⁻¹ • (u₀ + u₁)` where `uᵢ = ‖e i‖⁻¹ • e i`. -/
noncomputable def planarBisector (e : Fin 2 → E) (_hli : LinearIndependent ℝ e) : E :=
  let u₀ := ‖e 0‖⁻¹ • e 0
  let u₁ := ‖e 1‖⁻¹ • e 1
  (‖u₀ + u₁‖)⁻¹ • (u₀ + u₁)

/-- Definitional unfolding of `planarBisector`. -/
lemma planarBisector_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    planarBisector e hli =
      (‖‖e 0‖⁻¹ • e 0 + ‖e 1‖⁻¹ • e 1‖)⁻¹ • (‖e 0‖⁻¹ • e 0 + ‖e 1‖⁻¹ • e 1) :=
  rfl

/-- `planarBisector e hli` has unit norm. -/
@[simp, grind =]
theorem norm_planarBisector_eq_one (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖planarBisector e hli‖ = 1 := by
  rw [planarBisector_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (unitPair_add_ne_zero e hli))

/-- Self-inner-product of `planarBisector e hli` equals `1`. -/
@[grind =]
theorem inner_planarBisector_self (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ⟪planarBisector e hli, planarBisector e hli⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarBisector_eq_one, one_pow]

/-- `planarBisector e hli` is nonzero. -/
theorem planarBisector_ne_zero (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    planarBisector e hli ≠ 0 := by
  intro h0; have hn := norm_planarBisector_eq_one e hli; simp [h0] at hn

/-- Canonical unit vector orthogonal to `planarBisector e hli` in the plane spanned by `e`,
defined as `(‖u₀ - u₁‖)⁻¹ • (u₀ - u₁)`. -/
noncomputable def planarOrthBisector (e : Fin 2 → E) (_hli : LinearIndependent ℝ e) : E :=
  let u₀ := ‖e 0‖⁻¹ • e 0
  let u₁ := ‖e 1‖⁻¹ • e 1
  (‖u₀ - u₁‖)⁻¹ • (u₀ - u₁)

/-- Definitional unfolding of `planarOrthBisector`. -/
lemma planarOrthBisector_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    planarOrthBisector e hli =
      (‖‖e 0‖⁻¹ • e 0 - ‖e 1‖⁻¹ • e 1‖)⁻¹ • (‖e 0‖⁻¹ • e 0 - ‖e 1‖⁻¹ • e 1) :=
  rfl

/-- `planarOrthBisector e hli` has unit norm. -/
@[simp, grind =]
theorem norm_planarOrthBisector_eq_one (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖planarOrthBisector e hli‖ = 1 := by
  rw [planarOrthBisector_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (unitPair_sub_ne_zero e hli))

/-- Self-inner-product of `planarOrthBisector e hli` equals `1`. -/
@[grind =]
theorem inner_planarOrthBisector_self (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ⟪planarOrthBisector e hli, planarOrthBisector e hli⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarOrthBisector_eq_one, one_pow]

/-- `planarBisector e hli` and `planarOrthBisector e hli` are orthogonal. -/
@[simp, grind =]
theorem inner_planarBisector_planarOrthBisector (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ⟪planarBisector e hli, planarOrthBisector e hli⟫ = 0 := by
  rw [planarBisector_def, planarOrthBisector_def, real_inner_smul_left, real_inner_smul_right]
  have hid : ⟪unitVec (e 0) + unitVec (e 1), unitVec (e 0) - unitVec (e 1)⟫ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_unitVec (hli.ne_zero 0), norm_unitVec (hli.ne_zero 1),
      real_inner_comm (unitVec (e 1)) (unitVec (e 0))]
    ring
  change _ * (_ * ⟪unitVec (e 0) + unitVec (e 1), unitVec (e 0) - unitVec (e 1)⟫) = 0
  rw [hid, mul_zero, mul_zero]

/-- `planarOrthBisector e hli` and `planarBisector e hli` are orthogonal. -/
@[simp, grind =]
theorem inner_planarOrthBisector_planarBisector (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ⟪planarOrthBisector e hli, planarBisector e hli⟫ = 0 := by
  rw [real_inner_comm, inner_planarBisector_planarOrthBisector]

/-- The pair `(planarBisector e hli, planarOrthBisector e hli)` is orthonormal. -/
theorem planarBisector_orthonormal_pair (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    Orthonormal ℝ ![planarBisector e hli, planarOrthBisector e hli] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp

private lemma cos_sin_smul_planarBisector (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarBisector e hli =
      (2 : ℝ)⁻¹ • (unitVec (e 0) + unitVec (e 1)) ∧
    Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarOrthBisector e hli =
      (2 : ℝ)⁻¹ • (unitVec (e 0) - unitVec (e 1)) := by
  have hc := (cos_half_angle_pos e hli).ne'
  have hs := (sin_half_angle_pos e hli).ne'
  rw [planarBisector_def, planarOrthBisector_def]
  change _ • (‖unitVec (e 0) + unitVec (e 1)‖⁻¹ • _) = _ ∧
    _ • (‖unitVec (e 0) - unitVec (e 1)‖⁻¹ • _) = _
  rw [norm_unitPair_add e hli, norm_unitPair_sub e hli, smul_smul, smul_smul]
  exact ⟨by congr 1; field_simp [hc], by congr 1; field_simp [hs]⟩

/-- Decomposition of the first unit ray `‖e 0‖⁻¹ • e 0` in the `(wPlus, wMinus)` frame. -/
theorem unitize_zero_eq_cos_smul_add_sin_smul (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖e 0‖⁻¹ • e 0 =
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarBisector e hli +
        Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarOrthBisector e hli := by
  obtain ⟨h1, h2⟩ := cos_sin_smul_planarBisector e hli
  rw [h1, h2]; change unitVec (e 0) = _; module

/-- Decomposition of the second unit ray `‖e 1‖⁻¹ • e 1` in the `(wPlus, wMinus)` frame. -/
theorem unitize_one_eq_cos_smul_sub_sin_smul (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ‖e 1‖⁻¹ • e 1 =
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarBisector e hli -
        Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) • planarOrthBisector e hli := by
  obtain ⟨h1, h2⟩ := cos_sin_smul_planarBisector e hli
  rw [h1, h2]; change unitVec (e 1) = _; module

/-- The critical sector half-angle $\theta(\alpha) = \arctan\left(\left(\frac{1 + \sin^2(\alpha/2)}
{1 + \cos^2(\alpha/2)}\right)^{3/2}\right)$ governing the enlarged stationary sector for acute
planar cones. -/
noncomputable def planarSectorHalfAngle (α : ℝ) : ℝ :=
  Real.arctan (((1 + Real.sin (α / 2) ^ 2) / (1 + Real.cos (α / 2) ^ 2)) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `planarSectorHalfAngle`. -/
lemma planarSectorHalfAngle_def (α : ℝ) :
    planarSectorHalfAngle α =
      Real.arctan (((1 + Real.sin (α / 2) ^ 2) / (1 + Real.cos (α / 2) ^ 2)) ^ ((3 : ℝ) / 2)) :=
  rfl

/-- `planarSectorHalfAngle α` is strictly positive for all `α : ℝ`. -/
theorem planarSectorHalfAngle_pos (α : ℝ) : 0 < planarSectorHalfAngle α := by
  rw [planarSectorHalfAngle_def, ← Real.arctan_zero, Real.arctan_lt_arctan_iff]
  positivity

/-- `planarSectorHalfAngle α` is strictly less than `π / 2` for all `α : ℝ`. -/
theorem planarSectorHalfAngle_lt_pi_div_two (α : ℝ) :
    planarSectorHalfAngle α < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Exact value of `Real.tan (planarSectorHalfAngle α)`. -/
theorem tan_planarSectorHalfAngle (α : ℝ) :
    Real.tan (planarSectorHalfAngle α) =
      ((1 + Real.sin (α / 2) ^ 2) / (1 + Real.cos (α / 2) ^ 2)) ^ ((3 : ℝ) / 2) :=
  Real.tan_arctan _

/-- `Real.cos (planarSectorHalfAngle α)` is strictly positive for all `α : ℝ`. -/
theorem cos_planarSectorHalfAngle_pos (α : ℝ) :
    0 < Real.cos (planarSectorHalfAngle α) :=
  Real.cos_arctan_pos _

/-- `Real.sin (planarSectorHalfAngle α)` is strictly positive for all `α : ℝ`. -/
theorem sin_planarSectorHalfAngle_pos (α : ℝ) :
    0 < Real.sin (planarSectorHalfAngle α) :=
  Real.sin_pos_of_pos_of_lt_pi (planarSectorHalfAngle_pos α)
    ((planarSectorHalfAngle_lt_pi_div_two α).trans (by linarith [Real.pi_pos]))

/-- `Real.cos (planarSectorHalfAngle α)` is strictly less than `1` for all `α : ℝ`. -/
theorem cos_planarSectorHalfAngle_lt_one (α : ℝ) :
    Real.cos (planarSectorHalfAngle α) < 1 := by
  have hcos : Real.cos 0 = 1 := Real.cos_zero
  rw [← hcos]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    ((planarSectorHalfAngle_lt_pi_div_two α).le.trans (by linarith [Real.pi_pos]))
    (planarSectorHalfAngle_pos α)

/-- For an acute planar angle `0 < α < π / 2`, the half-angle `α / 2` is strictly smaller than
`planarSectorHalfAngle α`, proved via `(1 - s^2)*(1 + s^2)^3 - s^2*(2 - s^2)^3 = (1 - 2*s^2)^3`. -/
theorem half_angle_lt_planarSectorHalfAngle {α : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2) :
    α / 2 < planarSectorHalfAngle α := by
  have hs_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  let s := Real.sin (α / 2)
  let c := Real.cos (α / 2)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by
    dsimp [s, c]; linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have h12s2 : 1 - 2 * s ^ 2 = Real.cos α := by
    conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hid : (1 - s ^ 2) * (1 + s ^ 2) ^ 3 - s ^ 2 * (2 - s ^ 2) ^ 3 = (1 - 2 * s ^ 2) ^ 3 := by
    ring
  have hnum_pos : 0 < (1 - s ^ 2) * (1 + s ^ 2) ^ 3 - s ^ 2 * (2 - s ^ 2) ^ 3 := by
    rw [hid, h12s2]; exact pow_pos hcos_pos 3
  have hc_sq_pos : 0 < 1 - s ^ 2 := hc2 ▸ sq_pos_of_pos hc_pos
  have h2s2 : 1 + c ^ 2 = 2 - s ^ 2 := by rw [hc2]; ring
  have hsq_lt : (Real.tan (α / 2)) ^ 2 < (Real.tan (planarSectorHalfAngle α)) ^ 2 := by
    have hrpow : (((1 + s ^ 2) / (1 + c ^ 2)) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) =
        (1 + s ^ 2) ^ 3 / (1 + c ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow]
    rw [Real.tan_eq_sin_div_cos, div_pow, tan_planarSectorHalfAngle]
    change s ^ 2 / c ^ 2 < (((1 + s ^ 2) / (1 + c ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2
    rw [hrpow, h2s2, hc2, div_lt_div_iff₀ hc_sq_pos (pow_pos (by linarith) 3)]
    linarith
  have htan_lt : Real.tan (α / 2) < Real.tan (planarSectorHalfAngle α) := by
    have h2 : 0 ≤ Real.tan (planarSectorHalfAngle α) := by
      rw [tan_planarSectorHalfAngle]; positivity
    exact (abs_lt_of_sq_lt_sq' hsq_lt h2).2
  rw [← Real.arctan_tan (x := α / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    planarSectorHalfAngle_def, ← tan_planarSectorHalfAngle, Real.arctan_lt_arctan_iff]
  exact htan_lt

/-- The enlarged closed planar sector $T$ with the same bisector `planarBisector e hli` as
`hyperangleCone e hli hdim` and half-angle `planarSectorHalfAngle (angle (e 0) (e 1))`. -/
noncomputable def planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ProperCone ℝ E where
  carrier := {x : E |
    ‖x‖ * Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) ≤
      ⟪planarBisector e hli, x⟫}
  add_mem' {x y} hx hy := by
    have hcos : 0 ≤ Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) :=
      (cos_planarSectorHalfAngle_pos _).le
    calc ‖x + y‖ * Real.cos _
        ≤ (‖x‖ + ‖y‖) * Real.cos _ := mul_le_mul_of_nonneg_right (norm_add_le x y) hcos
      _ = ‖x‖ * Real.cos _ + ‖y‖ * Real.cos _ := add_mul _ _ _
      _ ≤ ⟪planarBisector e hli, x⟫ + ⟪planarBisector e hli, y⟫ := add_le_add hx hy
      _ = ⟪planarBisector e hli, x + y⟫ := (inner_add_right _ _ _).symm
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ‖(c : ℝ) • x‖ * Real.cos _ ≤ ⟪planarBisector e hli, (c : ℝ) • x⟫
    rw [norm_smul, Real.norm_of_nonneg c.2, mul_assoc, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left hx c.2
  isClosed' := by
    let θ := planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))
    let f : E → ℝ := fun x ↦ ⟪planarBisector e hli, x⟫ - ‖x‖ * Real.cos θ
    have hf : Continuous f :=
      (continuous_const.inner continuous_id).sub (continuous_norm.mul continuous_const)
    have hpre : {x : E | ‖x‖ * Real.cos θ ≤ ⟪planarBisector e hli, x⟫} = f ⁻¹' Set.Ici 0 := by
      ext x; simp [f, sub_nonneg]
    rw [hpre]
    exact isClosed_Ici.preimage hf

/-- Definitional unfolding of `planarEnlargedCone`. -/
lemma planarEnlargedCone_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    (planarEnlargedCone e hli : Set E) =
      {x : E | ‖x‖ * Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) ≤
        ⟪planarBisector e hli, x⟫} :=
  rfl

/-- Membership characterization for `planarEnlargedCone`. -/
@[simp, grind =]
lemma mem_planarEnlargedCone_iff (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {x : E} :
    x ∈ planarEnlargedCone e hli ↔
      ‖x‖ * Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) ≤
        ⟪planarBisector e hli, x⟫ :=
  Iff.rfl

private lemma inner_planarBisector_eq_norm_mul_cos_angle (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (x : E) :
    ⟪planarBisector e hli, x⟫ =
      ‖x‖ * Real.cos (InnerProductGeometry.angle (planarBisector e hli) x) := by
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, norm_planarBisector_eq_one, one_mul]
  ring

private lemma planarSectorHalfAngle_mem_Icc (α : ℝ) :
    planarSectorHalfAngle α ∈ Icc 0 Real.pi :=
  ⟨(planarSectorHalfAngle_pos _).le,
   (planarSectorHalfAngle_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])⟩

/-- Angle characterization of `planarEnlargedCone`: `x ∈ planarEnlargedCone e hli` iff `x = 0` or
`angle (planarBisector e hli) x ≤ planarSectorHalfAngle α`. -/
theorem mem_planarEnlargedCone_iff_angle (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {x : E} :
    x ∈ planarEnlargedCone e hli ↔
      x = 0 ∨ InnerProductGeometry.angle (planarBisector e hli) x ≤
        planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1)) := by
  rw [mem_planarEnlargedCone_iff]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [inner_planarBisector_eq_norm_mul_cos_angle, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx0)]
    simp only [hx0, false_or]
    exact Real.strictAntiOn_cos.le_iff_ge (planarSectorHalfAngle_mem_Icc _)
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩

/-- `planarEnlargedCone e hli` is salient. -/
theorem isSalient_planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    (planarEnlargedCone e hli).IsSalient := by
  intro x hx hnx
  rw [mem_planarEnlargedCone_iff] at hx hnx
  rw [norm_neg, inner_neg_right] at hnx
  have hcos_pos := cos_planarSectorHalfAngle_pos (InnerProductGeometry.angle (e 0) (e 1))
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])

/-- `planarEnlargedCone e hli` is salient as a `ConvexCone ℝ E`. -/
theorem salient_planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    ((planarEnlargedCone e hli : ProperCone ℝ E) : ConvexCone ℝ E).Salient :=
  ProperCone.isSalient_iff_salient_toConvexCone.mp (isSalient_planarEnlargedCone e hli)

/-- Interior characterization for `planarEnlargedCone`. -/
@[simp, grind =]
theorem mem_interior_planarEnlargedCone_iff (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {x : E} :
    x ∈ interior (planarEnlargedCone e hli : Set E) ↔
      ‖x‖ * Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) <
        ⟪planarBisector e hli, x⟫ := by
  let w := planarBisector e hli
  let θ := planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))
  let U : Set E := {y : E | ‖y‖ * Real.cos θ < ⟪w, y⟫}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.mul continuous_const)
    (continuous_const.inner continuous_id)
  refine ⟨fun hx ↦ ?_, fun hx ↦
    interior_maximal (t := U) (fun _ (hy : ‖_‖ * Real.cos θ < ⟪w, _⟫) ↦ hy.le) hU_open hx⟩
  refine lt_of_le_of_ne (interior_subset hx) fun heq ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t := r / 2
  have ht_pos : 0 < t := half_pos hr
  have hy_mem : x - t • w ∈ (planarEnlargedCone e hli : Set E) := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show x - t • w - x = -(t • w) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_planarBisector_eq_one, mul_one]
    dsimp [t]; linarith)
  rw [SetLike.mem_coe, mem_planarEnlargedCone_iff] at hy_mem
  have hnorm_lb : ‖x‖ - t ≤ ‖x - t • w‖ := by
    have htri : ‖x‖ ≤ ‖x - t • w‖ + ‖t • w‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - t • w) (t • w)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_planarBisector_eq_one, mul_one] at htri
    linarith
  have hcos_pos := cos_planarSectorHalfAngle_pos (InnerProductGeometry.angle (e 0) (e 1))
  have hcos_lt := cos_planarSectorHalfAngle_lt_one (InnerProductGeometry.angle (e 0) (e 1))
  have hinner : ⟪w, x - t • w⟫ = ⟪w, x⟫ - t := by
    simp [w, inner_sub_right, real_inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_right hnorm_lb hcos_pos.le
  rw [hinner, ← heq] at hy_mem
  nlinarith

/-- Angle characterization of `interior (planarEnlargedCone e hli : Set E)`. -/
theorem mem_interior_planarEnlargedCone_iff_angle (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    {x : E} :
    x ∈ interior (planarEnlargedCone e hli : Set E) ↔
      x ≠ 0 ∧ InnerProductGeometry.angle (planarBisector e hli) x <
        planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1)) := by
  rw [mem_interior_planarEnlargedCone_iff]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [inner_planarBisector_eq_norm_mul_cos_angle, mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hx0)]
    simp only [hx0, ne_eq, not_false_eq_true, true_and]
    exact Real.strictAntiOn_cos.lt_iff_gt (planarSectorHalfAngle_mem_Icc _)
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩

/-- Frontier characterization for `planarEnlargedCone`. -/
@[simp, grind =]
theorem mem_frontier_planarEnlargedCone_iff (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {x : E} :
    x ∈ frontier (planarEnlargedCone e hli : Set E) ↔
      ‖x‖ * Real.cos (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) =
        ⟪planarBisector e hli, x⟫ := by
  rw [frontier, (planarEnlargedCone e hli).isClosed.closure_eq, Set.mem_sdiff, SetLike.mem_coe,
    mem_planarEnlargedCone_iff, mem_interior_planarEnlargedCone_iff, not_lt, le_antisymm_iff]

/-- Angle characterization of `frontier (planarEnlargedCone e hli : Set E) \ {0}`. -/
theorem mem_frontier_planarEnlargedCone_sdiff_zero_iff_angle (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) {x : E} :
    x ∈ frontier (planarEnlargedCone e hli : Set E) \ {0} ↔
      x ≠ 0 ∧ InnerProductGeometry.angle (planarBisector e hli) x =
        planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1)) := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_frontier_planarEnlargedCone_iff]
  constructor
  · rintro ⟨heq, hx0⟩
    refine ⟨hx0, le_antisymm (((mem_planarEnlargedCone_iff_angle e hli).mp
      ((mem_planarEnlargedCone_iff e hli).mpr heq.le)).resolve_left hx0) (not_lt.mp fun hlt ↦ ?_)⟩
    have hint := (mem_interior_planarEnlargedCone_iff_angle e hli).mpr ⟨hx0, hlt⟩
    rw [mem_interior_planarEnlargedCone_iff] at hint; linarith
  · rintro ⟨hx0, hang⟩
    exact ⟨by rw [inner_planarBisector_eq_norm_mul_cos_angle, hang], hx0⟩

/-- `planarEnlargedCone e hli` is solid (`planarBisector e hli` lies in its interior). -/
theorem isSolid_planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    (planarEnlargedCone e hli).IsSolid := by
  refine ⟨planarBisector e hli, (mem_interior_planarEnlargedCone_iff e hli).mpr ?_⟩
  simpa using cos_planarSectorHalfAngle_lt_one _

/-- `planarEnlargedCone e hli` is a regular proper cone. -/
theorem isRegular_planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e) :
    (planarEnlargedCone e hli).IsRegular :=
  ⟨isSalient_planarEnlargedCone e hli, isSolid_planarEnlargedCone e hli⟩

end PlanarGeometry

/-! ### Two-dimensional orthonormal coordinates, strict containment, and reductions -/

section PlanarCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate expansion of any vector `x : E` in the canonical orthonormal frame
`(planarBisector e hli, planarOrthBisector e hli)` when `Module.finrank ℝ E = 2`. -/
theorem eq_inner_smul_planarBisector_add_planarOrthBisector (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) (x : E) :
    x = ⟪planarBisector e hli, x⟫ • planarBisector e hli +
      ⟪planarOrthBisector e hli, x⟫ • planarOrthBisector e hli := by
  let v : Fin 2 → E := ![planarBisector e hli, planarOrthBisector e hli]
  let b := basisOfLinearIndependentOfCardEqFinrank' v
    (planarBisector_orthonormal_pair e hli).linearIndependent (by rw [Fintype.card_fin, hdim])
  have hsum : x = b.repr x 0 • planarBisector e hli + b.repr x 1 • planarOrthBisector e hli := by
    have hx := b.sum_repr x; rw [Fin.sum_univ_two] at hx
    simpa [b, v, coe_basisOfLinearIndependentOfCardEqFinrank'] using hx.symm
  have h0 : ⟪planarBisector e hli, x⟫ = b.repr x 0 := by
    conv_lhs => rw [hsum]
    simp [inner_add_right, real_inner_smul_right]
  have h1 : ⟪planarOrthBisector e hli, x⟫ = b.repr x 1 := by
    conv_lhs => rw [hsum]
    simp [inner_add_right, real_inner_smul_right]
  rw [h0, h1]; exact hsum

/-- Inner product formula in the `(planarBisector e hli, planarOrthBisector e hli)` frame. -/
theorem inner_eq_planarCoords (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) (x y : E) :
    ⟪x, y⟫ = ⟪planarBisector e hli, x⟫ * ⟪planarBisector e hli, y⟫ +
      ⟪planarOrthBisector e hli, x⟫ * ⟪planarOrthBisector e hli, y⟫ := by
  conv_lhs => rw [eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim x]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Squared-norm identity in the `(planarBisector e hli, planarOrthBisector e hli)` frame. -/
theorem norm_sq_eq_planarCoords (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) (x : E) :
    ‖x‖ ^ 2 = ⟪planarBisector e hli, x⟫ ^ 2 + ⟪planarOrthBisector e hli, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_planarCoords e hli hdim x x, sq, sq]

private lemma hyperangleBasis_repr_planarCoords (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) (x : E) :
    let α := InnerProductGeometry.angle (e 0) (e 1)
    let c := Real.cos (α / 2)
    let s := Real.sin (α / 2)
    let X := ⟪planarBisector e hli, x⟫
    let Y := ⟪planarOrthBisector e hli, x⟫
    ‖e 0‖ * (hyperangleBasis e hli hdim).repr x 0 = (s * X + c * Y) / (2 * s * c) ∧
      ‖e 1‖ * (hyperangleBasis e hli hdim).repr x 1 = (s * X - c * Y) / (2 * s * c) := by
  intro α c s X Y
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  let c₀ := ‖e 0‖ * (hyperangleBasis e hli hdim).repr x 0
  let c₁ := ‖e 1‖ * (hyperangleBasis e hli hdim).repr x 1
  have hsum : x = c₀ • (‖e 0‖⁻¹ • e 0) + c₁ • (‖e 1‖⁻¹ • e 1) := by
    have hx := (sum_hyperangleBasis_repr_smul e hli hdim x).symm; rw [Fin.sum_univ_two] at hx
    have h0 : c₀ * ‖e 0‖⁻¹ = (hyperangleBasis e hli hdim).repr x 0 := by
      dsimp [c₀]; field_simp [norm_ne_zero_iff.mpr (hli.ne_zero 0)]
    have h1 : c₁ * ‖e 1‖⁻¹ = (hyperangleBasis e hli hdim).repr x 1 := by
      dsimp [c₁]; field_simp [norm_ne_zero_iff.mpr (hli.ne_zero 1)]
    simpa only [smul_smul, h0, h1] using hx
  have hXY : x = (c * (c₀ + c₁)) • planarBisector e hli +
      (s * (c₀ - c₁)) • planarOrthBisector e hli := by
    conv_lhs => rw [hsum, unitize_zero_eq_cos_smul_add_sin_smul e hli,
      unitize_one_eq_cos_smul_sub_sin_smul e hli]
    module
  have hX : X = c * (c₀ + c₁) := by
    dsimp [X]; conv_lhs => rw [hXY]
    simp [inner_add_right, real_inner_smul_right]
  have hY : Y = s * (c₀ - c₁) := by
    dsimp [Y]; conv_lhs => rw [hXY]
    simp [inner_add_right, real_inner_smul_right]
  constructor
  · rw [hX, hY]; change c₀ = _; field_simp [hs.ne', hc.ne']; ring
  · rw [hX, hY]; change c₁ = _; field_simp [hs.ne', hc.ne']; ring

omit [FiniteDimensional ℝ E] in
private lemma abs_le_div_mul_iff {s c X Y : ℝ} (hc : 0 < c) :
    (0 ≤ s * X + c * Y ∧ 0 ≤ s * X - c * Y) ↔ |Y| ≤ (s / c) * X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, abs_le,
    abs_of_pos hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [FiniteDimensional ℝ E] in
private lemma abs_lt_div_mul_iff {s c X Y : ℝ} (hc : 0 < c) :
    (0 < s * X + c * Y ∧ 0 < s * X - c * Y) ↔ |Y| < (s / c) * X := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, abs_lt,
    abs_of_pos hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Coordinate characterization of `hyperangleCone e hli hdim`:
`x ∈ K ↔ |⟪wMinus, x⟫| ≤ (sin(α/2) / cos(α/2)) * ⟪wPlus, x⟫`. -/
theorem mem_hyperangleCone_iff_abs_inner_le (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {x : E} :
    x ∈ hyperangleCone e hli hdim ↔
      |⟪planarOrthBisector e hli, x⟫| ≤
        (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) /
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)) *
          ⟪planarBisector e hli, x⟫ := by
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  have hden : 0 < 2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) := by positivity
  obtain ⟨hr0, hr1⟩ := hyperangleBasis_repr_planarCoords e hli hdim x
  rw [mem_hyperangleCone_iff, Fin.forall_fin_two, ← abs_le_div_mul_iff hc]
  exact and_congr
    (by rw [← mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr (hli.ne_zero 0)), hr0,
          div_nonneg_iff]; simp [hden.le, hden.not_ge])
    (by rw [← mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr (hli.ne_zero 1)), hr1,
          div_nonneg_iff]; simp [hden.le, hden.not_ge])

/-- Coordinate characterization of `interior (hyperangleCone e hli hdim : Set E)`. -/
theorem mem_interior_hyperangleCone_iff_abs_inner_lt (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {x : E} :
    x ∈ interior (hyperangleCone e hli hdim : Set E) ↔
      |⟪planarOrthBisector e hli, x⟫| <
        (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) /
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)) *
          ⟪planarBisector e hli, x⟫ := by
  have hc := cos_half_angle_pos e hli
  have hs := sin_half_angle_pos e hli
  have hden : 0 < 2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
      Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) := by positivity
  obtain ⟨hr0, hr1⟩ := hyperangleBasis_repr_planarCoords e hli hdim x
  rw [mem_interior_hyperangleCone_iff, Fin.forall_fin_two, ← abs_lt_div_mul_iff hc]
  exact and_congr
    (by rw [← mul_pos_iff_of_pos_left (norm_pos_iff.mpr (hli.ne_zero 0)), hr0,
          div_pos_iff_of_pos_right hden])
    (by rw [← mul_pos_iff_of_pos_left (norm_pos_iff.mpr (hli.ne_zero 1)), hr1,
          div_pos_iff_of_pos_right hden])

/-- Coordinate characterization of `(hyperangleCone e hli hdim).strictDualCone`. -/
theorem mem_strictDualCone_hyperangleCone_iff_abs_inner_lt (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {b : E} :
    b ∈ (hyperangleCone e hli hdim).strictDualCone ↔
      |⟪planarOrthBisector e hli, b⟫| <
        (Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) /
          Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)) *
          ⟪planarBisector e hli, b⟫ := by
  rw [mem_strictDualCone_hyperangleCone_iff, Fin.forall_fin_two,
    ← abs_lt_div_mul_iff (sin_half_angle_pos e hli)]
  refine and_congr ?_ ?_
  · rw [← mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 0))),
      ← real_inner_smul_right, unitize_zero_eq_cos_smul_add_sin_smul e hli, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm b, real_inner_comm b]
  · rw [← mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 1))),
      ← real_inner_smul_right, unitize_one_eq_cos_smul_sub_sin_smul e hli, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm b, real_inner_comm b]

omit [FiniteDimensional ℝ E] in
private lemma sqrt_sq_add_mul_cos_le_iff {X Y θ : ℝ} (hcos : 0 < Real.cos θ) (hsin : 0 < Real.sin θ)
    (nrm : ℝ) (hnrm0 : 0 ≤ nrm) (hnrm : nrm ^ 2 = X ^ 2 + Y ^ 2) :
    nrm * Real.cos θ ≤ X ↔ |Y| ≤ Real.tan θ * X := by
  have htan : 0 < Real.tan θ := Real.tan_eq_sin_div_cos θ ▸ div_pos hsin hcos
  have hsq_eq : (nrm * Real.cos θ) ^ 2 - X ^ 2 = (Y * Real.cos θ) ^ 2 - (X * Real.sin θ) ^ 2 := by
    rw [mul_pow, hnrm]; nlinarith [Real.sin_sq_add_cos_sq θ]
  constructor
  · intro hle
    have hX : 0 ≤ X := (mul_nonneg hnrm0 hcos.le).trans hle
    have hsq := pow_le_pow_left₀ (mul_nonneg hnrm0 hcos.le) hle 2
    have habs : |Y * Real.cos θ| ≤ |X * Real.sin θ| := sq_le_sq.mp (by linarith)
    rw [abs_mul, abs_of_pos hcos, abs_mul, abs_of_nonneg hX, abs_of_pos hsin] at habs
    rwa [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcos, mul_comm (Real.sin θ) X]
  · intro hle
    have hX : 0 ≤ X := nonneg_of_mul_nonneg_right ((abs_nonneg Y).trans hle) htan
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcos,
      mul_comm (Real.sin θ) X] at hle
    have hysq : (Y * Real.cos θ) ^ 2 ≤ (X * Real.sin θ) ^ 2 := by
      rw [← sq_abs (Y * Real.cos θ), ← sq_abs (X * Real.sin θ), abs_mul, abs_mul,
        abs_of_pos hcos, abs_of_pos hsin, abs_of_nonneg hX]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hcos.le) hle 2
    exact (abs_le_of_sq_le_sq' (by linarith) hX).2

omit [FiniteDimensional ℝ E] in
private lemma sqrt_sq_add_mul_cos_lt_iff {X Y θ : ℝ} (hcos : 0 < Real.cos θ) (hsin : 0 < Real.sin θ)
    (nrm : ℝ) (hnrm0 : 0 ≤ nrm) (hnrm : nrm ^ 2 = X ^ 2 + Y ^ 2) :
    nrm * Real.cos θ < X ↔ |Y| < Real.tan θ * X := by
  have htan : 0 < Real.tan θ := Real.tan_eq_sin_div_cos θ ▸ div_pos hsin hcos
  have hsq_eq : (nrm * Real.cos θ) ^ 2 - X ^ 2 = (Y * Real.cos θ) ^ 2 - (X * Real.sin θ) ^ 2 := by
    rw [mul_pow, hnrm]; nlinarith [Real.sin_sq_add_cos_sq θ]
  constructor
  · intro hlt
    have hX : 0 < X := (mul_nonneg hnrm0 hcos.le).trans_lt hlt
    have hsq : (nrm * Real.cos θ) ^ 2 < X ^ 2 :=
      pow_lt_pow_left₀ hlt (mul_nonneg hnrm0 hcos.le) (by norm_num)
    have habs : |Y * Real.cos θ| < |X * Real.sin θ| := sq_lt_sq.mp (by linarith)
    rw [abs_mul, abs_of_pos hcos, abs_mul, abs_of_pos hX, abs_of_pos hsin] at habs
    rwa [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, lt_div_iff₀ hcos, mul_comm (Real.sin θ) X]
  · intro hlt
    have hX : 0 < X := pos_of_mul_pos_right ((abs_nonneg Y).trans_lt hlt) htan.le
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, lt_div_iff₀ hcos,
      mul_comm (Real.sin θ) X] at hlt
    have hysq : (Y * Real.cos θ) ^ 2 < (X * Real.sin θ) ^ 2 := by
      rw [← sq_abs (Y * Real.cos θ), ← sq_abs (X * Real.sin θ), abs_mul, abs_mul,
        abs_of_pos hcos, abs_of_pos hsin, abs_of_pos hX]
      exact pow_lt_pow_left₀ hlt (mul_nonneg (abs_nonneg _) hcos.le) (by norm_num)
    exact (abs_lt_of_sq_lt_sq' (by linarith) hX.le).2

/-- Coordinate characterization of `planarEnlargedCone e hli`. -/
theorem mem_planarEnlargedCone_iff_abs_inner_le (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {x : E} :
    x ∈ planarEnlargedCone e hli ↔
      |⟪planarOrthBisector e hli, x⟫| ≤
        Real.tan (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) *
          ⟪planarBisector e hli, x⟫ := by
  rw [mem_planarEnlargedCone_iff]
  exact sqrt_sq_add_mul_cos_le_iff (cos_planarSectorHalfAngle_pos _)
    (sin_planarSectorHalfAngle_pos _) ‖x‖ (norm_nonneg x) (norm_sq_eq_planarCoords e hli hdim x)

/-- Coordinate characterization of `interior (planarEnlargedCone e hli : Set E)`. -/
theorem mem_interior_planarEnlargedCone_iff_abs_inner_lt (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {x : E} :
    x ∈ interior (planarEnlargedCone e hli : Set E) ↔
      |⟪planarOrthBisector e hli, x⟫| <
        Real.tan (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) *
          ⟪planarBisector e hli, x⟫ := by
  rw [mem_interior_planarEnlargedCone_iff]
  exact sqrt_sq_add_mul_cos_lt_iff (cos_planarSectorHalfAngle_pos _)
    (sin_planarSectorHalfAngle_pos _) ‖x‖ (norm_nonneg x) (norm_sq_eq_planarCoords e hli hdim x)

/-- Coordinate characterization of `frontier (planarEnlargedCone e hli : Set E)`. -/
theorem mem_frontier_planarEnlargedCone_iff_abs_inner_eq (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {x : E} :
    x ∈ frontier (planarEnlargedCone e hli : Set E) ↔
      |⟪planarOrthBisector e hli, x⟫| =
        Real.tan (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) *
          ⟪planarBisector e hli, x⟫ := by
  rw [frontier, (planarEnlargedCone e hli).isClosed.closure_eq, Set.mem_sdiff, SetLike.mem_coe,
    mem_planarEnlargedCone_iff_abs_inner_le e hli hdim,
    mem_interior_planarEnlargedCone_iff_abs_inner_lt e hli hdim, not_lt, le_antisymm_iff]

omit [FiniteDimensional ℝ E] in
private lemma sin_div_cos_half_angle_lt_tan_sector (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2) :
    Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) /
        Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) <
      Real.tan (planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))) := by
  rw [← Real.tan_eq_sin_div_cos]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
    (half_pos (angle_pos_of_linearIndependent e hli)).le (planarSectorHalfAngle_lt_pi_div_two _)
    (half_angle_lt_planarSectorHalfAngle (angle_pos_of_linearIndependent e hli) hacute)

/-- For an acute planar hyperangle (`angle (e 0) (e 1) < π / 2`), every nonzero vector in `K`
lies in the interior of the enlarged sector `planarEnlargedCone e hli`. -/
theorem hyperangleCone_sdiff_zero_subset_interior_planarEnlargedCone (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2) :
    (hyperangleCone e hli hdim : Set E) \ {0} ⊆ interior (planarEnlargedCone e hli : Set E) := by
  intro x ⟨hxK, hx0⟩
  rw [SetLike.mem_coe, mem_hyperangleCone_iff_abs_inner_le e hli hdim] at hxK
  rw [mem_interior_planarEnlargedCone_iff_abs_inner_lt e hli hdim]
  have hsc_pos := div_pos (sin_half_angle_pos e hli) (cos_half_angle_pos e hli)
  have hX_pos : 0 < ⟪planarBisector e hli, x⟫ := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hxK) hsc_pos)
      fun hX0 ↦ hx0 ?_
    have hY0 : ⟪planarOrthBisector e hli, x⟫ = 0 :=
      abs_nonpos_iff.mp (by simpa [← hX0] using hxK)
    rw [eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim x, ← hX0, hY0]; simp
  exact hxK.trans_lt (mul_lt_mul_of_pos_right
    (sin_div_cos_half_angle_lt_tan_sector e hli hacute) hX_pos)

/-- For an acute planar hyperangle (`angle (e 0) (e 1) < π / 2`), `hyperangleCone e hli hdim` is
strictly contained in `planarEnlargedCone e hli`. -/
theorem hyperangleCone_ssubset_planarEnlargedCone (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2)
    (hacute : InnerProductGeometry.angle (e 0) (e 1) < Real.pi / 2) :
    (hyperangleCone e hli hdim : Set E) ⊂ (planarEnlargedCone e hli : Set E) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact (planarEnlargedCone e hli).zero_mem
    · exact interior_subset
        (hyperangleCone_sdiff_zero_subset_interior_planarEnlargedCone e hli hdim hacute ⟨hx, hx0⟩)
  · let θ := planarSectorHalfAngle (InnerProductGeometry.angle (e 0) (e 1))
    let z : E := planarBisector e hli + Real.tan θ • planarOrthBisector e hli
    have hzX : ⟪planarBisector e hli, z⟫ = 1 := by
      simp [z, inner_add_right, real_inner_smul_right]
    have hzY : ⟪planarOrthBisector e hli, z⟫ = Real.tan θ := by
      simp [z, inner_add_right, real_inner_smul_right]
    have htan_pos : 0 < Real.tan θ :=
      Real.tan_eq_sin_div_cos θ ▸
        div_pos (sin_planarSectorHalfAngle_pos _) (cos_planarSectorHalfAngle_pos _)
    have hzT : z ∈ (planarEnlargedCone e hli : Set E) := by
      rw [SetLike.mem_coe, mem_planarEnlargedCone_iff_abs_inner_le e hli hdim, hzX, hzY, mul_one,
        abs_of_pos htan_pos]
    have hzK : z ∉ (hyperangleCone e hli hdim : Set E) := by
      rw [SetLike.mem_coe, mem_hyperangleCone_iff_abs_inner_le e hli hdim, hzX, hzY, mul_one,
        abs_of_pos htan_pos]
      linarith [sin_div_cos_half_angle_lt_tan_sector e hli hacute]
    exact hzK (heq ▸ hzT)

end PlanarCoordinates

/-! ### Stationarity reduction, cross-section length, and derivative sign -/

section VolumeAndStationarityReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Stationarity ratio function
$f_\alpha(r) = \frac{\sin(\alpha/2)}{\cos(\alpha/2)} \frac{(r - 1)(r^2 + 2\sin^2(\alpha/2) r + 1)}
{(r + 1)(r^2 - 2\cos^2(\alpha/2) r + 1)}$
on $(0, \infty)$. -/
noncomputable def planarRatioFn (α r : ℝ) : ℝ :=
  let s := Real.sin (α / 2)
  let c := Real.cos (α / 2)
  (s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
    ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))

/-- Definitional unfolding of `planarRatioFn`. -/
lemma planarRatioFn_def (α r : ℝ) :
    planarRatioFn α r =
      (Real.sin (α / 2) / Real.cos (α / 2)) *
        ((r - 1) * (r ^ 2 + 2 * Real.sin (α / 2) ^ 2 * r + 1)) /
        ((r + 1) * (r ^ 2 - 2 * Real.cos (α / 2) ^ 2 * r + 1)) :=
  rfl

/-- Unit-ray linear form $d_A(r) = a_0 + a_1 r$ where $a_0, a_1$ are the coordinates of $A$ in
the unitized ray basis $(\|e_0\|^{-1} e_0, \|e_1\|^{-1} e_1)$. -/
noncomputable def planarUnitRayCoord (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E)
    (r : ℝ) : ℝ :=
  let α := InnerProductGeometry.angle (e 0) (e 1)
  let c := Real.cos (α / 2)
  let s := Real.sin (α / 2)
  let X := ⟪planarBisector e hli, A⟫
  let Y := ⟪planarOrthBisector e hli, A⟫
  (s * X + c * Y) / (2 * s * c) + ((s * X - c * Y) / (2 * s * c)) * r

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `planarUnitRayCoord`. -/
lemma planarUnitRayCoord_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E) (r : ℝ) :
    planarUnitRayCoord e hli A r =
      (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) * ⟪planarBisector e hli, A⟫ +
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) * ⟪planarOrthBisector e hli, A⟫) /
        (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)) +
      (Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) * ⟪planarBisector e hli, A⟫ -
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) * ⟪planarOrthBisector e hli, A⟫) /
        (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
          Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)) * r :=
  rfl

/-- Parameterized normal vector $b_A(r)$ satisfying $\langle b_A(r), u_1 \rangle /
\langle b_A(r), u_0 \rangle = r$ and $\langle b_A(r), A \rangle = 1$ whenever $d_A(r) \neq 0$. -/
noncomputable def planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E)
    (r : ℝ) : E :=
  let α := InnerProductGeometry.angle (e 0) (e 1)
  let c := Real.cos (α / 2)
  let s := Real.sin (α / 2)
  let d := planarUnitRayCoord e hli A r
  ((1 + r) / (2 * c * d)) • planarBisector e hli +
    ((1 - r) / (2 * s * d)) • planarOrthBisector e hli

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `planarAdmissibleVec`. -/
lemma planarAdmissibleVec_def (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (A : E) (r : ℝ) :
    planarAdmissibleVec e hli A r =
      ((1 + r) / (2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) *
          planarUnitRayCoord e hli A r)) • planarBisector e hli +
        ((1 - r) / (2 * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) *
          planarUnitRayCoord e hli A r)) • planarOrthBisector e hli :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Strictly positive quadratic `r^2 - 2 cos^2(α/2) r + 1`. -/
lemma quad_cos_pos_of_pos (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {r : ℝ} :
    0 < r ^ 2 - 2 * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 * r + 1 := by
  set c := Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set s := Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)
  have hs : 0 < s := sin_half_angle_pos e hli
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsplit : r ^ 2 - 2 * c ^ 2 * r + 1 = (r - c ^ 2) ^ 2 + s ^ 2 * (1 + c ^ 2) := by
    have h1 : 1 - c ^ 4 = s ^ 2 * (1 + c ^ 2) := by
      calc 1 - c ^ 4 = (1 - c ^ 2) * (1 + c ^ 2) := by ring
        _ = s ^ 2 * (1 + c ^ 2) := by rw [show 1 - c ^ 2 = s ^ 2 by linarith]
    linarith [show (r - c ^ 2) ^ 2 + (1 - c ^ 4) = r ^ 2 - 2 * c ^ 2 * r + 1 from by ring]
  rw [hsplit]
  positivity

omit [FiniteDimensional ℝ E] in
/-- Strictly positive quadratic `r^2 - 2 cos(α) r + 1`. -/
lemma quad_cos_angle_pos (e : Fin 2 → E) (hli : LinearIndependent ℝ e) {r : ℝ} :
    0 < r ^ 2 - 2 * (Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2 -
      Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) ^ 2) * r + 1 := by
  set c := Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set s := Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)
  have hs : 0 < s := sin_half_angle_pos e hli
  have hc : 0 < c := cos_half_angle_pos e hli
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hid : r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 =
      (r - (c ^ 2 - s ^ 2)) ^ 2 + 4 * s ^ 2 * c ^ 2 := by
    have : (c ^ 2 - s ^ 2) ^ 2 + 4 * s ^ 2 * c ^ 2 = (s ^ 2 + c ^ 2) ^ 2 := by ring
    rw [hsc, one_pow] at this
    linarith [show (r - (c ^ 2 - s ^ 2)) ^ 2 + (1 - (c ^ 2 - s ^ 2) ^ 2) =
      r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 from by ring]
  rw [hid]
  positivity

omit [FiniteDimensional ℝ E] in
private lemma hyperangleRayPoint_eq_inv_smul_unitVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (b : E) (i : Fin 2) :
    hyperangleRayPoint e b i = (⟪b, unitVec (e i)⟫)⁻¹ • unitVec (e i) := by
  have hi : 0 < ‖e i‖ := norm_pos_iff.mpr (hli.ne_zero i)
  rw [hyperangleRayPoint_def, unitVec, real_inner_smul_right, mul_inv, inv_inv, smul_smul]
  congr 1; field_simp [hi.ne']

omit [FiniteDimensional ℝ E] in
private lemma inner_unitVec_planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (A : E) {r : ℝ} (hd_ne : planarUnitRayCoord e hli A r ≠ 0) :
    ⟪planarAdmissibleVec e hli A r, ‖e 0‖⁻¹ • e 0⟫ = (planarUnitRayCoord e hli A r)⁻¹ ∧
      ⟪planarAdmissibleVec e hli A r, ‖e 1‖⁻¹ • e 1⟫ = r * (planarUnitRayCoord e hli A r)⁻¹ := by
  set c := Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set s := Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set d := planarUnitRayCoord e hli A r
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  rw [unitize_zero_eq_cos_smul_add_sin_smul e hli, unitize_one_eq_cos_smul_sub_sin_smul e hli]
  simp only [planarAdmissibleVec_def, inner_add_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_planarBisector_self,
    inner_planarOrthBisector_self, inner_planarBisector_planarOrthBisector,
    inner_planarOrthBisector_planarBisector, mul_one, mul_zero, add_zero, zero_add]
  change c * ((1 + r) / (2 * c * d)) + s * ((1 - r) / (2 * s * d)) = d⁻¹ ∧
    c * ((1 + r) / (2 * c * d)) - s * ((1 - r) / (2 * s * d)) = r * d⁻¹
  constructor <;> (field_simp [hc.ne', hs.ne', hd_ne]; ring)

/-- Characterization of admissibility of `planarAdmissibleVec e hli A r`. -/
theorem planarAdmissibleVec_mem_admissibleVectors_iff (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) (A : E) (r : ℝ) :
    planarAdmissibleVec e hli A r ∈ admissibleVectors (hyperangleCone e hli hdim) A ↔
      0 < r ∧ 0 < planarUnitRayCoord e hli A r := by
  set c := Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set s := Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  set d := planarUnitRayCoord e hli A r
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have h0_pos : 0 < ‖e 0‖ := norm_pos_iff.mpr (hli.ne_zero 0)
  have h1_pos : 0 < ‖e 1‖ := norm_pos_iff.mpr (hli.ne_zero 1)
  rw [mem_admissibleVectors, mem_strictDualCone_hyperangleCone_iff, Fin.forall_fin_two,
    Convex.mem_coneHyperplane]
  have he0 : ⟪planarAdmissibleVec e hli A r, e 0⟫ =
      ‖e 0‖ * ⟪planarAdmissibleVec e hli A r, ‖e 0‖⁻¹ • e 0⟫ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h0_pos.ne', one_mul]
  have he1 : ⟪planarAdmissibleVec e hli A r, e 1⟫ =
      ‖e 1‖ * ⟪planarAdmissibleVec e hli A r, ‖e 1‖⁻¹ • e 1⟫ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h1_pos.ne', one_mul]
  constructor
  · rintro ⟨⟨hb0, hb1⟩, hbA⟩
    have hd0 : d ≠ 0 := by
      intro hd0
      have hbzero : planarAdmissibleVec e hli A r = 0 := by
        rw [planarAdmissibleVec_def]
        change ((1 + r) / (2 * c * d)) • _ + ((1 - r) / (2 * s * d)) • _ = 0
        rw [hd0, mul_zero, mul_zero, div_zero, div_zero, zero_smul, zero_smul, add_zero]
      simp [hbzero] at hbA
    obtain ⟨hu0, hu1⟩ := inner_unitVec_planarAdmissibleVec e hli A hd0
    have h0' : 0 < d⁻¹ := by rw [← hu0]; exact pos_of_mul_pos_right (he0 ▸ hb0) h0_pos.le
    have h1' : 0 < r * d⁻¹ := by rw [← hu1]; exact pos_of_mul_pos_right (he1 ▸ hb1) h1_pos.le
    exact ⟨pos_of_mul_pos_left h1' h0'.le, inv_pos.mp h0'⟩
  · rintro ⟨hr, hd⟩
    obtain ⟨hu0, hu1⟩ := inner_unitVec_planarAdmissibleVec e hli A hd.ne'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [he0, hu0]; exact mul_pos h0_pos (inv_pos.mpr hd)
    · rw [he1, hu1]; exact mul_pos h1_pos (mul_pos hr (inv_pos.mpr hd))
    · rw [inner_eq_planarCoords e hli hdim]
      have hbX : ⟪planarBisector e hli, planarAdmissibleVec e hli A r⟫ =
          (1 + r) / (2 * c * d) := by
        simp [planarAdmissibleVec_def, inner_add_right, real_inner_smul_right, c, d]
      have hbY : ⟪planarOrthBisector e hli, planarAdmissibleVec e hli A r⟫ =
          (1 - r) / (2 * s * d) := by
        simp [planarAdmissibleVec_def, inner_add_right, real_inner_smul_right, s, d]
      rw [hbX, hbY]
      have hnum : (1 + r) / (2 * c * d) * X + (1 - r) / (2 * s * d) * Y =
          ((s * X + c * Y) / (2 * s * c) + (s * X - c * Y) / (2 * s * c) * r) / d := by
        field_simp [hc.ne', hs.ne', hd.ne']; ring
      have hd_eq : (s * X + c * Y) / (2 * s * c) + (s * X - c * Y) / (2 * s * c) * r = d :=
        (planarUnitRayCoord_def e hli A r).symm
      rw [hnum, hd_eq, div_self hd.ne']

/-- Every `b ∈ admissibleVectors K A` is uniquely represented as `planarAdmissibleVec e hli A r`
with `r = ⟪b, ‖e 1‖⁻¹ • e 1⟫ / ⟪b, ‖e 0‖⁻¹ • e 0⟫`. -/
theorem eq_planarAdmissibleVec_of_mem_admissibleVectors (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A b : E}
    (hb : b ∈ admissibleVectors (hyperangleCone e hli hdim) A) :
    let r := ⟪b, ‖e 1‖⁻¹ • e 1⟫ / ⟪b, ‖e 0‖⁻¹ • e 0⟫
    0 < r ∧ 0 < planarUnitRayCoord e hli A r ∧ b = planarAdmissibleVec e hli A r := by
  intro r
  set c := Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set s := Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  set p := ⟪b, ‖e 0‖⁻¹ • e 0⟫
  set q := ⟪b, ‖e 1‖⁻¹ • e 1⟫
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have hb_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb.1
  have hp : 0 < p := by
    rw [show p = ‖e 0‖⁻¹ * ⟪b, e 0⟫ from real_inner_smul_right _ _ _]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 0))) (hb_pos 0)
  have hq : 0 < q := by
    rw [show q = ‖e 1‖⁻¹ * ⟪b, e 1⟫ from real_inner_smul_right _ _ _]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 1))) (hb_pos 1)
  have hp_eq : p = c * ⟪planarBisector e hli, b⟫ + s * ⟪planarOrthBisector e hli, b⟫ := by
    change ⟪b, ‖e 0‖⁻¹ • e 0⟫ = _
    rw [unitize_zero_eq_cos_smul_add_sin_smul e hli, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm b, real_inner_comm b]
  have hq_eq : q = c * ⟪planarBisector e hli, b⟫ - s * ⟪planarOrthBisector e hli, b⟫ := by
    change ⟪b, ‖e 1‖⁻¹ • e 1⟫ = _
    rw [unitize_one_eq_cos_smul_sub_sin_smul e hli, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm b, real_inner_comm b]
  have hbA : ⟪planarBisector e hli, b⟫ * X + ⟪planarOrthBisector e hli, b⟫ * Y = 1 := by
    rw [← inner_eq_planarCoords e hli hdim b A]; exact Convex.mem_coneHyperplane.mp hb.2
  have hd_eq : planarUnitRayCoord e hli A r = p⁻¹ := by
    have hrp : r * p = q := div_mul_cancel₀ q hp.ne'
    have hd_mul : planarUnitRayCoord e hli A r * p =
        ((s * X + c * Y) * p + (s * X - c * Y) * q) / (2 * s * c) := by
      rw [planarUnitRayCoord_def]
      change ((s * X + c * Y) / (2 * s * c) + (s * X - c * Y) / (2 * s * c) * r) * p = _
      rw [add_mul, mul_assoc ((s * X - c * Y) / (2 * s * c)) r p, hrp]; ring
    have hnum : (s * X + c * Y) * p + (s * X - c * Y) * q =
        2 * s * c * (⟪planarBisector e hli, b⟫ * X + ⟪planarOrthBisector e hli, b⟫ * Y) := by
      rw [hp_eq, hq_eq]; ring
    exact eq_inv_of_mul_eq_one_left (by rw [hd_mul, hnum, hbA, mul_one, div_self (by positivity)])
  refine ⟨div_pos hq hp, hd_eq ▸ inv_pos.mpr hp, ?_⟩
  conv_lhs => rw [eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim b]
  rw [planarAdmissibleVec_def, hd_eq]
  change _ = ((1 + q / p) / (2 * c * p⁻¹)) • planarBisector e hli +
    ((1 - q / p) / (2 * s * p⁻¹)) • planarOrthBisector e hli
  have hbX : ⟪planarBisector e hli, b⟫ = (1 + q / p) / (2 * c * p⁻¹) := by
    have hsum : p + q = 2 * c * ⟪planarBisector e hli, b⟫ := by rw [hp_eq, hq_eq]; ring
    field_simp [hc.ne', hp.ne']; linarith
  have hbY : ⟪planarOrthBisector e hli, b⟫ = (1 - q / p) / (2 * s * p⁻¹) := by
    have hsub : p - q = 2 * s * ⟪planarOrthBisector e hli, b⟫ := by rw [hp_eq, hq_eq]; ring
    field_simp [hs.ne', hp.ne']; linarith
  rw [hbX, hbY]

/-- In dimension `2`, the cross-section volume `Convex.coneSectionVolume K b` equals the distance
between `hyperangleRayPoint e b 0` and `hyperangleRayPoint e b 1`. -/
theorem coneSectionVolume_finrank_two_eq_dist [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {b : E}
    (hb : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    Convex.coneSectionVolume (hyperangleCone e hli hdim) b =
      dist (hyperangleRayPoint e b 0) (hyperangleRayPoint e b 1) := by
  rw [coneSectionVolume_eq_hyperangleSectionSimplex_volume (by omega : 1 ≤ 2) e hli hdim hb,
    Affine.Simplex.volume_eq_dist]
  rfl

/-- Exact rational formula for `Convex.coneSectionVolume K (planarAdmissibleVec e hli A r) ^ 2`. -/
theorem coneSectionVolume_sq_planarAdmissibleVec [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) (A : E) {r : ℝ}
    (hr : 0 < r) (hd : 0 < planarUnitRayCoord e hli A r) :
    let α := InnerProductGeometry.angle (e 0) (e 1)
    let c := Real.cos (α / 2)
    let s := Real.sin (α / 2)
    Convex.coneSectionVolume (hyperangleCone e hli hdim) (planarAdmissibleVec e hli A r) ^ 2 =
      planarUnitRayCoord e hli A r ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / r ^ 2 := by
  intro α c s
  have hadm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r).mpr ⟨hr, hd⟩
  obtain ⟨hu0, hu1⟩ := inner_unitVec_planarAdmissibleVec e hli A hd.ne'
  rw [coneSectionVolume_finrank_two_eq_dist e hli hdim hadm.1, dist_eq_norm,
    ← real_inner_self_eq_norm_sq, hyperangleRayPoint_eq_inv_smul_unitVec e hli _ 0,
    hyperangleRayPoint_eq_inv_smul_unitVec e hli _ 1]
  have hhu0 : (⟪planarAdmissibleVec e hli A r, unitVec (e 0)⟫)⁻¹ =
      planarUnitRayCoord e hli A r := by
    change (⟪planarAdmissibleVec e hli A r, ‖e 0‖⁻¹ • e 0⟫)⁻¹ = _; rw [hu0, inv_inv]
  have hhu1 : (⟪planarAdmissibleVec e hli A r, unitVec (e 1)⟫)⁻¹ =
      r⁻¹ * planarUnitRayCoord e hli A r := by
    change (⟪planarAdmissibleVec e hli A r, ‖e 1‖⁻¹ • e 1⟫)⁻¹ = _
    rw [hu1, mul_inv, inv_inv, mul_comm]
  have hn0 : ⟪unitVec (e 0), unitVec (e 0)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitVec (hli.ne_zero 0), one_pow]
  have hn1 : ⟪unitVec (e 1), unitVec (e 1)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitVec (hli.ne_zero 1), one_pow]
  have h01 : ⟪unitVec (e 0), unitVec (e 1)⟫ = c ^ 2 - s ^ 2 := by
    rw [inner_unitPair_eq_cos_angle e hli]
    conv_lhs =>
      rw [show InnerProductGeometry.angle (e 0) (e 1) =
        2 * (InnerProductGeometry.angle (e 0) (e 1) / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have h10 : ⟪unitVec (e 1), unitVec (e 0)⟫ = c ^ 2 - s ^ 2 := by
    rw [real_inner_comm]; exact h01
  rw [hhu0, hhu1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hn0, hn1, h01, h10]
  field_simp [hr.ne']; ring

private lemma planarDual_coords_and_centroid [MeasurableSpace E] [BorelSpace E] (e : Fin 2 → E)
    (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {b : E}
    (hb_dual : b ∈ (hyperangleCone e hli hdim).strictDualCone) :
    let α := InnerProductGeometry.angle (e 0) (e 1)
    let c := Real.cos (α / 2)
    let s := Real.sin (α / 2)
    let p := ⟪b, ‖e 0‖⁻¹ • e 0⟫
    let q := ⟪b, ‖e 1‖⁻¹ • e 1⟫
    let r := q / p
    0 < p ∧ 0 < q ∧ 0 < r ∧
      ⟪planarBisector e hli, b⟫ = (p + q) / (2 * c) ∧
      ⟪planarOrthBisector e hli, b⟫ = (p - q) / (2 * s) ∧
      ‖b‖ ^ 2 = p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2) ∧
      (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
        p⁻¹ • (‖e 0‖⁻¹ • e 0) + q⁻¹ • (‖e 1‖⁻¹ • e 1) := by
  intro α c s p q r
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have hb_pos := (mem_strictDualCone_hyperangleCone_iff e hli hdim).mp hb_dual
  have hp : 0 < p := by
    change 0 < ⟪b, ‖e 0‖⁻¹ • e 0⟫; rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 0))) (hb_pos 0)
  have hq : 0 < q := by
    change 0 < ⟪b, ‖e 1‖⁻¹ • e 1⟫; rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hli.ne_zero 1))) (hb_pos 1)
  have hp_eq : p = c * ⟪planarBisector e hli, b⟫ + s * ⟪planarOrthBisector e hli, b⟫ := by
    change ⟪b, ‖e 0‖⁻¹ • e 0⟫ = _
    rw [unitize_zero_eq_cos_smul_add_sin_smul e hli, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm b, real_inner_comm b]
  have hq_eq : q = c * ⟪planarBisector e hli, b⟫ - s * ⟪planarOrthBisector e hli, b⟫ := by
    change ⟪b, ‖e 1‖⁻¹ • e 1⟫ = _
    rw [unitize_one_eq_cos_smul_sub_sin_smul e hli, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm b, real_inner_comm b]
  have hbX : ⟪planarBisector e hli, b⟫ = (p + q) / (2 * c) := by
    rw [hp_eq, hq_eq]; field_simp [hc.ne']; ring
  have hbY : ⟪planarOrthBisector e hli, b⟫ = (p - q) / (2 * s) := by
    rw [hp_eq, hq_eq]; field_simp [hs.ne']; ring
  have hsc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hnorm_b : ‖b‖ ^ 2 = p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2) := by
    rw [norm_sq_eq_planarCoords e hli hdim b, hbX, hbY]
    have hq_rp : q = r * p := (div_mul_cancel₀ q hp.ne').symm
    rw [hq_rp]; field_simp [hc.ne', hs.ne']; rw [hsc]; ring
  have h2G : (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
      p⁻¹ • (‖e 0‖⁻¹ • e 0) + q⁻¹ • (‖e 1‖⁻¹ • e 1) := by
    rw [coneSectionCentroid_eq_hyperangleSectionSimplex_centroid (by omega : 1 ≤ 2) e hli hdim
      hb_dual]
    let simp2 := hyperangleSectionSimplex (by omega : 1 ≤ 2) e hli hdim hb_dual
    have hcent : simp2.centroid = (2 : ℝ)⁻¹ • (simp2.points 0 + simp2.points 1) := by
      rw [simp2.centroid_eq_smul_sum, Fin.sum_univ_two]; norm_num
    rw [hcent, smul_smul]; norm_num
    change hyperangleRayPoint e b 0 + hyperangleRayPoint e b 1 = _
    rw [hyperangleRayPoint_eq_inv_smul_unitVec e hli b 0,
      hyperangleRayPoint_eq_inv_smul_unitVec e hli b 1]; rfl
  exact ⟨hp, hq, div_pos hq hp, hbX, hbY, hnorm_b, h2G⟩

omit [FiniteDimensional ℝ E] in
private lemma inner_bisector_inv_unitRays (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (p q : ℝ) :
    ⟪planarBisector e hli, p⁻¹ • (‖e 0‖⁻¹ • e 0) + q⁻¹ • (‖e 1‖⁻¹ • e 1)⟫ =
      p⁻¹ * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) +
        q⁻¹ * Real.cos (InnerProductGeometry.angle (e 0) (e 1) / 2) ∧
    ⟪planarOrthBisector e hli, p⁻¹ • (‖e 0‖⁻¹ • e 0) + q⁻¹ • (‖e 1‖⁻¹ • e 1)⟫ =
      p⁻¹ * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) -
        q⁻¹ * Real.sin (InnerProductGeometry.angle (e 0) (e 1) / 2) := by
  rw [unitize_zero_eq_cos_smul_add_sin_smul e hli, unitize_one_eq_cos_smul_sub_sin_smul e hli]
  constructor
  · simp [inner_add_right, inner_sub_right, real_inner_smul_right]
  · simp [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

private lemma planar_algebra_X_eq {c s p r : ℝ} (hc : c ≠ 0) (hp : p ≠ 0)
    (hr : r ≠ 0) (hD : r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 ≠ 0) (hsc : c ^ 2 = 1 - s ^ 2) :
    (p⁻¹ * c + (r * p)⁻¹ * c) -
        (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
          ((p + r * p) / (2 * c)) =
      c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) /
        (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) := by
  rw [inv_div]; field_simp [hc, hp, hr, hD]; grind

private lemma planar_algebra_Y_eq {c s p r : ℝ} (hs : s ≠ 0) (hp : p ≠ 0)
    (hr : r ≠ 0) (hD : r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 ≠ 0) (hsc : c ^ 2 = 1 - s ^ 2) :
    (p⁻¹ * s - (r * p)⁻¹ * s) -
        (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
          ((p - r * p) / (2 * s)) =
      s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1) /
        (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) := by
  rw [inv_div]; field_simp [hs, hp, hr, hD]; grind

private lemma planar_algebra_d_eq {c s X r : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (hr1 : r + 1 ≠ 0) (hqc : r ^ 2 - 2 * c ^ 2 * r + 1 ≠ 0) (hsc : c ^ 2 = 1 - s ^ 2) :
    let f := (s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
      ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))
    (s * X + c * (X * f)) / (2 * s * c) + (s * X - c * (X * f)) / (2 * s * c) * r =
      X * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) /
        (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1)) := by
  intro f; dsimp only [f]; field_simp [hc, hs, hr1, hqc]; grind

private lemma planar_algebra_hprod {c s X p r : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (hr1 : r + 1 ≠ 0) (hqc : r ^ 2 - 2 * c ^ 2 * r + 1 ≠ 0) (hsc : c ^ 2 = 1 - s ^ 2) :
    let f := (s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
      ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))
    p * (X * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) /
        (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))) =
      (p + r * p) / (2 * c) * X + (p - r * p) / (2 * s) * (X * f) := by
  intro f; dsimp only [f]; field_simp [hc, hs, hr1, hqc]; grind

/-- Exact stationarity equivalence in dimension `2`: `IsStationaryHyperplane K A b` holds if and
only if `b ∈ K.strictDualCone`, `0 < ⟪wPlus, A⟫`, `⟪wMinus, A⟫ / ⟪wPlus, A⟫ = planarRatioFn α r`,
and `A ∈ Convex.coneHyperplane b` (with `r = ⟪b, u₁⟫ / ⟪b, u₀⟫ > 0`). -/
theorem isStationaryHyperplane_finrank_two_iff_planarRatioFn [MeasurableSpace E] [BorelSpace E]
    (e : Fin 2 → E) (hli : LinearIndependent ℝ e) (hdim : Module.finrank ℝ E = 2) {A b : E} :
    IsStationaryHyperplane (hyperangleCone e hli hdim) A b ↔
      b ∈ (hyperangleCone e hli hdim).strictDualCone ∧
        0 < ⟪planarBisector e hli, A⟫ ∧
        ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ =
          planarRatioFn (InnerProductGeometry.angle (e 0) (e 1))
            (⟪b, ‖e 1‖⁻¹ • e 1⟫ / ⟪b, ‖e 0‖⁻¹ • e 0⟫) ∧
        A ∈ Convex.coneHyperplane b := by
  set α := InnerProductGeometry.angle (e 0) (e 1)
  set c := Real.cos (α / 2)
  set s := Real.sin (α / 2)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  set p := ⟪b, ‖e 0‖⁻¹ • e 0⟫
  set q := ⟪b, ‖e 1‖⁻¹ • e 1⟫
  set r := q / p
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have hsc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hD_pos : 0 < r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 := quad_cos_angle_pos e hli
  have hqc_pos : 0 < r ^ 2 - 2 * c ^ 2 * r + 1 := quad_cos_pos_of_pos e hli
  constructor
  · intro hstat
    have hb_dual := hstat.1
    have hA_hyp := hstat.2.1
    have hG_mid := (remark_finrank_two_iff e hli hdim hb_dual hA_hyp).2.mp hstat
    obtain ⟨hp, _, hr, hbX, hbY, hnorm_b, h2G⟩ := planarDual_coords_and_centroid e hli hdim hb_dual
    have hq_rp : q = r * p := (div_mul_cancel₀ q hp.ne').symm
    have hA_eq : A = (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b -
        Convex.orthProjOriginHyperplane b := by
      have h2 : (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
          A + Convex.orthProjOriginHyperplane b := by
        rw [hG_mid, midpoint_eq_smul_add, smul_smul]; norm_num
      rw [h2, add_sub_cancel_right]
    obtain ⟨h1X, h1Y⟩ := inner_bisector_inv_unitRays e hli p q
    have hAX : X = c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) /
        (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) := by
      change ⟪planarBisector e hli, A⟫ = _
      rw [hA_eq, inner_sub_right, h2G, h1X, Convex.orthProjOriginHyperplane_def,
        real_inner_smul_right, hbX, hnorm_b]
      change (p⁻¹ * c + q⁻¹ * c) -
        (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
          ((p + q) / (2 * c)) = _
      rw [hq_rp]; exact planar_algebra_X_eq hc.ne' hp.ne' hr.ne' hD_pos.ne' hsc
    have hAY : Y = s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1) /
        (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) := by
      change ⟪planarOrthBisector e hli, A⟫ = _
      rw [hA_eq, inner_sub_right, h2G, h1Y, Convex.orthProjOriginHyperplane_def,
        real_inner_smul_right, hbY, hnorm_b]
      change (p⁻¹ * s - q⁻¹ * s) -
        (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
          ((p - q) / (2 * s)) = _
      rw [hq_rp]; exact planar_algebra_Y_eq hs.ne' hp.ne' hr.ne' hD_pos.ne' hsc
    have hX_pos : 0 < X := by rw [hAX]; positivity
    refine ⟨hb_dual, hX_pos, ?_, hA_hyp⟩
    rw [hAX, hAY, planarRatioFn_def,
      div_div_div_cancel_right₀ (by positivity : p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) ≠ 0)]
    change s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1) /
        (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1)) =
      (s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
        ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))
    rw [div_mul_eq_mul_div, div_div, ← mul_assoc s, ← mul_assoc c]
  · rintro ⟨hb_dual, hX_pos, hrat, hA_hyp⟩
    obtain ⟨hp, _, hr, hbX, hbY, hnorm_b, h2G⟩ := planarDual_coords_and_centroid e hli hdim hb_dual
    have hq_rp : q = r * p := (div_mul_cancel₀ q hp.ne').symm
    have hY_eq : Y = X * planarRatioFn α r := by rw [← hrat, mul_div_cancel₀ _ hX_pos.ne']
    have hp_prod : p * (X * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) =
        c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) := by
      have h1 : ⟪planarBisector e hli, b⟫ * X + ⟪planarOrthBisector e hli, b⟫ * Y = 1 := by
        rw [← inner_eq_planarCoords e hli hdim b A]; exact Convex.mem_coneHyperplane.mp hA_hyp
      rw [hbX, hbY, hY_eq] at h1
      change (p + q) / (2 * c) * X + (p - q) / (2 * s) * (X * planarRatioFn α r) = 1 at h1
      rw [hq_rp, planarRatioFn_def] at h1
      have hprod : p * (X * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) /
          (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))) = 1 :=
        (planar_algebra_hprod hc.ne' hs.ne' (by linarith : r + 1 ≠ 0) hqc_pos.ne' hsc).trans h1
      have hnum_pos : 0 < c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) := by positivity
      rwa [← mul_div_assoc, div_eq_iff hnum_pos.ne', one_mul] at hprod
    refine (remark_finrank_two_iff e hli hdim hb_dual hA_hyp).2.mpr ?_
    rw [midpoint_eq_smul_add]
    obtain ⟨h1X, h1Y⟩ := inner_bisector_inv_unitRays e hli p q
    have h2_eq : (2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b =
        A + Convex.orthProjOriginHyperplane b := by
      rw [eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim
          ((2 : ℝ) • Convex.coneSectionCentroid (hyperangleCone e hli hdim) b),
        eq_inner_smul_planarBisector_add_planarOrthBisector e hli hdim
          (A + Convex.orthProjOriginHyperplane b)]
      congr 1
      · congr 1
        rw [h2G, h1X, inner_add_right, Convex.orthProjOriginHyperplane_def, real_inner_smul_right,
          hbX, hnorm_b]
        change p⁻¹ * c + q⁻¹ * c = X +
          (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
            ((p + q) / (2 * c))
        rw [hq_rp]
        have hX_id := planar_algebra_X_eq hc.ne' hp.ne' hr.ne' hD_pos.ne' hsc
        have hX_val : c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) /
            (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) = X := by
          rw [div_eq_iff (by positivity)]; linarith [hp_prod]
        linarith
      · congr 1
        rw [h2G, h1Y, inner_add_right, Convex.orthProjOriginHyperplane_def, real_inner_smul_right,
          hbY, hnorm_b]
        change p⁻¹ * s - q⁻¹ * s = Y +
          (p ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) / (4 * s ^ 2 * c ^ 2))⁻¹ *
            ((p - q) / (2 * s))
        rw [hq_rp]
        have hY_id := planar_algebra_Y_eq hs.ne' hp.ne' hr.ne' hD_pos.ne' hsc
        have hY_val : s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1) /
            (p * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1)) = Y := by
          rw [hY_eq, planarRatioFn_def]
          change _ = X * ((s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
            ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1)))
          have hrhs : X * ((s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
              ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))) =
              X * (s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
                (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1)) := by
            rw [div_mul_eq_mul_div, div_div, ← mul_div_assoc, ← mul_assoc s, ← mul_assoc c]
          rw [hrhs, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination -(s * (r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) * hp_prod
        linarith
    rw [← h2_eq, smul_smul]; norm_num

/-- Convenience constructor for stationary hyperplanes from a positive ratio `r > 0` satisfying
`Y / X = planarRatioFn α r` and `0 < X`. -/
theorem isStationaryHyperplane_planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (hdim : Module.finrank ℝ E = 2) {A : E} {r : ℝ} (hr : 0 < r)
    (hX : 0 < ⟪planarBisector e hli, A⟫)
    (hrat : ⟪planarOrthBisector e hli, A⟫ / ⟪planarBisector e hli, A⟫ =
      planarRatioFn (InnerProductGeometry.angle (e 0) (e 1)) r)
    [MeasurableSpace E] [BorelSpace E] :
    IsStationaryHyperplane (hyperangleCone e hli hdim) A (planarAdmissibleVec e hli A r) := by
  set α := InnerProductGeometry.angle (e 0) (e 1)
  set c := Real.cos (α / 2)
  set s := Real.sin (α / 2)
  set X := ⟪planarBisector e hli, A⟫
  set Y := ⟪planarOrthBisector e hli, A⟫
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have hsc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hqc_pos : 0 < r ^ 2 - 2 * c ^ 2 * r + 1 := quad_cos_pos_of_pos e hli
  have hD_pos : 0 < r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1 := quad_cos_angle_pos e hli
  have hY_eq : Y = X * planarRatioFn α r := by rw [← hrat, mul_div_cancel₀ _ hX.ne']
  have hd_eq : planarUnitRayCoord e hli A r =
      X * r * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) /
        (c * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1)) := by
    rw [planarUnitRayCoord_def]
    change (s * X + c * Y) / (2 * s * c) + (s * X - c * Y) / (2 * s * c) * r = _
    rw [hY_eq, planarRatioFn_def]
    exact planar_algebra_d_eq hc.ne' hs.ne' (by linarith : r + 1 ≠ 0) hqc_pos.ne' hsc
  have hd_pos : 0 < planarUnitRayCoord e hli A r := by rw [hd_eq]; positivity
  have hadm := (planarAdmissibleVec_mem_admissibleVectors_iff e hli hdim A r).mpr ⟨hr, hd_pos⟩
  obtain ⟨hu0, hu1⟩ := inner_unitVec_planarAdmissibleVec e hli A hd_pos.ne'
  have hr_eq : ⟪planarAdmissibleVec e hli A r, ‖e 1‖⁻¹ • e 1⟫ /
      ⟪planarAdmissibleVec e hli A r, ‖e 0‖⁻¹ • e 0⟫ = r := by
    rw [hu0, hu1]; field_simp [hd_pos.ne']
  rw [← hr_eq] at hrat
  exact (isStationaryHyperplane_finrank_two_iff_planarRatioFn e hli hdim).mpr
    ⟨hadm.1, hX, hrat, hadm.2⟩

private lemma planar_algebra_deriv {c s X Y r : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0)
    (hr1 : r + 1 ≠ 0) (hqc : r ^ 2 - 2 * c ^ 2 * r + 1 ≠ 0) (hsc : c ^ 2 = 1 - s ^ 2) :
    let a₀ := (s * X + c * Y) / (2 * s * c)
    let a₁ := (s * X - c * Y) / (2 * s * c)
    let f := (s / c) * ((r - 1) * (r ^ 2 + 2 * s ^ 2 * r + 1)) /
      ((r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1))
    ((2 * (a₀ + a₁ * r) * a₁ * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) +
        (a₀ + a₁ * r) ^ 2 * (2 * r - 2 * (c ^ 2 - s ^ 2))) * r ^ 2 -
        (a₀ + a₁ * r) ^ 2 * (r ^ 2 - 2 * (c ^ 2 - s ^ 2) * r + 1) * (2 * r)) / (r ^ 2) ^ 2 =
      ((a₀ + a₁ * r) * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) / (s * r ^ 3)) * (X * f - Y) := by
  intro a₀ a₁ f; dsimp only [a₀, a₁, f]
  field_simp [hc, hs, hr, hr1, hqc]; grind

omit [FiniteDimensional ℝ E] in
/-- Derivative identity for the squared cross-section length function
$W(r) = d_A(r)^2 (r^2 - 2(c^2 - s^2)r + 1) / r^2$ along the admissible curve:
$W'(r) = Q(r) (X f_\alpha(r) - Y)$ with $Q(r) > 0$ on $\{r > 0 \mid d_A(r) > 0\}$. -/
theorem hasDerivAt_volumeSq_planarAdmissibleVec (e : Fin 2 → E) (hli : LinearIndependent ℝ e)
    (A : E) {r : ℝ} (hr : r ≠ 0) (hr1 : r + 1 ≠ 0) :
    let α := InnerProductGeometry.angle (e 0) (e 1)
    let c := Real.cos (α / 2)
    let s := Real.sin (α / 2)
    let X := ⟪planarBisector e hli, A⟫
    let Y := ⟪planarOrthBisector e hli, A⟫
    HasDerivAt
      (fun t : ℝ ↦ planarUnitRayCoord e hli A t ^ 2 *
        (t ^ 2 - 2 * (c ^ 2 - s ^ 2) * t + 1) / t ^ 2)
      ((planarUnitRayCoord e hli A r * (r + 1) * (r ^ 2 - 2 * c ^ 2 * r + 1) / (s * r ^ 3)) *
        (X * planarRatioFn α r - Y))
      r := by
  intro α c s X Y
  set a₀ := (s * X + c * Y) / (2 * s * c)
  set a₁ := (s * X - c * Y) / (2 * s * c)
  have hc : 0 < c := cos_half_angle_pos e hli
  have hs : 0 < s := sin_half_angle_pos e hli
  have hsc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hqc_pos : 0 < r ^ 2 - 2 * c ^ 2 * r + 1 := quad_cos_pos_of_pos e hli
  have hcoord : ∀ t : ℝ, planarUnitRayCoord e hli A t = a₀ + a₁ * t := fun t ↦
    planarUnitRayCoord_def e hli A t
  simp_rw [hcoord]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 r := hasDerivAt_id r
  have hu1 : HasDerivAt (fun t : ℝ ↦ a₀ + a₁ * t) a₁ r :=
    ((hasDerivAt_const r a₀).fun_add (hid.const_mul a₁)).congr_deriv (by ring)
  have hu1sq : HasDerivAt (fun t : ℝ ↦ (a₀ + a₁ * t) ^ 2) (2 * (a₀ + a₁ * r) * a₁) r :=
    (hu1.fun_pow 2).congr_deriv (by norm_num)
  have hu2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 * (c ^ 2 - s ^ 2) * t + 1)
      (2 * r - 2 * (c ^ 2 - s ^ 2)) r :=
    (((hid.fun_pow 2).fun_sub (hid.const_mul (2 * (c ^ 2 - s ^ 2)))).fun_add
      (hasDerivAt_const r 1)).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r :=
    (hid.fun_pow 2).congr_deriv (by norm_num)
  refine ((hu1sq.fun_mul hu2).fun_div hden (pow_ne_zero 2 hr)).congr_deriv ?_
  rw [planarRatioFn_def]
  exact planar_algebra_deriv hc.ne' hs.ne' hr hr1 hqc_pos.ne' hsc

end VolumeAndStationarityReduction

end Papers.arxiv_2502_19381
