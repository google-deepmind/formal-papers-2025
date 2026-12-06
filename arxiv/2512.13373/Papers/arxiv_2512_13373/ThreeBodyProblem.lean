module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13373.ChordExistence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Planar Circular Restricted Three-Body Problem (`arXiv:2512.13373v2`, §2.3 & Thm. 1.3)

This module defines the gravitational potential of the planar circular restricted three-body
problem in rotating coordinates (`3BDPotential`), proves that any smooth non-negative potential
agreeing with it outside the unit ball satisfies the exterior Newtonian decay and virial bounds
for `R₁ = max {2(1 - μ), ‖q₀‖, ‖q₁‖}` and `a = (1 - μ) R₁ / (R₁ - μ) + μ R₁ / (R₁ - (1 - μ))`
(`Cond3BD`), deduces the unconditional existence of radially confined Reeb chords (`Theorem 1.3`),
and verifies joint satisfiability of the hypotheses on the smooth regularized three-body potential
`regularizedThreeBodyPotential`.

## Main declarations

* `Papers.arxiv_2512_13373.primaryOne`, `Papers.arxiv_2512_13373.primaryTwo`,
  `Papers.arxiv_2512_13373.threeBodyPotential`: positions of the two primaries `(-μ, 0)` and
  `(1 - μ, 0)` and the rotating-frame gravitational potential (`3BDPotential`).
* `Papers.arxiv_2512_13373.threeBodyPotential_polarPt`: polar coordinate formula for
  `threeBodyPotential`.
* `Papers.arxiv_2512_13373.threeBodyRadius`, `Papers.arxiv_2512_13373.threeBodyDecayConst`:
  the exterior radius `R₁` and decay constant `a` (`Cond3BD`).
* `Papers.arxiv_2512_13373.threeBodyPotential_le_div`,
  `Papers.arxiv_2512_13373.threeBodyPotential_virial`,
  `Papers.arxiv_2512_13373.isAdmissiblePotential_of_eqOn_threeBodyPotential`: exterior
  admissibility of smooth potentials agreeing with `threeBodyPotential` for `‖q‖ ≥ 1`.
* `Papers.arxiv_2512_13373.thm_chords3BD`: existence of radially confined Reeb chords for the
  regularized restricted three-body Hamiltonian (`Theorem 1.3`).
* `Papers.arxiv_2512_13373.regularizedThreeBodyPotential`,
  `Papers.arxiv_2512_13373.regularizedThreeBodyPotential_admissible`,
  `Papers.arxiv_2512_13373.thm_chords3BD_nonvacuous`: smooth cutoff regularization and joint
  intended-domain non-vacuity theorem calling `thm_chords3BD`.

## Source correspondence

* `3BDPotential` (`main2.tex:94-96`): `threeBodyPotential`, `threeBodyPotential_polarPt`
* `Cond3BD` (`main2.tex:153`): `threeBodyRadius`, `threeBodyDecayConst`
* `thm:Chords3BD` (`main2.tex:150-157`, proof `main2.tex:530-557`): `thm_chords3BD`

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Rotating-Frame Three-Body Gravitational Potential (`3BDPotential`, `main2.tex:94-96`) -/

/-- Position `(-μ, 0)` of the larger primary in rotating coordinates. -/
@[nolint defsWithUnderscore]
def primaryOne (μ : ℝ) : Plane :=
  mkPlane (-μ) 0

/-- Definitional expansion of `primaryOne`. -/
theorem primaryOne_def (μ : ℝ) : primaryOne μ = mkPlane (-μ) 0 := by
  rw [primaryOne]

/-- Position `(1 - μ, 0)` of the smaller primary in rotating coordinates. -/
@[nolint defsWithUnderscore]
def primaryTwo (μ : ℝ) : Plane :=
  mkPlane (1 - μ) 0

/-- Definitional expansion of `primaryTwo`. -/
theorem primaryTwo_def (μ : ℝ) : primaryTwo μ = mkPlane (1 - μ) 0 := by
  rw [primaryTwo]

/-- Norm of the first primary position `(-μ, 0)` for `0 ≤ μ`. -/
theorem norm_primaryOne {μ : ℝ} (hμ : 0 ≤ μ) : ‖primaryOne μ‖ = μ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hμ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [primaryOne_def]

/-- Norm of the second primary position `(1 - μ, 0)` for `μ ≤ 1`. -/
theorem norm_primaryTwo {μ : ℝ} (hμ : μ ≤ 1) : ‖primaryTwo μ‖ = 1 - μ := by
  have h1 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ
  rw [← sq_eq_sq₀ (norm_nonneg _) h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [primaryTwo_def]

/-- The gravitational potential `V(q) = (1 - μ) / ‖q - (-μ, 0)‖ + μ / ‖q - (1 - μ, 0)‖` of the
planar circular restricted three-body problem in rotating coordinates. -/
@[nolint defsWithUnderscore]
def threeBodyPotential (μ : ℝ) (q : Plane) : ℝ :=
  (1 - μ) / ‖q - primaryOne μ‖ + μ / ‖q - primaryTwo μ‖

/-- Definitional expansion of `threeBodyPotential`. -/
theorem threeBodyPotential_def (μ : ℝ) (q : Plane) :
    threeBodyPotential μ q = (1 - μ) / ‖q - primaryOne μ‖ + μ / ‖q - primaryTwo μ‖ := by
  rw [threeBodyPotential]

/-- Polar coordinate formula for `threeBodyPotential`. -/
theorem threeBodyPotential_polarPt (μ r θ : ℝ) :
    threeBodyPotential μ (polarPt r θ) =
      (1 - μ) / Real.sqrt (r ^ 2 + 2 * r * μ * Real.cos θ + μ ^ 2) +
        μ / Real.sqrt (r ^ 2 - 2 * r * (1 - μ) * Real.cos θ + (1 - μ) ^ 2) := by
  have hn1 : ‖polarPt r θ - primaryOne μ‖ =
      Real.sqrt (r ^ 2 + 2 * r * μ * Real.cos θ + μ ^ 2) := by
    rw [norm_eq_sqrt_real_inner]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      WithLp.ofLp_sub, Pi.sub_apply, polarPt_apply_zero, polarPt_apply_one, primaryOne_def,
      mkPlane_apply_zero, mkPlane_apply_one, star_trivial]
    calc
      (r * Real.cos θ - -μ) * (r * Real.cos θ - -μ) + (r * Real.sin θ - 0) * (r * Real.sin θ - 0)
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 2 * r * μ * Real.cos θ + μ ^ 2 := by ring
      _ = r ^ 2 + 2 * r * μ * Real.cos θ + μ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hn2 : ‖polarPt r θ - primaryTwo μ‖ =
      Real.sqrt (r ^ 2 - 2 * r * (1 - μ) * Real.cos θ + (1 - μ) ^ 2) := by
    rw [norm_eq_sqrt_real_inner]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      WithLp.ofLp_sub, Pi.sub_apply, polarPt_apply_zero, polarPt_apply_one, primaryTwo_def,
      mkPlane_apply_zero, mkPlane_apply_one, star_trivial]
    calc
      (r * Real.cos θ - (1 - μ)) * (r * Real.cos θ - (1 - μ)) +
          (r * Real.sin θ - 0) * (r * Real.sin θ - 0)
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * r * (1 - μ) * Real.cos θ +
              (1 - μ) ^ 2 := by ring
      _ = r ^ 2 - 2 * r * (1 - μ) * Real.cos θ + (1 - μ) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [threeBodyPotential_def, hn1, hn2]

/-! ### Exterior Constants and Admissibility (`Cond3BD`, `main2.tex:153`, `535-555`) -/

/-- Exterior radius `R₁ = max {2(1 - μ), ‖q₀‖, ‖q₁‖}`. -/
@[nolint defsWithUnderscore]
def threeBodyRadius (μ : ℝ) (q₀ q₁ : Plane) : ℝ :=
  max (2 * (1 - μ)) (max ‖q₀‖ ‖q₁‖)

/-- Definitional expansion of `threeBodyRadius`. -/
theorem threeBodyRadius_def (μ : ℝ) (q₀ q₁ : Plane) :
    threeBodyRadius μ q₀ q₁ = max (2 * (1 - μ)) (max ‖q₀‖ ‖q₁‖) := by
  rw [threeBodyRadius]

/-- Decay constant `a = (1 - μ) R₁ / (R₁ - μ) + μ R₁ / (R₁ - (1 - μ))`. -/
@[nolint defsWithUnderscore]
def threeBodyDecayConst (μ R₁ : ℝ) : ℝ :=
  (1 - μ) * R₁ / (R₁ - μ) + μ * R₁ / (R₁ - (1 - μ))

/-- Definitional expansion of `threeBodyDecayConst`. -/
theorem threeBodyDecayConst_def (μ R₁ : ℝ) :
    threeBodyDecayConst μ R₁ = (1 - μ) * R₁ / (R₁ - μ) + μ * R₁ / (R₁ - (1 - μ)) := by
  rw [threeBodyDecayConst]

/-- Lower bound `2(1 - μ) ≤ threeBodyRadius μ q₀ q₁`. -/
theorem threeBodyRadius_ge_two_mul {μ : ℝ} (q₀ q₁ : Plane) :
    2 * (1 - μ) ≤ threeBodyRadius μ q₀ q₁ := by
  rw [threeBodyRadius_def]
  exact le_max_left _ _

/-- Lower bound `1 ≤ threeBodyRadius μ q₀ q₁` for `μ ≤ 1 / 2`. -/
theorem threeBodyRadius_ge_one {μ : ℝ} (hμ1 : μ ≤ 1 / 2) (q₀ q₁ : Plane) :
    1 ≤ threeBodyRadius μ q₀ q₁ := by
  linarith [threeBodyRadius_ge_two_mul (μ := μ) q₀ q₁]

/-- Bound `‖q₀‖ ≤ threeBodyRadius μ q₀ q₁`. -/
theorem left_le_threeBodyRadius (μ : ℝ) (q₀ q₁ : Plane) :
    ‖q₀‖ ≤ threeBodyRadius μ q₀ q₁ := by
  rw [threeBodyRadius_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- Bound `‖q₁‖ ≤ threeBodyRadius μ q₀ q₁`. -/
theorem right_le_threeBodyRadius (μ : ℝ) (q₀ q₁ : Plane) :
    ‖q₁‖ ≤ threeBodyRadius μ q₀ q₁ := by
  rw [threeBodyRadius_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Strict positivity of `threeBodyDecayConst μ R₁` for `0 < μ ≤ 1 / 2` and `1 ≤ R₁`. -/
theorem threeBodyDecayConst_pos {μ R₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hR₁ : 1 ≤ R₁) :
    0 < threeBodyDecayConst μ R₁ := by
  have h1 : 0 < 1 - μ := by linarith
  have h2 : 0 < R₁ - μ := by linarith
  have h3 : 0 < R₁ - (1 - μ) := by linarith
  rw [threeBodyDecayConst_def]
  positivity

/-- Exterior decay `V(q) ≤ a / ‖q‖` for `‖q‖ ≥ R₁`. -/
theorem threeBodyPotential_le_div {μ R₁ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hR₁ : 1 ≤ R₁)
    {q : Plane} (hq : R₁ ≤ ‖q‖) :
    threeBodyPotential μ q ≤ threeBodyDecayConst μ R₁ / ‖q‖ := by
  have h1m : 0 < 1 - μ := by linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hsub1 : ‖q‖ - μ ≤ ‖q - primaryOne μ‖ := by
    have htri := norm_sub_norm_le q (primaryOne μ)
    rwa [norm_primaryOne hμ0.le] at htri
  have hsub2 : ‖q‖ - (1 - μ) ≤ ‖q - primaryTwo μ‖ := by
    have htri := norm_sub_norm_le q (primaryTwo μ)
    rwa [norm_primaryTwo (by linarith)] at htri
  have hd1_pos : 0 < ‖q‖ - μ := by linarith
  have hd2_pos : 0 < ‖q‖ - (1 - μ) := by linarith
  have hR1_d1 : 0 < R₁ - μ := by linarith
  have hR1_d2 : 0 < R₁ - (1 - μ) := by linarith
  have hterm1 : (1 - μ) / ‖q - primaryOne μ‖ ≤ ((1 - μ) * R₁ / (R₁ - μ)) / ‖q‖ := by
    have hstep1 : (1 - μ) / ‖q - primaryOne μ‖ ≤ (1 - μ) / (‖q‖ - μ) :=
      div_le_div_of_nonneg_left h1m.le hd1_pos hsub1
    have hstep2 : (1 - μ) / (‖q‖ - μ) ≤ ((1 - μ) * R₁ / (R₁ - μ)) / ‖q‖ := by
      rw [div_div, div_le_div_iff₀ hd1_pos (mul_pos hR1_d1 hq_pos), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h1m.le
    exact hstep1.trans hstep2
  have hterm2 : μ / ‖q - primaryTwo μ‖ ≤ (μ * R₁ / (R₁ - (1 - μ))) / ‖q‖ := by
    have hstep1 : μ / ‖q - primaryTwo μ‖ ≤ μ / (‖q‖ - (1 - μ)) :=
      div_le_div_of_nonneg_left hμ0.le hd2_pos hsub2
    have hstep2 : μ / (‖q‖ - (1 - μ)) ≤ (μ * R₁ / (R₁ - (1 - μ))) / ‖q‖ := by
      rw [div_div, div_le_div_iff₀ hd2_pos (mul_pos hR1_d2 hq_pos), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hμ0.le
    exact hstep1.trans hstep2
  rw [threeBodyPotential_def, threeBodyDecayConst_def, add_div]
  exact add_le_add hterm1 hterm2

private lemma hasFDerivAt_inv_norm_sub {p₀ q : Plane} (hq : q ≠ p₀) :
    HasFDerivAt (fun y : Plane ↦ ‖y - p₀‖⁻¹)
      (-(‖q - p₀‖ ^ 3)⁻¹ • InnerProductSpace.toDual ℝ Plane (q - p₀)) q := by
  have hne : q - p₀ ≠ 0 := sub_ne_zero.mpr hq
  have hnorm : HasFDerivAt (fun y : Plane ↦ ‖y - p₀‖)
      (‖q - p₀‖⁻¹ • InnerProductSpace.toDual ℝ Plane (q - p₀)) q := by
    have heq : (fun y : Plane ↦ ‖y - p₀‖) = fun y : Plane ↦ Real.sqrt ⟪y - p₀, y - p₀⟫_ℝ := by
      ext y
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    have hsub : HasFDerivAt (fun y : Plane ↦ y - p₀) (ContinuousLinearMap.id ℝ Plane) q :=
      (hasFDerivAt_id q).sub_const p₀
    have hinner := hsub.inner ℝ hsub
    have hinner_ne : ⟪q - p₀, q - p₀⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    refine (hinner.sqrt hinner_ne).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      real_inner_comm v (q - p₀), real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      smul_eq_mul]
    have hr : ‖q - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hr]
    ring
  have hda : DifferentiableAt ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q := by
    have hcd : ContDiffAt ℝ 1 (fun y : Plane ↦ (1 : ℝ) / ‖y - p₀‖) q :=
      contDiffAt_const.div
        (((contDiff_id : ContDiff ℝ 1 (id : Plane → Plane)).sub
          contDiff_const).contDiffAt.norm ℝ hne)
        (norm_ne_zero_iff.mpr hne)
    have heq1 : (fun y : Plane ↦ (1 : ℝ) / ‖y - p₀‖) = fun y : Plane ↦ ‖y - p₀‖⁻¹ :=
      funext fun y ↦ one_div _
    rw [heq1] at hcd
    exact hcd.differentiableAt one_ne_zero
  have hprod := (hnorm.mul hda.hasFDerivAt).fderiv
  dsimp [Pi.mul_def] at hprod
  have hev1 : (fun y : Plane ↦ ‖y - p₀‖ * ‖y - p₀‖⁻¹) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hq] with y hy
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have hf0 : fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖ * ‖y - p₀‖⁻¹) q = 0 :=
    hev1.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
  refine hda.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hprod0 : ‖q - p₀‖ • fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q +
      ‖q - p₀‖⁻¹ • (‖q - p₀‖⁻¹ • InnerProductSpace.toDual ℝ Plane (q - p₀)) = 0 :=
    hprod.symm.trans hf0
  have hv0 : (‖q - p₀‖ • fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q +
      ‖q - p₀‖⁻¹ • (‖q - p₀‖⁻¹ • InnerProductSpace.toDual ℝ Plane (q - p₀))) v = 0 := by
    rw [hprod0]; rfl
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at hv0 ⊢
  have hr : ‖q - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hmul_hr : ‖q - p₀‖ * (fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q v) =
      -(‖q - p₀‖⁻¹ * (‖q - p₀‖⁻¹ * ⟪q - p₀, v⟫_ℝ)) := eq_neg_of_add_eq_zero_left hv0
  calc
    fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q v =
        ‖q - p₀‖⁻¹ * (‖q - p₀‖ * fderiv ℝ (fun y : Plane ↦ ‖y - p₀‖⁻¹) q v) := by
      rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    _ = ‖q - p₀‖⁻¹ * -(‖q - p₀‖⁻¹ * (‖q - p₀‖⁻¹ * ⟪q - p₀, v⟫_ℝ)) := by rw [hmul_hr]
    _ = -(‖q - p₀‖ ^ 3)⁻¹ * ⟪q - p₀, v⟫_ℝ := by
      rw [← inv_pow]
      ring

/-- Virial inequality `∂_r V(q) + (2 / ‖q‖) V(q) ≥ 0` for `‖q‖ ≥ 2(1 - μ)`. -/
theorem threeBodyPotential_virial {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {q : Plane} (hq : 2 * (1 - μ) ≤ ‖q‖) :
    0 ≤ radialDeriv (threeBodyPotential μ) q + 2 / ‖q‖ * threeBodyPotential μ q := by
  have h1m : 0 < 1 - μ := by linarith
  have hq_ge1 : 1 ≤ ‖q‖ := by linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp hq_pos.ne'
  have hq_ne1 : q ≠ primaryOne μ := by
    intro h
    have := norm_primaryOne hμ0.le (μ := μ)
    rw [← h] at this
    linarith
  have hq_ne2 : q ≠ primaryTwo μ := by
    intro h
    have := norm_primaryTwo (by linarith : μ ≤ 1) (μ := μ)
    rw [← h] at this
    linarith
  have hd1 := (hasFDerivAt_inv_norm_sub hq_ne1).const_mul (1 - μ)
  have hd2 := (hasFDerivAt_inv_norm_sub hq_ne2).const_mul μ
  have heq_pot : threeBodyPotential μ =
      fun y : Plane ↦ (1 - μ) * ‖y - primaryOne μ‖⁻¹ + μ * ‖y - primaryTwo μ‖⁻¹ := by
    ext y
    rw [threeBodyPotential_def, div_eq_mul_inv, div_eq_mul_inv]
  have hfd : fderiv ℝ (threeBodyPotential μ) q q =
      -(1 - μ) * (⟪q - primaryOne μ, q⟫_ℝ / ‖q - primaryOne μ‖ ^ 3) -
        μ * (⟪q - primaryTwo μ, q⟫_ℝ / ‖q - primaryTwo μ‖ ^ 3) := by
    have hsum := (hd1.add hd2).fderiv
    dsimp [Pi.add_def] at hsum
    rw [heq_pot, hsum]
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hnr : ‖q‖ ≠ 0 := hq_pos.ne'
  have hd1_ne : ‖q - primaryOne μ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne1)
  have hd2_ne : ‖q - primaryTwo μ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne2)
  have hcomb : radialDeriv (threeBodyPotential μ) q + 2 / ‖q‖ * threeBodyPotential μ q =
      ‖q‖⁻¹ * ((1 - μ) *
          ((2 * ‖q - primaryOne μ‖ ^ 2 - ⟪q - primaryOne μ, q⟫_ℝ) / ‖q - primaryOne μ‖ ^ 3) +
        μ * ((2 * ‖q - primaryTwo μ‖ ^ 2 - ⟪q - primaryTwo μ, q⟫_ℝ) /
          ‖q - primaryTwo μ‖ ^ 3)) := by
    rw [radialDeriv_eq_inv_norm_mul, hfd, threeBodyPotential_def]
    field_simp [hnr, hd1_ne, hd2_ne]
    ring
  have hnorm_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord_abs : |q 0| ≤ ‖q‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_sq]
    linarith [sq_nonneg (q 1)]
  have hnum1 : 0 ≤ 2 * ‖q - primaryOne μ‖ ^ 2 - ⟪q - primaryOne μ, q⟫_ℝ := by
    have hid : 2 * ‖q - primaryOne μ‖ ^ 2 - ⟪q - primaryOne μ, q⟫_ℝ =
        ‖q‖ ^ 2 + 3 * μ * q 0 + 2 * μ ^ 2 := by
      rw [hnorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, primaryOne_def, mkPlane_apply_zero,
        mkPlane_apply_one, Real.norm_eq_abs, sq_abs, star_trivial]
      ring
    have hq0_ge : -‖q‖ ≤ q 0 := (abs_le.mp hcoord_abs).1
    have hfac : 0 ≤ (‖q‖ - μ) * (‖q‖ - 2 * μ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hnum2 : 0 ≤ 2 * ‖q - primaryTwo μ‖ ^ 2 - ⟪q - primaryTwo μ, q⟫_ℝ := by
    have hid : 2 * ‖q - primaryTwo μ‖ ^ 2 - ⟪q - primaryTwo μ, q⟫_ℝ =
        ‖q‖ ^ 2 - 3 * (1 - μ) * q 0 + 2 * (1 - μ) ^ 2 := by
      rw [hnorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, primaryTwo_def, mkPlane_apply_zero,
        mkPlane_apply_one, Real.norm_eq_abs, sq_abs, star_trivial]
      ring
    have hq0_le : q 0 ≤ ‖q‖ := (abs_le.mp hcoord_abs).2
    have hfac : 0 ≤ (‖q‖ - (1 - μ)) * (‖q‖ - 2 * (1 - μ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [hcomb]
  positivity

/-- Any smooth non-negative potential agreeing with `threeBodyPotential μ` for `‖q‖ ≥ 1` is
admissible for `R₁ = max {2(1 - μ), ‖q₀‖, ‖q₁‖}` and `a = threeBodyDecayConst μ R₁`. -/
theorem isAdmissiblePotential_of_eqOn_threeBodyPotential
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {V : Plane → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ q : Plane, 0 ≤ V q)
    (hV_eq : ∀ q : Plane, 1 ≤ ‖q‖ → V q = threeBodyPotential μ q)
    (q₀ q₁ : Plane) :
    IsAdmissiblePotential V (threeBodyRadius μ q₀ q₁)
      (threeBodyDecayConst μ (threeBodyRadius μ q₀ q₁)) := by
  let R₁ := threeBodyRadius μ q₀ q₁
  have hR₁_ge1 : 1 ≤ R₁ := threeBodyRadius_ge_one hμ1 q₀ q₁
  rw [isAdmissiblePotential_iff]
  refine ⟨hV_cd, hV_nonneg, threeBodyDecayConst_pos hμ0 hμ1 hR₁_ge1, fun q hq ↦ ?_⟩
  have hq_ge1 : 1 ≤ ‖q‖ := hR₁_ge1.trans hq.le
  have hev : V =ᶠ[𝓝 q] threeBodyPotential μ := by
    have hopen : IsOpen {y : Plane | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (hR₁_ge1.trans_lt hq)] with y hy
    exact hV_eq y hy.le
  have hrd_eq : radialDeriv V q = radialDeriv (threeBodyPotential μ) q := by
    rw [radialDeriv_def, radialDeriv_def, hev.fderiv_eq]
  rw [hV_eq q hq_ge1, hrd_eq]
  exact ⟨threeBodyPotential_le_div hμ0 hμ1 hR₁_ge1 hq.le,
    threeBodyPotential_virial hμ0 hμ1
      ((threeBodyRadius_ge_two_mul q₀ q₁).trans hq.le)⟩

/-! ### Existence of Reeb Chords for the Three-Body Potential (`Theorem 1.3`) -/

/-- Existence of radially confined Hamiltonian Reeb chords for smooth potentials agreeing with
the restricted circular planar three-body potential outside the unit ball. -/
theorem thm_chords3BD
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    {V : Plane → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ q : Plane, 0 ≤ V q)
    (hV_eq : ∀ q : Plane, 1 ≤ ‖q‖ → V q = threeBodyPotential μ q)
    (q₀ q₁ : Plane) {c : ℝ}
    (hc : HighEnergyCond
      (threeBodyDecayConst μ (threeBodyRadius μ q₀ q₁))
      (threeBodyRadius μ q₀ q₁) c) :
    ∃ (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
      RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ∈ cotangentBall (threeBodyRadius μ q₀ q₁) := by
  let R₁ := threeBodyRadius μ q₀ q₁
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le (threeBodyRadius_ge_one hμ1 q₀ q₁)
  have hV := isAdmissiblePotential_of_eqOn_threeBodyPotential hμ0 hμ1 hV_cd hV_nonneg hV_eq q₀ q₁
  exact thm_existenceOfChords hR₁_pos hV
    (left_le_threeBodyRadius μ q₀ q₁) (right_le_threeBodyRadius μ q₀ q₁) (Or.inl hc)

/-! ### Intended-Domain Non-Vacuity Check: Smooth Regularized Three-Body Potential -/

/-- Smooth cutoff-regularized three-body potential equal to `0` on `‖q‖ ≤ 1 - μ / 2` (which
contains both primaries `(-μ, 0)` and `(1 - μ, 0)` for `0 < μ ≤ 1/2`) and agreeing identically
with `threeBodyPotential μ` for `‖q‖ ≥ 1`. -/
@[nolint defsWithUnderscore]
def regularizedThreeBodyPotential (μ : ℝ) (q : Plane) : ℝ :=
  if ‖q‖ ≤ 1 - μ / 2 then 0
  else (1 - stdCutoff ((‖q‖ - (1 - μ / 2)) / (μ / 2))) * threeBodyPotential μ q

/-- Definitional expansion of `regularizedThreeBodyPotential`. -/
theorem regularizedThreeBodyPotential_def (μ : ℝ) (q : Plane) :
    regularizedThreeBodyPotential μ q =
      if ‖q‖ ≤ 1 - μ / 2 then 0
      else (1 - stdCutoff ((‖q‖ - (1 - μ / 2)) / (μ / 2))) * threeBodyPotential μ q := by
  rw [regularizedThreeBodyPotential]

/-- Smoothness of `regularizedThreeBodyPotential μ` for `0 < μ ≤ 1/2`. -/
theorem regularizedThreeBodyPotential_contDiff {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    ContDiff ℝ ∞ (regularizedThreeBodyPotential μ) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases lt_or_ge ‖q‖ (1 - μ / 2) with hlt | hge
  · have hev : regularizedThreeBodyPotential μ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : Plane | ‖y‖ < 1 - μ / 2} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      rw [regularizedThreeBodyPotential_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hy.le).elim
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hq_gt : 1 - 3 * μ / 4 < ‖q‖ := by linarith
    have hev : regularizedThreeBodyPotential μ =ᶠ[𝓝 q]
        fun y ↦ (1 - stdCutoff ((‖y‖ - (1 - μ / 2)) / (μ / 2))) * threeBodyPotential μ y := by
      have hopen : IsOpen {y : Plane | 1 - 3 * μ / 4 < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hq_gt] with y _
      rw [regularizedThreeBodyPotential_def]
      split_ifs with hy1
      · have hle0 : (‖y‖ - (1 - μ / 2)) / (μ / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        rw [stdCutoff_eq_one_of_nonpos hle0, sub_self, zero_mul]
      · rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖q‖).ne'
    have hq_ne1 : q ≠ primaryOne μ := by
      intro h
      have := norm_primaryOne hμ0.le (μ := μ)
      rw [← h] at this
      linarith
    have hq_ne2 : q ≠ primaryTwo μ := by
      intro h
      have := norm_primaryTwo (by linarith : μ ≤ 1) (μ := μ)
      rw [← h] at this
      linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : Plane ↦ ‖y‖) q :=
      (contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).contDiffAt.norm ℝ hq0
    have hcut_cd : ContDiffAt ℝ ∞
        (fun y : Plane ↦ 1 - stdCutoff ((‖y‖ - (1 - μ / 2)) / (μ / 2))) q :=
      contDiffAt_const.sub ((contDiff_stdCutoff.contDiffAt).comp q
        ((hnorm_cd.sub contDiffAt_const).div_const (μ / 2)))
    have hn1_cd : ContDiffAt ℝ ∞ (fun y : Plane ↦ ‖y - primaryOne μ‖) q :=
      ((contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).sub contDiff_const).contDiffAt.norm
        ℝ (sub_ne_zero.mpr hq_ne1)
    have hn2_cd : ContDiffAt ℝ ∞ (fun y : Plane ↦ ‖y - primaryTwo μ‖) q :=
      ((contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)).sub contDiff_const).contDiffAt.norm
        ℝ (sub_ne_zero.mpr hq_ne2)
    have hpot_cd : ContDiffAt ℝ ∞ (threeBodyPotential μ) q := by
      have heq : threeBodyPotential μ =
          fun y : Plane ↦ (1 - μ) / ‖y - primaryOne μ‖ + μ / ‖y - primaryTwo μ‖ :=
        funext (threeBodyPotential_def μ)
      rw [heq]
      exact (contDiffAt_const.div hn1_cd (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne1))).add
        (contDiffAt_const.div hn2_cd (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq_ne2)))
    exact hcut_cd.mul hpot_cd

/-- Non-negativity of `regularizedThreeBodyPotential μ`. -/
theorem regularizedThreeBodyPotential_nonneg {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (q : Plane) :
    0 ≤ regularizedThreeBodyPotential μ q := by
  rw [regularizedThreeBodyPotential_def]
  split_ifs
  · exact le_rfl
  · have h1 : 0 ≤ 1 - stdCutoff ((‖q‖ - (1 - μ / 2)) / (μ / 2)) :=
      sub_nonneg.mpr (stdCutoff_le_one _)
    have h2 : 0 ≤ threeBodyPotential μ q := by
      rw [threeBodyPotential_def]
      exact add_nonneg (div_nonneg (by linarith) (norm_nonneg _))
        (div_nonneg hμ0.le (norm_nonneg _))
    exact mul_nonneg h1 h2

/-- Agreement of `regularizedThreeBodyPotential μ` with `threeBodyPotential μ` on `‖q‖ ≥ 1`. -/
theorem regularizedThreeBodyPotential_eqOn {μ : ℝ} (hμ0 : 0 < μ) {q : Plane} (hq : 1 ≤ ‖q‖) :
    regularizedThreeBodyPotential μ q = threeBodyPotential μ q := by
  rw [regularizedThreeBodyPotential_def]
  have hge1 : 1 ≤ (‖q‖ - (1 - μ / 2)) / (μ / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [ite_eq_right_iff.mpr fun hle ↦ (by linarith : False).elim,
    stdCutoff_eq_zero_of_one_le hge1, sub_zero, one_mul]

/-- Admissibility of `regularizedThreeBodyPotential μ` for `threeBodyRadius` and
`threeBodyDecayConst`. -/
theorem regularizedThreeBodyPotential_admissible {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (q₀ q₁ : Plane) :
    IsAdmissiblePotential (regularizedThreeBodyPotential μ)
      (threeBodyRadius μ q₀ q₁)
      (threeBodyDecayConst μ (threeBodyRadius μ q₀ q₁)) :=
  isAdmissiblePotential_of_eqOn_threeBodyPotential hμ0 hμ1
    (regularizedThreeBodyPotential_contDiff hμ0 hμ1)
    (regularizedThreeBodyPotential_nonneg hμ0 hμ1)
    (fun _ hq ↦ regularizedThreeBodyPotential_eqOn hμ0 hq) q₀ q₁

/-- Joint intended-domain non-vacuity check: for the symmetric three-body parameter `μ = 1 / 2`,
the smooth regularized potential `regularizedThreeBodyPotential (1 / 2)`, distinct endpoints
`q₀ = 0` and `q₁ = mkPlane 1 0`, and energy `c = 10`, all hypotheses of `thm_chords3BD` hold
simultaneously (`R₁ = 1`, `a = 2`), yielding a radially confined cotangent Reeb chord in
`T*B(1)`. -/
theorem thm_chords3BD_nonvacuous :
    let μ : ℝ := 1 / 2
    let V : Plane → ℝ := regularizedThreeBodyPotential μ
    let q₀ : Plane := 0
    let q₁ : Plane := mkPlane 1 0
    let c : ℝ := 10
    threeBodyRadius μ q₀ q₁ = 1 ∧
    threeBodyDecayConst μ (threeBodyRadius μ q₀ q₁) = 2 ∧
    HighEnergyCond (threeBodyDecayConst μ (threeBodyRadius μ q₀ q₁))
      (threeBodyRadius μ q₀ q₁) c ∧
    ∃ (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
      RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ∈ cotangentBall (threeBodyRadius μ q₀ q₁) := by
  have hR₁ : threeBodyRadius (1 / 2 : ℝ) 0 (mkPlane 1 0) = 1 := by
    rw [threeBodyRadius_def, norm_zero, norm_mkPlane_one_zero]
    norm_num
  have ha : threeBodyDecayConst (1 / 2 : ℝ) (threeBodyRadius (1 / 2 : ℝ) 0 (mkPlane 1 0)) = 2 := by
    rw [hR₁, threeBodyDecayConst_def]
    norm_num
  have hc : HighEnergyCond
      (threeBodyDecayConst (1 / 2 : ℝ) (threeBodyRadius (1 / 2 : ℝ) 0 (mkPlane 1 0)))
      (threeBodyRadius (1 / 2 : ℝ) 0 (mkPlane 1 0)) 10 := by
    rw [ha, hR₁, highEnergyCond_iff, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hr1_pow : ((32 * (2 : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 128 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hr1_pow]; norm_num)
    · have hr2_pow : ((2 * (2 : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hr2_lt : (2 * (2 : ℝ)) ^ ((1 : ℝ) / 3) < 2 :=
        lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hr2_pow]; norm_num)
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
  refine ⟨hR₁, ha, hc, thm_chords3BD (by norm_num) (by norm_num)
    (regularizedThreeBodyPotential_contDiff (by norm_num) (by norm_num))
    (regularizedThreeBodyPotential_nonneg (by norm_num) (by norm_num))
    (fun _ hq ↦ regularizedThreeBodyPotential_eqOn (by norm_num) hq) 0 (mkPlane 1 0) hc⟩

end Papers.arxiv_2512_13373

end
