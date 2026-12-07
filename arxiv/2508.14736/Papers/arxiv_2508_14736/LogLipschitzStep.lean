module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.AffineScaling

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2508_14736.AffineTranslation
import Papers.arxiv_2508_14736.HarmonicReplacement
import Papers.arxiv_2508_14736.HarmonicDecay
import Papers.arxiv_2508_14736.L2ToLInfty

/-!
# Flatness-to-Affine Approximation and Dyadic Iteration for Bounded Potentials

This module formalizes Lemma 3.1 (`\label{flatland log lip}`) and the dyadic affine approximation
iteration (`\eqref{control of coefs}`, lines 372–457) in Section 3 of *Borderline regularity in
singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean
axioms.

Given a local energy minimizer `u ∈ W^{1,2}(B_1(0))` of a bounded jointly measurable potential
`σ(x, t)` in the smallness regime `|σ(x, t)| ≤ δ`, we compare `u` with its harmonic replacement on
`B_1(0)`, apply the ball Poincaré inequality and first-order harmonic Taylor bounds to obtain a
universal single-step `L²` affine approximation, combine with the `L² → L^∞` bound to normalize in
`L²(B_1(0))`, and iterate across dyadic scales `r₀ ^ k`.

## Main declarations

* `Papers.«arxiv-2508.14736».setIntegral_value_rescaleW1p_restrictL_sq`: `L²` change-of-variables
  identity on balls for `rescaleW1p`.
* `Papers.«arxiv-2508.14736».ae_abs_sub_affine_of_rescaleW1p_restrictL`: transfers almost-everywhere
  pointwise affine error bounds from `rescaleW1p` on `B_s(0)` back to `B_{a s}(x₀)`.
* `Papers.«arxiv-2508.14736».exists_affine_approx_of_ae_abs_le_one`: universal `L^∞`-normalized
  single-step affine approximation in `L²(B_r(0))`.
* `Papers.«arxiv-2508.14736».exists_affine_approx_of_l2_le`: universal `L²`-normalized single-step
  affine approximation on `B_1(0)`.
* `Papers.«arxiv-2508.14736».exists_dyadic_affine_approx`: dyadic sequence of affine approximations
  `ℓ_k(x) = a_k + ⟪b_k, x⟫_ℝ` with geometric `L²`, `L^∞`, and coefficient-increment bounds.

## Source correspondence

Corresponds to Section 3 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Lemma 3.1 (`\label{flatland log lip}`, `lines 372–413`):
  `exists_affine_approx_of_ae_abs_le_one`.
* Proof of Proposition 3.2, dyadic affine iteration and `\eqref{control of coefs}`
  (`lines 425–457`): `exists_affine_approx_of_l2_le`, `exists_dyadic_affine_approx`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

/-! ### Change-of-variables and rescaling helpers on balls -/

section RescalingHelpers

variable {n : ℕ}

private theorem image_affineMap_ball_radius (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a ρ : ℝ}
    (ha : 0 < a) :
    (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • x) '' Metric.ball 0 ρ =
      Metric.ball x₀ (a * ρ) := by
  ext z
  simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left hx ha
  · intro hz
    refine ⟨a⁻¹ • (z - x₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
      exact (inv_mul_lt_iff₀ ha).2 hz
    · rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]

private theorem setIntegral_ball_affine_eq (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a ρ : ℝ}
    (ha : 0 < a) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∫ y in Metric.ball x₀ (a * ρ), g y) =
      a ^ (n + 1) * ∫ x in Metric.ball 0 ρ, g (x₀ + a • x) := by
  have himg := image_affineMap_ball_radius x₀ ha (ρ := ρ)
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (ε := ρ)).measurableSet
    (f := fun x ↦ x₀ + a • x)
    (f' := fun _ ↦ a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (fun x _ ↦ (hasFDerivAt_affineMap x₀ a x).hasFDerivWithinAt)
    (injective_affineMap x₀ ha).injOn g
  have hdet :
      |(a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).det| = a ^ (n + 1) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos ha (n + 1))]
  rw [← himg, hjac]
  simp only [hdet, smul_eq_mul, integral_const_mul]

private theorem ae_ball_comp_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a ρ : ℝ}
    (ha : 0 < a) {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ (a * ρ)), P y) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 ρ), P (x₀ + a • x) := by
  have hmap : MapsTo (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • x)
      (Metric.ball 0 ρ) (Metric.ball x₀ (a * ρ)) := by
    intro x hx; rw [← image_affineMap_ball_radius x₀ ha]; exact ⟨x, hx, rfl⟩
  exact ae_comp_of_map_absolutelyContinuous
    ((differentiableOn_affineMap x₀ a _).continuousOn.aemeasurable measurableSet_ball)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume Metric.isOpen_ball
        (differentiableOn_affineMap x₀ a _) (injective_affineMap x₀ ha).injOn hmap
        (pow_pos ha (n + 1))
        (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))])))
    hP

private theorem ae_ball_of_comp_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a ρ : ℝ}
    (ha : 0 < a) {Q : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hQ : ∀ᵐ x ∂volume.restrict (Metric.ball 0 ρ), Q x) :
    ∀ᵐ y ∂volume.restrict (Metric.ball x₀ (a * ρ)), Q (a⁻¹ • (y - x₀)) := by
  have hmap : MapsTo (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (Metric.ball x₀ (a * ρ)) (Metric.ball 0 ρ) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only
    have heq : (-a⁻¹ • x₀) + a⁻¹ • y = a⁻¹ • (y - x₀) := by rw [smul_sub, neg_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    exact (inv_mul_lt_iff₀ ha).2 hy
  have hcomp := ae_comp_of_map_absolutelyContinuous
    ((differentiableOn_affineMap (-a⁻¹ • x₀) a⁻¹ _).continuousOn.aemeasurable measurableSet_ball)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume Metric.isOpen_ball
        (differentiableOn_affineMap (-a⁻¹ • x₀) a⁻¹ _)
        (injective_affineMap (-a⁻¹ • x₀) (inv_pos.2 ha)).injOn hmap
        (pow_pos (inv_pos.2 ha) (n + 1))
        (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos (inv_pos.2 ha) (n + 1))])))
    hQ
  filter_upwards [hcomp] with y hy
  have heq : (-a⁻¹ • x₀) + a⁻¹ • y = a⁻¹ • (y - x₀) := by rw [smul_sub, neg_smul]; abel
  rwa [heq] at hy

private theorem setAverage_ball_zero_le_of_setIntegral_le {ρ M : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hint : ∫ x in Metric.ball 0 ρ, f x ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * ρ ^ (n + 1) * M) :
    ⨍ x in Metric.ball 0 ρ, f x ≤ M := by
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) =
      ρ ^ (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos 0 hρ,
      finrank_euclideanSpace_fin]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) := by
    rw [hvol]; positivity
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos, hvol]
  linarith

private theorem value_pullback_eq_mul_rescaleW1p_ae
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs1 : s ≤ 1)
    (hball : ballOpen x₀ a ≤ Omega) (u : W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 s),
      W1p.value u (x₀ + a • x) =
        b * W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) x := by
  have hres : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ (a * 1)),
      W1p.value (W1p.restrictL hball u) y = W1p.value u y := by
    rw [mul_one]; exact W1p.value_restrictL_ae hball u
  have hpull := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hs1)
    (ae_ball_comp_affineMap x₀ ha hres)
  have hsc := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hs1)
    (value_rescaleW1p_ae x₀ ha hb (W1p.restrictL hball u))
  filter_upwards [hpull, hsc] with x hx1 hx2
  rw [hx2, hx1, mul_div_cancel₀ _ hb.ne']

private theorem setIntegral_sub_affine_rescaleW1p_restrictL_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs1 : s ≤ 1)
    (hball : ballOpen x₀ a ≤ Omega) (u : W1p volume Omega 2)
    (α : ℝ) (β : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ y in Metric.ball x₀ (a * s),
        (W1p.value u y - (b * α + ⟪(b / a) • β, y - x₀⟫_ℝ)) ^ 2 =
      a ^ (n + 1) * b ^ 2 *
        ∫ x in Metric.ball 0 s,
          (W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) x - (α + ⟪β, x⟫_ℝ)) ^ 2 := by
  rw [setIntegral_ball_affine_eq x₀ ha, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [value_pullback_eq_mul_rescaleW1p_ae x₀ ha hb hs1 hball u] with x hx
  have hinner : ⟪(b / a) • β, x₀ + a • x - x₀⟫_ℝ = b * ⟪β, x⟫_ℝ := by
    have ha0 : a ≠ 0 := ha.ne'
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [hx, hinner]
  ring

/-- `L²` change-of-variables identity on balls for `rescaleW1p` applied to a restriction. -/
theorem setIntegral_value_rescaleW1p_restrictL_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ballOpen x₀ a ≤ Omega) (u : W1p volume Omega 2) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) x ^ 2 =
      (a ^ (n + 1) * b ^ 2)⁻¹ * ∫ y in Metric.ball x₀ a, W1p.value u y ^ 2 := by
  have h := setIntegral_sub_affine_rescaleW1p_restrictL_sq x₀ ha hb le_rfl hball u 0 0
  simp only [mul_one, mul_zero, smul_zero, inner_zero_left, add_zero, sub_zero] at h
  rw [h, inv_mul_cancel_left₀ (mul_pos (pow_pos ha (n + 1)) (sq_pos_of_pos hb)).ne']

/-- Transfers an almost-everywhere affine approximation bound on `rescaleW1p` over `B_s(0)`
(`0 < s ≤ 1`) back to `u` over `B_{a * s}(x₀)`. -/
theorem ae_abs_sub_affine_of_rescaleW1p_restrictL
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b s L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs1 : s ≤ 1)
    (hball : ballOpen x₀ a ≤ Omega) (u : W1p volume Omega 2)
    (α : ℝ) (β : EuclideanSpace ℝ (Fin (n + 1)))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) s),
      |W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) x - (α + ⟪β, x⟫_ℝ)| ≤ L) :
    ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (a * s)),
      |W1p.value u z - (b * α + ⟪(b / a) • β, z - x₀⟫_ℝ)| ≤ b * L := by
  have hcomb : ∀ᵐ x ∂volume.restrict (Metric.ball 0 s),
      |W1p.value u (x₀ + a • x) - (b * α + b * ⟪β, x⟫_ℝ)| ≤ b * L := by
    filter_upwards [hae, value_pullback_eq_mul_rescaleW1p_ae x₀ ha hb hs1 hball u] with x hx hval
    have hid : W1p.value u (x₀ + a • x) - (b * α + b * ⟪β, x⟫_ℝ) =
        b * (W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) x - (α + ⟪β, x⟫_ℝ)) := by
      rw [hval]; ring
    rw [hid, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hx hb.le
  filter_upwards [ae_ball_of_comp_affineMap x₀ ha hcomb] with z hz
  have hcancel : x₀ + a • (a⁻¹ • (z - x₀)) = z := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
  have hinner : b * ⟪β, a⁻¹ • (z - x₀)⟫_ℝ = ⟪(b / a) • β, z - x₀⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_smul_left, div_eq_mul_inv, mul_assoc]
  rwa [hcancel, hinner] at hz

end RescalingHelpers

/-! ### Single-step `L^∞`-normalized affine approximation (Lemma 3.1) -/

section FlatlandLogLip

private theorem exists_affine_approx_of_ae_abs_le_one_eps (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r δ C_b : ℝ), 0 < r ∧ r ≤ 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧ 0 < C_b ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ 1) →
          ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))),
            |a| ≤ 1 ∧ ‖b‖ ≤ C_b ∧
            ∫ x in Metric.ball 0 r, (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
              ε * r ^ (n + 1 + 2) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 1
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  obtain ⟨C_b, hCb_pos, htaylor⟩ := exists_harmonic_taylor_first_order (n := n)
  obtain ⟨C_h, hCh_pos, hharm_sq⟩ := exists_harmonic_sub_affine_sq_le (n := n)
  let r : ℝ := min (1 / 4) (ε / (4 * C_h + 4 * ε))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
  have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr_le_half : r ≤ 1 / 2 := hr_le_quarter.trans (by norm_num)
  have hr_le_one : r ≤ 1 := hr_le_quarter.trans (by norm_num)
  have hCh_r2 : 2 * C_h * r ^ 2 ≤ ε / 2 := by
    have hr_sq_le : r ^ 2 ≤ r := by nlinarith [hr_pos, hr_le_one]
    calc 2 * C_h * r ^ 2 ≤ 2 * C_h * r := mul_le_mul_of_nonneg_left hr_sq_le (by positivity)
      _ ≤ 2 * C_h * (ε / (4 * C_h + 4 * ε)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (2 * C_h + 2 * ε) * (ε / (4 * C_h + 4 * ε)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by
          have : 4 * C_h + 4 * ε ≠ 0 := by positivity
          field_simp
          norm_num
  let δ : ℝ := min (1 / 2) (ε * r ^ (n + 1 + 2) / (64 * ω))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_term : 32 * ω * δ ≤ (ε / 2) * r ^ (n + 1 + 2) := by
    calc 32 * ω * δ ≤ 32 * ω * (ε * r ^ (n + 1 + 2) / (64 * ω)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (ε / 2) * r ^ (n + 1 + 2) := by
          have : ω ≠ 0 := hω.ne'
          field_simp
          norm_num
  refine ⟨r, δ, C_b, hr_pos, hr_le_quarter, hδ_pos, hδ_lt_one, hCb_pos, ?_⟩
  intro σ hσ_meas hσ_bdd u hu hubdd
  obtain ⟨h, hh⟩ := exists_isHarmonicReplacement_of_subset_ball (Omega := B₁) subset_rfl u
  obtain ⟨hRep, hhRep, hae_h⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hhRep_bdd : ∀ x ∈ Metric.ball 0 1, |hRep x| ≤ 1 :=
    hh.abs_le_const_of_harmonicOnNhd subset_rfl zero_le_one hubdd hhRep hae_h
  have hsub_hu : h - u ∈ w1p0Submodule volume B₁ 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume B₁ 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    rwa [neg_sub] at hneg
  have hB₁_fin : volume (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ :=
    volume_ballOpen_ne_top 0 1
  have hint_σu := integrableOn_potential_of_bound hσ_meas hσ_bdd hB₁_fin u
  have hint_σh := integrableOn_potential_of_bound hσ_meas hσ_bdd hB₁_fin h
  have hmin_int := (dirichletPotentialEnergy_le_iff_integral hint_σu hint_σh).1
    ((isEnergyMinimizer_iff _ _).1 hu.isEnergyMinimizer h hsub_hu)
  have hpyth := hh.setIntegral_norm_gradient_sub_sq_eq
  have hpot_diff :
      (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), σ x (W1p.value h x)) -
        (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), σ x (W1p.value u x)) ≤
      2 * δ * ω := by
    have _ : IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isFiniteMeasure_restrict.2 hB₁_fin
    rw [← integral_sub hint_σh hint_σu]
    calc ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            (σ x (W1p.value h x) - σ x (W1p.value u x))
        ≤ ∫ _x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))), (2 * δ : ℝ) := by
          refine integral_mono (hint_σh.sub hint_σu) (integrable_const _) fun x ↦ ?_
          linarith [(le_abs_self _).trans (hσ_bdd x (W1p.value h x)),
            (neg_le_abs _).trans (hσ_bdd x (W1p.value u x))]
      _ = 2 * δ * ω := by rw [setIntegral_const, smul_eq_mul, coe_ballOpen, mul_comm]
  have hgrad_diff :
      ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 ≤ 4 * ω * δ := by
    linarith
  have hpoinc : ∫ x in Metric.ball 0 1, (W1p.value u x - W1p.value h x) ^ 2 ≤ 16 * ω * δ := by
    have hp := setIntegral_value_sub_sq_le_of_sub_mem_w1p0 (x₀ := 0) (R := 1)
      hh.sub_mem_w1p0Submodule
    exact hp.trans ((mul_le_mul_of_nonneg_left hgrad_diff (by positivity)).trans_eq (by ring))
  have hint_uh : IntegrableOn (fun x ↦ (W1p.value u x - hRep x) ^ 2) (Metric.ball 0 1) volume := by
    have hsub_ae : (fun x ↦ (W1p.value (u - h) x) ^ 2) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun x ↦ (W1p.value u x - hRep x) ^ 2 := by
      filter_upwards [W1p.value_sub_ae u h, hae_h] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    exact (Lp.memLp (W1p.value (u - h))).integrable_sq.congr hsub_ae
  have huh_ball_r : ∫ x in Metric.ball 0 r, (W1p.value u x - hRep x) ^ 2 ≤ 16 * ω * δ := by
    calc ∫ x in Metric.ball 0 r, (W1p.value u x - hRep x) ^ 2
        ≤ ∫ x in Metric.ball 0 1, (W1p.value u x - hRep x) ^ 2 :=
          setIntegral_mono_set hint_uh (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Metric.ball_subset_ball hr_le_one).eventuallySubset
      _ = ∫ x in Metric.ball 0 1, (W1p.value u x - W1p.value h x) ^ 2 := by
          refine integral_congr_ae ?_; filter_upwards [hae_h] with x hx; rw [hx]
      _ ≤ 16 * ω * δ := hpoinc
  let a : ℝ := hRep 0
  let b : EuclideanSpace ℝ (Fin (n + 1)) := ∇ hRep 0
  have ha_le : |a| ≤ 1 := hhRep_bdd 0 (Metric.mem_ball_self one_pos)
  have hb_le : ‖b‖ ≤ C_b := by
    simpa only [mul_one] using (htaylor hhRep zero_le_one hhRep_bdd).1
  have hharm_r : ∫ x in Metric.ball 0 r, (hRep x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
      C_h * r ^ (n + 1 + 4) := by
    simpa only [one_pow, mul_one] using hharm_sq hhRep zero_le_one hhRep_bdd hr_pos hr_le_half
  have hint_uh_r : IntegrableOn (fun x ↦ (W1p.value u x - hRep x) ^ 2) (Metric.ball 0 r) volume :=
    hint_uh.mono_set (Metric.ball_subset_ball hr_le_one)
  have hint_harm_r : IntegrableOn (fun x ↦ (hRep x - (a + ⟪b, x⟫_ℝ)) ^ 2)
      (Metric.ball 0 r) volume := by
    have hsub_cb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (by linarith)
    have hcont : ContinuousOn (fun x ↦ (hRep x - (a + ⟪b, x⟫_ℝ)) ^ 2) (Metric.closedBall 0 r) :=
      (((hhRep.continuousOn.mono hsub_cb).sub
        (continuousOn_const.add (continuous_const.inner continuous_id).continuousOn)).pow 2)
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hint_uℓ_r : IntegrableOn (fun x ↦ (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2)
      (Metric.ball 0 r) volume := by
    let uℓ := u - affineW1p B₁ (isBounded_ballOpen 0 1) a b
    have hcongr : (fun x ↦ (W1p.value uℓ x) ^ 2) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun x ↦ (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 := by
      filter_upwards [W1p.value_sub_ae u (affineW1p B₁ (isBounded_ballOpen 0 1) a b),
        value_affineW1p_ae B₁ (isBounded_ballOpen 0 1) a b] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    exact IntegrableOn.mono_set ((Lp.memLp (W1p.value uℓ)).integrable_sq.congr hcongr)
      (Metric.ball_subset_ball hr_le_one)
  have hcomb_int : ∫ x in Metric.ball 0 r, (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
      32 * ω * δ + 2 * C_h * r ^ (n + 1 + 4) := by
    have hle_sum : ∫ x in Metric.ball 0 r, (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
        ∫ x in Metric.ball 0 r,
          (2 * (W1p.value u x - hRep x) ^ 2 + 2 * (hRep x - (a + ⟪b, x⟫_ℝ)) ^ 2) := by
      refine integral_mono hint_uℓ_r ((hint_uh_r.const_mul 2).add (hint_harm_r.const_mul 2))
        fun x ↦ ?_
      nlinarith [sq_nonneg ((W1p.value u x - hRep x) - (hRep x - (a + ⟪b, x⟫_ℝ)))]
    rw [integral_add (hint_uh_r.const_mul 2) (hint_harm_r.const_mul 2),
      integral_const_mul, integral_const_mul] at hle_sum
    linarith
  have hCh_term : 2 * C_h * r ^ (n + 1 + 4) ≤ (ε / 2) * r ^ (n + 1 + 2) := by
    have hpow : r ^ (n + 1 + 4) = r ^ 2 * r ^ (n + 1 + 2) := by
      rw [show n + 1 + 4 = 2 + (n + 1 + 2) by omega, pow_add]
    rw [hpow]
    calc 2 * C_h * (r ^ 2 * r ^ (n + 1 + 2)) = (2 * C_h * r ^ 2) * r ^ (n + 1 + 2) := by ring
      _ ≤ (ε / 2) * r ^ (n + 1 + 2) :=
          mul_le_mul_of_nonneg_right hCh_r2 (pow_nonneg hr_pos.le _)
  exact ⟨a, b, ha_le, hb_le, by linarith⟩

/-- **Universal `L^∞`-normalized single-step affine approximation on `B_1(0)`.**
There exist universal parameters `r ∈ (0, 1 / 4]`, `δ ∈ (0, 1)`, and `C_b > 0` depending only on
`n` such that for any jointly measurable potential `|σ(x, t)| ≤ δ` and any local energy minimizer
`u ∈ W^{1,2}(B_1(0))` with `|u| ≤ 1` almost everywhere on `B_1(0)`, there exist `a ∈ ℝ` and
`b ∈ ℝ^{n + 1}` with `|a| ≤ 1`, `‖b‖ ≤ C_b`, and
`∫_{B_r(0)} (u(x) - (a + ⟪b, x⟫))² dx ≤ r ^ (n + 1 + 2)`. -/
theorem exists_affine_approx_of_ae_abs_le_one (n : ℕ) :
    ∃ (r δ C_b : ℝ), 0 < r ∧ r ≤ 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧ 0 < C_b ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
            |W1p.value u x| ≤ 1) →
          ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))),
            |a| ≤ 1 ∧ ‖b‖ ≤ C_b ∧
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
              (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤ r ^ (n + 1 + 2) := by
  obtain ⟨r, δ, C_b, hr0, hr4, hδ0, hδ1, hCb, hstep⟩ :=
    exists_affine_approx_of_ae_abs_le_one_eps n one_pos
  refine ⟨r, δ, C_b, hr0, hr4, hδ0, hδ1, hCb, fun {_} hσ_meas hσ_bdd {_} hu hubdd ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hint⟩ := hstep hσ_meas hσ_bdd hu hubdd
  exact ⟨a, b, ha, hb, by simpa only [one_mul] using hint⟩

end FlatlandLogLip

/-! ### `L²`-normalized single-step affine approximation and dyadic iteration -/

section DyadicIteration

/-- **Universal `L²`-normalized single-step affine approximation on `B_1(0)`.**
Combining the interior `L² → L^∞` estimate on `B_1 → B_{1/2}` with rescaling `B_{1/2} → B_1` and
the `L^∞` flatness lemma yields universal parameters `r₀ ∈ (0, 1 / 8]`, `δ₀ ∈ (0, 1)`, and
`C_a, C_b > 0` depending only on `n` such that `∫_{B_1} u² ≤ |B_1|` and `|σ| ≤ δ₀` imply
`∫_{B_{r₀}} (u - (a + ⟪b, ·⟫))² ≤ |B_1| * r₀ ^ (n + 1 + 2)` (equivalently `⨍ ≤ r₀²`). -/
theorem exists_affine_approx_of_l2_le (n : ℕ) :
    ∃ (r₀ δ₀ C_a C_b : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < C_a ∧ 0 < C_b ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ₀) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            W1p.value u x ^ 2 ≤
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))),
            |a| ≤ C_a ∧ ‖b‖ ≤ C_b ∧
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀,
              (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
                  r₀ ^ (n + 1 + 2) ∧
            ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀,
              (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤ r₀ ^ 2 := by
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  obtain ⟨C_inf, hCinf_pos, hl2inf⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  let K : ℝ := max 1 (C_inf * (√ω + 1))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hε_pos : 0 < ω / (4 * K ^ 2) := by positivity
  obtain ⟨r₁, δ₀, C_b₁, hr₁_pos, hr₁_le, hδ₀_pos, hδ₀_lt, hCb₁_pos, hflat⟩ :=
    exists_affine_approx_of_ae_abs_le_one_eps n hε_pos
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_le : r₀ ≤ 1 / 8 := by dsimp [r₀]; linarith
  refine ⟨r₀, δ₀, K, 2 * K * C_b₁, hr₀_pos, hr₀_le, hδ₀_pos, hδ₀_lt, hK_pos, by positivity, ?_⟩
  intro σ hσ_meas hσ_bdd u hu hul2
  have hubdd_half : ∀ᵐ x ∂volume.restrict (Metric.ball 0 (1 / 2)), |W1p.value u x| ≤ K := by
    have hae := hl2inf hσ_meas hσ_bdd hδ₀_pos.le hu
    have hbound : C_inf * (√(∫ y in Metric.ball 0 1, W1p.value u y ^ 2) + √δ₀) ≤ K :=
      (mul_le_mul_of_nonneg_left
        (add_le_add (Real.sqrt_le_sqrt hul2) ((Real.sqrt_le_one).2 hδ₀_lt.le))
        hCinf_pos.le).trans (le_max_right _ _)
    filter_upwards [hae] with x hx
    exact hx.trans hbound
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sub : ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ≤ ballOpen 0 1 :=
    ballOpen_mono (by norm_num)
  let w := rescaleW1p 0 hhalf_pos hK_pos (W1p.restrictL hhalf_sub u)
  let σ_w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun x t ↦ ((1 / 2 : ℝ) / K) ^ 2 * σ (0 + (1 / 2 : ℝ) • x) (K * t)
  have hw_min : IsLocalEnergyMinimizer σ_w w :=
    isLocalEnergyMinimizer_rescaleW1p_restrictL 0 hhalf_pos hK_pos hhalf_sub hu
  have hσw_meas : Measurable (Function.uncurry σ_w) :=
    measurable_const.mul (hσ_meas.comp
      ((measurable_const.add (measurable_fst.const_smul (1 / 2 : ℝ))).prodMk
        (measurable_snd.const_mul K)))
  have hσw_bdd : ∀ x t, |σ_w x t| ≤ δ₀ := fun x t ↦ by
    dsimp only [σ_w]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hfrac_le : ((1 / 2 : ℝ) / K) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hK_pos).2 (by linarith))
    exact (mul_le_of_le_one_left (abs_nonneg _) hfrac_le).trans (hσ_bdd _ _)
  have hw_bdd : ∀ᵐ y ∂volume.restrict (Metric.ball 0 1), |W1p.value w y| ≤ 1 := by
    have hpull := ae_ball_comp_affineMap 0 hhalf_pos (ρ := 1)
      (by simpa only [mul_one] using hubdd_half)
    filter_upwards [value_pullback_eq_mul_rescaleW1p_ae 0 hhalf_pos hK_pos le_rfl hhalf_sub u,
      hpull] with y hy1 hy2
    rw [hy1, abs_mul, abs_of_pos hK_pos] at hy2
    exact le_of_mul_le_mul_left (hy2.trans_eq (mul_one K).symm) hK_pos
  obtain ⟨a', b', ha'_le, hb'_le, hw_int⟩ := hflat hσw_meas hσw_bdd hw_min hw_bdd
  let a : ℝ := K * a'
  let b : EuclideanSpace ℝ (Fin (n + 1)) := (2 * K) • b'
  have ha_le : |a| ≤ K := by
    rw [abs_mul, abs_of_pos hK_pos]; exact mul_le_of_le_one_right hK_pos.le ha'_le
  have hb_le : ‖b‖ ≤ 2 * K * C_b₁ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hb'_le (by positivity)
  have hcov := setIntegral_sub_affine_rescaleW1p_restrictL_sq 0 hhalf_pos hK_pos
    (hr₁_le.trans (by norm_num)) hhalf_sub u a' b'
  have hb_eq : (K / (1 / 2 : ℝ)) • b' = b := by dsimp [b]; congr 1; ring
  have hr₀_eq : (1 / 2 : ℝ) * r₁ = r₀ := by dsimp [r₀]; ring
  simp only [hr₀_eq, hb_eq, sub_zero] at hcov
  have hint_r₀ : ∫ x in Metric.ball 0 r₀, (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
      ω * r₀ ^ (n + 1 + 2) := by
    rw [show a = K * a' from rfl, hcov]
    calc (1 / 2 : ℝ) ^ (n + 1) * K ^ 2 *
            ∫ x in Metric.ball 0 r₁, (W1p.value w x - (a' + ⟪b', x⟫_ℝ)) ^ 2
        ≤ (1 / 2 : ℝ) ^ (n + 1) * K ^ 2 * ((ω / (4 * K ^ 2)) * r₁ ^ (n + 1 + 2)) := by gcongr
      _ = ω * r₀ ^ (n + 1 + 2) := by
          have hr₁_two : r₁ = 2 * r₀ := by dsimp [r₀]; ring
          have h2pow : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
            rw [← mul_pow]; norm_num
          have hsplit : (1 / 2 : ℝ) ^ (n + 1) * K ^ 2 * ((ω / (4 * K ^ 2)) * r₁ ^ (n + 1 + 2)) =
              ((1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1)) *
                (K ^ 2 * (ω / (4 * K ^ 2)) * 4 * r₀ ^ (n + 1 + 2)) := by
            rw [hr₁_two, mul_pow, pow_add (2 : ℝ) (n + 1) 2]
            ring
          rw [hsplit, h2pow, one_mul]
          have : K ^ 2 ≠ 0 := (sq_pos_of_pos hK_pos).ne'
          field_simp
  have havg_r₀ : ⨍ x in Metric.ball 0 r₀, (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤ r₀ ^ 2 :=
    setAverage_ball_zero_le_of_setIntegral_le hr₀_pos
      (by simpa only [pow_add, mul_assoc] using hint_r₀)
  exact ⟨a, b, ha_le, hb_le, hint_r₀, havg_r₀⟩

private theorem exists_seq_of_step {E : Type*} [NormedAddCommGroup E]
    {Inv : ℕ → ℝ → E → Prop} {r₀ C_a C_b : ℝ} (hr₀ : 0 < r₀)
    (h0 : Inv 0 0 0)
    (hst : ∀ k a_k b_k, Inv k a_k b_k →
      ∃ p : ℝ × E, |p.1| ≤ C_a ∧ ‖p.2‖ ≤ C_b ∧ Inv (k + 1) (a_k + r₀ ^ k * p.1) (b_k + p.2)) :
    ∃ (a : ℕ → ℝ) (b : ℕ → E),
      a 0 = 0 ∧ b 0 = 0 ∧ (∀ k, Inv k (a k) (b k)) ∧
      (∀ k, |a (k + 1) - a k| ≤ C_a * r₀ ^ k) ∧ (∀ k, ‖b (k + 1) - b k‖ ≤ C_b) := by
  let St (k : ℕ) := { q : ℝ × E // Inv k q.1 q.2 }
  let seq : (k : ℕ) → St k := Nat.rec ⟨(0, 0), h0⟩ fun k s ↦
    let p := Classical.choose (hst k s.1.1 s.1.2 s.2)
    ⟨(s.1.1 + r₀ ^ k * p.1, s.1.2 + p.2),
      (Classical.choose_spec (hst k s.1.1 s.1.2 s.2)).2.2⟩
  refine ⟨fun k ↦ (seq k).1.1, fun k ↦ (seq k).1.2, rfl, rfl, fun k ↦ (seq k).2,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have hp := (Classical.choose_spec (hst k (seq k).1.1 (seq k).1.2 (seq k).2)).1
    have hd : (seq (k + 1)).1.1 - (seq k).1.1 =
        r₀ ^ k * (Classical.choose (hst k (seq k).1.1 (seq k).1.2 (seq k).2)).1 :=
      add_sub_cancel_left _ _
    rw [hd, abs_mul, abs_of_pos (pow_pos hr₀ k), mul_comm]
    exact mul_le_mul_of_nonneg_right hp (pow_nonneg hr₀.le k)
  · have hp := (Classical.choose_spec (hst k (seq k).1.1 (seq k).1.2 (seq k).2)).2.1
    have hd : (seq (k + 1)).1.2 - (seq k).1.2 =
        (Classical.choose (hst k (seq k).1.1 (seq k).1.2 (seq k).2)).2 :=
      add_sub_cancel_left _ _
    rwa [hd]

private theorem dyadic_scale_step {n : ℕ} {r₀ δ₀ C_a C_b C_inf : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1) (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    (hCinf_pos : 0 < C_inf)
    (hstep1 : ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
      Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ₀) →
      ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        IsLocalEnergyMinimizer σ u →
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u x ^ 2 ≤
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1))),
          |a| ≤ C_a ∧ ‖b‖ ≤ C_b ∧
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀,
            (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
                r₀ ^ (n + 1 + 2) ∧
          ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀,
            (W1p.value u x - (a + ⟪b, x⟫_ℝ)) ^ 2 ≤ r₀ ^ 2)
    (hl2inf : ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M : ℝ},
      Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
      ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        IsLocalEnergyMinimizer σ u →
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)),
          |W1p.value u x| ≤
            C_inf * (√(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              W1p.value u y ^ 2) + √M))
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ δ₀)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu : IsLocalEnergyMinimizer σ u)
    (k : ℕ) (a_k : ℝ) (b_k : EuclideanSpace ℝ (Fin (n + 1)))
    (hk_int : ∫ y in Metric.ball 0 (r₀ ^ k),
      (W1p.value u y - (a_k + ⟪b_k, y⟫_ℝ)) ^ 2 ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
          (r₀ ^ k) ^ (n + 1 + 2)) :
    let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (∀ᵐ z ∂volume.restrict (Metric.ball 0 ((1 / 2) * r₀ ^ k)),
      |W1p.value u z - (a_k + ⟪b_k, z⟫_ℝ)| ≤ C_inf * (√ω + 1) * r₀ ^ k) ∧
    ∃ p : ℝ × EuclideanSpace ℝ (Fin (n + 1)),
      |p.1| ≤ C_a ∧ ‖p.2‖ ≤ C_b ∧
      ∫ y in Metric.ball 0 (r₀ ^ (k + 1)),
        (W1p.value u y - ((a_k + r₀ ^ k * p.1) + ⟪b_k + p.2, y⟫_ℝ)) ^ 2 ≤
          ω * (r₀ ^ (k + 1)) ^ (n + 1 + 2) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 1
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hrk_pos : 0 < r₀ ^ k := pow_pos hr₀_pos k
  have hrk_le1 : r₀ ^ k ≤ 1 := pow_le_one₀ hr₀_pos.le hr₀_le1
  have hball_k : ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) (r₀ ^ k) ≤ B₁ :=
    ballOpen_mono hrk_le1
  obtain ⟨u_sh, hu_sh⟩ : ∃ w, w = u - affineW1p B₁ (isBounded_ballOpen 0 1) a_k b_k := ⟨_, rfl⟩
  obtain ⟨v_k, hv_k⟩ : ∃ v, v = rescaleW1p 0 hrk_pos hrk_pos (W1p.restrictL hball_k u_sh) :=
    ⟨_, rfl⟩
  have hv_eq : v_k = rescaleW1p 0 hrk_pos hrk_pos
      (W1p.restrictL hball_k u -
        affineW1p (ballOpen 0 (r₀ ^ k)) (isBounded_ballOpen 0 (r₀ ^ k)) a_k b_k) := by
    rw [hv_k, hu_sh, ContinuousLinearMap.map_sub, restrictL_affineW1p]
  let σ_k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun x t ↦ (r₀ ^ k / r₀ ^ k) ^ 2 *
      σ (0 + r₀ ^ k • x) (r₀ ^ k * t + (a_k + ⟪b_k, 0 + r₀ ^ k • x⟫_ℝ))
  have hvk_min : IsLocalEnergyMinimizer σ_k v_k := by
    rw [hv_eq]
    exact isLocalEnergyMinimizer_affineSubRescale_restrictL 0 hrk_pos hrk_pos hball_k
      hσ_meas hσ_bdd a_k b_k hu
  have hσk_meas : Measurable (Function.uncurry σ_k) := by
    have haff : Measurable (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ 0 + r₀ ^ k • q.1) :=
      measurable_const.add (measurable_fst.const_smul (r₀ ^ k))
    exact measurable_const.mul (hσ_meas.comp
      (haff.prodMk ((measurable_snd.const_mul (r₀ ^ k)).add
        (measurable_const.add ((innerSL ℝ b_k).continuous.measurable.comp haff)))))
  have hσk_bdd : ∀ x t, |σ_k x t| ≤ δ₀ := fun x t ↦ by
    dsimp only [σ_k]; rw [div_self hrk_pos.ne', one_pow, one_mul]; exact hσ_bdd _ _
  have hush_ae_B1 : W1p.value u_sh =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun y ↦ W1p.value u y - (a_k + ⟪b_k, y⟫_ℝ) := by
    rw [hu_sh]
    filter_upwards [W1p.value_sub_ae u (affineW1p B₁ (isBounded_ballOpen 0 1) a_k b_k),
      value_affineW1p_ae B₁ (isBounded_ballOpen 0 1) a_k b_k] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2]
  have hvk_l2 : ∫ x in Metric.ball 0 1, W1p.value v_k x ^ 2 ≤ ω := by
    rw [hv_k, setIntegral_value_rescaleW1p_restrictL_sq 0 hrk_pos hrk_pos hball_k u_sh]
    have hcongr_rk : ∫ y in Metric.ball 0 (r₀ ^ k), W1p.value u_sh y ^ 2 =
        ∫ y in Metric.ball 0 (r₀ ^ k), (W1p.value u y - (a_k + ⟪b_k, y⟫_ℝ)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hrk_le1)
        hush_ae_B1] with y hy
      rw [hy]
    rw [hcongr_rk, ← pow_add]
    calc ((r₀ ^ k) ^ (n + 1 + 2))⁻¹ *
          ∫ y in Metric.ball 0 (r₀ ^ k), (W1p.value u y - (a_k + ⟪b_k, y⟫_ℝ)) ^ 2
        ≤ ((r₀ ^ k) ^ (n + 1 + 2))⁻¹ * (ω * (r₀ ^ k) ^ (n + 1 + 2)) := by gcongr
      _ = ω := by rw [mul_comm ω, inv_mul_cancel_left₀ (pow_pos hrk_pos _).ne']
  have hvk_inf : ∀ᵐ x ∂volume.restrict (Metric.ball 0 (1 / 2)),
      |W1p.value v_k x - (0 + ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))), x⟫_ℝ)| ≤
        C_inf * (√ω + 1) := by
    have hae := hl2inf hσk_meas hσk_bdd hδ₀_pos.le hvk_min
    have hbound : C_inf * (√(∫ y in Metric.ball 0 1, W1p.value v_k y ^ 2) + √δ₀) ≤
        C_inf * (√ω + 1) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (Real.sqrt_le_sqrt hvk_l2) ((Real.sqrt_le_one).2 hδ₀_lt.le)) hCinf_pos.le
    filter_upwards [hae] with x hx
    simpa only [inner_zero_left, add_zero, sub_zero] using hx.trans hbound
  have hu_inf : ∀ᵐ z ∂volume.restrict (Metric.ball 0 ((1 / 2) * r₀ ^ k)),
      |W1p.value u z - (a_k + ⟪b_k, z⟫_ℝ)| ≤ C_inf * (√ω + 1) * r₀ ^ k := by
    rw [hv_k] at hvk_inf
    have htrans := ae_abs_sub_affine_of_rescaleW1p_restrictL 0 hrk_pos hrk_pos (by norm_num)
      hball_k u_sh 0 0 hvk_inf
    rw [show r₀ ^ k * (1 / 2 : ℝ) = (1 / 2) * r₀ ^ k by ring] at htrans
    have hsub_half : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((1 / 2) * r₀ ^ k) ⊆
        Metric.ball 0 1 := Metric.ball_subset_ball (by nlinarith [hrk_pos, hrk_le1])
    filter_upwards [htrans, ae_restrict_of_ae_restrict_of_subset hsub_half hush_ae_B1]
      with z hz1 hz2
    rw [mul_zero, smul_zero, inner_zero_left, add_zero, sub_zero, hz2] at hz1
    linarith
  obtain ⟨α, β, hα_le, hβ_le, hvk_r₀, -⟩ := hstep1 hσk_meas hσk_bdd hvk_min hvk_l2
  refine ⟨hu_inf, ⟨(α, β), hα_le, hβ_le, ?_⟩⟩
  have hcov := setIntegral_sub_affine_rescaleW1p_restrictL_sq 0 hrk_pos hrk_pos hr₀_le1
    hball_k u_sh α β
  have hrk_succ : r₀ ^ k * r₀ = r₀ ^ (k + 1) := (pow_succ r₀ k).symm
  have hβ_eq : (r₀ ^ k / r₀ ^ k) • β = β := by rw [div_self hrk_pos.ne', one_smul]
  have hpow_comb : (r₀ ^ k) ^ (n + 1) * (r₀ ^ k) ^ 2 = (r₀ ^ k) ^ (n + 1 + 2) :=
    (pow_add (r₀ ^ k) (n + 1) 2).symm
  rw [← hv_k, hrk_succ, hβ_eq, hpow_comb] at hcov
  have hcongr_next : ∫ y in Metric.ball 0 (r₀ ^ (k + 1)),
        (W1p.value u y - ((a_k + r₀ ^ k * α) + ⟪b_k + β, y⟫_ℝ)) ^ 2 =
      ∫ y in Metric.ball 0 (r₀ ^ (k + 1)),
        (W1p.value u_sh y - (r₀ ^ k * α + ⟪β, y - 0⟫_ℝ)) ^ 2 := by
    refine integral_congr_ae ?_
    have hsub_rk1 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r₀ ^ (k + 1)) ⊆
        Metric.ball 0 1 :=
      Metric.ball_subset_ball (pow_le_one₀ hr₀_pos.le hr₀_le1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_rk1 hush_ae_B1] with y hy
    rw [hy, sub_zero, inner_add_left]
    ring
  rw [hcongr_next, hcov]
  calc (r₀ ^ k) ^ (n + 1 + 2) *
          ∫ x in Metric.ball 0 r₀, (W1p.value v_k x - (α + ⟪β, x⟫_ℝ)) ^ 2
      ≤ (r₀ ^ k) ^ (n + 1 + 2) * (ω * r₀ ^ (n + 1 + 2)) := by gcongr
    _ = ω * (r₀ ^ (k + 1)) ^ (n + 1 + 2) := by
        have hpow : (r₀ ^ k) ^ (n + 1 + 2) * r₀ ^ (n + 1 + 2) =
            (r₀ ^ (k + 1)) ^ (n + 1 + 2) := by rw [← mul_pow, hrk_succ]
        rw [← mul_left_comm ω, hpow]

/-- **Dyadic affine approximation iteration on `B_1(0)`.**
There exist universal parameters `r₀ ∈ (0, 1 / 8]`, `δ₀ ∈ (0, 1)`, and `C_a, C_b, C₀ > 0`
depending only on `n` such that for any jointly measurable potential `|σ(x, t)| ≤ δ₀` and any local
energy minimizer `u ∈ W^{1,2}(B_1(0))` with `∫_{B_1(0)} u² ≤ |B_1(0)|`, there exist sequences
`a : ℕ → ℝ` and `b : ℕ → ℝ^{n + 1}` with `a 0 = 0` and `b 0 = 0` satisfying for every `k : ℕ`:
1. `∫_{B_{r₀^k}(0)} (u(x) - (a_k + ⟪b_k, x⟫))² dx ≤ |B_1(0)| * (r₀^k)^(n + 1 + 2)`,
2. `⨍_{B_{r₀^k}(0)} (u(x) - (a_k + ⟪b_k, x⟫))² dx ≤ r₀^(2 k)`,
3. `|a_{k + 1} - a_k| ≤ C_a * r₀^k` and `‖b_{k + 1} - b_k‖ ≤ C_b`,
4. `|u(x) - (a_k + ⟪b_k, x⟫)| ≤ C₀ * r₀^k` for almost every `x ∈ B_{(1/2) r₀^k}(0)`. -/
theorem exists_dyadic_affine_approx (n : ℕ) :
    ∃ (r₀ δ₀ C_a C_b C₀ : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < C_a ∧ 0 < C_b ∧ 0 < C₀ ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ δ₀) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            W1p.value u x ^ 2 ≤
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          ∃ (a : ℕ → ℝ) (b : ℕ → EuclideanSpace ℝ (Fin (n + 1))),
            a 0 = 0 ∧ b 0 = 0 ∧
            (∀ k : ℕ,
              ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r₀ ^ k),
                (W1p.value u x - (a k + ⟪b k, x⟫_ℝ)) ^ 2 ≤
                  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
                    (r₀ ^ k) ^ (n + 1 + 2)) ∧
            (∀ k : ℕ,
              ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r₀ ^ k),
                (W1p.value u x - (a k + ⟪b k, x⟫_ℝ)) ^ 2 ≤ r₀ ^ (2 * k)) ∧
            (∀ k : ℕ, |a (k + 1) - a k| ≤ C_a * r₀ ^ k) ∧
            (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C_b) ∧
            (∀ k : ℕ,
              ∀ᵐ x ∂volume.restrict
                (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((1 / 2) * r₀ ^ k)),
                |W1p.value u x - (a k + ⟪b k, x⟫_ℝ)| ≤ C₀ * r₀ ^ k) := by
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  obtain ⟨r₀, δ₀, C_a, C_b, hr₀_pos, hr₀_le, hδ₀_pos, hδ₀_lt, hCa_pos, hCb_pos, hstep1⟩ :=
    exists_affine_approx_of_l2_le n
  obtain ⟨C_inf, hCinf_pos, hl2inf⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  have hr₀_le1 : r₀ ≤ 1 := hr₀_le.trans (by norm_num)
  refine ⟨r₀, δ₀, C_a, C_b, C_inf * (√ω + 1), hr₀_pos, hr₀_le, hδ₀_pos, hδ₀_lt,
    hCa_pos, hCb_pos, by positivity, ?_⟩
  intro σ hσ_meas hσ_bdd u hu hul2
  have hstep := dyadic_scale_step hr₀_pos hr₀_le1 hδ₀_pos hδ₀_lt hCinf_pos hstep1 hl2inf
    hσ_meas hσ_bdd hu
  obtain ⟨a, b, ha0, hb0, hinv, ha_step, hb_step⟩ := exists_seq_of_step hr₀_pos
    (Inv := fun k a_k b_k ↦ ∫ y in Metric.ball 0 (r₀ ^ k),
      (W1p.value u y - (a_k + ⟪b_k, y⟫_ℝ)) ^ 2 ≤ ω * (r₀ ^ k) ^ (n + 1 + 2))
    (by simpa using hul2) (fun k a_k b_k hk ↦ (hstep k a_k b_k hk).2)
  refine ⟨a, b, ha0, hb0, hinv, fun k ↦ ?_, ha_step, hb_step,
    fun k ↦ (hstep k (a k) (b k) (hinv k)).1⟩
  have hpow : (r₀ ^ k) ^ (n + 1 + 2) = (r₀ ^ k) ^ (n + 1) * r₀ ^ (2 * k) := by
    rw [pow_add (r₀ ^ k) (n + 1) 2, ← pow_mul r₀ k 2, mul_comm k 2]
  exact setAverage_ball_zero_le_of_setIntegral_le (pow_pos hr₀_pos k)
    (by simpa only [hpow, mul_assoc] using hinv k)

end DyadicIteration

end Papers.arxiv_2508_14736
