module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09471.MinimalImmersion
public import PaperLib.Geometry.Hyperbolic.BeltramiKleinKilling

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Infinitesimal Cayley–Klein Bound and Poisson Rigidity for Minimal Disks

This file formalizes the core analytic ingredient of the Forstnerič–Kalaj Schwarz–Pick lemma
(Theorem `th:distance-decreasing` of David Kalaj, `arXiv:2509.09471v4`): the `L^2` Poisson-kernel
identity and infinitesimal Cayley–Klein estimate at the origin (`infinitesimal_ck_at_zero`),
together with its affine-disk rigidity characterization (`IsAffineDiskMap`).

## Main declarations

- `IsAffineDiskMap`: parametrization of `ball 0 1` onto a planar slice `A ∩ B^n` via a Poincaré
  isometry `β : 𝔻 → 𝔻`.
- `infinitesimal_ck_at_zero`: for any conformal minimal immersion `F : 𝔻 → B^n` and `‖v‖ = 1`,
  `TauCeti.kleinBallMetric (F 0) (fderiv ℝ F 0 v) (fderiv ℝ F 0 v) ≤ 1`, with equality forcing
  `IsAffineDiskMap F`.
-/

public section

namespace Papers.arxiv_2509_09471

open Complex Metric Set InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate Topology

/-! ### Affine Disk Predicate -/

/-- Predicate asserting that `F : ℂ → EuclideanSpace ℝ (Fin n)` maps `ball 0 1` onto a totally
geodesic affine disk through a Poincaré isometry `β : 𝔻 → 𝔻`. -/
def IsAffineDiskMap {n : ℕ} (F : ℂ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (e₁ e₂ p_perp : EuclideanSpace ℝ (Fin n)) (β : ℂ → ℂ),
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ ⟪p_perp, e₁⟫_ℝ = 0 ∧ ⟪p_perp, e₂⟫_ℝ = 0 ∧
    ‖p_perp‖ < 1 ∧ BijOn β (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (β z) (β w) = TauCeti.hyperbolicDist z w) ∧
    ∀ z ∈ ball (0 : ℂ) 1, F z = (Real.sqrt (1 - ‖p_perp‖ ^ 2) * (β z).re) • e₁ +
      (Real.sqrt (1 - ‖p_perp‖ ^ 2) * (β z).im) • e₂ + p_perp

/-- Defining characterization of `IsAffineDiskMap`. -/
@[simp]
lemma isAffineDiskMap_iff {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} :
    IsAffineDiskMap F ↔
      ∃ (e₁ e₂ p_perp : EuclideanSpace ℝ (Fin n)) (β : ℂ → ℂ),
        ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ ⟪p_perp, e₁⟫_ℝ = 0 ∧ ⟪p_perp, e₂⟫_ℝ = 0 ∧
        ‖p_perp‖ < 1 ∧ BijOn β (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
          TauCeti.hyperbolicDist (β z) (β w) = TauCeti.hyperbolicDist z w) ∧
        ∀ z ∈ ball (0 : ℂ) 1, F z = (Real.sqrt (1 - ‖p_perp‖ ^ 2) * (β z).re) • e₁ +
          (Real.sqrt (1 - ‖p_perp‖ ^ 2) * (β z).im) • e₂ + p_perp := by
  rfl

/-! ### Private Algebraic, Sphere, and Circle-Average Helpers -/

private lemma norm_sq_ortho2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, he₁, he₂, h12]
  simp [sq_abs]

private lemma norm_sq_ortho3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ p : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (hp₁ : ⟪p, e₁⟫_ℝ = 0) (hp₂ : ⟪p, e₂⟫_ℝ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂ + p‖ ^ 2 = x ^ 2 + y ^ 2 + ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sq_ortho2 he₁ he₂ h12, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm p e₁, real_inner_comm p e₂, hp₁, hp₂]
  ring

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h
  linarith only [h, sq z.re, sq z.im]

private lemma real_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

private lemma one_sub_norm_sq_pos {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : x ∈ ball (0 : E) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith only [mem_ball_zero_iff.mp hx, norm_nonneg x]

private lemma sphere_conj_eq_inv {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : conj ζ = ζ⁻¹ := by
  have h1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, Complex.mul_conj', h1]; norm_num)

private lemma sphere_mul_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
  have h1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, h1, mul_one]
  exact hr1

private lemma continuousOn_inv_sphere : ContinuousOn (fun ζ : ℂ ↦ ζ⁻¹) (sphere (0 : ℂ) 1) :=
  continuousOn_inv₀.mono fun ζ hζ h0 ↦ by rw [h0] at hζ; simp at hζ

private lemma continuousOn_comp_mul_sphere {E : Type*} [TopologicalSpace E] {f : ℂ → E}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun ζ : ℂ ↦ f ((r : ℂ) * ζ)) (sphere (0 : ℂ) 1) :=
  hf.comp (continuous_const.mul continuous_id).continuousOn fun _ hζ ↦
    sphere_mul_mem_ball hr0 hr1 hζ

private lemma norm_one_add_mul_sq_sphere (c : ℝ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ‖1 + (c : ℂ) * ζ‖ ^ 2 = 1 + c ^ 2 + 2 * c * ζ.re := by
  have h1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [complex_re_sq_add_im_sq, h1, one_pow]
  rw [← complex_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
  nlinarith only [hsq]

private lemma circleAverage_mul_const {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) (f : ℂ → 𝕜) :
    Real.circleAverage (fun ζ : ℂ ↦ a * f ζ) 0 1 = a * Real.circleAverage f 0 1 := by
  simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := a) (f := f) (c := 0) (R := 1)

private lemma circleAverage_add_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1))
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ f ζ + g ζ) 0 1 =
      Real.circleAverage f 0 1 + Real.circleAverage g 0 1 :=
  Real.circleAverage_fun_add (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))

private lemma circleAverage_sub_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1))
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ f ζ - g ζ) 0 1 =
      Real.circleAverage f 0 1 - Real.circleAverage g 0 1 :=
  Real.circleAverage_fun_sub (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))

private lemma clm_circleAverage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ L (f ζ)) 0 1 = L (Real.circleAverage f 0 1) :=
  L.circleAverage_comp_comm (hf.circleIntegrable (by norm_num))

private lemma circleAverage_id_zero_one : Real.circleAverage (fun ζ : ℂ ↦ ζ) 0 1 = 0 :=
  (differentiableOn_id.diffContOnCl (s := ball (0 : ℂ) |(1 : ℝ)|)).circleAverage

private lemma harmonicAt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (e : E) : HarmonicAt (fun u ↦ f u • e) z := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  rw [show (fun u ↦ f u • e) = L ∘ f from funext fun u ↦ by simp [L]]
  exact hf.comp_CLM L

private lemma hyperbolicDist_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z w : ℂ) :
    TauCeti.hyperbolicDist (ζ * z) (ζ * w) = TauCeti.hyperbolicDist z w := by
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]; congr 1
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div]
  have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ]; norm_num
  rw [show ‖ζ * z - ζ * w‖ = ‖z - w‖ by rw [← mul_sub, norm_mul, hζ, one_mul],
    show conj (ζ * w) * (ζ * z) = conj w * z by
      rw [map_mul]
      calc (conj ζ * conj w) * (ζ * z) = (conj ζ * ζ) * (conj w * z) := by ring
        _ = conj w * z := by rw [hzz, one_mul]]

private lemma frame_params {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p e₁ e₂ p_perp : E} {a : ℝ} (hp : p ∈ ball (0 : E) 1)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hp₁ : ⟪p_perp, e₁⟫_ℝ = 0) (hp₂ : ⟪p_perp, e₂⟫_ℝ = 0)
    (ha : 0 ≤ a) (hp_eq : p = a • e₁ + p_perp) :
    ‖p‖ ^ 2 = a ^ 2 + ‖p_perp‖ ^ 2 ∧ 0 < 1 - ‖p‖ ^ 2 ∧ 0 < 1 - ‖p_perp‖ ^ 2 ∧
    0 < Real.sqrt (1 - ‖p_perp‖ ^ 2) ∧ Real.sqrt (1 - ‖p_perp‖ ^ 2) ^ 2 = 1 - ‖p_perp‖ ^ 2 ∧
    0 ≤ a / Real.sqrt (1 - ‖p_perp‖ ^ 2) ∧ a / Real.sqrt (1 - ‖p_perp‖ ^ 2) < 1 ∧
    Real.sqrt (1 - ‖p_perp‖ ^ 2) * (a / Real.sqrt (1 - ‖p_perp‖ ^ 2)) = a := by
  have hpsq : ‖p‖ ^ 2 = a ^ 2 + ‖p_perp‖ ^ 2 := by
    rw [hp_eq]; simpa using norm_sq_ortho3 he₁ he₂ he₁₂ hp₁ hp₂ a 0
  have h1p : 0 < 1 - ‖p‖ ^ 2 := one_sub_norm_sq_pos hp
  have h1b : 0 < 1 - ‖p_perp‖ ^ 2 := by nlinarith only [hpsq, h1p, sq_nonneg a]
  have hR_pos := Real.sqrt_pos.mpr h1b
  have hR_sq := Real.sq_sqrt h1b.le
  exact ⟨hpsq, h1p, h1b, hR_pos, hR_sq, div_nonneg ha hR_pos.le,
    (div_lt_one hR_pos).mpr (by nlinarith only [hpsq, h1p, hR_sq, ha, hR_pos]),
    mul_div_cancel₀ a hR_pos.ne'⟩

/-! ### Rotated Frame, L^2 Poisson Inequality, and Rigidity -/

private lemma exists_rotated_frame {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) :
    ∃ (ζ : ℂ) (e₁ e₂ p_perp : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      ‖ζ‖ = 1 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      ⟪p_perp, e₁⟫_ℝ = 0 ∧ ⟪p_perp, e₂⟫_ℝ = 0 ∧ 0 ≤ a ∧ F 0 = a • e₁ + p_perp ∧
      fderiv ℝ (F ∘ fun z : ℂ ↦ ζ * z) 0 1 = ‖fderiv ℝ F 0‖ • e₁ ∧
      fderiv ℝ (F ∘ fun z : ℂ ↦ ζ * z) 0 I = ‖fderiv ℝ F 0‖ • e₂ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set lam := ‖fderiv ℝ F 0‖
  have hlam : 0 < lam := hF.norm_fderiv_pos h0
  set u₁ := lam⁻¹ • fderiv ℝ F 0 1
  set u₂ := lam⁻¹ • fderiv ℝ F 0 I
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, hF.norm_fderiv_one h0,
      inv_mul_cancel₀ hlam.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, hF.norm_fderiv_I h0,
      inv_mul_cancel₀ hlam.ne']
  have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hF.inner_fderiv_one_I h0, mul_zero, mul_zero]
  set x₁ := ⟪F 0, u₁⟫_ℝ
  set x₂ := ⟪F 0, u₂⟫_ℝ
  set w : ℂ := (x₁ : ℂ) + (x₂ : ℂ) * I
  set a := ‖w‖
  let ζ : ℂ := if w = 0 then 1 else w / (a : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    by_cases hw : w = 0
    · simp [ζ, hw]
    have ha : 0 < a := norm_pos_iff.mpr hw
    simp only [ζ, hw, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact div_self ha.ne'
  have hζ_mul : ζ.re * x₁ + ζ.im * x₂ = a ∧ -ζ.im * x₁ + ζ.re * x₂ = 0 := by
    by_cases hw : w = 0
    · simp [ζ, hw, a, show x₁ = 0 by simpa [w] using congrArg Complex.re hw,
        show x₂ = 0 by simpa [w] using congrArg Complex.im hw]
    have ha : 0 < a := norm_pos_iff.mpr hw
    have hsq : x₁ ^ 2 + x₂ ^ 2 = a ^ 2 := by simpa [w] using complex_re_sq_add_im_sq w
    simp only [ζ, hw, ↓reduceIte, w, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    exact ⟨by field_simp [ha.ne']; linarith only [hsq], by ring⟩
  set e₁ := ζ.re • u₁ + ζ.im • u₂
  set e₂ := (-ζ.im) • u₁ + ζ.re • u₂
  have hζsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [complex_re_sq_add_im_sq, hζ, one_pow]
  have he₁ : ‖e₁‖ = 1 := by
    nlinarith only [show ‖e₁‖ ^ 2 = 1 by rw [norm_sq_ortho2 hu₁ hu₂ hu₁₂, hζsq], norm_nonneg e₁]
  have he₂ : ‖e₂‖ = 1 := by
    nlinarith only [show ‖e₂‖ ^ 2 = 1 by rw [norm_sq_ortho2 hu₁ hu₂ hu₁₂, neg_sq, add_comm, hζsq],
      norm_nonneg e₂]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    have hu₂₁ : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, hu₁₂]
    simp only [e₁, e₂, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    ring
  have hfd_decomp : ∀ v : ℂ, fderiv ℝ F 0 v = lam • (v.re • u₁ + v.im • u₂) := fun v ↦ by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
    simp [u₁, u₂, smul_add, smul_smul, mul_left_comm lam _ lam⁻¹, mul_inv_cancel₀ hlam.ne']
  refine ⟨ζ, e₁, e₂, F 0 - a • e₁, a, hζ, he₁, he₂, he₁₂, ?_, ?_, norm_nonneg w, by abel,
    by rw [hF.fderiv_comp_rotation ζ 1, mul_one, hfd_decomp ζ],
    by rw [hF.fderiv_comp_rotation ζ I, hfd_decomp (ζ * I)]; simp [e₂]⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]
    simp only [e₁, inner_add_right, real_inner_smul_right]
    linarith only [hζ_mul.1]
  · rw [inner_sub_left, real_inner_smul_left, he₁₂]
    simp only [e₂, inner_add_right, real_inner_smul_right]
    linarith only [hζ_mul.2]

private lemma circleAverage_weight (c : ℝ) :
    Real.circleAverage (fun ζ : ℂ ↦ ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 = 1 + c ^ 2 := by
  rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ (1 + c ^ 2) + (2 * c) * Complex.reCLM ζ)
      fun ζ hζ ↦ by rw [abs_one] at hζ; exact norm_one_add_mul_sq_sphere c hζ,
    circleAverage_add_cont]
  · rw [Real.circleAverage_const, circleAverage_mul_const, clm_circleAverage Complex.reCLM,
      circleAverage_id_zero_one]
    · simp
    · exact continuousOn_id
  · exact continuousOn_const
  · exact continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn continuousOn_id)

private lemma miracle_l2_inequality {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {e₁ e₂ p_perp : EuclideanSpace ℝ (Fin n)} {a lam : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hp₁ : ⟪p_perp, e₁⟫_ℝ = 0) (hp₂ : ⟪p_perp, e₂⟫_ℝ = 0)
    (ha : 0 ≤ a) (hF0 : F 0 = a • e₁ + p_perp)
    (hfd1 : fderiv ℝ F 0 1 = lam • e₁) (hfdI : fderiv ℝ F 0 I = lam • e₂)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let R := Real.sqrt (1 - ‖p_perp‖ ^ 2)
    let c := a / R
    let E : ℂ → ℂ := fun ζ ↦ (R : ℂ) * (ζ + (c : ℂ)) / (1 + (c : ℂ) * ζ)
    let G₀ : ℂ → EuclideanSpace ℝ (Fin n) := fun ζ ↦ (E ζ).re • e₁ + (E ζ).im • e₂ + p_perp
    Real.circleAverage (fun ζ : ℂ ↦ ‖F ((r : ℂ) * ζ) - G₀ ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 ≤
      2 * ((1 - ‖F 0‖ ^ 2) - r * lam * R) := by
  intro R c E G₀
  obtain ⟨hF0_sq, -, -, (hR_pos : 0 < R), (hR_sq : R ^ 2 = 1 - ‖p_perp‖ ^ 2), (hc_nn : 0 ≤ c),
    (hc_lt : c < 1), (hRc : R * c = a)⟩ :=
    frame_params (hmaps (by simp)) he₁ he₂ he₁₂ hp₁ hp₂ ha hF0
  have hden_ne : ∀ ζ ∈ sphere (0 : ℂ) 1, (1 : ℂ) + (c : ℂ) * ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 : ‖(c : ℂ) * ζ‖ = c := by
      simp [abs_of_nonneg hc_nn, show ‖ζ‖ = 1 by simpa [mem_sphere_zero_iff_norm] using hζ]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1
    linarith only [h1, hc_lt]
  have hG₀_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖G₀ ζ‖ ^ 2 = 1 := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hzz : conj ζ * ζ = 1 := by rw [mul_comm, Complex.mul_conj', hζ1]; norm_num
    have hmul : ‖ζ + (c : ℂ)‖ = ‖(1 : ℂ) + (c : ℂ) * ζ‖ := by
      calc ‖ζ + (c : ℂ)‖ = ‖conj (ζ + (c : ℂ))‖ := (Complex.norm_conj _).symm
        _ = ‖conj ζ * (1 + (c : ℂ) * ζ)‖ := by simp [mul_add, mul_left_comm (conj ζ), hzz]
        _ = ‖(1 : ℂ) + (c : ℂ) * ζ‖ := by rw [norm_mul, Complex.norm_conj, hζ1, one_mul]
    rw [norm_sq_ortho3 he₁ he₂ he₁₂ hp₁ hp₂, complex_re_sq_add_im_sq, show ‖E ζ‖ = R by
      simp only [E, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        hmul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hden_ne ζ hζ))], hR_sq]
    ring
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hp₁' : ⟪e₁, p_perp⟫_ℝ = 0 := by rw [real_inner_comm, hp₁]
  have hp₂' : ⟪e₂, p_perp⟫_ℝ = 0 := by rw [real_inner_comm, hp₂]
  have hm₁ := hF.circleAverage_inner_moments e₁ hr0 hr1
  have hm₂ := hF.circleAverage_inner_moments e₂ hr0 hr1
  have hm₃ := hF.circleAverage_inner_moments p_perp hr0 hr1
  simp only [hF0, hfd1, hfdI, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    he₁, he₂, he₁₂, he₂₁, hp₁, hp₂, hp₁', hp₂', one_pow, mul_one, mul_zero, add_zero, zero_add,
    Complex.ofReal_zero, sub_zero, zero_sub] at hm₁ hm₂ hm₃
  have hFr_c := continuousOn_comp_mul_sphere hF.continuousOn hr0 hr1
  have hEc : ContinuousOn E (sphere (0 : ℂ) 1) :=
    (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hden_ne
  have hG₀c : ContinuousOn G₀ (sphere (0 : ℂ) 1) :=
    (((Complex.continuous_re.comp_continuousOn hEc).smul continuousOn_const).add
      ((Complex.continuous_im.comp_continuousOn hEc).smul continuousOn_const)).add
      continuousOn_const
  have hwc : ContinuousOn (fun ζ : ℂ ↦ ‖1 + (c : ℂ) * ζ‖ ^ 2) (sphere (0 : ℂ) 1) :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).norm).pow 2
  have hmono : Real.circleAverage
      (fun ζ : ℂ ↦ ‖F ((r : ℂ) * ζ) - G₀ ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun ζ : ℂ ↦ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2 -
        2 * (⟪F ((r : ℂ) * ζ), G₀ ζ⟫_ℝ * ‖1 + (c : ℂ) * ζ‖ ^ 2)) 0 1 := by
    refine Real.circleAverage_mono
      (((((hFr_c.sub hG₀c).norm).pow 2).mul hwc).circleIntegrable (by norm_num))
      (((continuousOn_const.mul hwc).sub
        (continuousOn_const.mul ((hFr_c.inner hG₀c).mul hwc))).circleIntegrable (by norm_num))
      fun ζ hζ ↦ ?_
    rw [abs_one] at hζ
    nlinarith only [show ‖F ((r : ℂ) * ζ) - G₀ ζ‖ ^ 2 ≤ 2 - 2 * ⟪F ((r : ℂ) * ζ), G₀ ζ⟫_ℝ by
      rw [norm_sub_sq_real, hG₀_norm ζ hζ]
      nlinarith only [mem_ball_zero_iff.mp (hmaps (sphere_mul_mem_ball hr0 hr1 hζ)),
        norm_nonneg (F ((r : ℂ) * ζ))], sq_nonneg ‖(1 : ℂ) + (c : ℂ) * ζ‖]
  set g : ℂ → ℂ := fun ζ ↦ (⟪F ((r : ℂ) * ζ), e₁⟫_ℝ : ℂ) + I * (⟪F ((r : ℂ) * ζ), e₂⟫_ℝ : ℂ)
  have hu1c : ContinuousOn (fun ζ ↦ (⟪F ((r : ℂ) * ζ), e₁⟫_ℝ : ℂ)) (sphere (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hFr_c.inner continuousOn_const)
  have hu2c : ContinuousOn (fun ζ ↦ (⟪F ((r : ℂ) * ζ), e₂⟫_ℝ : ℂ)) (sphere (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hFr_c.inner continuousOn_const)
  have hgc : ContinuousOn g (sphere (0 : ℂ) 1) := hu1c.add (continuousOn_const.mul hu2c)
  have havg_g : Real.circleAverage (fun ζ : ℂ ↦
      ((E ζ).re * ⟪F ((r : ℂ) * ζ), e₁⟫_ℝ + (E ζ).im * ⟪F ((r : ℂ) * ζ), e₂⟫_ℝ) *
        ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 = r * lam * R + 2 * a ^ 2 := by
    have hg0 : Real.circleAverage g 0 1 = (a : ℂ) := by
      rw [show g = fun ζ ↦ Complex.ofRealCLM ⟪F ((r : ℂ) * ζ), e₁⟫_ℝ +
            I * Complex.ofRealCLM ⟪F ((r : ℂ) * ζ), e₂⟫_ℝ from rfl, circleAverage_add_cont]
      · rw [circleAverage_mul_const, clm_circleAverage Complex.ofRealCLM,
          clm_circleAverage Complex.ofRealCLM, hm₁.1, hm₂.1]
        · simp
        · exact hFr_c.inner continuousOn_const
        · exact hFr_c.inner continuousOn_const
      · exact hu1c
      · exact continuousOn_const.mul hu2c
    have hginv : Real.circleAverage (fun ζ : ℂ ↦ g ζ * ζ⁻¹) 0 1 = ((r * lam : ℝ) : ℂ) := by
      rw [show (fun ζ : ℂ ↦ g ζ * ζ⁻¹) = fun ζ ↦ (⟪F ((r : ℂ) * ζ), e₁⟫_ℝ : ℂ) * ζ⁻¹ +
            I * ((⟪F ((r : ℂ) * ζ), e₂⟫_ℝ : ℂ) * ζ⁻¹) from
          funext fun ζ ↦ by simp [g, add_mul, mul_assoc], circleAverage_add_cont]
      · rw [circleAverage_mul_const, hm₁.2.1, hm₂.2.1, Complex.ofReal_mul]
        linear_combination -((r : ℂ) / 2 * (lam : ℂ)) * Complex.I_mul_I
      · exact hu1c.mul continuousOn_inv_sphere
      · exact continuousOn_const.mul (hu2c.mul continuousOn_inv_sphere)
    have hgpos : Real.circleAverage (fun ζ : ℂ ↦ g ζ * ζ) 0 1 = 0 := by
      rw [show (fun ζ : ℂ ↦ g ζ * ζ) = fun ζ ↦ (⟪F ((r : ℂ) * ζ), e₁⟫_ℝ : ℂ) * ζ +
            I * ((⟪F ((r : ℂ) * ζ), e₂⟫_ℝ : ℂ) * ζ) from
          funext fun ζ ↦ by simp [g, add_mul, mul_assoc], circleAverage_add_cont]
      · rw [circleAverage_mul_const, hm₁.2.2, hm₂.2.2]
        linear_combination ((r : ℂ) / 2 * (lam : ℂ)) * Complex.I_mul_I
      · exact hu1c.mul continuousOn_id
      · exact continuousOn_const.mul (hu2c.mul continuousOn_id)
    rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ Complex.reCLM ((R : ℂ) * (g ζ * ζ⁻¹ +
        ((2 * c : ℝ) : ℂ) * g ζ + ((c ^ 2 : ℝ) : ℂ) * (g ζ * ζ)))) fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
      have hζc := sphere_conj_eq_inv hζ
      have hden_c : (1 : ℂ) + (c : ℂ) * ζ⁻¹ ≠ 0 := by
        simpa [map_add, map_mul, hζc] using (map_ne_zero (starRingEnd ℂ)).mpr (hden_ne ζ hζ)
      have hconjE : (‖1 + (c : ℂ) * ζ‖ ^ 2 : ℂ) * conj (E ζ) =
          (R : ℂ) * (ζ⁻¹ + ((2 * c : ℝ) : ℂ) + ((c ^ 2 : ℝ) : ℂ) * ζ) := by
        rw [show (‖1 + (c : ℂ) * ζ‖ ^ 2 : ℂ) = (1 + (c : ℂ) * ζ) * (1 + (c : ℂ) * ζ⁻¹) by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          simp [hζc]]
        simp only [E, map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal, hζc]
        rw [mul_assoc, mul_div_cancel₀ _ hden_c]
        push_cast
        linear_combination (R : ℂ) * (c : ℂ) * mul_inv_cancel₀ hζ0
      rw [show ((E ζ).re * ⟪F ((r : ℂ) * ζ), e₁⟫_ℝ + (E ζ).im * ⟪F ((r : ℂ) * ζ), e₂⟫_ℝ) *
          ‖1 + (c : ℂ) * ζ‖ ^ 2 = (g ζ * ((‖1 + (c : ℂ) * ζ‖ ^ 2 : ℂ) * conj (E ζ))).re by
        rw [← mul_assoc, mul_comm (g ζ), mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
          mul_comm, show (g ζ * conj (E ζ)).re = (E ζ).re * ⟪F ((r : ℂ) * ζ), e₁⟫_ℝ +
            (E ζ).im * ⟪F ((r : ℂ) * ζ), e₂⟫_ℝ by
              simp [g, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]; ring],
        hconjE]
      simp only [Complex.reCLM_apply]; congr 1; ring, clm_circleAverage Complex.reCLM]
    · rw [circleAverage_mul_const, circleAverage_add_cont]
      · rw [circleAverage_add_cont]
        · rw [circleAverage_mul_const, circleAverage_mul_const, hginv, hg0, hgpos]
          simp only [Complex.reCLM_apply, mul_zero, add_zero]
          rw [show (R : ℂ) * (((r * lam : ℝ) : ℂ) + ((2 * c : ℝ) : ℂ) * (a : ℂ)) =
              (((R * (r * lam + 2 * c * a) : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
          linear_combination 2 * a * hRc
        · exact hgc.mul continuousOn_inv_sphere
        · exact continuousOn_const.mul hgc
      · exact (hgc.mul continuousOn_inv_sphere).add (continuousOn_const.mul hgc)
      · exact continuousOn_const.mul (hgc.mul continuousOn_id)
    · exact continuousOn_const.mul (((hgc.mul continuousOn_inv_sphere).add
        (continuousOn_const.mul hgc)).add (continuousOn_const.mul (hgc.mul continuousOn_id)))
  have havg_u3 : Real.circleAverage
      (fun ζ : ℂ ↦ ⟪F ((r : ℂ) * ζ), p_perp⟫_ℝ * ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 =
      ‖p_perp‖ ^ 2 * (1 + c ^ 2) := by
    have hu3c : ContinuousOn (fun ζ ↦ ⟪F ((r : ℂ) * ζ), p_perp⟫_ℝ) (sphere (0 : ℂ) 1) :=
      hFr_c.inner continuousOn_const
    have hu3_re := (Complex.continuous_ofReal.comp_continuousOn hu3c).mul continuousOn_id
    rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ (1 + c ^ 2) *
        ⟪F ((r : ℂ) * ζ), p_perp⟫_ℝ +
        (2 * c) * Complex.reCLM ((⟪F ((r : ℂ) * ζ), p_perp⟫_ℝ : ℂ) * ζ)) fun ζ hζ ↦ by
      rw [abs_one] at hζ; rw [norm_one_add_mul_sq_sphere c hζ]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring, circleAverage_add_cont]
    · rw [circleAverage_mul_const, circleAverage_mul_const, hm₃.1, clm_circleAverage Complex.reCLM]
      · rw [hm₃.2.2]; simp [mul_comm]
      · exact hu3_re
    · exact continuousOn_const.mul hu3c
    · exact continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn hu3_re)
  have havg_inner : Real.circleAverage
      (fun ζ : ℂ ↦ ⟪F ((r : ℂ) * ζ), G₀ ζ⟫_ℝ * ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 =
      r * lam * R + 2 * a ^ 2 + ‖p_perp‖ ^ 2 * (1 + c ^ 2) := by
    rw [show (fun ζ : ℂ ↦ ⟪F ((r : ℂ) * ζ), G₀ ζ⟫_ℝ * ‖1 + (c : ℂ) * ζ‖ ^ 2) =
          fun ζ ↦ ((E ζ).re * ⟪F ((r : ℂ) * ζ), e₁⟫_ℝ + (E ζ).im * ⟪F ((r : ℂ) * ζ), e₂⟫_ℝ) *
            ‖1 + (c : ℂ) * ζ‖ ^ 2 + ⟪F ((r : ℂ) * ζ), p_perp⟫_ℝ * ‖1 + (c : ℂ) * ζ‖ ^ 2 from
        funext fun ζ ↦ by simp only [G₀, inner_add_right, real_inner_smul_right]; ring,
      circleAverage_add_cont]
    · rw [havg_g, havg_u3]
    · exact (((Complex.continuous_re.comp_continuousOn hEc).mul
        (hFr_c.inner continuousOn_const)).add ((Complex.continuous_im.comp_continuousOn hEc).mul
          (hFr_c.inner continuousOn_const))).mul hwc
    · exact (hFr_c.inner continuousOn_const).mul hwc
  rw [circleAverage_sub_cont] at hmono
  · rw [circleAverage_mul_const, circleAverage_mul_const,
      circleAverage_weight c, havg_inner] at hmono
    nlinarith only [hmono, hF0_sq, hR_sq, show R ^ 2 * c ^ 2 = a ^ 2 by rw [← mul_pow, hRc]]
  · exact continuousOn_const.mul hwc
  · exact continuousOn_const.mul ((hFr_c.inner hG₀c).mul hwc)

private lemma poisson_rigidity_normalized {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {e₁ e₂ p_perp : EuclideanSpace ℝ (Fin n)} {a lam : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hp₁ : ⟪p_perp, e₁⟫_ℝ = 0) (hp₂ : ⟪p_perp, e₂⟫_ℝ = 0)
    (ha : 0 ≤ a) (hF0 : F 0 = a • e₁ + p_perp)
    (hfd1 : fderiv ℝ F 0 1 = lam • e₁) (hfdI : fderiv ℝ F 0 I = lam • e₂)
    (heq : lam * Real.sqrt (1 - ‖p_perp‖ ^ 2) = 1 - ‖F 0‖ ^ 2) :
    let R := Real.sqrt (1 - ‖p_perp‖ ^ 2)
    let c := a / R
    let E : ℂ → ℂ := fun z ↦ (R : ℂ) * (z + (c : ℂ)) / (1 + (c : ℂ) * z)
    ∀ w ∈ ball (0 : ℂ) 1, F w = (E w).re • e₁ + (E w).im • e₂ + p_perp := by
  intro R c E w hw
  set G : ℂ → EuclideanSpace ℝ (Fin n) := fun z ↦ (E z).re • e₁ + (E z).im • e₂ + p_perp
  obtain ⟨-, h1F0, -, -, -, (hc_nn : 0 ≤ c), (hc_lt : c < 1), -⟩ :=
    frame_params (hmaps (by simp)) he₁ he₂ he₁₂ hp₁ hp₂ ha hF0
  have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
  let r₁ : ℝ := if c = 0 then 2 else (1 + c⁻¹) / 2
  have hr₁_gt : 1 < r₁ := by
    by_cases hc0 : c = 0
    · simp [r₁, hc0]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      have hcinv : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt
      simp only [r₁, hc0, ↓reduceIte]
      linarith only [hcinv]
  have hr₁_bd : ∀ z ∈ ball (0 : ℂ) r₁, ‖(c : ℂ) * z‖ < 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn]
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      simp only [r₁, hc0, ↓reduceIte] at hz
      have hmul := mul_lt_mul_of_pos_left hz hc_pos
      rw [show c * ((1 + c⁻¹) / 2) = (c + 1) / 2 by field_simp [hc_pos.ne']] at hmul
      linarith only [hmul, hc_lt]
  have hE_an : AnalyticOnNhd ℂ E (closedBall (0 : ℂ) 1) :=
    (((differentiableOn_const _).mul (differentiableOn_id.add (differentiableOn_const _))).div
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      (fun z hz h0 ↦ by
        have hcz := hr₁_bd z hz
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hcz
        linarith only [hcz])
      |>.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr₁_gt)
  have hG_harm : HarmonicOnNhd G (closedBall (0 : ℂ) 1) := fun z hz ↦
    ((harmonicAt_smul_const (hE_an z hz).harmonicAt_re e₁).add
      (harmonicAt_smul_const (hE_an z hz).harmonicAt_im e₂)).add (harmonicAt_const p_perp)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  suffices hcoord : ∀ i : Fin n, ⟪b i, F w - G w⟫_ℝ = 0 by
    exact sub_eq_zero.mp (by rw [← b.sum_repr' (F w - G w)]; simp [hcoord])
  intro i; by_contra hne
  set δ := |⟪b i, F w - G w⟫_ℝ|; have hδ : 0 < δ := abs_pos.mpr hne
  have hnw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw; let r₀ := (1 + ‖w‖) / 2
  have hr₀ : 0 < r₀ ∧ ‖w‖ < r₀ ∧ r₀ < 1 :=
    ⟨by dsimp [r₀]; linarith only [norm_nonneg w], by dsimp [r₀]; linarith only [hnw],
      by dsimp [r₀]; linarith only [hnw]⟩
  let q := ‖w‖ / r₀; have hq_lt : q < 1 := (div_lt_one hr₀.1).mpr hr₀.2.1
  let M := (1 + q) / (1 - q)
  have hM_pos : 0 < M :=
    div_pos (by linarith only [div_nonneg (norm_nonneg w) hr₀.1.le]) (by linarith only [hq_lt])
  let ε := δ / (3 * M); have hε_pos : 0 < ε := by positivity
  have hGc1 : ContinuousAt (fun r : ℝ ↦ ⟪b i, G (w / (r : ℂ))⟫_ℝ) 1 :=
    ContinuousAt.comp (g := fun z : ℂ ↦ ⟪b i, G z⟫_ℝ)
      ((innerSL ℝ (b i)).continuous.continuousAt.comp
        (hG_harm (w / ((1 : ℝ) : ℂ)) (by simpa [mem_closedBall_zero_iff] using hnw.le)
          |>.1.continuousAt))
      (continuousAt_const.div Complex.continuous_ofReal.continuousAt (by norm_num) :
        ContinuousAt (fun r : ℝ ↦ w / (r : ℂ)) 1)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hGc1 (δ / 3) (by positivity)
  let C := (M / (4 * ε)) * (1 - c)⁻¹ ^ 2 * (2 * (1 - ‖F 0‖ ^ 2)); have hC_pos : 0 < C := by
    positivity
  let gap := min (min (1 - r₀) η) (δ / (3 * C))
  have hgap_pos : 0 < gap := lt_min (lt_min (by linarith only [hr₀.2.2]) hη_pos) (by positivity)
  let r := 1 - gap / 2
  have hr_gt_r0 : r₀ < r := by
    dsimp [r]
    linarith only [show gap ≤ 1 - r₀ from (min_le_left _ _).trans (min_le_left _ _), hgap_pos]
  have hr0 : 0 < r := hr₀.1.trans hr_gt_r0
  have hr1 : r < 1 := by dsimp [r]; linarith only [hgap_pos]
  have hG_close : |⟪b i, G (w / (r : ℂ))⟫_ℝ - ⟪b i, G w⟫_ℝ| < δ / 3 := by
    simpa [Real.dist_eq] using hη_ball (by
      rw [Real.dist_eq, abs_of_neg (by linarith only [hr1])]; dsimp [r]
      linarith only [show gap ≤ η from (min_le_left _ _).trans (min_le_right _ _), hgap_pos])
  have h1mr_C : C * (1 - r) < δ / 3 := by
    have h2 : C * (gap / 2) ≤ C * ((δ / (3 * C)) / 2) := by gcongr; exact min_le_right _ _
    rw [show 1 - r = gap / 2 by dsimp [r]; ring]
    linarith only [h2, show C * ((δ / (3 * C)) / 2) = δ / 6 by field_simp [hC_pos.ne']; ring, hδ]
  set h_r : ℂ → ℝ := fun z ↦ ⟪b i, F ((r : ℂ) * z) - G z⟫_ℝ
  have h_r_harm : HarmonicOnNhd h_r (closedBall (0 : ℂ) 1) :=
    ((hF.harmonicOnNhd_comp_analyticOnNhd (φ := fun z : ℂ ↦ (r : ℂ) * z)
      ((((differentiableOn_const (r : ℂ)).mul differentiableOn_id).analyticOnNhd
        isOpen_univ).mono (subset_univ _)) fun z hz ↦ by
          rw [mem_closedBall_zero_iff] at hz
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
          nlinarith only [hz, hr0, hr1, norm_nonneg z]).sub hG_harm).comp_CLM (innerSL ℝ (b i))
  set w_r : ℂ := w / (r : ℂ)
  have hw_r_norm : ‖w_r‖ ≤ q := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact div_le_div_of_nonneg_left (norm_nonneg w) hr₀.1 hr_gt_r0.le
  have hw_r_mem : w_r ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_r_norm.trans_lt hq_lt)
  have hP_c : ContinuousOn (poissonKernel 0 w_r) (sphere (0 : ℂ) 1) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (by
      simpa using continuousOn_herglotzRieszKernel_sphere
        (show w_r ∉ sphere (0 : ℂ) |(1 : ℝ)| by simp [(mem_ball_zero_iff.mp hw_r_mem).ne]))
  have hL2_c : ContinuousOn
      (fun ζ : ℂ ↦ ‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) (sphere (0 : ℂ) 1) :=
    ((((continuousOn_comp_mul_sphere hF.continuousOn hr0 hr1).sub
      (hG_harm.continuousOn.mono sphere_subset_closedBall)).norm).pow 2).mul
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).norm).pow 2)
  have hmir' : Real.circleAverage
      (fun ζ : ℂ ↦ ‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) 0 1 ≤
      2 * (1 - ‖F 0‖ ^ 2) * (1 - r) := by
    have hmir := miracle_l2_inequality hF hmaps he₁ he₂ he₁₂ hp₁ hp₂ ha hF0 hfd1 hfdI hr0 hr1
    linarith only [hmir, show 2 * ((1 - ‖F 0‖ ^ 2) - r * lam * R) =
      2 * (1 - ‖F 0‖ ^ 2) * (1 - r) by rw [show r * lam * R = r * (lam * R) by ring, heq]; ring]
  have hhr_bound : |h_r w_r| ≤ M * ε + C * (1 - r) := by
    rw [← h_r_harm.circleAverage_poissonKernel_smul hw_r_mem]
    have h1 := Real.abs_circleAverage_le_circleAverage_abs (f := poissonKernel 0 w_r • h_r)
      (c := 0) (R := 1)
    have hmono : Real.circleAverage (|poissonKernel 0 w_r • h_r|) 0 1 ≤
        Real.circleAverage (fun ζ : ℂ ↦ M * ε + (M / (4 * ε)) * (1 - c)⁻¹ ^ 2 *
          (‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2)) 0 1 := by
      refine Real.circleAverage_mono
        (((hP_c.smul (h_r_harm.continuousOn.mono sphere_subset_closedBall)).abs).circleIntegrable
          (by norm_num))
        ((continuousOn_const.add (continuousOn_const.mul hL2_c)).circleIntegrable (by norm_num))
        fun ζ hζ ↦ ?_
      rw [abs_one] at hζ; have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hwr_lt : ‖w_r‖ < 1 := mem_ball_zero_iff.mp hw_r_mem
      have hP_bd : 0 ≤ poissonKernel 0 w_r ζ ∧ poissonKernel 0 w_r ζ ≤ M := by
        rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
        exact ⟨(div_nonneg (by rw [sub_zero]; linarith only [hwr_lt])
            (by rw [sub_zero]; linarith only [norm_nonneg w_r])).trans
            (le_re_herglotzRieszKernel hζ hw_r_mem),
          (re_herglotzRieszKernel_le hζ hw_r_mem).trans (by
            rw [sub_zero, div_le_div_iff₀ (by linarith only [hwr_lt]) (by linarith only [hq_lt])]
            nlinarith only [hw_r_norm])⟩
      change |poissonKernel 0 w_r ζ * h_r ζ| ≤ _
      rw [abs_mul, abs_of_nonneg hP_bd.1]
      have habs : |h_r ζ| ≤ ε + (h_r ζ) ^ 2 / (4 * ε) := by
        rw [← sq_abs (h_r ζ)]
        linarith only [show 0 ≤ (|h_r ζ| - 2 * ε) ^ 2 / (4 * ε) by positivity,
          show ε + |h_r ζ| ^ 2 / (4 * ε) - |h_r ζ| = (|h_r ζ| - 2 * ε) ^ 2 / (4 * ε) by
            field_simp [hε_pos.ne']; ring]
      have hcoord_le : (h_r ζ) ^ 2 ≤ ‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 := by
        have hcs := abs_real_inner_le_norm (b i) (F ((r : ℂ) * ζ) - G ζ)
        rw [b.orthonormal.1 i, one_mul] at hcs
        simpa [h_r] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hcs)
      have hnorm_le : ‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 ≤
          (1 - c)⁻¹ ^ 2 * (‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) := by
        have hw_lo : (1 - c) ^ 2 ≤ ‖1 + (c : ℂ) * ζ‖ ^ 2 := by
          have htri := norm_sub_norm_le (1 : ℂ) (-((c : ℂ) * ζ))
          simp only [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hc_nn, hζ1, mul_one] at htri
          nlinarith only [htri, h1c]
        have hinv : 1 ≤ (1 - c)⁻¹ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2 := by
          rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]; exact hw_lo
        nlinarith only [hinv, sq_nonneg ‖F ((r : ℂ) * ζ) - G ζ‖]
      linarith only [(mul_le_mul_of_nonneg_right hP_bd.2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left habs hM_pos.le),
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hcoord_le.trans hnorm_le)
          (by positivity : 0 ≤ 4 * ε)) hM_pos.le,
        show M * ((1 - c)⁻¹ ^ 2 * (‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) / (4 * ε))
          = (M / (4 * ε)) * (1 - c)⁻¹ ^ 2 *
            (‖F ((r : ℂ) * ζ) - G ζ‖ ^ 2 * ‖1 + (c : ℂ) * ζ‖ ^ 2) by ring]
    rw [circleAverage_add_cont] at hmono
    · rw [Real.circleAverage_const, circleAverage_mul_const] at hmono
      linarith only [h1, hmono, mul_le_mul_of_nonneg_left hmir'
        (by positivity : 0 ≤ (M / (4 * ε)) * (1 - c)⁻¹ ^ 2), show (M / (4 * ε)) * (1 - c)⁻¹ ^ 2 *
        (2 * (1 - ‖F 0‖ ^ 2) * (1 - r)) = C * (1 - r) by dsimp [C]; ring]
    · exact continuousOn_const
    · exact continuousOn_const.mul hL2_c
  have htri : δ ≤ |h_r w_r| + |⟪b i, G w_r⟫_ℝ - ⟪b i, G w⟫_ℝ| := by
    rw [show h_r w_r = ⟪b i, F w - G w_r⟫_ℝ by
        simp only [h_r, w_r, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')],
      show δ = |⟪b i, F w - G w⟫_ℝ| from rfl,
      show ⟪b i, F w - G w⟫_ℝ = ⟪b i, F w - G w_r⟫_ℝ + (⟪b i, G w_r⟫_ℝ - ⟪b i, G w⟫_ℝ) by
        simp only [inner_sub_right]; ring]
    exact abs_add_le _ _
  linarith only [htri, hhr_bound, show M * ε = δ / 3 by dsimp [ε]; field_simp [hM_pos.ne'],
    h1mr_C, hG_close]

/-- Infinitesimal Cayley–Klein Schwarz–Pick inequality and rigidity at the origin: for a conformal
minimal immersion `F : 𝔻 → B^n` and unit vector `v`,
`TauCeti.kleinBallMetric (F 0) (fderiv ℝ F 0 v) (fderiv ℝ F 0 v) ≤ 1`, and equality forces
`IsAffineDiskMap F`. -/
theorem infinitesimal_ck_at_zero {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)}
    (hF : IsConformalMinimalImmersion F) (hmaps : MapsTo F (ball (0 : ℂ) 1) (ball 0 1))
    {v : ℂ} (hv : ‖v‖ = 1) :
    TauCeti.kleinBallMetric (F 0) (fderiv ℝ F 0 v) (fderiv ℝ F 0 v) ≤ 1 ∧
    (TauCeti.kleinBallMetric (F 0) (fderiv ℝ F 0 v) (fderiv ℝ F 0 v) = 1 →
      IsAffineDiskMap F) := by
  obtain ⟨ζ, e₁, e₂, p_perp, a, hζ, he₁, he₂, he₁₂, hp₁, hp₂, ha, hF0, hfd1, hfdI⟩ :=
    exists_rotated_frame hF
  set F' := F ∘ fun z : ℂ ↦ ζ * z
  have hF' : IsConformalMinimalImmersion F' := hF.comp_rotation hζ
  have hmaps' : MapsTo F' (ball (0 : ℂ) 1) (ball 0 1) :=
    fun z hz ↦ hmaps (by simpa [mem_ball_zero_iff, norm_mul, hζ] using hz)
  have hF'0 : F' 0 = a • e₁ + p_perp := by simpa [F'] using hF0
  have hF'0_eq : F' 0 = F 0 := by simp [F']
  set lam := ‖fderiv ℝ F 0‖
  have hlam : 0 < lam := hF.norm_fderiv_pos (by simp : (0 : ℂ) ∈ ball 0 1)
  set R := Real.sqrt (1 - ‖p_perp‖ ^ 2)
  obtain ⟨hF0_sq, h1F0, h1p, (hR_pos : 0 < R), (hR_sq : R ^ 2 = 1 - ‖p_perp‖ ^ 2), hc_nn, hc_lt,
    -⟩ := frame_params (hmaps (by simp)) he₁ he₂ he₁₂ hp₁ hp₂ ha hF0
  have hlamR_le : lam * R ≤ 1 - ‖F 0‖ ^ 2 := by
    by_contra hlt; push Not at hlt
    let q := (1 - ‖F 0‖ ^ 2) / (lam * R)
    have hq0 : 0 < q := div_pos h1F0 (mul_pos hlam hR_pos)
    have hq1 : q < 1 := (div_lt_one (mul_pos hlam hR_pos)).mpr hlt
    let r := (1 + q) / 2
    have hmir := miracle_l2_inequality hF' hmaps' he₁ he₂ he₁₂ hp₁ hp₂ ha hF'0 hfd1 hfdI (r := r)
      (by dsimp [r]; linarith only [hq0]) (by dsimp [r]; linarith only [hq1])
    have hnn : 0 ≤ Real.circleAverage (fun ξ : ℂ ↦ ‖F' ((r : ℂ) * ξ) - (((R : ℂ) *
        (ξ + ((a / R : ℝ) : ℂ)) / (1 + ((a / R : ℝ) : ℂ) * ξ)).re • e₁ + ((R : ℂ) *
        (ξ + ((a / R : ℝ) : ℂ)) / (1 + ((a / R : ℝ) : ℂ) * ξ)).im • e₂ + p_perp)‖ ^ 2 *
        ‖1 + ((a / R : ℝ) : ℂ) * ξ‖ ^ 2) 0 1 :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
    rw [hF'0_eq] at hmir
    nlinarith only [hmir, hnn, div_mul_cancel₀ (1 - ‖F 0‖ ^ 2) (mul_pos hlam hR_pos).ne',
      show q < r by dsimp [r]; linarith only [hq1], mul_pos hlam hR_pos]
  have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
  set w : ℂ := ζ⁻¹ * v; have hw : ‖w‖ = 1 := by rw [norm_mul, norm_inv, hζ, hv]; norm_num
  have hfd_v : fderiv ℝ F 0 v = (w.re * lam) • e₁ + (w.im * lam) • e₂ := by
    rw [show fderiv ℝ F 0 v = fderiv ℝ F' 0 w by
      rw [hF.fderiv_comp_rotation ζ w]; simp [w, mul_inv_cancel_left₀ hζ0]]
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, hfd1, hfdI, smul_smul, smul_smul]
  have hinner_v : ⟪F 0, fderiv ℝ F 0 v⟫_ℝ = w.re * lam * a := by
    rw [hfd_v, hF0]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁, he₁₂, hp₁, hp₂]
    ring
  have hnorm_v : ‖fderiv ℝ F 0 v‖ = lam := by rw [hF.norm_fderiv_apply (by simp) v, hv, mul_one]
  have hwa_le : (w.re * lam * a) ^ 2 ≤ lam ^ 2 * a ^ 2 := by
    have h1 := complex_re_sq_add_im_sq w; rw [hw, one_pow] at h1
    nlinarith only [show w.re ^ 2 ≤ 1 by nlinarith only [h1, sq_nonneg w.im], sq_nonneg (lam * a)]
  have hlamR_sq : lam ^ 2 * R ^ 2 ≤ (1 - ‖F 0‖ ^ 2) ^ 2 := by
    nlinarith only [mul_self_le_mul_self (by positivity) hlamR_le]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [TauCeti.kleinBallMetric_self, hnorm_v, hinner_v,
      div_add_div _ _ h1F0.ne' (pow_ne_zero 2 h1F0.ne'), div_le_one (by positivity)]
    nlinarith only [show lam ^ 2 * (1 - ‖F 0‖ ^ 2) + (w.re * lam * a) ^ 2 ≤ (1 - ‖F 0‖ ^ 2) ^ 2 by
      nlinarith only [hwa_le, hlamR_sq, hF0_sq, hR_sq], h1F0]
  · have hlamR_eq : lam * R = 1 - ‖F' 0‖ ^ 2 := by
      rw [hF'0_eq]
      rw [TauCeti.kleinBallMetric_self, hnorm_v, hinner_v,
        div_add_div _ _ h1F0.ne' (pow_ne_zero 2 h1F0.ne'), div_eq_one_iff_eq (by positivity)] at heq
      have hcancel := mul_left_cancel₀ h1F0.ne' (show (1 - ‖F 0‖ ^ 2) *
        (lam ^ 2 * (1 - ‖F 0‖ ^ 2) + (w.re * lam * a) ^ 2) =
        (1 - ‖F 0‖ ^ 2) * (1 - ‖F 0‖ ^ 2) ^ 2 by linarith only [heq])
      have hsq : lam ^ 2 * R ^ 2 = (1 - ‖F 0‖ ^ 2) ^ 2 := by
        nlinarith only [hcancel, hwa_le, hlamR_sq, hF0_sq, hR_sq]
      nlinarith only [hsq, mul_pos hlam hR_pos, h1F0]
    have hrig := poisson_rigidity_normalized hF' hmaps' he₁ he₂ he₁₂ hp₁ hp₂ ha hF'0 hfd1 hfdI
      hlamR_eq
    set c := a / R; have hc_ball := real_mem_ball hc_nn hc_lt
    have hζinv_norm : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ, inv_one]
    have hrot_bij : BijOn (fun z : ℂ ↦ ζ⁻¹ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      ⟨fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hζinv_norm] using hz,
        fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hζ0) h,
        fun u hu ↦ ⟨ζ * u, by simpa [mem_ball_zero_iff, norm_mul, hζ] using hu,
          inv_mul_cancel_left₀ hζ0 u⟩⟩
    set β : ℂ → ℂ := Complex.scaledDiskAut 1 (c : ℂ) ∘ fun z : ℂ ↦ ζ⁻¹ * z
    refine ⟨e₁, e₂, p_perp, β, he₁, he₂, he₁₂, hp₁, hp₂,
      by nlinarith only [h1p, norm_nonneg p_perp],
      (Complex.bijOn_scaledDiskAut_ball hc_ball).comp hrot_bij, fun z hz u hu ↦ by
        simp only [β, Function.comp_apply]
        rw [scaledDiskAut_one_hyperbolicDist hc_ball (hrot_bij.1 hz) (hrot_bij.1 hu),
          hyperbolicDist_rot hζinv_norm], fun z hz ↦ ?_⟩
    have h1 := hrig (ζ⁻¹ * z) (hrot_bij.1 hz); dsimp only at h1
    change F' (ζ⁻¹ * z) = ((R : ℂ) * (ζ⁻¹ * z + (c : ℂ)) / (1 + (c : ℂ) * (ζ⁻¹ * z))).re • e₁ +
      ((R : ℂ) * (ζ⁻¹ * z + (c : ℂ)) / (1 + (c : ℂ) * (ζ⁻¹ * z))).im • e₂ + p_perp at h1
    rw [show F' (ζ⁻¹ * z) = F z by simp [F', mul_inv_cancel_left₀ hζ0],
      show (R : ℂ) * (ζ⁻¹ * z + (c : ℂ)) / (1 + (c : ℂ) * (ζ⁻¹ * z)) = (R : ℂ) * β z by
        simp only [β, Function.comp_apply, Complex.scaledDiskAut_apply, Complex.conj_ofReal,
          Complex.ofReal_one]
        ring,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
    exact h1

end Papers.arxiv_2509_09471
