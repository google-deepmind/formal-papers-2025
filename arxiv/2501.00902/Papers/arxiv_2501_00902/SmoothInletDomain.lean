module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen,
   "Rational Approximation", arXiv:2501.00902, https://arxiv.org/abs/2501.00902.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2501_00902.InletDomain

/-!
# Concrete $C^\infty$-Smooth U-Shaped Jordan Domain for Figure 6

This module constructs an explicit $C^\infty$-smooth nonconvex U-shaped Jordan domain
`Papers.arxiv_2501_00902.inletSmoothDomain L w` (`1 < L`, `0 < w`) bent around `[0, ∞)`,
corresponding directly to the smooth U-shaped domain of Figure 6 in Lloyd N. Trefethen's
*Rational Approximation* (`arXiv:2501.00902`, `p.tex`, lines 141–160).

## Main declarations

* `Papers.arxiv_2501_00902.inletSmoothDomain`,
  `Papers.arxiv_2501_00902.inletSmoothBoundaryCurve`: smooth U-shaped domain obtained as the image
  of `ball (0 : ℂ) 1` under an explicit $C^\infty$ plane diffeomorphism, and its $2\pi$-periodic
  $C^\infty$ boundary parametrization with nonvanishing derivative everywhere.
* `Papers.arxiv_2501_00902.contDiff_inletSmoothBoundaryCurve`,
  `Papers.arxiv_2501_00902.deriv_inletSmoothBoundaryCurve_ne_zero`,
  `Papers.arxiv_2501_00902.injOn_inletSmoothBoundaryCurve`,
  `Papers.arxiv_2501_00902.inletSmoothBoundaryCurve_image_eq_frontier`: $C^\infty$ regularity,
  nonvanishing velocity, injectivity on `[0, 2π)`, and boundary parametrization.
* `Papers.arxiv_2501_00902.isJordanDomain_inletSmoothDomain`,
  `Papers.arxiv_2501_00902.not_convex_inletSmoothDomain`,
  `Papers.arxiv_2501_00902.closure_inletSmoothDomain_subset_neg_slitPlane`,
  `Papers.arxiv_2501_00902.inletPolygonDomain_subset_inletSmoothDomain`: Jordan-domain,
  nonconvexity, slit-plane avoidance, and polygonal-inlet inclusion properties.
* `Papers.arxiv_2501_00902.fig6_smooth_inlet_sqrt_neg_witness`,
  `Papers.arxiv_2501_00902.fig6_smooth_inlet_rate_tendsto_one`: full rational/polynomial dichotomy
  for $f(z) = (-z)^{1/2}$ on `closure (inletSmoothDomain L w)`, including geometric rational
  convergence `O(q ^ (2 * n))`, polynomial convergence `O(r ^ (-n))` for `1 < r < ‖φ(0)‖`,
  polynomial obstruction above `‖φ(0)‖`, explicit exponential inlet bound, and `‖φ(0)‖ → 1` as
  `L → ∞`.

## Source correspondence

* Lloyd N. Trefethen, *Rational Approximation*, arXiv:2501.00902, Figure 6 (`p.tex`,
  lines 141–160).

## Formalization Notes

None.
-/

public section

open Bornology Complex Filter Metric Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2501_00902

private noncomputable def inletSmoothShift (w y : ℝ) : ℝ :=
  Real.smoothTransition ((y ^ 2 - w ^ 2) / (3 * w ^ 2))

private lemma inletSmoothShift_nonneg (w y : ℝ) : 0 ≤ inletSmoothShift w y :=
  Real.smoothTransition.nonneg _

private lemma inletSmoothShift_le_one (w y : ℝ) : inletSmoothShift w y ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma inletSmoothShift_eq_zero {w y : ℝ} (hw : 0 < w) (hy : |y| ≤ w) :
    inletSmoothShift w y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hy2 : y ^ 2 ≤ w ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hw])
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy2) (by positivity)

private lemma inletSmoothShift_eq_one {w y : ℝ} (hw : 0 < w) (hy : 2 * w ≤ |y|) :
    inletSmoothShift w y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h2w : 0 ≤ 2 * w := by positivity
  have hy2 : (2 * w) ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg h2w])
  rw [one_le_div (by positivity)]
  nlinarith

private lemma contDiff_inletSmoothShift (w : ℝ) :
    ContDiff ℝ ∞ (inletSmoothShift w) := by
  unfold inletSmoothShift
  refine Real.smoothTransition.contDiff.comp ?_
  exact (((contDiff_id.pow 2).sub contDiff_const).div_const _)

private noncomputable def inletSmoothMap (L w : ℝ) (z : ℂ) : ℂ :=
  Complex.ofReal ((1 + L * inletSmoothShift w (5 * w * z.im)) * z.re - 3 / 2 +
      (L / 2) * inletSmoothShift w (5 * w * z.im)) +
    Complex.ofReal (5 * w * z.im) * I

private noncomputable def inletSmoothInv (L w : ℝ) (u : ℂ) : ℂ :=
  Complex.ofReal ((u.re + 3 / 2 - (L / 2) * inletSmoothShift w u.im) /
      (1 + L * inletSmoothShift w u.im)) +
    Complex.ofReal (u.im / (5 * w)) * I

private lemma inletSmoothMap_re (L w : ℝ) (z : ℂ) :
    (inletSmoothMap L w z).re =
      (1 + L * inletSmoothShift w (5 * w * z.im)) * z.re - 3 / 2 +
        (L / 2) * inletSmoothShift w (5 * w * z.im) := by
  simp [inletSmoothMap]

private lemma inletSmoothMap_im (L w : ℝ) (z : ℂ) :
    (inletSmoothMap L w z).im = 5 * w * z.im := by
  simp [inletSmoothMap]

private lemma inletSmoothInv_re (L w : ℝ) (u : ℂ) :
    (inletSmoothInv L w u).re =
      (u.re + 3 / 2 - (L / 2) * inletSmoothShift w u.im) /
        (1 + L * inletSmoothShift w u.im) := by
  simp only [inletSmoothInv, add_re, mul_I_re, ofReal_re, ofReal_im, neg_zero, add_zero]

private lemma inletSmoothInv_im (L w : ℝ) (u : ℂ) :
    (inletSmoothInv L w u).im = u.im / (5 * w) := by
  simp only [inletSmoothInv, add_im, mul_I_im, ofReal_im, ofReal_re, zero_add]

private lemma one_add_mul_inletSmoothShift_pos {L w : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    0 < 1 + L * inletSmoothShift w y := by
  have hs := inletSmoothShift_nonneg w y
  nlinarith

private lemma inletSmoothInv_leftInv {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) (z : ℂ) :
    inletSmoothInv L w (inletSmoothMap L w z) = z := by
  have hden : 1 + L * inletSmoothShift w (5 * w * z.im) ≠ 0 :=
    (one_add_mul_inletSmoothShift_pos hL _).ne'
  apply Complex.ext
  · rw [inletSmoothInv_re, inletSmoothMap_re, inletSmoothMap_im]
    field_simp [hden]
    ring
  · rw [inletSmoothInv_im, inletSmoothMap_im]
    field_simp [hw.ne']

private lemma inletSmoothMap_rightInv {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) (u : ℂ) :
    inletSmoothMap L w (inletSmoothInv L w u) = u := by
  have hden : 1 + L * inletSmoothShift w u.im ≠ 0 :=
    (one_add_mul_inletSmoothShift_pos hL _).ne'
  have him_eq : 5 * w * (inletSmoothInv L w u).im = u.im := by
    rw [inletSmoothInv_im]
    field_simp [hw.ne']
  apply Complex.ext
  · rw [inletSmoothMap_re, him_eq, inletSmoothInv_re]
    field_simp [hden]
    ring
  · rw [inletSmoothMap_im, him_eq]

private lemma contDiff_inletSmoothMap (L w : ℝ) :
    ContDiff ℝ ∞ (inletSmoothMap L w) := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ inletSmoothShift w (5 * w * z.im)) :=
    (contDiff_inletSmoothShift w).comp (contDiff_const.mul him)
  have hre_out : ContDiff ℝ ∞ (fun z : ℂ ↦
      (1 + L * inletSmoothShift w (5 * w * z.im)) * z.re - 3 / 2 +
        (L / 2) * inletSmoothShift w (5 * w * z.im)) :=
    (((contDiff_const.add (contDiff_const.mul hs)).mul hre).sub contDiff_const).add
      (contDiff_const.mul hs)
  have him_out : ContDiff ℝ ∞ (fun z : ℂ ↦ 5 * w * z.im) := contDiff_const.mul him
  exact (Complex.ofRealCLM.contDiff.comp hre_out).add
    ((Complex.ofRealCLM.contDiff.comp him_out).mul contDiff_const)

private lemma contDiff_inletSmoothInv {L w : ℝ} (hL : 0 ≤ L) :
    ContDiff ℝ ∞ (inletSmoothInv L w) := by
  have hre : ContDiff ℝ ∞ (fun u : ℂ ↦ u.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun u : ℂ ↦ u.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun u : ℂ ↦ inletSmoothShift w u.im) :=
    (contDiff_inletSmoothShift w).comp him
  have hre_out : ContDiff ℝ ∞ (fun u : ℂ ↦
      (u.re + 3 / 2 - (L / 2) * inletSmoothShift w u.im) /
        (1 + L * inletSmoothShift w u.im)) :=
    ((hre.add contDiff_const).sub (contDiff_const.mul hs)).div
      (contDiff_const.add (contDiff_const.mul hs))
      fun u ↦ (one_add_mul_inletSmoothShift_pos hL u.im).ne'
  have him_out : ContDiff ℝ ∞ (fun u : ℂ ↦ u.im / (5 * w)) := him.div_const _
  exact (Complex.ofRealCLM.contDiff.comp hre_out).add
    ((Complex.ofRealCLM.contDiff.comp him_out).mul contDiff_const)

private noncomputable def inletSmoothHomeo {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) : ℂ ≃ₜ ℂ where
  toFun := inletSmoothMap L w
  invFun := inletSmoothInv L w
  left_inv := inletSmoothInv_leftInv hL hw
  right_inv := inletSmoothMap_rightInv hL hw
  continuous_toFun := (contDiff_inletSmoothMap L w).continuous
  continuous_invFun := (contDiff_inletSmoothInv hL).continuous

private lemma inletSmoothHomeo_coe {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    ⇑(inletSmoothHomeo hL hw) = inletSmoothMap L w :=
  rfl

/-- Concrete $C^\infty$-smooth nonconvex U-shaped Jordan domain with inlet of length `L` and
half-width scaling `w > 0`, constructed as the image of `ball (0 : ℂ) 1` under an explicit
$C^\infty$ diffeomorphism of `ℂ` bending around `[0, ∞)`. -/
@[nolint defsWithUnderscore] noncomputable def inletSmoothDomain (L w : ℝ) : Set ℂ :=
  inletSmoothMap L w '' ball (0 : ℂ) 1

/-- Explicit $2\pi$-periodic $C^\infty$ boundary parametrization of
`Papers.arxiv_2501_00902.inletSmoothDomain L w`. -/
@[nolint defsWithUnderscore] noncomputable def inletSmoothBoundaryCurve
    (L w : ℝ) (t : ℝ) : ℂ :=
  inletSmoothMap L w (Complex.exp ((t : ℂ) * I))

/-- Definitional formula for `inletSmoothDomain`. -/
theorem inletSmoothDomain_def (L w : ℝ) :
    inletSmoothDomain L w =
      (fun z : ℂ ↦
        let s := Real.smoothTransition (((5 * w * z.im) ^ 2 - w ^ 2) / (3 * w ^ 2))
        Complex.ofReal ((1 + L * s) * z.re - 3 / 2 + (L / 2) * s) +
          Complex.ofReal (5 * w * z.im) * I) '' ball (0 : ℂ) 1 := by
  rfl

/-- Definitional formula for `inletSmoothBoundaryCurve`. -/
theorem inletSmoothBoundaryCurve_def (L w : ℝ) (t : ℝ) :
    inletSmoothBoundaryCurve L w t =
      let z := Complex.exp ((t : ℂ) * I)
      let s := Real.smoothTransition (((5 * w * z.im) ^ 2 - w ^ 2) / (3 * w ^ 2))
      Complex.ofReal ((1 + L * s) * z.re - 3 / 2 + (L / 2) * s) +
        Complex.ofReal (5 * w * z.im) * I := by
  rfl

/-- The boundary curve `inletSmoothBoundaryCurve L w` is infinitely differentiable (`C^∞`). -/
theorem contDiff_inletSmoothBoundaryCurve (L w : ℝ) :
    ContDiff ℝ ∞ (inletSmoothBoundaryCurve L w) := by
  have hmul : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_id).mul (contDiff_const (c := I))
  exact (contDiff_inletSmoothMap L w).comp hmul.cexp

/-- For `0 ≤ L` and `0 < w`, the boundary curve `inletSmoothBoundaryCurve L w` has nonvanishing
velocity everywhere (`deriv (inletSmoothBoundaryCurve L w) t ≠ 0`). -/
theorem deriv_inletSmoothBoundaryCurve_ne_zero {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) (t : ℝ) :
    deriv (inletSmoothBoundaryCurve L w) t ≠ 0 := by
  let ψ : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * I)
  have hψ_deriv : HasDerivAt ψ (ψ t * I) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) (1 * I) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const I
    simpa [ψ, one_mul] using hlin.cexp
  have hmap_fderiv : HasFDerivAt (inletSmoothMap L w)
      (fderiv ℝ (inletSmoothMap L w) (ψ t)) (ψ t) :=
    ((contDiff_inletSmoothMap L w).differentiable (by simp) (ψ t)).hasFDerivAt
  have hγ_deriv : HasDerivAt (inletSmoothBoundaryCurve L w)
      (fderiv ℝ (inletSmoothMap L w) (ψ t) (ψ t * I)) t :=
    hmap_fderiv.comp_hasDerivAt t hψ_deriv
  have hinv_fderiv : HasFDerivAt (inletSmoothInv L w)
      (fderiv ℝ (inletSmoothInv L w) (inletSmoothBoundaryCurve L w t))
      (inletSmoothBoundaryCurve L w t) :=
    ((contDiff_inletSmoothInv hL).differentiable (by simp) _).hasFDerivAt
  have hid_comp : HasFDerivAt (inletSmoothInv L w ∘ inletSmoothMap L w)
      ((fderiv ℝ (inletSmoothInv L w) (inletSmoothBoundaryCurve L w t)).comp
        (fderiv ℝ (inletSmoothMap L w) (ψ t))) (ψ t) :=
    hinv_fderiv.comp (ψ t) hmap_fderiv
  have hcomp_eq : inletSmoothInv L w ∘ inletSmoothMap L w = id :=
    funext (inletSmoothInv_leftInv hL hw)
  have hfderiv_id :
      (fderiv ℝ (inletSmoothInv L w) (inletSmoothBoundaryCurve L w t)).comp
        (fderiv ℝ (inletSmoothMap L w) (ψ t)) = ContinuousLinearMap.id ℝ ℂ := by
    rw [hcomp_eq] at hid_comp
    exact hid_comp.unique (hasFDerivAt_id (ψ t))
  intro hzero
  have h1 : fderiv ℝ (inletSmoothInv L w) (inletSmoothBoundaryCurve L w t)
      (deriv (inletSmoothBoundaryCurve L w) t) = ψ t * I := by
    rw [hγ_deriv.deriv]
    exact DFunLike.congr_fun hfderiv_id (ψ t * I)
  rw [hzero, map_zero] at h1
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h1.symm

/-- For `0 ≤ L` and `0 < w`, `inletSmoothBoundaryCurve L w` is injective on `[0, 2π)`. -/
theorem injOn_inletSmoothBoundaryCurve {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    InjOn (inletSmoothBoundaryCurve L w) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht heq
  have hexp : Complex.exp ((s : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
    have h1 := congrArg (inletSmoothInv L w) heq
    simpa [inletSmoothBoundaryCurve, inletSmoothInv_leftInv hL hw] using h1
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : (s : ℝ) = t + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [mul_assoc] using him
  have hk0 : k = 0 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlt1 : -1 < (k : ℝ) := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hlt2 : (k : ℝ) < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have hk_int2 : k < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real
  exact hk_real

/-- For `0 ≤ L` and `0 < w`, the image of `[0, 2π]` under `inletSmoothBoundaryCurve L w` equals
`frontier (inletSmoothDomain L w)`. -/
theorem inletSmoothBoundaryCurve_image_eq_frontier {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    inletSmoothBoundaryCurve L w '' Icc 0 (2 * Real.pi) =
      frontier (inletSmoothDomain L w) := by
  have he_fr : frontier (inletSmoothDomain L w) =
      inletSmoothHomeo hL hw '' sphere (0 : ℂ) 1 := by
    rw [inletSmoothDomain, ← inletSmoothHomeo_coe hL hw,
      ← Homeomorph.image_frontier (inletSmoothHomeo hL hw) (ball (0 : ℂ) 1),
      frontier_ball (0 : ℂ) one_ne_zero]
  rw [he_fr]
  have hsphere : (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) '' Icc 0 (2 * Real.pi) =
      sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      simp [Complex.norm_exp_ofReal_mul_I]
    · intro hz
      have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      let θ : ℝ := Complex.arg z
      have harg_eq : Complex.exp ((θ : ℂ) * I) = z := by
        simpa [θ, hz_norm] using Complex.norm_mul_exp_arg_mul_I z
      by_cases hθ : 0 ≤ θ
      · refine ⟨θ, ⟨hθ, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, harg_eq⟩
      · have hθ_neg : θ < 0 := not_le.mp hθ
        refine ⟨θ + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
        dsimp only
        rw [ofReal_add, add_mul, Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * I =
          2 * Real.pi * I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
        exact harg_eq
  calc inletSmoothBoundaryCurve L w '' Icc 0 (2 * Real.pi)
      = inletSmoothHomeo hL hw '' ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) ''
          Icc 0 (2 * Real.pi)) := by
        ext u; simp [inletSmoothBoundaryCurve, inletSmoothHomeo]
    _ = inletSmoothHomeo hL hw '' sphere (0 : ℂ) 1 := by rw [hsphere]

/-- For `0 ≤ L` and `0 < w`, `inletSmoothDomain L w` is a planar Jordan domain. -/
theorem isJordanDomain_inletSmoothDomain {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    TauCeti.IsJordanDomain (inletSmoothDomain L w) where
  isOpen := by
    rw [inletSmoothDomain, ← inletSmoothHomeo_coe hL hw]
    exact (inletSmoothHomeo hL hw).isOpen_image.mpr isOpen_ball
  isConnected :=
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr zero_lt_one)).image _
      (contDiff_inletSmoothMap L w).continuous.continuousOn
  isBounded := by
    have hcomp : IsCompact (inletSmoothMap L w '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image (contDiff_inletSmoothMap L w).continuous
    exact hcomp.isBounded.subset (image_mono ball_subset_closedBall)
  isJordanCurve_frontier := by
    rw [inletSmoothDomain, ← inletSmoothHomeo_coe hL hw,
      ← Homeomorph.image_frontier (inletSmoothHomeo hL hw) (ball (0 : ℂ) 1),
      TauCeti.isJordanCurve_image_homeomorph_iff]
    exact (TauCeti.isJordanDomain_ball (0 : ℂ) zero_lt_one).isJordanCurve_frontier

private lemma closure_inletSmoothDomain {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    closure (inletSmoothDomain L w) = inletSmoothMap L w '' closedBall (0 : ℂ) 1 := by
  rw [inletSmoothDomain, ← inletSmoothHomeo_coe hL hw,
    ← (inletSmoothHomeo hL hw).image_closure (ball (0 : ℂ) 1),
    closure_ball (0 : ℂ) one_ne_zero]

/-- `closure (inletSmoothDomain L w)` lies inside `{z : ℂ | -z ∈ Complex.slitPlane}`, avoiding
the branch cut `[0, ∞)`. -/
theorem closure_inletSmoothDomain_subset_neg_slitPlane {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) :
    closure (inletSmoothDomain L w) ⊆ {z : ℂ | -z ∈ slitPlane} := by
  rw [closure_inletSmoothDomain hL hw]
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_closedBall_zero_iff] at hζ
  rw [mem_ofPred_eq, Complex.mem_slitPlane_iff]
  by_cases him : (inletSmoothMap L w ζ).im = 0
  · left
    have hζ_im : ζ.im = 0 := by
      rw [inletSmoothMap_im] at him
      exact (mul_eq_zero.mp him).resolve_left (by positivity)
    have hζ_re : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans hζ
    have hs0 : inletSmoothShift w (5 * w * ζ.im) = 0 := by
      rw [hζ_im, mul_zero]
      exact inletSmoothShift_eq_zero hw (by simp [hw.le])
    rw [neg_re, inletSmoothMap_re, hs0]
    linarith
  · right
    simpa [neg_im] using him

/-- For `1 < L` and `0 < w`, `inletSmoothDomain L w` is nonconvex. -/
theorem not_convex_inletSmoothDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    ¬ Convex ℝ (inletSmoothDomain L w) := by
  intro hconv
  have hL0 : 0 ≤ L := zero_le_one.trans hL.le
  let ζ₁ : ℂ := (1 / 2 : ℝ) + ((3 / 5 : ℝ) : ℂ) * I
  let ζ₂ : ℂ := (1 / 2 : ℝ) + ((-3 / 5 : ℝ) : ℂ) * I
  have hζ₁ : ζ₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg ζ₁), ← Complex.normSq_eq_norm_sq,
      Real.sqrt_lt' one_pos]
    simp [ζ₁, Complex.normSq_apply]
    norm_num
  have hζ₂ : ζ₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg ζ₂), ← Complex.normSq_eq_norm_sq,
      Real.sqrt_lt' one_pos]
    simp [ζ₂, Complex.normSq_apply]
    norm_num
  have hs₁ : inletSmoothShift w (5 * w * ζ₁.im) = 1 := by
    refine inletSmoothShift_eq_one hw ?_
    have him : ζ₁.im = 3 / 5 := by simp [ζ₁]
    rw [him, show 5 * w * (3 / 5 : ℝ) = 3 * w by ring, abs_of_pos (by positivity)]
    linarith
  have hs₂ : inletSmoothShift w (5 * w * ζ₂.im) = 1 := by
    refine inletSmoothShift_eq_one hw ?_
    have him : ζ₂.im = -(3 / 5) := by simp [ζ₂]; norm_num
    rw [him, show 5 * w * -(3 / 5 : ℝ) = -(3 * w) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hp₁_eq : inletSmoothMap L w ζ₁ = ((L - 1 : ℝ) : ℂ) + ((3 * w : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [inletSmoothMap_re, hs₁]
      have hre : ζ₁.re = 1 / 2 := by simp [ζ₁]
      simp [hre]; ring
    · rw [inletSmoothMap_im]
      have him : ζ₁.im = 3 / 5 := by simp [ζ₁]
      simp [him]; ring
  have hp₂_eq : inletSmoothMap L w ζ₂ = ((L - 1 : ℝ) : ℂ) + ((-3 * w : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [inletSmoothMap_re, hs₂]
      have hre : ζ₂.re = 1 / 2 := by simp [ζ₂]
      simp [hre]; ring
    · rw [inletSmoothMap_im]
      have him : ζ₂.im = -(3 / 5) := by simp [ζ₂]; norm_num
      simp [him]; ring
  have hmid : ((L - 1 : ℝ) : ℂ) ∈ inletSmoothDomain L w := by
    have h1 := hconv (⟨ζ₁, hζ₁, rfl⟩ : inletSmoothMap L w ζ₁ ∈ inletSmoothDomain L w)
      (⟨ζ₂, hζ₂, rfl⟩ : inletSmoothMap L w ζ₂ ∈ inletSmoothDomain L w)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • inletSmoothMap L w ζ₁ + (1 / 2 : ℝ) • inletSmoothMap L w ζ₂ =
        ((L - 1 : ℝ) : ℂ) := by
      rw [hp₁_eq, hp₂_eq]
      apply Complex.ext
      · simp; ring
      · simp
    rwa [hmid_eq] at h1
  have hmem_slit := closure_inletSmoothDomain_subset_neg_slitPlane hL0 hw (subset_closure hmid)
  rw [mem_ofPred_eq, Complex.mem_slitPlane_iff] at hmem_slit
  rcases hmem_slit with hre | him
  · simp only [neg_re, ofReal_re] at hre
    linarith
  · simp only [neg_im, ofReal_im, neg_zero, ne_eq, not_true_eq_false] at him

/-- For `1 < L` and `0 < w`, the polygonal U-shaped Jordan domain `inletPolygonDomain L (2 * w)`
lies inside the $C^\infty$-smooth U-shaped Jordan domain `inletSmoothDomain L w`. -/
theorem inletPolygonDomain_subset_inletSmoothDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    inletPolygonDomain L (2 * w) ⊆ inletSmoothDomain L w := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL.le
  intro z hz
  rw [mem_inletPolygonDomain_iff] at hz
  rcases hz with ⟨⟨hz_re1, hz_re2⟩, ⟨hz_im1, hz_im2⟩, hz_not⟩
  let ζ : ℂ := inletSmoothInv L w z
  have hz_eq : inletSmoothMap L w ζ = z := inletSmoothMap_rightInv hL0 hw z
  refine ⟨ζ, ?_, hz_eq⟩
  rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg ζ), ← Complex.normSq_eq_norm_sq,
    Real.sqrt_lt' one_pos, Complex.normSq_apply, ← sq, ← sq]
  have hζ_im : ζ.im ^ 2 < 16 / 25 := by
    have him_abs : |ζ.im| < 4 / 5 := by
      rw [inletSmoothInv_im, abs_div, abs_of_pos (by positivity : 0 < 5 * w),
        div_lt_iff₀ (by positivity : 0 < 5 * w)]
      rw [abs_lt]
      constructor <;> linarith
    have : ζ.im ^ 2 = |ζ.im| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg ζ.im]
  have hζ_re : ζ.re ^ 2 < 1 / 4 := by
    let s : ℝ := inletSmoothShift w z.im
    have hs0 : 0 ≤ s := inletSmoothShift_nonneg w z.im
    have hs1 : s ≤ 1 := inletSmoothShift_le_one w z.im
    have hden : 0 < 1 + L * s := one_add_mul_inletSmoothShift_pos hL0 z.im
    have hnum_abs : |z.re + 3 / 2 - (L / 2) * s| < (1 + L * s) / 2 := by
      rw [abs_lt]
      by_cases hre_ge : -1 ≤ z.re
      · have him_out : ¬ (z.im ∈ Icc (-(2 * w)) (2 * w)) := fun him ↦
          hz_not ⟨hre_ge, by simpa using him⟩
        have habs_im : 2 * w ≤ |z.im| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at him_out
          rcases him_out with hlt | hlt
          · exact (neg_le_abs z.im).trans' (by linarith)
          · exact (le_abs_self _).trans' hlt.le
        have hs_eq : s = 1 := inletSmoothShift_eq_one hw habs_im
        rw [hs_eq, mul_one]
        constructor <;> linarith
      · have hre_lt : z.re < -1 := not_le.mp hre_ge
        constructor <;> nlinarith
    have hre_abs : |ζ.re| < 1 / 2 := by
      rw [inletSmoothInv_re, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
      dsimp only [s] at hnum_abs
      linarith
    have : ζ.re ^ 2 = |ζ.re| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg ζ.re]
  linarith

/-- On the closure of the $C^\infty$-smooth nonconvex U-shaped Jordan domain `inletSmoothDomain L w`
(`1 < L`, `0 < w`), for `f(z) = (-z) ^ (1 / 2 : ℂ)`:
(a) type-`(n, n)` rational approximants achieve geometric convergence `O(q ^ (2 * n))` with `q < 1`;
(b) polynomial approximants converge exponentially at rate `O(r^(-n))` for every
    `1 < r < ‖exteriorConformalMap (inletSmoothDomain L w) 0‖`, and convergence at rate
    `O(R^(-n))` is strictly obstructed for every
    `R > ‖exteriorConformalMap (inletSmoothDomain L w) 0‖ > 1`;
(c) `‖exteriorConformalMap (inletSmoothDomain L w) 0‖` satisfies the explicit exponential inlet
    bound inherited from `inletPolygonDomain L (2 * w) ⊆ inletSmoothDomain L w`. -/
theorem fig6_smooth_inlet_sqrt_neg_witness {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    let D := inletSmoothDomain L w
    let q := supNormOn (closure D)
      (fun z ↦ (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ)))
    (q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
      ratBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * q ^ (2 * n)) ∧
    (1 < ‖exteriorConformalMap D 0‖ ∧
      (∀ r : ℝ, 1 < r → r < ‖exteriorConformalMap D 0‖ →
        ∃ M > (0 : ℝ), ∀ n : ℕ,
          polyBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ M * r ^ (-(n : ℤ))) ∧
      (∀ R : ℝ, ‖exteriorConformalMap D 0‖ < R →
        ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
          polyBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ M * R ^ (-(n : ℤ)))) ∧
    ‖exteriorConformalMap D 0‖ ≤
      Real.exp (Real.sqrt 2 *
        Real.log (2 * (L + 4 * w + 1) / min (1 / 2) (4 * w) + 1) *
        Real.cosh (Real.pi / (8 * w)) / Real.cosh (Real.pi * L / (8 * w))) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL.le
  let D := inletSmoothDomain L w
  have hD : TauCeti.IsJordanDomain D := isJordanDomain_inletSmoothDomain hL0 hw
  have hK_slit : closure D ⊆ {z : ℂ | -z ∈ slitPlane} :=
    closure_inletSmoothDomain_subset_neg_slitPlane hL0 hw
  have h0_compl_cl : (0 : ℂ) ∈ (closure D)ᶜ := fun h0 ↦ by
    have hs := hK_slit h0
    simp [Complex.mem_slitPlane_iff] at hs
  have hsub : inletPolygonDomain L (2 * w) ⊆ D :=
    inletPolygonDomain_subset_inletSmoothDomain hL hw
  have hrate := inlet_superset_rate_bound hD hL (by positivity : 0 < 2 * w) hsub h0_compl_cl
  have hf_cont : ContinuousOn (fun z : ℂ ↦ (-z) ^ (1 / 2 : ℂ)) (closure D) :=
    continuous_neg.continuousOn.cpow_const fun z hz ↦ hK_slit hz
  have hsq : ∀ z ∈ D, ((-z) ^ (1 / 2 : ℂ)) ^ 2 = -(z - 0) := fun z _ ↦ by
    have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
    rw [hhalf, cpow_ofNat_inv_pow, sub_zero]
  refine ⟨ratBestError_neg_cpow_half_le hD.isCompact_closure hK_slit,
    ⟨hrate.1, polyBestError_le_of_sqrt_branch hD h0_compl_cl hf_cont hsq,
      not_polyBestError_decay_faster_than_sqrt_branch hD h0_compl_cl hf_cont hsq⟩, ?_⟩
  simpa only [show 2 * (2 * w) = 4 * w by ring, show 4 * (2 * w) = 8 * w by ring] using hrate.2.2

/-- As inlet length `L → ∞`, the polynomial convergence threshold
`‖exteriorConformalMap (inletSmoothDomain L w) 0‖` of the $C^\infty$-smooth U-shaped Jordan domain
converges to `1`. -/
theorem fig6_smooth_inlet_rate_tendsto_one {w : ℝ} (hw : 0 < w) :
    Tendsto (fun L : ℝ ↦ ‖exteriorConformalMap (inletSmoothDomain L w) 0‖) atTop (𝓝 1) := by
  refine inlet_superset_rate_tendsto_one (by positivity : 0 < 2 * w) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : 0 ≤ L := zero_le_one.trans hL.le
  refine ⟨isJordanDomain_inletSmoothDomain hL0 hw,
    inletPolygonDomain_subset_inletSmoothDomain hL hw, ?_⟩
  intro h0
  have hs := closure_inletSmoothDomain_subset_neg_slitPlane hL0 hw h0
  simp [Complex.mem_slitPlane_iff] at hs

end Papers.arxiv_2501_00902

end
