module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20219.Defs

/-!
# Curvature Properties and Equivalence Between LSUC and $L$-$\mathrm{QG}^+$

Structural properties of sharp minima, self-boundedness, local star upper curvature (LSUC), and
quadratic upper boundedness ($L$-$\mathrm{QG}^+$) from Orabona and D'Orazio (`arXiv:2505.20219v2`).

## Main declarations

* `Papers.arxiv_2505_20219.not_differentiableAt_of_hasSharpMin`,
  `Papers.arxiv_2505_20219.sharpMin_le_lipschitz`: non-differentiability at an $s$-sharp
  minimizer and the bound `s ≤ G` under $G$-Lipschitzness on nontrivial spaces.
* `Papers.arxiv_2505_20219.isSelfBounded_of_hasLipschitzGrad`: $L$-smooth functions bounded
  below are $L$-self-bounded.
* `Papers.arxiv_2505_20219.convexOn_of_forall_subdifferential_nonempty`,
  `Papers.arxiv_2505_20219.convexOn_of_forall_hasLSUCAtSubgrad`,
  `Papers.arxiv_2505_20219.inner_sub_le_of_convexOn_hasLipschitzGrad`,
  `Papers.arxiv_2505_20219.hasLSUCAt_of_convexOn_hasLipschitzGrad`: convexity from everywhere
  nonempty subdifferentials or LSUC subgradients, co-coercivity of convex $L$-smooth functions,
  and global $L$-LSUC for convex $L$-smooth functions.
* `Papers.arxiv_2505_20219.fig1_example_witness`: verification that
  `f x = |x + 2| + x ^ 2 / 2` has unique global minimizer `-1`, is convex, `2`-LSUC, and
  `9`-self-bounded, yet is neither differentiable at `-2` nor $L$-smooth.
* `Papers.arxiv_2505_20219.hasLSUCAt_of_isQuadUpperBounded`,
  `Papers.arxiv_2505_20219.sub_le_half_mul_norm_sub_sq_of_hasLSUCAt`,
  `Papers.arxiv_2505_20219.sub_sInf_le_infDist_sq_of_forall_hasLSUCAt`,
  `Papers.arxiv_2505_20219.exists_isMinOn_infDist_eq`,
  `Papers.arxiv_2505_20219.sub_sInf_le_infDist_sq_of_convexOn_hasLSUCAt`,
  `Papers.arxiv_2505_20219.isQuadUpperBounded_iff_forall_hasLSUCAt_of_convexOn`:
  equivalence between $L$-$\mathrm{QG}^+$ and global $L$-LSUC, and local quadratic upper growth
  from local LSUC.

## Source correspondence

Read against `main.tex` (`arXiv:2505.20219v2`):

* Section 3 (`main.tex:216-217`, `226`): sharp minimum remarks and smoothness-to-self-boundedness.
* Section 4 (`main.tex:242-271`, `fig:ineq`): LSUC convexity/smoothness remarks and Figure 1
  nonsmooth `2`-LSUC, `9`-self-bounded witness `f(x) = |x + 2| + x^2 / 2`.
* Appendix B (`sec:equivalence`, `main.tex:1003-1055`): equivalence between global $L$-LSUC and
  $L$-$\mathrm{QG}^+$, plus local $\lambda_x$-LSUC upper growth.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### Sharp minima remarks -/

section SharpMin

variable {H : Type*} [NormedAddCommGroup H]

/-- A function with an `s`-sharp minimum at `xStar` on a nontrivial normed real space cannot be
Fréchet differentiable at `xStar`. -/
theorem not_differentiableAt_of_hasSharpMin [NormedSpace ℝ H] [Nontrivial H]
    {f : H → ℝ} {xStar : H} {s : ℝ} (hs : HasSharpMin f xStar s) :
    ¬ DifferentiableAt ℝ f xStar := by
  intro hd
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set L : H →L[ℝ] ℝ := fderiv ℝ f xStar
  have hbound : ∀ᶠ y in 𝓝 xStar, ‖f y - f xStar - L (y - xStar)‖ ≤ (s / 2) * ‖y - xStar‖ :=
    hd.hasFDerivAt.isLittleO.bound (half_pos hs.pos)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδpos, hδ⟩ := hbound
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := δ / (2 * ‖v‖)
  have htpos : 0 < t := div_pos hδpos (by positivity)
  have hdist_pos : dist (xStar + t • v) xStar < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have hmul : t * ‖v‖ = δ / 2 := by
      dsimp only [t]
      field_simp [hvpos.ne']
    linarith
  have hdist_neg : dist (xStar - t • v) xStar < δ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le]
    have hmul : t * ‖v‖ = δ / 2 := by
      dsimp only [t]
      field_simp [hvpos.ne']
    linarith
  have hplus := hδ hdist_pos
  have hminus := hδ hdist_neg
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg htpos.le,
    Real.norm_eq_abs, abs_le] at hplus
  rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul,
    Real.norm_of_nonneg htpos.le, Real.norm_eq_abs, abs_le] at hminus
  have hs_plus : s * (t * ‖v‖) ≤ f (xStar + t • v) - f xStar := by
    simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] using hs.le (xStar + t • v)
  have hs_minus : s * (t * ‖v‖) ≤ f (xStar - t • v) - f xStar := by
    simpa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le] using
      hs.le (xStar - t • v)
  have hstv : 0 < s * (t * ‖v‖) := mul_pos hs.pos (mul_pos htpos hvpos)
  linarith [hplus.2, hminus.2]

/-- If `f` has an `s`-sharp minimum at `xStar` on a nontrivial normed group and is `G`-Lipschitz,
then `s ≤ G`. -/
theorem sharpMin_le_lipschitz [Nontrivial H] {f : H → ℝ} {xStar : H} {s G : ℝ}
    (hs : HasSharpMin f xStar s) (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖) : s ≤ G := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : s * ‖v‖ ≤ f (xStar + v) - f xStar := by
    simpa [add_sub_cancel_left] using hs.le (xStar + v)
  have h2 : f (xStar + v) - f xStar ≤ G * ‖v‖ := by
    have habs := hlip (xStar + v) xStar
    rw [add_sub_cancel_left] at habs
    exact (le_abs_self _).trans habs
  exact le_of_mul_le_mul_right (h1.trans h2) hvpos

end SharpMin

/-! ### Smoothness implies self-boundedness -/

section SmoothSelfBounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eq_grad_of_hasFDerivAt_of_mem_subdifferential {f : H → ℝ} {G : H → H} {x g : H}
    (hf : HasFDerivAt f (innerSL ℝ (G x)) x)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    g = G x := by
  have hdom : ∀ᶠ x' in 𝓝 x, (f x' : EReal) ≠ ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
  have hf' : HasFDerivAt (fun x' ↦ ((f x' : EReal)).toReal) (innerSL ℝ (G x)) x := by
    simpa only [EReal.toReal_coe] using hf
  have happly := TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential (innerₗ H) hg hdom hf'
  have hzero : ⟪G x - g, G x - g⟫ = 0 := by
    have h1 := happly (G x - g)
    rw [innerSL_apply_apply, innerₗ_apply_apply] at h1
    rw [inner_sub_left, h1, real_inner_comm]
    exact sub_self _
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

/-- Every `L`-smooth function bounded below on a real inner product space is `L`-self-bounded. -/
theorem isSelfBounded_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {G : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f G) (hbdd : BddBelow (range f)) :
    IsSelfBounded f L := by
  rw [isSelfBounded_iff]
  refine ⟨hsmooth.nonneg, hbdd, fun x g hg ↦ ?_⟩
  have hge : g = G x := eq_grad_of_hasFDerivAt_of_mem_subdifferential (hsmooth.hasFDerivAt x) hg
  subst hge
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_mul]
    by_contra hlt
    have hpos : 0 < ‖G x‖ ^ 2 := lt_of_not_ge hlt
    set t : ℝ := (f x - sInf (range f) + 1) / ‖G x‖ ^ 2
    set y : H := x - t • G x
    have hlow : sInf (range f) ≤ f y := csInf_le hbdd ⟨y, rfl⟩
    have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [← hL0, zero_div, zero_mul, add_zero] at hupp
    have hinner : ⟪G x, y - x⟫ = -(f x - sInf (range f) + 1) := by
      have hgn : ‖G x‖ ≠ 0 := fun h ↦ by simp [h] at hpos
      dsimp only [y]
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp only [t]
      field_simp [hgn]
    linarith
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (hsmooth.apply_le_add_inner_add_div_norm_sq x) (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)

/-- Direct quadratic-upper-bound bridge (`main.tex:208, 226`): any Fréchet-differentiable function
bounded below satisfying `f y ≤ f x + ⟪G x, y - x⟫ + (L / 2) * ‖x - y‖ ^ 2` (`0 ≤ L`) is
`L`-self-bounded. -/
theorem isSelfBounded_of_quad_upper_bound {L : ℝ} {f : H → ℝ} {G : H → H} (hL : 0 ≤ L)
    (hfderiv : ∀ x : H, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hquad : ∀ x y : H, f y ≤ f x + ⟪G x, y - x⟫ + (L / 2) * ‖x - y‖ ^ 2)
    (hbdd : BddBelow (range f)) :
    IsSelfBounded f L := by
  rw [isSelfBounded_iff]
  refine ⟨hL, hbdd, fun x g hg ↦ ?_⟩
  have hge : g = G x := eq_grad_of_hasFDerivAt_of_mem_subdifferential (hfderiv x) hg
  subst hge
  rcases hL.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_mul]
    by_contra hlt
    have hpos : 0 < ‖G x‖ ^ 2 := lt_of_not_ge hlt
    set t : ℝ := (f x - sInf (range f) + 1) / ‖G x‖ ^ 2
    set y : H := x - t • G x
    have hlow : sInf (range f) ≤ f y := csInf_le hbdd ⟨y, rfl⟩
    have hupp := hquad x y
    rw [← hL0, zero_div, zero_mul, add_zero] at hupp
    have hinner : ⟪G x, y - x⟫ = -(f x - sInf (range f) + 1) := by
      have hgn : ‖G x‖ ≠ 0 := fun h ↦ by simp [h] at hpos
      dsimp only [y]
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp only [t]; field_simp [hgn]
    linarith
  · refine TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos (fun y ↦ ?_)
      (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    simpa only [norm_sub_rev] using hquad x y

/-- Equivalence of `main.tex:208`'s quadratic-upper-bound `L`-smoothness with
`TauCeti.HasLipschitzGrad L f G` for convex functions (`Nesterov04`, Theorem 2.1.5). -/
theorem hasLipschitzGrad_of_convexOn_quad_upper_bound {L : ℝ} {f : H → ℝ} {G : H → H}
    (hL : 0 ≤ L) (hconv : ConvexOn ℝ univ f)
    (hfderiv : ∀ x : H, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hquad : ∀ x y : H, f y ≤ f x + ⟪G x, y - x⟫ + (L / 2) * ‖x - y‖ ^ 2) :
    TauCeti.HasLipschitzGrad L f G := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, hfderiv, fun x y ↦ ?_⟩
  rcases hL.eq_or_lt with hL0 | hLpos
  · rw [← hL0, zero_mul]
    have haff : ∀ z : H, f z = f 0 + ⟪G 0, z⟫ := fun z ↦ by
      have h1 := hconv.add_inner_le_of_hasFDerivAt (hfderiv 0) z
      have h2 := hquad 0 z
      rw [← hL0, zero_div, zero_mul, add_zero, sub_zero] at h2
      rw [sub_zero] at h1
      linarith
    have hgx : ∀ z : H, G z = G 0 := fun z ↦ by
      have hd1 : HasFDerivAt (fun w : H ↦ f 0 + ⟪G 0, w⟫) (innerSL ℝ (G 0)) z := by
        simpa using ((innerSL ℝ (G 0)).hasFDerivAt (x := z)).const_add (f 0)
      have heq_f : f = fun w : H ↦ f 0 + ⟪G 0, w⟫ := funext haff
      have hd2 : HasFDerivAt (fun w : H ↦ f 0 + ⟪G 0, w⟫) (innerSL ℝ (G z)) z := heq_f ▸ hfderiv z
      have hclm := hd2.unique hd1
      have happly := ContinuousLinearMap.ext_iff.mp hclm (G z - G 0)
      simp only [innerSL_apply_apply] at happly
      have h0 : ⟪G z - G 0, G z - G 0⟫ = 0 := by rw [inner_sub_left, happly, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    rw [hgx x, hgx y, sub_self, norm_zero]
  · have hbound : ∀ u v : H, ‖G u - G v‖ ^ 2 ≤ 2 * L * (f u - f v - ⟪G v, u - v⟫) := fun u v ↦ by
      let h : H → ℝ := fun w ↦ f w - f v - ⟪G v, w - v⟫
      have hlow : ∀ w : H, 0 ≤ h w := fun w ↦ by
        have hc := hconv.add_inner_le_of_hasFDerivAt (hfderiv v) w
        dsimp only [h]; linarith
      have hup : ∀ w : H, h w ≤ h u + ⟪G u - G v, w - u⟫ + L / 2 * ‖w - u‖ ^ 2 := fun w ↦ by
        have hq := hquad u w
        rw [norm_sub_rev u w] at hq
        have hin : ⟪G u - G v, w - u⟫ = ⟪G u, w - u⟫ - (⟪G v, w - v⟫ - ⟪G v, u - v⟫) := by
          rw [inner_sub_left, ← inner_sub_right, sub_sub_sub_cancel_right]
        dsimp only [h]; linarith
      simpa [h] using TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos hup hlow
    have hsum := add_le_add (hbound x y) (hbound y x)
    have hinner_symm : (f x - f y - ⟪G y, x - y⟫) + (f y - f x - ⟪G x, y - x⟫) =
        ⟪G x - G y, x - y⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    have h2 : ‖G x - G y‖ ^ 2 ≤ L * (‖G x - G y‖ * ‖x - y‖) := by
      rw [norm_sub_rev (G y) (G x), ← mul_add, hinner_symm] at hsum
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (G x - G y) (x - y))
        (by positivity : 0 ≤ 2 * L)
      linarith [show 2 * L * (‖G x - G y‖ * ‖x - y‖) = 2 * (L * (‖G x - G y‖ * ‖x - y‖)) by ring]
    rcases eq_or_ne (G x - G y) 0 with h0 | hne
    · rw [h0, norm_zero]; positivity
    · have hpos : 0 < ‖G x - G y‖ := norm_pos_iff.mpr hne
      exact le_of_mul_le_mul_left (by linarith [sq ‖G x - G y‖]) hpos

end SmoothSelfBounded

/-! ### LSUC properties, smoothness bridge, and Figure 1 witness -/

section LSUCProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a real-valued function on a real inner product space has a nonempty subdifferential at every
point, then it is globally convex on `Set.univ`. -/
theorem convexOn_of_forall_subdifferential_nonempty {f : H → ℝ}
    (hsub : ∀ y : H,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y).Nonempty) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  obtain ⟨g, hg⟩ := hsub z
  have hx := apply_add_inner_le_of_mem_subdifferential hg x
  have hy := apply_add_inner_le_of_mem_subdifferential hg y
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    dsimp only [z]
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul, sub_self]
  have hcomb : a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
  have hmulx : a * f z + a * ⟪g, x - z⟫ ≤ a * f x := by
    have := mul_le_mul_of_nonneg_left hx ha
    linarith
  have hmuly : b * f z + b * ⟪g, y - z⟫ ≤ b * f y := by
    have := mul_le_mul_of_nonneg_left hy hb
    linarith
  calc f (a • x + b • y) = (a + b) * f z := by rw [hab, one_mul]
    _ = a * f z + b * f z + (a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫) := by rw [hcomb]; ring
    _ ≤ a * f x + b * f y := by linarith

/-- If at every point `y` there exist a subgradient `g ∈ ∂f(y)` and `lam > 0` witnessing
`HasLSUCAtSubgrad f xStar y g lam`, then `f` is convex on `Set.univ`. -/
theorem convexOn_of_forall_hasLSUCAtSubgrad {f : H → ℝ} {xStar : H}
    (hlsuc : ∀ y : H, ∃ (g : H) (lam : ℝ), HasLSUCAtSubgrad f xStar y g lam) :
    ConvexOn ℝ univ f := by
  refine convexOn_of_forall_subdifferential_nonempty fun y ↦ ?_
  obtain ⟨g, _, h⟩ := hlsuc y
  exact ⟨g, (hasLSUCAtSubgrad_iff.mp h).2.1⟩

/-- Co-coercivity of convex `L`-smooth functions (`0 < L`):
`(1 / (2 * L)) * ‖G x - G y‖ ^ 2 ≤ f x - f y - ⟪G y, x - y⟫` for all `x, y`. -/
theorem inner_sub_le_of_convexOn_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {G : H → H}
    (hconv : ConvexOn ℝ univ f) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f G)
    (x y : H) :
    (1 / (2 * L)) * ‖G x - G y‖ ^ 2 ≤ f x - f y - ⟪G y, x - y⟫ := by
  let h : H → ℝ := fun z ↦ f z - f y - ⟪G y, z - y⟫
  have hmin : IsMinOn h univ y := by
    intro z _
    have hc := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z
    change f y - f y - ⟪G y, y - y⟫ ≤ f z - f y - ⟪G y, z - y⟫
    rw [sub_self, sub_self, inner_zero_right, sub_zero]
    linarith
  have hgrad_h : ∀ z : H, HasFDerivAt h (innerSL ℝ (G z - G y)) z := by
    intro z
    have h1 := (hsmooth.hasFDerivAt z).sub_const (f y)
    have haff : HasFDerivAt (fun w : H ↦ ⟪G y, w - y⟫) (innerSL ℝ (G y)) z := by
      have hid := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
      have hlin := (innerSL ℝ (G y)).hasFDerivAt.comp z hid
      simpa only [Function.comp_def, id_eq, innerSL_apply_apply,
        ContinuousLinearMap.comp_id] using hlin
    have h2 := h1.sub haff
    refine h2.congr_fderiv ?_
    ext w
    simp
  have hsmooth_h : TauCeti.HasLipschitzGrad L h (fun z ↦ G z - G y) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨hL.le, hgrad_h, fun z₁ z₂ ↦ ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hsmooth.lipschitz z₁ z₂
  have hself := hsmooth_h.norm_grad_sq_le_two_mul_sub_of_isMin hmin x
  have hy0 : h y = 0 := by simp [h]
  rw [hy0, sub_zero] at hself
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Every convex `L`-smooth function (`0 < L`) with global minimizer `xStar` satisfies
`HasLSUCAt f xStar y L` at every point `y`. -/
theorem hasLSUCAt_of_convexOn_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {G : H → H} {xStar : H}
    (hconv : ConvexOn ℝ univ f) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f G)
    (hmin : IsMinOn f univ xStar) (y : H) :
    HasLSUCAt f xStar y L := by
  rw [hasLSUCAt_iff]
  refine ⟨hL, fun g hg ↦ ?_⟩
  have hge : g = G y := eq_grad_of_hasFDerivAt_of_mem_subdifferential (hsmooth.hasFDerivAt y) hg
  subst hge
  have hcoco := inner_sub_le_of_convexOn_hasLipschitzGrad hconv hL hsmooth xStar y
  rwa [hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg] at hcoco

end LSUCProperties

section Fig1Witness

private lemma fig1_sub_min (x : ℝ) :
    (3 / 2 : ℝ) ≤ |x + 2| + x ^ 2 / 2 := by
  by_cases hx : -2 ≤ x
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (x + 1)]
  · rw [abs_of_neg (by linarith)]
    nlinarith [sq_nonneg (x - 1)]

private lemma fig1_mem_subdifferential_of_gt {y g : ℝ} (hy : -2 < y)
    (hg : g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun z : ℝ ↦ ((|z + 2| + z ^ 2 / 2 : ℝ) : EReal)) y) :
    g = y + 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  set d : ℝ := (y + 2) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set eps : ℝ := min d ((y + 1 - g) / 2)
    have heps : 0 < eps := lt_min hd (by linarith)
    have h3 := hg (y - eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h3
    have hy_eps : 0 ≤ y - eps + 2 := by
      have : eps ≤ d := min_le_left _ _
      dsimp only [d] at this
      linarith
    rw [abs_of_nonneg hy_eps, abs_of_nonneg (by linarith : 0 ≤ y + 2)] at h3
    have hmul : (y + 1 - g) * eps ≤ eps * (eps / 2) := by nlinarith
    have heps_le : y + 1 - g ≤ eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    have : eps ≤ (y + 1 - g) / 2 := min_le_right _ _
    linarith
  · set eps : ℝ := (g - (y + 1)) / 2
    have heps : 0 < eps := by dsimp only [eps]; linarith
    have h3 := hg (y + eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h3
    rw [abs_of_nonneg (by linarith : 0 ≤ y + eps + 2),
      abs_of_nonneg (by linarith : 0 ≤ y + 2)] at h3
    have hmul : eps * g ≤ eps * (y + 1 + eps / 2) := by nlinarith
    have heps_le : g ≤ y + 1 + eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    dsimp only [eps] at heps_le
    linarith

private lemma fig1_mem_subdifferential_of_lt {y g : ℝ} (hy : y < -2)
    (hg : g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun z : ℝ ↦ ((|z + 2| + z ^ 2 / 2 : ℝ) : EReal)) y) :
    g = y - 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  set d : ℝ := -(y + 2) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set eps : ℝ := (y - 1 - g) / 2
    have heps : 0 < eps := by dsimp only [eps]; linarith
    have h3 := hg (y - eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h3
    rw [abs_of_neg (by linarith : y - eps + 2 < 0),
      abs_of_neg (by linarith : y + 2 < 0)] at h3
    have hmul : (y - 1 - g) * eps ≤ eps * (eps / 2) := by nlinarith
    have heps_le : y - 1 - g ≤ eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    dsimp only [eps] at heps_le
    linarith
  · set eps : ℝ := min d ((g - (y - 1)) / 2)
    have heps : 0 < eps := lt_min hd (by linarith)
    have h3 := hg (y + eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h3
    have hy_eps : y + eps + 2 < 0 := by
      have : eps ≤ d := min_le_left _ _
      dsimp only [d] at this
      linarith
    rw [abs_of_neg hy_eps, abs_of_neg (by linarith : y + 2 < 0)] at h3
    have hmul : g * eps ≤ (y - 1) * eps + eps ^ 2 / 2 := by nlinarith
    have heps_le : g ≤ y - 1 + eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    have : eps ≤ (g - (y - 1)) / 2 := min_le_right _ _
    linarith

private lemma fig1_mem_subdifferential_at_neg_two {g : ℝ}
    (hg : g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun z : ℝ ↦ ((|z + 2| + z ^ 2 / 2 : ℝ) : EReal)) (-2)) :
    -3 ≤ g ∧ g ≤ -1 := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  constructor
  · by_contra hlt
    push Not at hlt
    set eps : ℝ := (-3 - g) / 2
    have heps : 0 < eps := by dsimp only [eps]; linarith
    have h1 := hg (-2 - eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h1
    rw [abs_of_neg (by linarith : -2 - eps + 2 < 0),
      show |(-2 : ℝ) + 2| = 0 by norm_num] at h1
    have hmul : (-3 - g) * eps ≤ eps * (eps / 2) := by nlinarith
    have heps_le : -3 - g ≤ eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    dsimp only [eps] at heps_le
    linarith
  · by_contra hgt
    push Not at hgt
    set eps : ℝ := (g - (-1)) / 2
    have heps : 0 < eps := by dsimp only [eps]; linarith
    have h1 := hg (-2 + eps)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ -2 + eps + 2),
      show |(-2 : ℝ) + 2| = 0 by norm_num] at h1
    have hmul : (g - (-1)) * eps ≤ eps * (eps / 2) := by nlinarith
    have heps_le : g - (-1) ≤ eps / 2 := le_of_mul_le_mul_right (by linarith) heps
    dsimp only [eps] at heps_le
    linarith

/-- Nonsmooth witness `f x = |x + 2| + x ^ 2 / 2`: it has unique global minimizer `-1`, is convex
on `ℝ`, is `2`-LSUC around every point with respect to `-1`, and is `9`-self-bounded, yet is
neither differentiable at `-2` nor `L`-smooth for any `L` and `G`. -/
theorem fig1_example_witness :
    let f : ℝ → ℝ := fun x ↦ |x + 2| + x ^ 2 / 2
    IsMinOn f univ (-1) ∧
      (∀ y : ℝ, IsMinOn f univ y → y = -1) ∧
      ConvexOn ℝ univ f ∧
      (∀ y : ℝ, HasLSUCAt f (-1) y 2) ∧
      IsSelfBounded f 9 ∧
      ¬ DifferentiableAt ℝ f (-2) ∧
      (∀ (L : ℝ) (G : ℝ → ℝ), ¬ TauCeti.HasLipschitzGrad L f G) := by
  intro f
  have hf_min_val : f (-1) = 3 / 2 := by
    dsimp only [f]
    norm_num
  have hmin : IsMinOn f univ (-1) := by
    intro x _
    change f (-1) ≤ f x
    rw [hf_min_val]
    exact fig1_sub_min x
  have huniq : ∀ y : ℝ, IsMinOn f univ y → y = -1 := by
    intro y hy
    have hle : f y ≤ f (-1) := hy (mem_univ (-1))
    rw [hf_min_val] at hle
    dsimp only [f] at hle
    by_cases hy2 : -2 ≤ y
    · rw [abs_of_nonneg (by linarith)] at hle
      have hsq : (y + 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (y + 1)]
    · rw [abs_of_neg (by linarith)] at hle
      nlinarith [sq_nonneg (y - 1)]
  have hconv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]
    have habs : |a • x + b • y + 2| ≤ a * |x + 2| + b * |y + 2| := by
      have heq : a • x + b • y + 2 = a * (x + 2) + b * (y + 2) := by
        calc a • x + b • y + 2 = a * x + b * y + (a + b) * 2 := by rw [hab]; simp
          _ = a * (x + 2) + b * (y + 2) := by ring
      calc |a • x + b • y + 2| = |a * (x + 2) + b * (y + 2)| := by rw [heq]
        _ ≤ |a * (x + 2)| + |b * (y + 2)| := abs_add_le _ _
        _ = a * |x + 2| + b * |y + 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : (a • x + b • y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
      have hdiff :
          a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
            a * b * (x - y) ^ 2 / 2 := by
        calc a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) / 2 - (a * x + b * y) ^ 2 / 2 := by
                rw [hab, one_mul]; ring
          _ = a * b * (x - y) ^ 2 / 2 := by ring
      have hnonneg : 0 ≤ a * b * (x - y) ^ 2 / 2 := by positivity
      simp only [smul_eq_mul]
      linarith
    simp only [smul_eq_mul] at habs hsq ⊢
    linarith
  have hlsuc : ∀ y : ℝ, HasLSUCAt f (-1) y 2 := by
    intro y
    rw [hasLSUCAt_iff]
    refine ⟨by norm_num, fun g hg ↦ ?_⟩
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, sq_abs]
    dsimp only [f] at hg ⊢
    rw [show |(-1 : ℝ) + 2| + (-1 : ℝ) ^ 2 / 2 = 3 / 2 by norm_num]
    rcases lt_trichotomy y (-2) with hy_lt | rfl | hy_gt
    · have hge := fig1_mem_subdifferential_of_lt hy_lt hg
      subst hge
      rw [abs_of_neg (by linarith)]
      nlinarith [sq_nonneg (y + 3)]
    · obtain ⟨hg1, hg2⟩ := fig1_mem_subdifferential_at_neg_two hg
      rw [show |(-2 : ℝ) + 2| = 0 by norm_num]
      nlinarith [sq_nonneg (g + 2)]
    · have hge := fig1_mem_subdifferential_of_gt hy_gt hg
      subst hge
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (y + 1)]
  have hbdd : BddBelow (range f) := ⟨3 / 2, fun _ ⟨x, hx⟩ ↦ hx ▸ fig1_sub_min x⟩
  have hinf : sInf (range f) = 3 / 2 := by
    apply le_antisymm
    · rw [← hf_min_val]
      exact csInf_le hbdd ⟨-1, rfl⟩
    · exact le_csInf (range_nonempty f) fun _ ⟨x, hx⟩ ↦ hx ▸ fig1_sub_min x
  have hself : IsSelfBounded f 9 := by
    rw [isSelfBounded_iff]
    refine ⟨by norm_num, hbdd, fun y g hg ↦ ?_⟩
    rw [hinf, Real.norm_eq_abs, sq_abs]
    dsimp only [f] at hg ⊢
    rcases lt_trichotomy y (-2) with hy_lt | rfl | hy_gt
    · have hge := fig1_mem_subdifferential_of_lt hy_lt hg
      subst hge
      rw [abs_of_neg (by linarith)]
      have hfac : (y - 4) * (y + 2) > 0 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith
    · obtain ⟨hg1, hg2⟩ := fig1_mem_subdifferential_at_neg_two hg
      rw [show |(-2 : ℝ) + 2| = 0 by norm_num]
      nlinarith
    · have hge := fig1_mem_subdifferential_of_gt hy_gt hg
      subst hge
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (y + 1)]
  have hneg3 : (-3 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (f z : EReal)) (-2) := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]
    dsimp only [f]
    rw [show |(-2 : ℝ) + 2| + (-2 : ℝ) ^ 2 / 2 = 2 by norm_num]
    by_cases hz : -2 ≤ z
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (z + 2)]
    · rw [abs_of_neg (by linarith)]
      nlinarith [sq_nonneg (z + 2)]
  have hneg1 : (-1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (f z : EReal)) (-2) := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]
    dsimp only [f]
    rw [show |(-2 : ℝ) + 2| + (-2 : ℝ) ^ 2 / 2 = 2 by norm_num]
    by_cases hz : -2 ≤ z
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (z + 2)]
    · rw [abs_of_neg (by linarith)]
      nlinarith [sq_nonneg (z + 2)]
  have hndiff : ¬ DifferentiableAt ℝ f (-2) := by
    intro hd
    have h1 := eq_gradient_of_mem_subdifferential hneg3 hd
    have h2 := eq_gradient_of_mem_subdifferential hneg1 hd
    linarith
  have hnsmooth : ∀ (L : ℝ) (G : ℝ → ℝ), ¬ TauCeti.HasLipschitzGrad L f G := by
    intro L G hsm
    exact hndiff (hsm.hasFDerivAt (-2)).differentiableAt
  exact ⟨hmin, huniq, hconv, hlsuc, hself, hndiff, hnsmooth⟩

end Fig1Witness

/-! ### Equivalence between LSUC and $L$-$\mathrm{QG}^+$ -/

section Equivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every $L$-$\mathrm{QG}^+$ function (`0 < L`) with a global minimizer `xStar` satisfies
`HasLSUCAt f xStar y L` at every point `y`. -/
theorem hasLSUCAt_of_isQuadUpperBounded {L : ℝ} {f : H → ℝ} {xStar : H} (hL : 0 < L)
    (hq : IsQuadUpperBounded f L) (hmin : IsMinOn f univ xStar) (y : H) :
    HasLSUCAt f xStar y L := by
  rw [isQuadUpperBounded_iff] at hq
  rcases hq with ⟨_, hbdd, _, hqg⟩
  have hinf : sInf (range f) = f xStar := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨xStar, rfl⟩
    · exact le_csInf (range_nonempty f) fun _ ⟨z, hz⟩ ↦ hz ▸ hmin (mem_univ z)
  rw [hasLSUCAt_iff]
  refine ⟨hL, fun g hg ↦ ?_⟩
  set x : H := xStar + L⁻¹ • g
  have hsub := apply_add_inner_le_of_mem_subdifferential hg x
  have hup := hqg x
  rw [hinf] at hup
  have hmem : xStar ∈ {z : H | IsMinOn f univ z} := hmin
  have hdist : Metric.infDist x {z : H | IsMinOn f univ z} ≤ dist x xStar :=
    Metric.infDist_le_dist_of_mem hmem
  have hdist_eq : dist x xStar = L⁻¹ * ‖g‖ := by
    dsimp only [x]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  have hsq_bound :
      (L / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2 ≤ (1 / (2 * L)) * ‖g‖ ^ 2 := by
    have hsq : (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2 ≤ (L⁻¹ * ‖g‖) ^ 2 := by
      have : Metric.infDist x {z : H | IsMinOn f univ z} ≤ L⁻¹ * ‖g‖ := hdist.trans_eq hdist_eq
      exact pow_le_pow_left₀ Metric.infDist_nonneg this 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L / 2)
    have hid : (L / 2) * (L⁻¹ * ‖g‖) ^ 2 = (1 / (2 * L)) * ‖g‖ ^ 2 := by
      field_simp [hL.ne']
    linarith
  have hinner : ⟪g, x - y⟫ = ⟪g, xStar - y⟫ + L⁻¹ * ‖g‖ ^ 2 := by
    have heq : x - y = (xStar - y) + L⁻¹ • g := by
      dsimp only [x]
      abel
    rw [heq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hid2 : L⁻¹ * ‖g‖ ^ 2 - (1 / (2 * L)) * ‖g‖ ^ 2 = (1 / (2 * L)) * ‖g‖ ^ 2 := by
    field_simp [hL.ne']
    ring
  linarith

/-- Local quadratic upper growth at `x` from `HasLSUCAt f xStar x lam` when `∂f(x)` is
nonempty. -/
theorem sub_le_half_mul_norm_sub_sq_of_hasLSUCAt {f : H → ℝ} {xStar x : H} {lam : ℝ}
    (hsub : (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x).Nonempty)
    (hlsuc : HasLSUCAt f xStar x lam) :
    f x - f xStar ≤ (lam / 2) * ‖x - xStar‖ ^ 2 := by
  obtain ⟨g, hg⟩ := hsub
  have hpos := hlsuc.pos
  have hineq := hlsuc.ineq hg
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hineq
  have hcs : ⟪g, x - xStar⟫ ≤ ‖g‖ * ‖x - xStar‖ := real_inner_le_norm g (x - xStar)
  have hsq : 0 ≤ (1 / (2 * lam)) * (‖g‖ - lam * ‖x - xStar‖) ^ 2 := by positivity
  have halg :
      (1 / (2 * lam)) * (‖g‖ - lam * ‖x - xStar‖) ^ 2 =
        (1 / (2 * lam)) * ‖g‖ ^ 2 - ‖g‖ * ‖x - xStar‖ + (lam / 2) * ‖x - xStar‖ ^ 2 := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Local distance-squared upper bound `f x - sInf (range f) ≤ (Lx / 2) * infDist x X* ^ 2`
from `HasLSUCAt f z x Lx` over all global minimizers `z ∈ X*` when `∂f(x)` is nonempty. -/
theorem sub_sInf_le_infDist_sq_of_forall_hasLSUCAt {f : H → ℝ} {x : H} {Lx : ℝ}
    (hX : {z : H | IsMinOn f univ z}.Nonempty) (hbdd : BddBelow (range f))
    (hsub : (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x).Nonempty)
    (hlsuc : ∀ z ∈ {z : H | IsMinOn f univ z}, HasLSUCAt f z x Lx) :
    f x - sInf (range f) ≤ (Lx / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hX
  have hLx_pos : 0 < Lx := (hlsuc z₀ hz₀).pos
  set r : ℝ := Metric.infDist x {z : H | IsMinOn f univ z}
  have hev : ∀ᶠ eps : ℝ in 𝓝[>] 0, f x - sInf (range f) ≤ (Lx / 2) * (r + eps) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff ⟨z₀, hz₀⟩).mp (lt_add_of_pos_right r heps)
    have hinf : sInf (range f) = f z := by
      apply le_antisymm
      · exact csInf_le hbdd ⟨z, rfl⟩
      · exact le_csInf (range_nonempty f) fun _ ⟨w, hw⟩ ↦ hw ▸ hz (mem_univ w)
    have hloc := sub_le_half_mul_norm_sub_sq_of_hasLSUCAt hsub (hlsuc z hz)
    have hsq : ‖x - z‖ ^ 2 ≤ (r + eps) ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg hdist.le 2
    have hmul : (Lx / 2) * ‖x - z‖ ^ 2 ≤ (Lx / 2) * (r + eps) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hlim : Tendsto (fun eps : ℝ ↦ (Lx / 2) * (r + eps) ^ 2) (𝓝[>] 0)
      (𝓝 ((Lx / 2) * r ^ 2)) := by
    have hcont : Continuous fun eps : ℝ ↦ (Lx / 2) * (r + eps) ^ 2 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim hev

/-- In finite dimension, when `f` is continuous and attains its minimum, the infimal distance from
`x` to the global minimizer set `X*` is attained at some `xStar ∈ X*`. -/
theorem exists_isMinOn_infDist_eq [FiniteDimensional ℝ H] {f : H → ℝ} (hcont : Continuous f)
    (hX : {z : H | IsMinOn f univ z}.Nonempty) (x : H) :
    ∃ xStar ∈ {z : H | IsMinOn f univ z},
      Metric.infDist x {z : H | IsMinOn f univ z} = ‖x - xStar‖ := by
  have hclosed : IsClosed {z : H | IsMinOn f univ z} := by
    have heq : {z : H | IsMinOn f univ z} = ⋂ y : H, {z : H | f z ≤ f y} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h y ↦ h (mem_univ y), fun h y _ ↦ h y⟩
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_le hcont continuous_const
  obtain ⟨xStar, hxStar, hdist⟩ := hclosed.exists_infDist_eq_dist hX x
  exact ⟨xStar, hxStar, by rwa [dist_eq_norm] at hdist⟩

/-- Finite-dimensional specialization of `sub_sInf_le_infDist_sq_of_forall_hasLSUCAt` for convex
functions, where subdifferentials are automatically nonempty. -/
theorem sub_sInf_le_infDist_sq_of_convexOn_hasLSUCAt [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    {Lx : ℝ} (hconv : ConvexOn ℝ univ f) (hX : {z : H | IsMinOn f univ z}.Nonempty)
    (hbdd : BddBelow (range f))
    (hlsuc : ∀ z ∈ {z : H | IsMinOn f univ z}, HasLSUCAt f z x Lx) :
    f x - sInf (range f) ≤ (Lx / 2) * (Metric.infDist x {z : H | IsMinOn f univ z}) ^ 2 :=
  sub_sInf_le_infDist_sq_of_forall_hasLSUCAt hX hbdd
    (subdifferential_nonempty_of_convexOn_finiteDimensional hconv x) hlsuc

/-- On a finite-dimensional real inner product space, a convex function attaining its global
minimum satisfies `IsQuadUpperBounded f L` (`0 < L`) if and only if it is `L`-LSUC everywhere
with respect to every global minimizer. -/
theorem isQuadUpperBounded_iff_forall_hasLSUCAt_of_convexOn [FiniteDimensional ℝ H] {f : H → ℝ}
    {L : ℝ} (hconv : ConvexOn ℝ univ f) (hL : 0 < L)
    (hX : {z : H | IsMinOn f univ z}.Nonempty) :
    IsQuadUpperBounded f L ↔
      ∀ z ∈ {z : H | IsMinOn f univ z}, ∀ y : H, HasLSUCAt f z y L := by
  constructor
  · intro hq z hz y
    exact hasLSUCAt_of_isQuadUpperBounded hL hq hz y
  · intro hlsuc
    have ⟨z₀, hz₀⟩ := hX
    have hbdd : BddBelow (range f) := ⟨f z₀, fun _ ⟨y, hy⟩ ↦ hy ▸ hz₀ (mem_univ y)⟩
    rw [isQuadUpperBounded_iff]
    refine ⟨hL.le, hbdd, hX, fun x ↦ ?_⟩
    exact sub_sInf_le_infDist_sq_of_convexOn_hasLSUCAt hconv hX hbdd fun z hz ↦ hlsuc z hz x

end Equivalence

end Papers.arxiv_2505_20219

end
