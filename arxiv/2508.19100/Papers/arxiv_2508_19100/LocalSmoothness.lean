/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19100.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Local Smoothness Properties and Tightness for Gradient Descent

Formalization of Section 3.1 of Andrea Iannelli, "Adaptive control
mechanisms in gradient descent algorithms" (`arXiv:2508.19100`), establishing the pairwise local
smoothness quadratic upper bound, single-step optimality-gap descent under gradient descent,
quadratic distance Lyapunov decrease for $L_k \alpha_k \in (0, 1/2]$, and the constructive
tightness witness for the local smoothness upper bound on any nontrivial real Hilbert space, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_19100.apply_le_add_inner_add_localSmoothnessEst`: quadratic upper bound
  $f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + L(y, x)\|y - x\|^2$ for convex
  differentiable functions.
* `Papers.arxiv_2508_19100.apply_succ_le_of_localSmoothness`,
  `Papers.arxiv_2508_19100.optGap_succ_le_of_localSmoothness`: one-step objective and optimality
  gap descent $F_{k+1} \le F_k - (1 - L_k \alpha_k)\alpha_k \|\nabla f(x_k)\|^2$ along gradient
  descent.
* `Papers.arxiv_2508_19100.lyapunovSmooth_sub_le_of_localSmoothness_half`,
  `Papers.arxiv_2508_19100.lyapunovSmooth_sub_le_of_localSmoothness_mem_Ioo`: standard quadratic
  Lyapunov decrease $V^{\mathrm{s}}_{k+1}(x^\star) - V^{\mathrm{s}}_k(x^\star) \le -2\alpha_k
  F_{k+1}$ when $L_k \alpha_k \le 1/2$ and $0 \le \alpha_k$, in particular for
  $L_k \alpha_k \in (0, 1/2)$.
* `Papers.arxiv_2508_19100.exists_convex_differentiable_localSmoothness_tight`: constructive
  existence for every $\beta \in (0, 1)$ of a convex differentiable function $f_\beta$ and points
  $y \ne x$ with $L(y, x) > 0$ realizing $f_\beta(y) \ge f_\beta(x) + \langle \nabla f_\beta(x),
  y - x \rangle + \beta L(y, x)\|y - x\|^2$.

## Source correspondence

From `main.tex` (`arXiv:2508.19100v1`), Section 3.1:

* Lemma 1 (`main.tex:239-257`, Eqs. `(10)`–`(12)`): `apply_le_add_inner_add_localSmoothnessEst`,
  `apply_succ_le_of_localSmoothness`, `optGap_succ_le_of_localSmoothness`,
  `lyapunovSmooth_sub_le_of_localSmoothness_half`,
  `lyapunovSmooth_sub_le_of_localSmoothness_mem_Ioo`.
* Lemma 2 (`main.tex:263-268`, Eq. `(13)`, citing Proposition 2.3 of Mishkin et al., 2024):
  `exists_convex_differentiable_localSmoothness_tight`.

## Formalization Notes

In Lemma 2 (`main.tex:263-268`, Eq. `(13)`), non-degeneracy (`y ≠ x`) and nontrivial local
smoothness (`0 < localSmoothnessEst f y x`) are stated explicitly in
`exists_convex_differentiable_localSmoothness_tight` to rule out trivial `0 / 0 = 0` witnesses.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section LocalSmoothnessUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Local smoothness quadratic upper bound**: for any convex
differentiable function `f : E → ℝ` on a real Hilbert space and all `y, x : E`,
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + L(y, x)\|y - x\|^2$. -/
theorem apply_le_add_inner_add_localSmoothnessEst {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) (y x : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + localSmoothnessEst f y x * ‖y - x‖ ^ 2 := by
  have htan :=
    (convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ (hdiff z).hasGradientAt).mp hf
  have hconv_yx : f y + ⟪gradient f y, x - y⟫ ≤ f x :=
    htan y (mem_univ y) x (mem_univ x)
  have hxy : x - y = -(y - x) := by abel
  rw [hxy, inner_neg_right] at hconv_yx
  have hsplit : ⟪gradient f y, y - x⟫ =
      ⟪gradient f x, y - x⟫ + ⟪gradient f y - gradient f x, y - x⟫ := by
    rw [inner_sub_left]; ring
  have hcs : ⟪gradient f y - gradient f x, y - x⟫ ≤
      ‖gradient f y - gradient f x‖ * ‖y - x‖ :=
    real_inner_le_norm _ _
  have hquad : ‖gradient f y - gradient f x‖ * ‖y - x‖ ≤
      localSmoothnessEst f y x * ‖y - x‖ ^ 2 := by
    rw [localSmoothnessEst_apply]
    by_cases hyx : y = x
    · simp [hyx]
    · have hnorm : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
      have heq : ‖gradient f y - gradient f x‖ / ‖y - x‖ * ‖y - x‖ ^ 2 =
          ‖gradient f y - gradient f x‖ * ‖y - x‖ := by
        field_simp [hnorm]
      exact heq.ge
  linarith

/-- **One-step objective descent under local smoothness**: for a convex differentiable function
`f : E → ℝ` and a gradient descent sequence `x_{k+1} = x_k - \alpha_k \nabla f(x_k)`,
$f(x_{k+1}) \le f(x_k) - (1 - L_k \alpha_k)\alpha_k \|\nabla f(x_k)\|^2$. -/
theorem apply_succ_le_of_localSmoothness {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hgd : IsGDSeq f α x) (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) - (1 - seqLocalSmoothness f x k * α k) * α k * ‖gradient f (x k)‖ ^ 2 := by
  have hstep := apply_le_add_inner_add_localSmoothnessEst hf hdiff (x (k + 1)) (x k)
  have hdiff_x : x (k + 1) - x k = -(α k • gradient f (x k)) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  have hinner : ⟪gradient f (x k), x (k + 1) - x k⟫ = -α k * ‖gradient f (x k)‖ ^ 2 := by
    rw [hdiff_x, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖x (k + 1) - x k‖ ^ 2 = (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [hdiff_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← seqLocalSmoothness_apply, hinner, hnorm_sq] at hstep
  linarith

/-- **One-step optimality-gap descent under local smoothness**:
along gradient descent on a convex differentiable function `f : E → ℝ` in a real Hilbert space,
$F_{k+1} \le F_k - (1 - L_k \alpha_k)\alpha_k \|\nabla f(x_k)\|^2$. -/
theorem optGap_succ_le_of_localSmoothness {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hgd : IsGDSeq f α x) (k : ℕ) :
    optGap f x (k + 1) ≤
      optGap f x k - (1 - seqLocalSmoothness f x k * α k) * α k * ‖gradient f (x k)‖ ^ 2 := by
  have hobj := apply_succ_le_of_localSmoothness hf hdiff hgd k
  rw [optGap_apply, optGap_apply]
  linarith

/-- **Quadratic distance Lyapunov decrease for $L_k \alpha_k \le 1/2$**: on any real Hilbert
space `E`, if `f : E → ℝ` is convex and
differentiable, `xstar ∈ minimizerSet f`, `x` is generated by gradient descent with `0 ≤ α k`,
and $L_k \alpha_k \le 1/2$, then
$V^{\mathrm{s}}_{k+1}(x^\star) - V^{\mathrm{s}}_k(x^\star) \le -2\alpha_k F_{k+1}$. -/
theorem lyapunovSmooth_sub_le_of_localSmoothness_half {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) {k : ℕ}
    (hα : 0 ≤ α k) (hLkα : seqLocalSmoothness f x k * α k ≤ 1 / 2) :
    lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k ≤
      -2 * α k * optGap f x (k + 1) := by
  have htan :=
    (convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ (hdiff z).hasGradientAt).mp hf
  have hconv_star : f (x k) + ⟪gradient f (x k), xstar - x k⟫ ≤ f xstar :=
    htan (x k) (mem_univ _) xstar (mem_univ _)
  have hstar_sub : xstar - x k = -(x k - xstar) := by abel
  rw [hstar_sub, inner_neg_right] at hconv_star
  have hgap_k : optGap f x k ≤ ⟪gradient f (x k), x k - xstar⟫ := by
    rw [optGap_eq_sub_of_mem_minimizerSet hxstar]
    linarith
  have hstep_x : x (k + 1) - xstar = (x k - xstar) - α k • gradient f (x k) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  have hpyth : lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k =
      -2 * α k * ⟪gradient f (x k), x k - xstar⟫ + (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [lyapunovSmooth_apply, lyapunovSmooth_apply, hstep_x, norm_sub_sq_real,
      inner_smul_right, real_inner_comm (x k - xstar), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hdec := optGap_succ_le_of_localSmoothness hf hdiff hgd k
  have hmul_gap : 2 * α k * optGap f x k ≤ 2 * α k * ⟪gradient f (x k), x k - xstar⟫ :=
    mul_le_mul_of_nonneg_left hgap_k (by positivity)
  have hmul_dec : 2 * α k * optGap f x (k + 1) ≤
      2 * α k * (optGap f x k -
        (1 - seqLocalSmoothness f x k * α k) * α k * ‖gradient f (x k)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hdec (by positivity)
  have hrem_nonpos :
      (2 * (seqLocalSmoothness f x k * α k) - 1) * ((α k) ^ 2 * ‖gradient f (x k)‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- **Quadratic distance Lyapunov decrease for $L_k \alpha_k \in (0, 1/2)$**: on any real
Hilbert space `E`, direct corollary of
`lyapunovSmooth_sub_le_of_localSmoothness_half` under the open-interval stepsize condition
$L_k \alpha_k \in (0, 1/2)$. -/
theorem lyapunovSmooth_sub_le_of_localSmoothness_mem_Ioo {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) {k : ℕ}
    (hLkα : seqLocalSmoothness f x k * α k ∈ Ioo (0 : ℝ) (1 / 2)) :
    lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k ≤
      -2 * α k * optGap f x (k + 1) := by
  have hα : 0 ≤ α k := by
    by_contra hlt
    push Not at hlt
    have hnonpos : seqLocalSmoothness f x k * α k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (seqLocalSmoothness_nonneg f x k) hlt.le
    linarith [hLkα.1]
  exact lyapunovSmooth_sub_le_of_localSmoothness_half hf hdiff hxstar hgd hα hLkα.2.le

end LocalSmoothnessUpperBound

section LocalSmoothnessTightness

/-- One-dimensional Huber-like quadratic-linear witness function
$g_\delta(t) = 0$ for $t \le 0$, $t^2 / (2\delta)$ for $0 < t \le \delta$, and
$\delta / 2 + (t - \delta)$ for $t > \delta$. -/
private noncomputable def tightnessWitness1D (δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ δ then t ^ 2 / (2 * δ) else δ / 2 + (t - δ)

/-- Derivative of `tightnessWitness1D δ`. -/
private noncomputable def tightnessWitness1DDeriv (δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ δ then t / δ else 1

private lemma tightnessWitness1D_of_nonpos {δ t : ℝ} (ht : t ≤ 0) :
    tightnessWitness1D δ t = 0 := by
  simp [tightnessWitness1D, ht]

private lemma tightnessWitness1D_of_mem_Ioc {δ t : ℝ} (ht0 : 0 < t) (htδ : t ≤ δ) :
    tightnessWitness1D δ t = t ^ 2 / (2 * δ) := by
  simp [tightnessWitness1D, not_le.mpr ht0, htδ]

private lemma tightnessWitness1D_of_gt {δ t : ℝ} (htδ : δ < t) (hδ : 0 < δ) :
    tightnessWitness1D δ t = δ / 2 + (t - δ) := by
  have ht0 : ¬(t ≤ 0) := not_le.mpr (hδ.trans htδ)
  simp [tightnessWitness1D, ht0, not_le.mpr htδ]

private lemma hasDerivAt_quad_piece {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * δ)) (t / δ) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * δ)) ((2 * t) / (2 * δ)) t := by
    simpa using ((hasDerivAt_pow 2 t).div_const (2 * δ))
  refine h1.congr_deriv ?_
  field_simp [hδ.ne']

private lemma hasDerivAt_lin_piece (δ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ δ / 2 + (s - δ)) 1 t := by
  simpa using (((hasDerivAt_id t).sub_const δ).const_add (δ / 2))

private lemma hasDerivAt_tightnessWitness1D {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (tightnessWitness1D δ) (tightnessWitness1DDeriv δ t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hderiv_eq : tightnessWitness1DDeriv δ t = 0 := by
      simp [tightnessWitness1DDeriv, ht0.le]
    rw [hderiv_eq]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs
    exact tightnessWitness1D_of_nonpos (mem_Iio.mp hs).le
  · have hderiv_eq : tightnessWitness1DDeriv δ 0 = 0 := by
      simp [tightnessWitness1DDeriv]
    rw [hderiv_eq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
      · intro s hs
        exact tightnessWitness1D_of_nonpos hs
      · exact tightnessWitness1D_of_nonpos le_rfl
    · rw [← hasDerivWithinAt_inter (Iio_mem_nhds hδ)]
      have hq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * δ)) 0 0 := by
        simpa using hasDerivAt_quad_piece hδ 0
      refine hq0.hasDerivWithinAt.congr ?_ ?_
      · intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp [tightnessWitness1D_of_nonpos le_rfl]
        · exact tightnessWitness1D_of_mem_Ioc hs_pos (mem_Iio.mp hs.2).le
      · simp [tightnessWitness1D_of_nonpos le_rfl]
  · rcases lt_trichotomy t δ with htδ | h_eq | htδ
    · have hderiv_eq : tightnessWitness1DDeriv δ t = t / δ := by
        simp only [tightnessWitness1DDeriv, not_le.mpr ht0, htδ.le, ↓reduceIte]
      rw [hderiv_eq]
      refine (hasDerivAt_quad_piece hδ t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 htδ] with s hs
      exact tightnessWitness1D_of_mem_Ioc hs.1 hs.2.le
    · subst h_eq
      have hderiv_eq : tightnessWitness1DDeriv t t = 1 := by
        simp only [tightnessWitness1DDeriv, not_le.mpr ht0, le_rfl, ↓reduceIte, div_self ht0.ne']
      rw [hderiv_eq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      refine HasDerivWithinAt.union ?_ ?_
      · rw [← hasDerivWithinAt_inter (Ioi_mem_nhds ht0)]
        have hqt : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * t)) 1 t := by
          simpa [div_self ht0.ne'] using hasDerivAt_quad_piece ht0 t
        refine hqt.hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          exact tightnessWitness1D_of_mem_Ioc hs.2 hs.1
        · exact tightnessWitness1D_of_mem_Ioc ht0 le_rfl
      · refine (hasDerivAt_lin_piece t t).hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          rcases eq_or_lt_of_le (show t ≤ s from hs) with rfl | hs_gt
          · rw [tightnessWitness1D_of_mem_Ioc ht0 le_rfl]
            field_simp [ht0.ne']
            ring
          · exact tightnessWitness1D_of_gt hs_gt ht0
        · rw [tightnessWitness1D_of_mem_Ioc ht0 le_rfl]
          field_simp [ht0.ne']
          ring
    · have hderiv_eq : tightnessWitness1DDeriv δ t = 1 := by
        simp only [tightnessWitness1DDeriv, not_le.mpr (hδ.trans htδ), not_le.mpr htδ, ↓reduceIte]
      rw [hderiv_eq]
      refine (hasDerivAt_lin_piece δ t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds htδ] with s hs
      exact tightnessWitness1D_of_gt hs hδ

private lemma monotone_tightnessWitness1DDeriv {δ : ℝ} (hδ : 0 < δ) :
    Monotone (tightnessWitness1DDeriv δ) := by
  intro a b hab
  by_cases ha0 : a ≤ 0
  · simp only [tightnessWitness1DDeriv, ha0, ↓reduceIte]
    by_cases hb0 : b ≤ 0
    · simp only [hb0, ↓reduceIte, le_rfl]
    · by_cases hbδ : b ≤ δ
      · simp only [hb0, hbδ, ↓reduceIte]
        exact div_nonneg (not_le.mp hb0).le hδ.le
      · simp only [hb0, hbδ, ↓reduceIte, zero_le_one]
  · have hb0 : ¬(b ≤ 0) := not_le.mpr ((not_le.mp ha0).trans_le hab)
    by_cases haδ : a ≤ δ
    · by_cases hbδ : b ≤ δ
      · simp only [tightnessWitness1DDeriv, ha0, haδ, hb0, hbδ, ↓reduceIte]
        exact div_le_div_of_nonneg_right hab hδ.le
      · simp only [tightnessWitness1DDeriv, ha0, haδ, hb0, hbδ, ↓reduceIte]
        exact (div_le_one hδ).mpr haδ
    · have hbδ : ¬(b ≤ δ) := not_le.mpr ((not_le.mp haδ).trans_le hab)
      simp only [tightnessWitness1DDeriv, ha0, haδ, hb0, hbδ, ↓reduceIte, le_rfl]

private lemma convexOn_tightnessWitness1D {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ univ (tightnessWitness1D δ) := by
  have hdiff : Differentiable ℝ (tightnessWitness1D δ) :=
    fun t ↦ (hasDerivAt_tightnessWitness1D hδ t).differentiableAt
  have hderiv : deriv (tightnessWitness1D δ) = tightnessWitness1DDeriv δ :=
    deriv_eq (hasDerivAt_tightnessWitness1D hδ)
  exact Monotone.convexOn_univ_of_deriv hdiff (hderiv ▸ monotone_tightnessWitness1DDeriv hδ)

/-- **Tightness of the local smoothness upper bound** (Lemma 2, `main.tex:263-268`, Eq. `(13)`,
citing Mishkin et al., 2024): on any nontrivial real Hilbert space `E` and for every
`β ∈ (0, 1)`, there exist a convex differentiable function `f : E → ℝ` and points `y, x : E` with
`y ≠ x` and `0 < localSmoothnessEst f y x` such that
$f(y) \ge f(x) + \langle \nabla f(x), y - x \rangle + \beta L(y, x)\|y - x\|^2$. -/
theorem exists_convex_differentiable_localSmoothness_tight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ (f : E → ℝ) (y x : E), ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧
      y ≠ x ∧ 0 < localSmoothnessEst f y x ∧
      f y ≥ f x + ⟪gradient f x, y - x⟫ + β * localSmoothnessEst f y x * ‖y - x‖ ^ 2 := by
  set δ : ℝ := 1 - β
  have hδ0 : 0 < δ := sub_pos.mpr hβ.2
  have hδ1 : δ < 1 := by linarith [hβ.1]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hv_norm]
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have he_inner : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let f : E → ℝ := fun z ↦ tightnessWitness1D δ ⟪e, z⟫
  have hconv : ConvexOn ℝ univ f := by
    simpa [f, Function.comp_def] using
      (convexOn_tightnessWitness1D hδ0).comp_linearMap (innerSL ℝ e).toLinearMap
  have hgrad : ∀ z : E, HasGradientAt f (tightnessWitness1DDeriv δ ⟪e, z⟫ • e) z := by
    intro z
    have hcomp : HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (tightnessWitness1DDeriv δ ⟪e, z⟫)).comp (innerSL ℝ e)) z :=
      (hasDerivAt_tightnessWitness1D hδ0 ⟪e, z⟫).hasFDerivAt.comp z (innerSL ℝ e).hasFDerivAt
    refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
    convert hcomp using 1
    ext w
    simp [mul_comm]
  have hdiff : Differentiable ℝ f := fun z ↦ (hgrad z).differentiableAt
  have hf0 : f 0 = 0 := by
    simp only [f, inner_zero_right, tightnessWitness1D_of_nonpos le_rfl]
  have hfe : f e = δ / 2 + (1 - δ) := by
    simp only [f, he_inner, tightnessWitness1D_of_gt hδ1 hδ0]
  have hg0 : gradient f 0 = 0 := by
    rw [(hgrad 0).gradient]
    simp only [inner_zero_right, tightnessWitness1DDeriv, le_rfl, ↓reduceIte, zero_smul]
  have hge : gradient f e = e := by
    rw [(hgrad e).gradient]
    simp only [he_inner, tightnessWitness1DDeriv, not_le.mpr zero_lt_one, not_le.mpr hδ1,
      ↓reduceIte, one_smul]
  have hL : localSmoothnessEst f e 0 = 1 := by
    rw [localSmoothnessEst_apply, hge, hg0, sub_zero, he_norm, div_one]
  refine ⟨f, e, 0, hconv, hdiff, he_ne, by rw [hL]; exact zero_lt_one, ?_⟩
  rw [hf0, hfe, hg0, inner_zero_left, sub_zero, hL, he_norm]
  dsimp only [δ]
  linarith [hβ.2]

end LocalSmoothnessTightness

end Papers.arxiv_2508_19100
