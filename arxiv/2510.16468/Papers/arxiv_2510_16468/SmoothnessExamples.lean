module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2510_16468.Smoothness

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Concrete $(L_0, L_1)$-Smoothness and $L$-Smoothness Objective Examples

Formalization of the smoothness properties for `x ↦ ‖x‖ ^ n` (`2 ≤ n`), `x ↦ exp ⟪a, x⟫_ℝ`,
single logistic loss, and finite-sum logistic regression from A. A. Vyguzov and F. S. Stonyakin,
*Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`, compiled source
`FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- `Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_exp_inner`,
  `Papers.arxiv_2510_16468.isL0L1Smooth_exp_inner`.
- `Papers.arxiv_2510_16468.convexOn_logisticLoss`,
  `Papers.arxiv_2510_16468.hasLipschitzGrad_logisticLoss`,
  `Papers.arxiv_2510_16468.hasLipschitzGrad_logisticLoss_sq`,
  `Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_logisticLoss`,
  `Papers.arxiv_2510_16468.isL0L1Smooth_logisticLoss`,
  `Papers.arxiv_2510_16468.isLocalL0L1Smooth_logisticLoss`.
- `Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_norm_pow`,
  `Papers.arxiv_2510_16468.isL0L1Smooth_norm_pow`.
- `Papers.arxiv_2510_16468.convexOn_logisticRegression`,
  `Papers.arxiv_2510_16468.hasLipschitzGrad_logisticRegression_quarter`,
  `Papers.arxiv_2510_16468.hasLipschitzGrad_logisticRegression`,
  `Papers.arxiv_2510_16468.exists_logisticRegression_not_l0l1Smooth_zero`.

## Source correspondence

- Section 2 (`arXiv:2510.16468v5`): `isTwiceDiffL0L1Smooth_norm_pow`, `isL0L1Smooth_norm_pow`
  (`2 ≤ n` for differentiability at `0`), `isTwiceDiffL0L1Smooth_exp_inner`,
  `isL0L1Smooth_exp_inner`, `isTwiceDiffL0L1Smooth_logisticLoss`, `isL0L1Smooth_logisticLoss`,
  `hasLipschitzGrad_logisticLoss`, `hasLipschitzGrad_logisticLoss_sq`,
  `isLocalL0L1Smooth_logisticLoss`.
- Section 6.1 (`arXiv:2510.16468v5`): `hasLipschitzGrad_logisticRegression_quarter`,
  `hasLipschitzGrad_logisticRegression` (`L = (max_i ‖A i‖ ^ 2) / 4 ≤ max_i ‖A i‖ ^ 2`),
  `convexOn_logisticRegression`, `exists_logisticRegression_not_l0l1Smooth_zero` (logistic
  regression with `n ≥ 2` terms can have vanishing gradient with positive Hessian, precluding
  `(L₀, L₁) = (0, max_i ‖A i‖)`).
-/

public section

namespace Papers.arxiv_2510_16468

open Filter MeasureTheory Optimization Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

section Helpers

private theorem isLittleO_of_norm_le_const_mul_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {g : E → F} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : E, ‖y‖ ≤ 1 → ‖g y‖ ≤ C * ‖y‖ ^ 2) :
    g =o[𝓝 (0 : E)] (fun y : E ↦ y) :=
  Asymptotics.IsLittleO.of_bound fun ε hε ↦ by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hε hC))] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 := hbound y (hy.trans_le (min_le_left _ _)).le
    have h2 : C * ‖y‖ ≤ ε := (le_div_iff₀' hC).1 (hy.trans_le (min_le_right _ _)).le
    exact h1.trans ((by ring : C * ‖y‖ ^ 2 = C * ‖y‖ * ‖y‖).trans_le
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg y)))

private theorem norm_smul_innerSL_smulRight_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) {w : ℝ} (hw : 0 ≤ w) :
    ‖(w • innerSL ℝ a).smulRight a‖ ≤ w * ‖a‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs]
  calc |w * ⟪a, v⟫_ℝ| * ‖a‖ = w * |⟪a, v⟫_ℝ| * ‖a‖ := by rw [abs_mul, abs_of_nonneg hw]
    _ ≤ w * (‖a‖ * ‖v‖) * ‖a‖ := by gcongr; exact abs_real_inner_le_norm a v
    _ = w * ‖a‖ ^ 2 * ‖v‖ := by ring

end Helpers

section PaperExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Exponential linear objective** `x ↦ Real.exp ⟪a, x⟫_ℝ` is twice-differentiably
`(0, ‖a‖)`-smooth on any real Hilbert space. -/
theorem isTwiceDiffL0L1Smooth_exp_inner (a : E) :
    IsTwiceDiffL0L1Smooth 0 ‖a‖ (fun x : E ↦ Real.exp ⟪a, x⟫_ℝ) := by
  let f : E → ℝ := fun x ↦ Real.exp ⟪a, x⟫_ℝ
  have hf1 : ∀ x : E, HasFDerivAt f (Real.exp ⟪a, x⟫_ℝ • innerSL ℝ a) x := fun x ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp ⟪a, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt
  have hgrad : ∀ x : E, gradient f x = Real.exp ⟪a, x⟫_ℝ • a := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2 ((hf1 x).congr_fderiv (by ext v; simp))).gradient
  refine (isTwiceDiffL0L1Smooth_iff _ _ _).2
    ⟨le_rfl, norm_nonneg a, Real.contDiff_exp.comp (innerSL ℝ a).contDiff, fun x ↦ ?_⟩
  rw [(((hf1 x).smul_const a).congr_of_eventuallyEq (Eventually.of_forall hgrad)).fderiv,
    hgrad x, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (norm_smul_innerSL_smulRight_le a (Real.exp_pos _).le).trans_eq (by ring)

/-- **Exponential linear objective** `x ↦ Real.exp ⟪a, x⟫_ℝ` is `(0, ‖a‖)`-smooth (`IsL0L1Smooth`)
on any real Hilbert space. -/
theorem isL0L1Smooth_exp_inner (a : E) :
    IsL0L1Smooth 0 ‖a‖ (fun x : E ↦ Real.exp ⟪a, x⟫_ℝ) :=
  (isTwiceDiffL0L1Smooth_exp_inner a).isL0L1Smooth
    (convexOn_exp.comp_linearMap (innerSL ℝ a).toLinearMap)

private theorem logistic_profile_contDiff :
    ContDiff ℝ 2 (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log
    fun t ↦ (add_pos zero_lt_one (Real.exp_pos (-t))).ne'

private theorem logistic_profile_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s))) (-(1 + Real.exp t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1
  refine (h1.log (add_pos zero_lt_one (Real.exp_pos (-t))).ne').congr_deriv ?_
  rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring

private theorem logistic_sigmoid_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(1 + Real.exp s)⁻¹) (Real.exp t / (1 + Real.exp t) ^ 2) t :=
  (((Real.hasDerivAt_exp t).const_add 1).inv
    (add_pos zero_lt_one (Real.exp_pos t)).ne').neg.congr_deriv (by ring)

private theorem logistic_profile_convexOn :
    ConvexOn ℝ univ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
  convexOn_of_hasDerivWithinAt2_nonneg convex_univ logistic_profile_contDiff.continuous.continuousOn
    (fun t _ ↦ (logistic_profile_hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (logistic_sigmoid_hasDerivAt t).hasDerivWithinAt) (fun _ _ ↦ by positivity)

private theorem logisticLoss_gradient (a x : E) :
    gradient (fun y : E ↦ Real.log (1 + Real.exp (-⟪a, y⟫_ℝ))) x =
      (-(1 + Real.exp ⟪a, x⟫_ℝ)⁻¹) • a :=
  (hasGradientAt_iff_hasFDerivAt.2 (((by
    simpa [Function.comp_def] using (logistic_profile_hasDerivAt ⟪a, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ a).hasFDerivAt : HasFDerivAt _ _ x)).congr_fderiv (by ext v; simp))).gradient

private theorem logisticLoss_fderiv_gradient (a x : E) :
    HasFDerivAt (gradient (fun y : E ↦ Real.log (1 + Real.exp (-⟪a, y⟫_ℝ))))
      (((Real.exp ⟪a, x⟫_ℝ / (1 + Real.exp ⟪a, x⟫_ℝ) ^ 2) • innerSL ℝ a).smulRight a) x :=
  ((by
    simpa [Function.comp_def] using (logistic_sigmoid_hasDerivAt ⟪a, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ a).hasFDerivAt : HasFDerivAt _ _ x).smul_const a).congr_of_eventuallyEq
    (Eventually.of_forall (logisticLoss_gradient a))

end PaperExamples

section ConvexExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of the logistic loss `x ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))`. -/
theorem convexOn_logisticLoss (a : E) :
    ConvexOn ℝ univ (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))) :=
  logistic_profile_convexOn.comp_linearMap (innerSL ℝ a).toLinearMap

/-- Convexity of the finite-sum logistic regression objective. -/
theorem convexOn_logisticRegression (n : ℕ) (A : Fin n → E) (y : Fin n → ℝ) :
    ConvexOn ℝ univ
      (fun x : E ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))) := by
  have hsum : ∀ s : Finset (Fin n),
      ConvexOn ℝ univ (fun x : E ↦ ∑ i ∈ s, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a s ha ih =>
      have h1 := (show (fun x : E ↦ Real.log (1 + Real.exp (-y a * ⟪A a, x⟫_ℝ))) =
        fun x : E ↦ Real.log (1 + Real.exp (-⟪y a • A a, x⟫_ℝ)) from
        funext fun x ↦ by simp [real_inner_smul_left]) ▸ convexOn_logisticLoss (y a • A a)
      rw [show (fun x : E ↦ ∑ i ∈ insert a s, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))) =
          (fun x : E ↦ Real.log (1 + Real.exp (-y a * ⟪A a, x⟫_ℝ))) +
          (fun x : E ↦ ∑ i ∈ s, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))) from
        funext fun x ↦ Finset.sum_insert ha]
      exact h1.add ih
  simpa only [smul_eq_mul] using (hsum Finset.univ).smul (inv_nonneg.2 (Nat.cast_nonneg n))

end ConvexExamples

section PaperExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sharp global `L`-smoothness of the logistic loss with `L = ‖a‖ ^ 2 / 4`. -/
theorem hasLipschitzGrad_logisticLoss (a : E) :
    TauCeti.HasLipschitzGrad (‖a‖ ^ 2 / 4)
      (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ)))
      (gradient (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ)))) := by
  refine PaperLib.Optimization.hasLipschitzGrad_gradient_iff.2 ⟨by positivity,
    (logistic_profile_contDiff.comp (innerSL ℝ a).contDiff).differentiable (by norm_num),
    fun x y ↦ ?_⟩
  refine (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (logisticLoss_fderiv_gradient a z).hasFDerivWithinAt) (fun z _ ↦ ?_)
    (mem_univ y) (mem_univ x)).trans_eq (by rw [norm_sub_rev x y])
  have hw : Real.exp ⟪a, z⟫_ℝ / (1 + Real.exp ⟪a, z⟫_ℝ) ^ 2 ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).2
      (by nlinarith [sq_nonneg (Real.exp ⟪a, z⟫_ℝ - 1)])
  exact (norm_smul_innerSL_smulRight_le a (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by ring))

/-- Global `L`-smoothness of the logistic loss with `L = ‖a‖ ^ 2`. -/
theorem hasLipschitzGrad_logisticLoss_sq (a : E) :
    TauCeti.HasLipschitzGrad (‖a‖ ^ 2)
      (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ)))
      (gradient (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ)))) :=
  (hasLipschitzGrad_logisticLoss a).mono (by linarith [sq_nonneg ‖a‖])

/-- **Logistic loss** `x ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))` is twice-differentiably
`(0, ‖a‖)`-smooth on any real Hilbert space. -/
theorem isTwiceDiffL0L1Smooth_logisticLoss (a : E) :
    IsTwiceDiffL0L1Smooth 0 ‖a‖ (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))) := by
  let f : E → ℝ := fun x ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))
  refine (isTwiceDiffL0L1Smooth_iff _ _ _).2 ⟨le_rfl, norm_nonneg a,
    (logistic_profile_contDiff.comp (innerSL ℝ a).contDiff).of_le le_rfl, fun x ↦ ?_⟩
  have hw : Real.exp ⟪a, x⟫_ℝ / (1 + Real.exp ⟪a, x⟫_ℝ) ^ 2 ≤ (1 + Real.exp ⟪a, x⟫_ℝ)⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2
      (by nlinarith [(Real.exp_pos ⟪a, x⟫_ℝ).le])
  have hgrad_norm : ‖gradient f x‖ = (1 + Real.exp ⟪a, x⟫_ℝ)⁻¹ * ‖a‖ := by
    rw [logisticLoss_gradient, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 (by positivity))]
  calc ‖fderiv ℝ (gradient f) x‖
      ≤ (Real.exp ⟪a, x⟫_ℝ / (1 + Real.exp ⟪a, x⟫_ℝ) ^ 2) * ‖a‖ ^ 2 :=
        (logisticLoss_fderiv_gradient a x).fderiv ▸ norm_smul_innerSL_smulRight_le a (by positivity)
    _ ≤ (1 + Real.exp ⟪a, x⟫_ℝ)⁻¹ * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = 0 + ‖a‖ * ‖gradient f x‖ := by rw [hgrad_norm]; ring

/-- **Logistic loss** `x ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))` is `(0, ‖a‖)`-smooth
(`IsL0L1Smooth`) on any real Hilbert space. -/
theorem isL0L1Smooth_logisticLoss (a : E) :
    IsL0L1Smooth 0 ‖a‖ (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))) :=
  (isTwiceDiffL0L1Smooth_logisticLoss a).isL0L1Smooth (convexOn_logisticLoss a)

/-- **Local `(L₀, L₁)`-smoothness of the logistic loss** with parameters
`(0, (Real.exp 1 - 1) * ‖a‖)`. -/
theorem isLocalL0L1Smooth_logisticLoss (a : E) :
    IsLocalL0L1Smooth 0 ((Real.exp 1 - 1) * ‖a‖)
      (fun x : E ↦ Real.log (1 + Real.exp (-⟪a, x⟫_ℝ))) := by
  have he1 : 1 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  refine (isLocalL0L1Smooth_iff _ _ _).2 ⟨le_rfl, mul_nonneg (by linarith) (norm_nonneg a),
    (logistic_profile_contDiff.comp (innerSL ℝ a).contDiff).differentiable (by norm_num),
    fun x y hxy ↦ ?_⟩
  rw [logisticLoss_gradient a x, logisticLoss_gradient a y, ← sub_smul, norm_smul,
    Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.2 (add_pos zero_lt_one (Real.exp_pos _))), zero_add]
  set t : ℝ := ⟪a, x⟫_ℝ; set s : ℝ := ⟪a, y⟫_ℝ
  have hts_abs : |s - t| ≤ ‖a‖ * ‖x - y‖ :=
    (show s - t = ⟪a, y - x⟫_ℝ by simp [s, t, inner_sub_right]) ▸
      (abs_real_inner_le_norm a (y - x)).trans_eq (by rw [norm_sub_rev])
  have hax_le_one : ‖a‖ * ‖x - y‖ ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg (norm_nonneg a) (norm_nonneg _)) he1).trans
      (by linarith [show (Real.exp 1 - 1) * (‖a‖ * ‖x - y‖) =
        (Real.exp 1 - 1) * ‖a‖ * ‖x - y‖ by ring])
  have hdiff_sig : |-(1 + Real.exp t)⁻¹ - -(1 + Real.exp s)⁻¹| ≤
      (1 + Real.exp s)⁻¹ * ((Real.exp 1 - 1) * |s - t|) := by
    have hpos_t : 0 < 1 + Real.exp t := by positivity
    have hpos_s : 0 < 1 + Real.exp s := by positivity
    rw [show -(1 + Real.exp t)⁻¹ - -(1 + Real.exp s)⁻¹ =
        (1 + Real.exp s)⁻¹ * ((Real.exp t - Real.exp s) / (1 + Real.exp t)) by
        field_simp [hpos_t.ne', hpos_s.ne']; ring,
      abs_mul, abs_of_pos (inv_pos.2 hpos_s), abs_div, abs_of_pos hpos_t]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hpos_s).le
    have hratio : |Real.exp t - Real.exp s| / Real.exp t = |1 - Real.exp (s - t)| := by
      calc |Real.exp t - Real.exp s| / Real.exp t
          = |Real.exp t - Real.exp s| / |Real.exp t| := by rw [abs_of_pos (Real.exp_pos t)]
        _ = |(Real.exp t - Real.exp s) / Real.exp t| := (abs_div _ _).symm
        _ = |1 - Real.exp (s - t)| := by
            rw [Real.exp_sub]; congr 1; field_simp [(Real.exp_pos t).ne']
    have hden : |Real.exp t - Real.exp s| / (1 + Real.exp t) ≤ |1 - Real.exp (s - t)| :=
      hratio ▸ div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos t) (by linarith)
    refine hden.trans ?_
    rcases le_total (s - t) 0 with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 hle)), abs_of_nonpos hle]
      exact (by linarith [Real.add_one_le_exp (s - t)] : 1 - Real.exp (s - t) ≤ -(s - t)).trans
        (le_mul_of_one_le_left (by linarith) he1)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hge)), abs_of_nonneg hge]
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
        (sub_nonneg.2 ((le_abs_self (s - t)).trans (hts_abs.trans hax_le_one))) hge
        (sub_add_cancel 1 (s - t))
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv; linarith
  exact (mul_le_mul_of_nonneg_right hdiff_sig (norm_nonneg a)).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts_abs (by linarith)) (by positivity))
    (norm_nonneg a)).trans_eq (by ring))

private lemma nat_sub_one_le_two_pow_sub_one : ∀ n : ℕ, 2 ≤ n → (n : ℝ) - 1 ≤ 2 ^ (n - 1)
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by norm_num
  | n + 3, _ => by
    have ih := nat_sub_one_le_two_pow_sub_one (n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega] at ih
    rw [show n + 3 - 1 = n + 2 by omega, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    simp only [Nat.cast_add, Nat.cast_ofNat] at ih ⊢; linarith

private lemma norm_pow_ineq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2) ≤
      2 * (n : ℝ) + (2 * (n : ℝ) - 1) * ((n : ℝ) * r ^ (n - 1)) := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n1 : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
  rcases le_or_gt r (1 / 2) with hr_le | hr_gt
  · have h2m : (n : ℝ) - 1 ≤ 2 * (2 : ℝ) ^ (n - 2) := by
      have h := nat_sub_one_le_two_pow_sub_one n hn
      rwa [show n - 1 = (n - 2) + 1 by omega, pow_succ'] at h
    have hstep1 : ((n : ℝ) - 1) * (1 / 2 : ℝ) ^ (n - 2) ≤ 2 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num) _)]; linarith
    have hstep2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr_le (n - 2)) (by linarith)).trans hstep1
    have hmain : (n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2) ≤ 2 * (n : ℝ) := by nlinarith
    linarith [mul_nonneg h2n1 (mul_nonneg hnR (pow_nonneg hr (n - 1)))]
  · have h12 : (n : ℝ) - 1 ≤ (2 * (n : ℝ) - 1) * r := by nlinarith
    have hmain : (n : ℝ) * ((n : ℝ) - 1) * r ^ (n - 2) ≤
        (2 * (n : ℝ) - 1) * ((n : ℝ) * r ^ (n - 1)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hnR)
        (pow_nonneg hr _)).trans_eq (by
          rw [← show r * r ^ (n - 2) = r ^ (n - 1) by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]]; ring)
    linarith

private theorem norm_fderiv_gradient_le_norm_iteratedFDeriv_two {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) : ‖fderiv ℝ (gradient f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  let T : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm, map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun c u ↦ by simp, cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  have hcomp : HasFDerivAt (gradient f) (T.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (T.hasFDerivAt.comp x (((hf.fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero) x).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, show ‖T (fderiv ℝ (fderiv ℝ f) x v)‖ =
      ‖fderiv ℝ (fderiv ℝ f) x v‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map _]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![v, w]
  rw [iteratedFDeriv_two_apply] at h; simpa [Fin.prod_univ_two, mul_assoc] using h

/-- **Norm-power objective** `x ↦ ‖x‖ ^ n` (`2 ≤ n`) is twice-differentiably
`(2 * n, 2 * n - 1)`-smooth on any real Hilbert space. -/
theorem isTwiceDiffL0L1Smooth_norm_pow {n : ℕ} (hn : 2 ≤ n) :
    IsTwiceDiffL0L1Smooth (2 * n) (2 * n - 1) (fun x : E ↦ ‖x‖ ^ n) := by
  let f : E → ℝ := fun x ↦ ‖x‖ ^ n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hgrad : ∀ x : E, gradient f x = (2 : ℝ) • x := fun x ↦ by
      simpa [f, one_div] using TauCeti.gradient_mul_norm_sq_add (E := E) 2 0 x
    refine (isTwiceDiffL0L1Smooth_iff _ _ _).2
      ⟨by norm_num, by norm_num, contDiff_norm_sq ℝ (n := 2), fun x ↦ ?_⟩
    have hfd : HasFDerivAt (gradient f) ((2 : ℝ) • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).const_smul (2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (hgrad y).symm ▸ rfl)
    rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg zero_le_two]
    have hle := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      zero_le_two
    nlinarith [norm_nonneg (gradient f x)]
  · have hf_eq : f = fun x : E ↦ ‖x‖ ^ (n : ℝ) := funext fun x ↦ (Real.rpow_natCast ‖x‖ n).symm
    have hf_c2 : ContDiff ℝ 2 f := hf_eq ▸ TauCeti.contDiff_norm_rpow_of_lt (by exact_mod_cast hn3)
    have hnorm_g : ∀ {x : E}, x ≠ 0 → ‖gradient f x‖ = (n : ℝ) * ‖x‖ ^ (n - 1) := fun {x} hx ↦ by
      have hg1 : gradient f x = ((n : ℝ) * ‖x‖ ^ ((n : ℝ) - 2)) • x :=
        (hasGradientAt_iff_hasFDerivAt.2 ((hf_eq ▸ TauCeti.hasFDerivAt_norm_rpow_of_ne
          (n : ℝ) hx).congr_fderiv (by ext v; simp))).gradient
      rw [hg1, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        ← Real.rpow_add_one (norm_pos_iff.2 hx).ne',
        show ((n : ℝ) - 2) + 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; ring,
        Real.rpow_natCast]
    have hgrad_zero : gradient f 0 = 0 := by
      have hf0 : HasFDerivAt f (0 : StrongDual ℝ E) 0 := HasFDerivAt.of_isLittleO <| by
        simpa only [f, norm_zero, zero_pow (by omega : n ≠ 0), sub_zero, zero_apply] using
          isLittleO_of_norm_le_const_mul_sq (E := E) (C := 1) one_pos fun y hy1 ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg y) n), one_mul]
            exact pow_le_pow_of_le_one (norm_nonneg y) hy1 hn
      simpa only [map_zero] using hf0.hasGradientAt.gradient
    refine (isTwiceDiffL0L1Smooth_iff _ _ _).2 ⟨by positivity, by linarith, hf_c2, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · have hfd0 : HasFDerivAt (gradient f) (0 : E →L[ℝ] E) 0 := HasFDerivAt.of_isLittleO <| by
        simpa only [sub_zero, hgrad_zero, zero_apply] using
          isLittleO_of_norm_le_const_mul_sq (E := E) (C := (n : ℝ)) (by positivity) fun y hy1 ↦ by
            rcases eq_or_ne y 0 with rfl | hy0
            · simp [hgrad_zero]
            · exact (hnorm_g hy0).symm ▸ mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (norm_nonneg y) hy1 (by omega : 2 ≤ n - 1)) (by positivity)
      rw [hfd0.fderiv, norm_zero, hgrad_zero, norm_zero, mul_zero, add_zero]; positivity
    · have h3 := TauCeti.norm_iteratedFDeriv_two_norm_rpow_le (n : ℝ) hx
      rw [← hf_eq, show |(n : ℝ)| * (|(n : ℝ) - 2| + 1) * ‖x‖ ^ ((n : ℝ) - 2) =
          (n : ℝ) * ((n : ℝ) - 1) * ‖x‖ ^ (n - 2) by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          ← Real.rpow_natCast ‖x‖ (n - 2), Nat.cast_sub hn, Nat.cast_ofNat]; ring] at h3
      calc ‖fderiv ℝ (gradient f) x‖
          ≤ ‖iteratedFDeriv ℝ 2 f x‖ := norm_fderiv_gradient_le_norm_iteratedFDeriv_two hf_c2 x
        _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ‖x‖ ^ (n - 2) := h3
        _ ≤ 2 * (n : ℝ) + (2 * (n : ℝ) - 1) * ((n : ℝ) * ‖x‖ ^ (n - 1)) :=
            norm_pow_ineq hn (norm_nonneg x)
        _ = 2 * (n : ℝ) + (2 * (n : ℝ) - 1) * ‖gradient f x‖ := by rw [hnorm_g hx]

/-- **Norm-power objective** `x ↦ ‖x‖ ^ n` (`2 ≤ n`) is `(2 * n, 2 * n - 1)`-smooth
(`IsL0L1Smooth`) on any real Hilbert space. -/
theorem isL0L1Smooth_norm_pow {n : ℕ} (hn : 2 ≤ n) :
    IsL0L1Smooth (2 * n) (2 * n - 1) (fun x : E ↦ ‖x‖ ^ n) :=
  (isTwiceDiffL0L1Smooth_norm_pow hn).isL0L1Smooth
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) n)

/-- Sharp global `L`-smoothness of the finite-sum logistic regression objective with
`L = (max_i ‖A i‖ ^ 2) / 4` when `1 ≤ n` and `∀ i, |y i| ≤ 1`. -/
theorem hasLipschitzGrad_logisticRegression_quarter {n : ℕ} (hn : 1 ≤ n) (A : Fin n → E)
    (y : Fin n → ℝ) (hy : ∀ i : Fin n, |y i| ≤ 1) :
    TauCeti.HasLipschitzGrad
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖A i‖ ^ 2) / 4)
      (fun x : E ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ)))
      (gradient (fun x : E ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ)))) := by
  set Lmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖A i‖ ^ 2)
  have hLmax : 0 ≤ Lmax :=
    (sq_nonneg ‖A ⟨0, hn⟩‖).trans (Finset.le_sup' (fun i : Fin n ↦ ‖A i‖ ^ 2) (Finset.mem_univ _))
  refine PaperLib.Optimization.hasLipschitzGrad_avg (div_nonneg hLmax (by norm_num)) fun i ↦ ?_
  rw [show (fun x : E ↦ Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))) =
      fun x : E ↦ Real.log (1 + Real.exp (-⟪y i • A i, x⟫_ℝ)) from
    funext fun x ↦ by simp [real_inner_smul_left]]
  have hnorm_le : ‖y i • A i‖ ^ 2 ≤ Lmax := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [hy i, abs_nonneg (y i)]) (sq_nonneg _)).trans
      ((one_mul _).trans_le (Finset.le_sup' (fun j : Fin n ↦ ‖A j‖ ^ 2) (Finset.mem_univ i)))
  exact (hasLipschitzGrad_logisticLoss (y i • A i)).mono
    (div_le_div_of_nonneg_right hnorm_le (by norm_num))

/-- Global `L`-smoothness of the finite-sum logistic regression objective with
`L = max_i ‖A i‖ ^ 2` when `1 ≤ n` and `∀ i, |y i| ≤ 1`. -/
theorem hasLipschitzGrad_logisticRegression {n : ℕ} (hn : 1 ≤ n) (A : Fin n → E) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, |y i| ≤ 1) :
    TauCeti.HasLipschitzGrad
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖A i‖ ^ 2))
      (fun x : E ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ)))
      (gradient (fun x : E ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ)))) :=
  (hasLipschitzGrad_logisticRegression_quarter hn A y hy).mono
    (by linarith [(hasLipschitzGrad_logisticRegression_quarter hn A y hy).nonneg])

end PaperExamples

section LogisticRegressionErratum

/-- **Logistic regression with `L₀ = 0` counterexample.** For `n = 2`, `A = ![1, -1]`,
`y = ![1, 1]` on `ℝ`, the logistic regression average is convex and `C²` yet fails
`IsTwiceDiffL0L1Smooth 0 L₁`, `IsL0L1Smooth 0 L₁`, and `IsLocalL0L1Smooth 0 L₁` for every
`L₁ : ℝ`. -/
theorem exists_logisticRegression_not_l0l1Smooth_zero :
    ∃ (A : Fin 2 → ℝ) (y : Fin 2 → ℝ), (∀ i : Fin 2, |y i| ≤ 1) ∧
      let f : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))
      ConvexOn ℝ univ f ∧ ContDiff ℝ 2 f ∧
        ∀ L₁ : ℝ, ¬ IsTwiceDiffL0L1Smooth 0 L₁ f ∧ ¬ IsL0L1Smooth 0 L₁ f ∧
          ¬ IsLocalL0L1Smooth 0 L₁ f := by
  let A : Fin 2 → ℝ := ![1, -1]; let y : Fin 2 → ℝ := ![1, 1]
  let f : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log (1 + Real.exp (-y i * ⟪A i, x⟫_ℝ))
  refine ⟨A, y, fun i ↦ by fin_cases i <;> norm_num [y], ?_⟩
  change ConvexOn ℝ univ f ∧ ContDiff ℝ 2 f ∧ ∀ L₁ : ℝ,
    ¬ IsTwiceDiffL0L1Smooth 0 L₁ f ∧ ¬ IsL0L1Smooth 0 L₁ f ∧ ¬ IsLocalL0L1Smooth 0 L₁ f
  have hf_eq : f = fun x : ℝ ↦
      (2 : ℝ)⁻¹ * (Real.log (1 + Real.exp (-x)) + Real.log (1 + Real.exp x)) := by
    ext x; simp [f, A, y, Fin.sum_univ_two]
  have hf_conv : ConvexOn ℝ univ f := by simpa [f] using convexOn_logisticRegression 2 A y
  have hf_c2 : ContDiff ℝ 2 f := hf_eq ▸ contDiff_const.mul (logistic_profile_contDiff.add
    ((contDiff_const.add Real.contDiff_exp).log fun t ↦ (add_pos zero_lt_one (Real.exp_pos t)).ne'))
  have hf_grad : ∀ t : ℝ,
      gradient f t = (2 : ℝ)⁻¹ * (-(1 + Real.exp t)⁻¹ + (1 + Real.exp (-t))⁻¹) := fun t ↦ by
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x)) ((1 + Real.exp (-t))⁻¹) t :=
      (((logistic_profile_hasDerivAt (-t)).comp t (hasDerivAt_neg t)).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
    rw [gradient_eq_deriv]
    exact (hf_eq ▸ ((logistic_profile_hasDerivAt t).add d2).const_mul (2 : ℝ)⁻¹).deriv
  have hf_grad0 : gradient f 0 = 0 := by simp [hf_grad]
  have hf_grad_pos : ∀ t : ℝ, 0 < t → 0 < gradient f t := fun t ht ↦ by
    rw [hf_grad]
    have hinv : (1 + Real.exp t)⁻¹ < (1 + Real.exp (-t))⁻¹ := inv_strictAnti₀ (by positivity)
      (by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht), Real.one_lt_exp_iff.2 ht])
    linarith
  have hf_deriv2_0 : HasDerivAt (gradient f) (1 / 4 : ℝ) 0 := by
    rw [show gradient f = fun t : ℝ ↦
        (2 : ℝ)⁻¹ * (-(1 + Real.exp t)⁻¹ + (1 + Real.exp (-t))⁻¹) from funext hf_grad]
    have d1 := (logistic_sigmoid_hasDerivAt 0).congr_deriv (by norm_num : _ = (1 / 4 : ℝ))
    have d2 : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹) (1 / 4 : ℝ) 0 :=
      ((((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg 0)).const_add 1).inv
        (add_pos zero_lt_one (Real.exp_pos (-(0 : ℝ)))).ne').congr_deriv (by norm_num)
    exact ((d1.add d2).const_mul (2 : ℝ)⁻¹).congr_deriv (by norm_num)
  have hnot_td : ∀ L₁ : ℝ, ¬ IsTwiceDiffL0L1Smooth 0 L₁ f := fun L₁ htd ↦ by
    have hle := htd.norm_fderiv_gradient_le 0
    rw [hf_grad0, norm_zero, mul_zero, add_zero] at hle
    have h1 := (fderiv ℝ (gradient f) 0).le_opNorm (1 : ℝ)
    rw [show (fderiv ℝ (gradient f) 0) (1 : ℝ) = 1 / 4 by
      rw [hf_deriv2_0.hasFDerivAt.fderiv]; simp] at h1
    norm_num at h1; linarith
  refine ⟨hf_conv, hf_c2, fun L₁ ↦ ⟨hnot_td L₁, fun hsl ↦ ?_, fun hloc ↦ ?_⟩⟩
  · by_cases hL₁ : 0 ≤ L₁
    · exact hnot_td L₁ ((isTwiceDiffL0L1Smooth_iff_isL0L1Smooth le_rfl hL₁ hf_c2 hf_conv).2 hsl)
    · have hbound := hsl.norm_gradient_sub_le 1 0
      rw [hf_grad0, sub_zero, zero_add, sub_zero, norm_one, mul_one] at hbound
      nlinarith [not_le.1 hL₁, norm_pos_iff.2 (hf_grad_pos 1 zero_lt_one).ne',
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 hL₁).le
          (sSup_norm_gradient_segment_nonneg hf_conv (hf_c2.differentiable (by norm_num)) 1 0)]
  · set x : ℝ := (L₁ + 1)⁻¹
    have hx : 0 < x := inv_pos.2 (by linarith [hloc.nonneg_right])
    have hbound := hloc.norm_gradient_sub_le_of_mul_le (x := x) (y := 0) (by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos hx, show L₁ * x = L₁ / (L₁ + 1) from rfl,
        div_le_one (by linarith [hloc.nonneg_right])]; linarith)
    rw [hf_grad0, sub_zero, norm_zero, mul_zero, add_zero, zero_mul, norm_le_zero_iff] at hbound
    exact (hf_grad_pos x hx).ne' hbound

end LogisticRegressionErratum

end Papers.arxiv_2510_16468

end
