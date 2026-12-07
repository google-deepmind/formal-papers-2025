module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.SufficientlyConvex

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Robustness of the Trace-Log-Det Covariance Estimator

Specializes the sufficiently convex covariance-estimation framework to the trace-log-det generator
$g(x) = x - \ln x$ with Lambert-$W$ inverse branches $g_1(y) = -W_0(-e^{-y})$ and
$g_2(y) = -W_{-1}(-e^{-y})$, establishes the matrix identity
$\mathrm{Re}\,\mathrm{tr}(Z^{-1} W) + \ln(\mathrm{Re}\,\det Z) = f(Z, W) + \ln(\mathrm{Re}\,\det W)$
on $\mathbb{HPD}^M$, and proves quantitative operator-norm robustness with explicit modulus
$\delta_{\mathrm{tld}}(\varepsilon)$ for `arXiv:2510.07044v2`.

## Main declarations

* `Papers.arxiv_2510_07044.lambertW_neg_log_four_div_four`,
  `Papers.arxiv_2510_07044.lambertWNeg_neg_log_four_div_four`: branch evaluations
  $W_0(-\ln 4 / 4) = -\ln 2$ and $W_{-1}(-\ln 4 / 4) = -\ln 4$.
* `Papers.arxiv_2510_07044.posDef_det_re_pos`,
  `Papers.arxiv_2510_07044.posDef_det_eq_ofReal_re`: positivity and reality of $\det Z$ for
  $Z \in \mathbb{HPD}^M$.
* `Papers.arxiv_2510_07044.isSufficientlyConvexTuple_traceLogDet`,
  `Papers.arxiv_2510_07044.isSufficientlyConvex_traceLogDetGenerator`,
  `Papers.arxiv_2510_07044.traceLogDetObj_eq_covEstimatorObj_add_log_det`,
  `Papers.arxiv_2510_07044.traceLogDetObj_self_le`,
  `Papers.arxiv_2510_07044.traceLogDetObj_eq_self_iff`: sufficient convexity of the trace-log-det
  tuple, objective decomposition, and exact characterization of unperturbed minimizers.
* `Papers.arxiv_2510_07044.traceLogDetRobustDelta`,
  `Papers.arxiv_2510_07044.traceLogDetRobustDelta_eq_convexRobustDelta`,
  `Papers.arxiv_2510_07044.opNorm_sub_le_of_traceLogDet_minimizer`,
  `Papers.arxiv_2510_07044.exists_traceLogDet_robust_modulus`: explicit robustness modulus
  $\delta_{\mathrm{tld}}(\varepsilon)$ and error bound $\|X - Z\|_{2 \to 2} \le \varepsilon$.

## Source correspondence

* `Sections/proof_trace_log_det_estimation.tex`:
  `\label{Equation:W_0:value}`, `\label{Equation:Theorem:trace_logdet:optimization}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Lambert-$W$ Branch Evaluations at $-\ln 4 / 4$ -/

private lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.log_pow]; ring

/-- Principal Lambert-$W$ evaluation $W_0(-\ln 4 / 4) = -\ln 2$. -/
theorem lambertW_neg_log_four_div_four : Real.lambertW (-Real.log 4 / 4) = -Real.log 2 := by
  have hw : -1 ≤ -Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hexp : (-Real.log 2) * Real.exp (-Real.log 2) = -Real.log 4 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), log_four_eq_two_mul_log_two]
    ring
  rw [← hexp, Real.lambertW_mul_exp_self hw]

/-- Lower Lambert-$W$ evaluation $W_{-1}(-\ln 4 / 4) = -\ln 4$. -/
theorem lambertWNeg_neg_log_four_div_four : Real.lambertWNeg (-Real.log 4 / 4) = -Real.log 4 := by
  have hw : -Real.log 4 ≤ -1 := by linarith [Real.log_two_gt_d9, log_four_eq_two_mul_log_two]
  have hexp : (-Real.log 4) * Real.exp (-Real.log 4) = -Real.log 4 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
  rw [← hexp, Real.lambertWNeg_mul_exp_self hw]

/-! ### 2. Determinant Reality and Positivity on $\mathbb{HPD}^M$ -/

/-- For $Z \in \mathbb{HPD}^M$, $\mathrm{Re}\,\det Z = \prod_{m=1}^M \lambda_m(Z)$. -/
theorem posDef_det_re_eq_prod_eigenvalues {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef) :
    Z.det.re = ∏ m : Fin M, hZ.isHermitian.eigenvalues m := by
  have hdet : Z.det = ((∏ m : Fin M, hZ.isHermitian.eigenvalues m : ℝ) : ℂ) := by
    rw [hZ.isHermitian.det_eq_prod_eigenvalues]; push_cast; rfl
  rw [hdet, Complex.ofReal_re]

/-- For $Z \in \mathbb{HPD}^M$, $\det Z$ is real and equals $(\mathrm{Re}\,\det Z : \mathbb{C})$. -/
theorem posDef_det_eq_ofReal_re {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef) :
    Z.det = (Z.det.re : ℂ) := by
  rw [posDef_det_re_eq_prod_eigenvalues hZ, hZ.isHermitian.det_eq_prod_eigenvalues]
  push_cast; rfl

/-- For $Z \in \mathbb{HPD}^M$, $\mathrm{Re}\,\det Z > 0$. -/
theorem posDef_det_re_pos {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef) :
    0 < Z.det.re := by
  rw [posDef_det_re_eq_prod_eigenvalues hZ]
  exact Finset.prod_pos fun m _ ↦ hZ.eigenvalues_pos m

/-! ### 3. Sufficient Convexity of the Trace-Log-Det Generator Tuple -/

private lemma hasDerivAt_traceLogDetGenerator {x : ℝ} (hx : 0 < x) :
    HasDerivAt traceLogDetGenerator (1 - x⁻¹) x := by
  rw [traceLogDetGenerator_def]
  exact (hasDerivAt_id x).sub (Real.hasDerivAt_log hx.ne')

private lemma deriv_traceLogDetGenerator {x : ℝ} (hx : 0 < x) :
    deriv traceLogDetGenerator x = 1 - x⁻¹ :=
  (hasDerivAt_traceLogDetGenerator hx).deriv

private lemma neg_exp_neg_ge_of_one_le {y : ℝ} (hy : 1 ≤ y) : -Real.exp (-1) ≤ -Real.exp (-y) :=
  neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hy))

/-- The trace-log-det tuple
$(x \mapsto x - \ln x,\, y \mapsto -W_0(-e^{-y}),\, y \mapsto -W_{-1}(-e^{-y}),\,
  (1 - \ln 2)/\ln 2,\, \ln 4 - 1)$ is sufficiently convex. -/
theorem isSufficientlyConvexTuple_traceLogDet :
    IsSufficientlyConvexTuple traceLogDetGenerator traceLogDetInvLeft traceLogDetInvRight
      ((1 - Real.log 2) / Real.log 2) (Real.log 4 - 1) where
  ν_pos := div_pos (by linarith [Real.log_two_lt_d9]) (by linarith [Real.log_two_gt_d9])
  ε₀_mem := ⟨by linarith [Real.log_two_gt_d9, log_four_eq_two_mul_log_two],
    by linarith [Real.log_two_lt_d9, log_four_eq_two_mul_log_two]⟩
  g₁_mem y hy := by
    simp only [traceLogDetGenerator_apply, Real.log_one, sub_zero] at hy
    rw [traceLogDetInvLeft_apply]
    have hge := neg_exp_neg_ge_of_one_le hy
    have hlt0 : -Real.exp (-y) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    have hw_lt : Real.lambertW (-Real.exp (-y)) < 0 := by
      simpa [Real.lambertW_zero] using Real.lambertW_strictMonoOn hge
        (show -Real.exp (-1) ≤ 0 by linarith [Real.exp_pos (-1)]) hlt0
    exact ⟨neg_pos.mpr hw_lt, by linarith [Real.lambertW_ge_neg_one hge]⟩
  g₂_mem y hy := by
    simp only [traceLogDetGenerator_apply, Real.log_one, sub_zero] at hy
    rw [traceLogDetInvRight_apply, mem_Ici]
    linarith [Real.lambertWNeg_le_neg_one (neg_exp_neg_ge_of_one_le hy)
      (neg_lt_zero.mpr (Real.exp_pos _))]
  tendsto_zero := by
    rw [traceLogDetGenerator_def]
    have h1 : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [sub_eq_add_neg] using Filter.Tendsto.add_atTop h1 h2
  tendsto_atTop := by
    refine Filter.tendsto_atTop_mono' atTop
      (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
      (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog := Real.log_le_sub_one_of_pos (half_pos hx_pos)
    rw [Real.log_div hx_pos.ne' two_ne_zero] at hlog
    rw [traceLogDetGenerator_apply]
    dsimp only [id]
    linarith [Real.log_two_lt_d9]
  continuousOn := by
    rw [traceLogDetGenerator_def]
    exact continuousOn_id.sub (Real.continuousOn_log.mono fun x hx ↦ (mem_Ioi.mp hx).ne')
  strictAntiOn_Ioc := by
    have hcont : ContinuousOn traceLogDetGenerator (Ioc 0 1) := by
      rw [traceLogDetGenerator_def]
      exact continuousOn_id.sub (Real.continuousOn_log.mono fun x hx ↦ hx.1.ne')
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont ?_
    rw [interior_Ioc]
    intro x hx
    rw [deriv_traceLogDetGenerator hx.1]
    have hinv : 1 < x⁻¹ := one_lt_inv₀ hx.1 |>.mpr hx.2
    linarith
  g₁_left_inv x hx := by
    rw [traceLogDetInvLeft_apply, traceLogDetGenerator_apply]
    have hexp : -Real.exp (-(x - Real.log x)) = (-x) * Real.exp (-x) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hx.1]; ring
    rw [hexp, Real.lambertW_mul_exp_self (by linarith [hx.2]), neg_neg]
  g₁_right_inv y hy := by
    simp only [traceLogDetGenerator_apply, Real.log_one, sub_zero] at hy
    rw [traceLogDetInvLeft_apply, traceLogDetGenerator_apply]
    have hge := neg_exp_neg_ge_of_one_le hy
    set w : ℝ := Real.lambertW (-Real.exp (-y))
    have hw_lt : w < 0 := by
      simpa [w, Real.lambertW_zero] using Real.lambertW_strictMonoOn hge
        (show -Real.exp (-1) ≤ 0 by linarith [Real.exp_pos (-1)])
        (neg_lt_zero.mpr (Real.exp_pos _))
    have hw_eq : (-w) * Real.exp w = Real.exp (-y) := by
      have hm := Real.lambertW_mul_exp hge; dsimp only [w] at hm ⊢; linarith
    have hlog := congr_arg Real.log hw_eq
    rw [Real.log_mul (neg_pos.mpr hw_lt).ne' (Real.exp_pos w).ne', Real.log_exp, Real.log_exp]
      at hlog
    linarith
  strictMonoOn_Ici := by
    have hcont : ContinuousOn traceLogDetGenerator (Ici 1) := by
      rw [traceLogDetGenerator_def]
      exact continuousOn_id.sub
        (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx).ne')
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
    rw [interior_Ici]
    intro x hx
    rw [deriv_traceLogDetGenerator (lt_trans zero_lt_one hx)]
    have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    linarith
  g₂_left_inv x hx := by
    rw [traceLogDetInvRight_apply, traceLogDetGenerator_apply]
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hexp : -Real.exp (-(x - Real.log x)) = (-x) * Real.exp (-x) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hx_pos]; ring
    rw [hexp, Real.lambertWNeg_mul_exp_self (by linarith), neg_neg]
  g₂_right_inv y hy := by
    simp only [traceLogDetGenerator_apply, Real.log_one, sub_zero] at hy
    rw [traceLogDetInvRight_apply, traceLogDetGenerator_apply]
    have hge := neg_exp_neg_ge_of_one_le hy
    have hlt0 : -Real.exp (-y) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    set w : ℝ := Real.lambertWNeg (-Real.exp (-y))
    have hw_le : w ≤ -1 := Real.lambertWNeg_le_neg_one hge hlt0
    have hw_eq : (-w) * Real.exp w = Real.exp (-y) := by
      have hm := Real.lambertWNeg_mul_exp hge hlt0; dsimp only [w] at hm ⊢; linarith
    have hlog := congr_arg Real.log hw_eq
    rw [Real.log_mul (by linarith : -w ≠ 0) (Real.exp_pos w).ne', Real.log_exp, Real.log_exp]
      at hlog
    linarith
  symm_bound ε hε := by
    set h : ℝ → ℝ := fun t ↦ -2 * t - Real.log (1 - t) + Real.log (1 + t)
    have hcont : ContinuousOn h (Icc 0 ε) := by
      have hc1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Icc 0 ε) :=
        Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦
          (by linarith [ht.2, hε.2] : 1 - t ≠ 0)
      have hc2 : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Icc 0 ε) :=
        Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun t ht ↦
          (by linarith [ht.1] : 1 + t ≠ 0)
      exact ((continuousOn_const.mul continuousOn_id).sub hc1).add hc2
    have hderiv : ∀ t ∈ Ioo 0 ε,
        HasDerivAt h (-2 * 1 - (1 - t)⁻¹ * (0 - 1) + (1 + t)⁻¹ * (0 + 1)) t := by
      intro t ht
      have hd1 := (Real.hasDerivAt_log (by linarith [ht.2, hε.2] : 1 - t ≠ 0)).comp t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have hd2 := (Real.hasDerivAt_log (by linarith [ht.1] : 1 + t ≠ 0)).comp t
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
      exact (((hasDerivAt_id t).const_mul (-2)).sub hd1).add hd2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hcont
      (fun t ht ↦ (hderiv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        have hpos1 : 0 < 1 - t := by linarith [ht.2, hε.2]
        have hpos2 : 0 < 1 + t := by linarith [ht.1]
        have heq : -2 * 1 - (1 - t)⁻¹ * (0 - 1) + (1 + t)⁻¹ * (0 + 1) =
            2 * t ^ 2 / ((1 - t) * (1 + t)) := by field_simp; ring
        rw [heq]; positivity
    have h0le := hmono (left_mem_Icc.mpr hε.1.le) (right_mem_Icc.mpr hε.1.le) hε.1.le
    dsimp only [h] at h0le
    simp only [mul_zero, sub_zero, add_zero, Real.log_one] at h0le
    simp only [traceLogDetGenerator_apply]; linarith
  convexOn_Ici := by
    rw [traceLogDetGenerator_def]
    refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hy) ha hb hab
    simp only [smul_eq_mul] at hlog ⊢
    linarith
  differentiableOn x hx :=
    (hasDerivAt_traceLogDetGenerator (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
  deriv_ne_zero x hx hne := by
    rw [deriv_traceLogDetGenerator hx]
    intro h0
    have h1 : x⁻¹ = 1 := by linarith
    exact hne (inv_eq_one.mp h1)
  deriv_ratio_ge ε hε := by
    have hε_lt1 : ε < 1 := by linarith [hε.2, Real.log_two_lt_d9, log_four_eq_two_mul_log_two]
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    have h1m : 0 < 1 - ε := by linarith
    rw [deriv_traceLogDetGenerator h1p, deriv_traceLogDetGenerator h1m]
    have hε_ne : ε ≠ 0 := hε.1.ne'
    have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    have h2 : 1 - (1 - ε)⁻¹ = -ε / (1 - ε) := by field_simp; ring
    have hsimp : -(1 - (1 + ε)⁻¹) / (1 - (1 - ε)⁻¹) = (1 - ε) / (1 + ε) := by
      rw [h1, h2]; field_simp
    rw [hsimp, div_le_div_iff₀ (by linarith [Real.log_two_gt_d9]) h1p]
    linarith [hε.2, log_four_eq_two_mul_log_two]

/-- The trace-log-det scalar generator $x \mapsto x - \ln x$ is sufficiently convex. -/
theorem isSufficientlyConvex_traceLogDetGenerator : IsSufficientlyConvex traceLogDetGenerator :=
  (isSufficientlyConvex_iff traceLogDetGenerator).mpr
    ⟨traceLogDetInvLeft, traceLogDetInvRight, (1 - Real.log 2) / Real.log 2, Real.log 4 - 1,
      isSufficientlyConvexTuple_traceLogDet⟩

/-! ### 4. Trace-Log-Det Matrix Objective Decomposition and Exact Minimizer -/

/-- Exact decomposition $\mathrm{Re}\,\mathrm{tr}(Z^{-1} W) + \ln(\mathrm{Re}\,\det Z) =
f(Z, W) + \ln(\mathrm{Re}\,\det W)$ for all $W, Z \in \mathbb{HPD}^M$. -/
theorem traceLogDetObj_eq_covEstimatorObj_add_log_det {M : ℕ}
    {Z W : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef) (hW : W.PosDef) :
    traceLogDetObj Z W = covEstimatorObj traceLogDetGenerator Z W + Real.log W.det.re := by
  set S : Matrix (Fin M) (Fin M) ℂ := sandwichMatrix Z W
  have hS_pd : S.PosDef := posDef_sandwichMatrix hZ hW
  have hS : S.IsHermitian := isHermitian_sandwichMatrix hZ.isHermitian W
  have htr : (Z⁻¹ * W).trace.re = ∑ m : Fin M, hS.eigenvalues m := by
    have htr_eq : S.trace = (Z⁻¹ * W).trace := by
      rw [show S = _ from sandwichMatrix_def Z W]
      exact hW.posSemidef.trace_sqrt_mul_mul_sqrt Z⁻¹
    rw [← htr_eq, hS.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have hdet_mul : S.det.re * Z.det.re = W.det.re := by
    have : 0 ≤ W := hW.posSemidef.nonneg
    have hZ_det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
    have hC : S.det * Z.det = W.det := by
      calc S.det * Z.det
          = (CFC.sqrt W).det * (Z⁻¹).det * (CFC.sqrt W).det * Z.det := by
              simp only [S, sandwichMatrix_def, Matrix.det_mul]
        _ = ((CFC.sqrt W).det * (CFC.sqrt W).det) * ((Z⁻¹).det * Z.det) := by ring
        _ = (CFC.sqrt W * CFC.sqrt W).det * (Z⁻¹ * Z).det := by
              rw [← Matrix.det_mul, ← Matrix.det_mul]
        _ = W.det := by rw [CFC.sqrt_mul_sqrt_self W, Matrix.nonsing_inv_mul Z hZ_det,
            Matrix.det_one, mul_one]
    rw [posDef_det_eq_ofReal_re hS_pd, posDef_det_eq_ofReal_re hZ, posDef_det_eq_ofReal_re hW,
      ← Complex.ofReal_mul] at hC
    exact Complex.ofReal_injective hC
  have hlog_Z : Real.log Z.det.re =
      Real.log W.det.re - ∑ m : Fin M, Real.log (hS.eigenvalues m) := by
    have hlog_W : Real.log W.det.re = Real.log S.det.re + Real.log Z.det.re := by
      rw [← hdet_mul, Real.log_mul (posDef_det_re_pos hS_pd).ne' (posDef_det_re_pos hZ).ne']
    have hlog_S : Real.log S.det.re = ∑ m : Fin M, Real.log (hS.eigenvalues m) := by
      rw [posDef_det_re_eq_prod_eigenvalues hS_pd,
        Real.log_prod fun m _ ↦ (hS_pd.eigenvalues_pos m).ne']
    linarith
  rw [traceLogDetObj_apply, htr, hlog_Z,
    covEstimatorObj_eq_sum_eigenvalues traceLogDetGenerator hS]
  have hsum : ∑ m : Fin M, traceLogDetGenerator (hS.eigenvalues m) =
      (∑ m : Fin M, hS.eigenvalues m) - ∑ m : Fin M, Real.log (hS.eigenvalues m) := by
    simp only [traceLogDetGenerator_apply, Finset.sum_sub_distrib]
  linarith

/-- Global lower bound $\mathrm{traceLogDetObj}(X, X) \le \mathrm{traceLogDetObj}(Z, X)$ for all
$X, Z \in \mathbb{HPD}^M$. -/
theorem traceLogDetObj_self_le {M : ℕ} {X Z : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (hZ : Z.PosDef) :
    traceLogDetObj X X ≤ traceLogDetObj Z X := by
  rw [traceLogDetObj_eq_covEstimatorObj_add_log_det hX hX,
      traceLogDetObj_eq_covEstimatorObj_add_log_det hZ hX, covEstimatorObj_self _ hX]
  have hS := isHermitian_sandwichMatrix hZ.isHermitian X
  rw [covEstimatorObj_of_isHermitian _ hS]
  have hnice := isSufficientlyConvexTuple_traceLogDet.toSufficientlyNiceTuple
  have hsum : (M : ℝ) * traceLogDetGenerator 1 ≤
      ∑ m : Fin M, traceLogDetGenerator (sortedEig hS m) := by
    rw [show (M : ℝ) * traceLogDetGenerator 1 = ∑ _m : Fin M, traceLogDetGenerator 1 by simp]
    exact Finset.sum_le_sum fun m _ ↦
      hnice.apply_ge_one (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hX) m)
  linarith

/-- For $X, Z \in \mathbb{HPD}^M$, $\mathrm{traceLogDetObj}(Z, X) = \mathrm{traceLogDetObj}(X, X)$
if and only if $Z = X$. -/
theorem traceLogDetObj_eq_self_iff {M : ℕ} {X Z : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (hZ : Z.PosDef) :
    traceLogDetObj Z X = traceLogDetObj X X ↔ Z = X := by
  refine ⟨fun heq ↦ ?_, fun hZX ↦ by rw [hZX]⟩
  rcases eq_or_ne M 0 with rfl | hM_ne
  · ext i; exact Fin.elim0 i
  · have : NeZero M := ⟨hM_ne⟩
    have hnice := isSufficientlyConvexTuple_traceLogDet.toSufficientlyNiceTuple
    have hS := isHermitian_sandwichMatrix hZ.isHermitian X
    have hS_pd := posDef_sandwichMatrix hZ hX
    rw [traceLogDetObj_eq_covEstimatorObj_add_log_det hZ hX,
      traceLogDetObj_eq_covEstimatorObj_add_log_det hX hX, covEstimatorObj_self _ hX,
      covEstimatorObj_of_isHermitian _ hS] at heq
    have hsum_eq : ∑ m : Fin M, traceLogDetGenerator (sortedEig hS m) =
        ∑ _m : Fin M, traceLogDetGenerator 1 := by
      have hc : (M : ℝ) * traceLogDetGenerator 1 = ∑ _m : Fin M, traceLogDetGenerator 1 := by simp
      linarith
    have hall_eq : ∀ m : Fin M, sortedEig hS m = 1 := by
      intro m
      have hge : ∀ m' ∈ (Finset.univ : Finset (Fin M)),
          traceLogDetGenerator 1 ≤ traceLogDetGenerator (sortedEig hS m') := fun m' _ ↦
        hnice.apply_ge_one (sortedEig_pos_of_posDef hS_pd m')
      have hm_eq := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq.symm m (Finset.mem_univ m)
      exact (hnice.apply_eq_one_iff (sortedEig_pos_of_posDef hS_pd m)).mp hm_eq.symm
    have hmin1 : hS.minEigenvalue = 1 := by rw [← sortedEig_zero hS, hall_eq 0]
    have hmax1 : hS.maxEigenvalue = 1 := by rw [← sortedEig_last hS, hall_eq _]
    have hS1_norm : ‖sandwichMatrix Z X - 1‖ ≤ 0 := by
      have hI : (1 : Matrix (Fin M) (Fin M) ℂ).IsHermitian := isHermitian_one
      have hS1 : (sandwichMatrix Z X - 1).IsHermitian := hS.sub hI
      have hmax0 : hS1.maxEigenvalue ≤ 0 := by
        have h1 := hS.maxEigenvalue_add_le hI.neg
        have hcongr : (hS.add hI.neg).maxEigenvalue = hS1.maxEigenvalue := by
          have he : sandwichMatrix Z X + -1 = sandwichMatrix Z X - 1 := (sub_eq_add_neg _ 1).symm
          revert hS1; rw [← he]; intro hS1; rfl
        rw [hcongr, hI.maxEigenvalue_neg, IsHermitian.minEigenvalue_one, hmax1] at h1
        linarith
      have hmin0 : hS1.minEigenvalue ≤ 0 ∧ 0 ≤ hS1.minEigenvalue := by
        have h1 := hS1.le_minEigenvalue_add hI
        rw [(hS1.add hI).minEigenvalue_congr (sub_add_cancel _ 1) hS,
          IsHermitian.minEigenvalue_one, hmin1] at h1
        have h2 := hS.le_minEigenvalue_add hI.neg
        rw [(hS.add hI.neg).minEigenvalue_congr (sub_eq_add_neg _ 1).symm hS1,
          hI.minEigenvalue_neg, IsHermitian.maxEigenvalue_one, hmin1] at h2
        exact ⟨by linarith, by linarith⟩
      rw [hS1.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
      have hmin_eq0 : hS1.minEigenvalue = 0 := le_antisymm hmin0.1 hmin0.2
      have hmax_eq0 : hS1.maxEigenvalue = 0 :=
        le_antisymm hmax0 (hmin_eq0 ▸ hS1.minEigenvalue_le_maxEigenvalue)
      simp [hmin_eq0, hmax_eq0]
    have hS_eq_one : sandwichMatrix Z X = 1 :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hS1_norm)
    have hX_nn : 0 ≤ X := hX.posSemidef.nonneg
    have hsqrt_unit : IsUnit (CFC.sqrt X).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_of_mul_isUnit_left (by rw [CFC.sqrt_mul_sqrt_self X]; exact hX.isUnit))
    have hZinv_eq_Xinv : Z⁻¹ = X⁻¹ := by
      calc Z⁻¹
          = 1 * Z⁻¹ * 1 := by simp
        _ = ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * Z⁻¹ * (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hsqrt_unit, Matrix.mul_nonsing_inv _ hsqrt_unit]
        _ = (CFC.sqrt X)⁻¹ * sandwichMatrix Z X * (CFC.sqrt X)⁻¹ := by
              simp only [sandwichMatrix_def, Matrix.mul_assoc]
        _ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ := by rw [hS_eq_one, Matrix.mul_one]
        _ = CFC.sqrt X⁻¹ * CFC.sqrt X⁻¹ := by rw [hX.posSemidef.inv_sqrt]
        _ = X⁻¹ := by
              have : 0 ≤ X⁻¹ := hX.inv.posSemidef.nonneg
              exact CFC.sqrt_mul_sqrt_self X⁻¹
    rw [← Matrix.nonsing_inv_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit),
      hZinv_eq_Xinv, Matrix.nonsing_inv_nonsing_inv X
        ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)]

/-! ### 5. Explicit Robustness Modulus $\delta_{\mathrm{tld}}(\varepsilon)$ and Theorem -/

section TraceLogDetRobustness

variable {M : ℕ} [NeZero M]

/-- Explicit robustness modulus $\delta_{\mathrm{tld}}(\varepsilon)$ for the trace-log-det
covariance estimator. -/
def traceLogDetRobustDelta {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (β η ε : ℝ) : ℝ :=
  let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  let r_inv := Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
  min
    (min
      ((((1 - Real.log 2) * (M : ℝ)⁻¹) / (2 * Real.log 2)) *
        (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
        ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
        (Real.lambertW (-Real.exp (-(1 + η))) / Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε)
      ((1 / 2 : ℝ) * ε))
    (min
      (min
        ((Real.log 4 - 1) * (M : ℝ) * hX.isHermitian.maxEigenvalue * r_inv *
          (Real.lambertWNeg (-Real.exp (-(1 + η))) / Real.lambertW (-Real.exp (-(1 + η)))))
        (hX.isHermitian.minEigenvalue * r *
          (1 + Real.lambertW (-Real.exp (-(1 + η / (M : ℝ)))))))
      (min
        ((1 - Real.log 2) * hX.isHermitian.minEigenvalue * r)
        β))

theorem traceLogDetRobustDelta_def {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (β η ε : ℝ) :
    traceLogDetRobustDelta hX β η ε =
      let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
      let r_inv :=
        Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
      min
        (min
          ((((1 - Real.log 2) * (M : ℝ)⁻¹) / (2 * Real.log 2)) *
            (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
            ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
            (Real.lambertW (-Real.exp (-(1 + η))) / Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε)
          ((1 / 2 : ℝ) * ε))
        (min
          (min
            ((Real.log 4 - 1) * (M : ℝ) * hX.isHermitian.maxEigenvalue * r_inv *
              (Real.lambertWNeg (-Real.exp (-(1 + η))) / Real.lambertW (-Real.exp (-(1 + η)))))
            (hX.isHermitian.minEigenvalue * r *
              (1 + Real.lambertW (-Real.exp (-(1 + η / (M : ℝ)))))))
          (min
            ((1 - Real.log 2) * hX.isHermitian.minEigenvalue * r)
            β)) := by rfl

/-- Exact equality $\delta_{\mathrm{tld}}(\varepsilon) = \delta_c(\varepsilon)$ between
`traceLogDetRobustDelta` and `convexRobustDelta` specialized to the trace-log-det tuple. -/
theorem traceLogDetRobustDelta_eq_convexRobustDelta {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.PosDef) (β η ε : ℝ) :
    traceLogDetRobustDelta hX β η ε =
      convexRobustDelta traceLogDetGenerator traceLogDetInvLeft traceLogDetInvRight
        ((1 - Real.log 2) / Real.log 2) (Real.log 4 - 1) hX β η ε := by
  rw [traceLogDetRobustDelta_def, convexRobustDelta_def]
  simp only [traceLogDetGenerator_apply, traceLogDetInvLeft_apply, traceLogDetInvRight_apply,
    Real.log_one, sub_zero, neg_div_neg_eq, sub_neg_eq_add, add_sub_cancel]
  have hlog4_pos : 0 < Real.log 4 := by linarith [Real.log_two_gt_d9, log_four_eq_two_mul_log_two]
  have hexp4 : -Real.exp (-(Real.log 4 - Real.log (Real.log 4))) = -Real.log 4 / 4 := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hlog4_pos, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
  rw [hexp4, lambertW_neg_log_four_div_four]
  congr 1
  · congr 1; ring
  · congr 1
    · congr 1; ring
    · congr 1; ring

/-- Positivity of `traceLogDetRobustDelta` for $0 < \beta < \lambda_1(X)$, $\eta > 0$, and
$\varepsilon > 0$. -/
theorem traceLogDetRobustDelta_pos {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β η ε : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue)
    (hη : 0 < η) (hε : 0 < ε) :
    0 < traceLogDetRobustDelta hX β η ε := by
  rw [traceLogDetRobustDelta_eq_convexRobustDelta]
  exact convexRobustDelta_pos isSufficientlyConvexTuple_traceLogDet hX hβ_pos hβ_lt hη hε

/-- Local linearity of `traceLogDetRobustDelta` in a neighborhood $(0, r)$ of $0$. -/
theorem traceLogDetRobustDelta_eventually_linear {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef)
    {β η : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ c > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r, traceLogDetRobustDelta hX β η ε = c * ε := by
  simp_rw [traceLogDetRobustDelta_eq_convexRobustDelta]
  exact convexRobustDelta_eventually_linear isSufficientlyConvexTuple_traceLogDet hX hβ_pos hβ_lt hη

/-- Existence of a trace-log-det minimizer over any nonempty $\mathcal{H} \subseteq \mathbb{HPD}^M$
closed in $\mathbb{HPD}^M$. -/
theorem exists_traceLogDet_minimizer {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    (hH_ne : H.Nonempty) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef) :
    ∃ Z ∈ H, IsMinOn (fun Z' ↦ traceLogDetObj Z' W) H Z := by
  obtain ⟨Z, hZ_mem, hZ_min⟩ := exists_covEstimator_minimizer
    isSufficientlyConvexTuple_traceLogDet.toSufficientlyNiceTuple hH_sub hH_closed hH_ne hW
  refine ⟨Z, hZ_mem, fun Z' hZ' ↦ ?_⟩
  have hle : covEstimatorObj traceLogDetGenerator Z W ≤
      covEstimatorObj traceLogDetGenerator Z' W := hZ_min hZ'
  dsimp
  rw [traceLogDetObj_eq_covEstimatorObj_add_log_det (hH_sub hZ_mem) hW,
    traceLogDetObj_eq_covEstimatorObj_add_log_det (hH_sub hZ') hW]
  linarith [hle]

/-- Quantitative estimation-error bound for the trace-log-det covariance estimator: whenever
$X \in \mathcal{H} \subseteq \mathbb{HPD}^M$, $W \in \mathbb{HPD}^M$, and
$\|W - X\|_{2 \to 2} \le \delta_{\mathrm{tld}}(\varepsilon)$, every minimizer $Z \in \mathcal{H}$
of $Z' \mapsto \mathrm{traceLogDetObj}(Z', W)$ over $\mathcal{H}$ satisfies
$\|X - Z\|_{2 \to 2} \le \varepsilon$. -/
theorem opNorm_sub_le_of_traceLogDet_minimizer {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef}) {X W Z : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H)
    (hW : W.PosDef) {β η ε : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε)
    (hWX : ‖W - X‖ ≤ traceLogDetRobustDelta (hH_sub hX_mem) β η ε)
    (hZ_mem : Z ∈ H) (hZ_min : IsMinOn (fun Z' ↦ traceLogDetObj Z' W) H Z) : ‖X - Z‖ ≤ ε := by
  rw [traceLogDetRobustDelta_eq_convexRobustDelta] at hWX
  refine opNorm_sub_le_of_convexRobustDelta isSufficientlyConvexTuple_traceLogDet hH_sub hX_mem hW
    hβ_pos hβ_lt hη hε hWX hZ_mem fun Z' hZ' ↦ ?_
  have hle : traceLogDetObj Z W ≤ traceLogDetObj Z' W := hZ_min hZ'
  rw [traceLogDetObj_eq_covEstimatorObj_add_log_det (hH_sub hZ_mem) hW,
    traceLogDetObj_eq_covEstimatorObj_add_log_det (hH_sub hZ') hW] at hle
  dsimp; linarith

/-- Existential robustness theorem for the trace-log-det covariance estimator on
$\mathcal{H} \subseteq \mathbb{HPD}^M$ closed in $\mathbb{HPD}^M$. -/
theorem exists_traceLogDet_robust_modulus {H : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hH_sub : H ⊆ {A | A.PosDef})
    (hH_closed : IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H))
    {X : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) {β η : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef → ‖W - X‖ ≤ δ ε →
        (∃ Z ∈ H, IsMinOn (fun Z' ↦ traceLogDetObj Z' W) H Z) ∧
        ∀ Z ∈ H, IsMinOn (fun Z' ↦ traceLogDetObj Z' W) H Z → ‖X - Z‖ ≤ ε :=
  ⟨fun ε ↦ traceLogDetRobustDelta (hH_sub hX_mem) β η ε,
    fun _ hε ↦ traceLogDetRobustDelta_pos (hH_sub hX_mem) hβ_pos hβ_lt hη hε,
    fun _ hε _ hW hWX ↦ ⟨exists_traceLogDet_minimizer hH_sub hH_closed ⟨X, hX_mem⟩ hW,
      fun _ hZ_mem hZ_min ↦
        opNorm_sub_le_of_traceLogDet_minimizer hH_sub hX_mem hW hβ_pos hβ_lt hη hε
          hWX hZ_mem hZ_min⟩⟩

end TraceLogDetRobustness

end Papers.arxiv_2510_07044
