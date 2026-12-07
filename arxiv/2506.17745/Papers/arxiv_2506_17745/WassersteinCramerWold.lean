module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs
public import Papers.arxiv_2506_17745.WassersteinSmoothing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Papers.arxiv_2506_17745.Cutoff
import Papers.arxiv_2506_17745.FourierBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Quantitative Cramér–Wold Theorem for Kantorovich–Wasserstein Distance (Section 1)

Formalization of Theorem 1.1 (eq. `(1.1)`) and the compactly supported unit-ball specialization
(eq. `(1.2)`) from Sergey G. Bobkov and Friedrich Götze, *A Quantitative Cramér–Wold Theorem for
Zolotarev Distances* (`arXiv:2506.17745`), proven under standard Lean axioms using the smoothing
and homogeneity API in `Papers.arxiv_2506_17745.WassersteinSmoothing`.

## Main declarations

- `Papers.arxiv_2506_17745.theorem_1_1_wasserstein_cramer_wold`:
  Theorem 1.1
  (`W₁(μ, ν) ≤ c b^{1-β} (sup_{|θ|=1} W₁(μ_θ, ν_θ))^β`, `β = 2 / (2 + d q / (q - 1))`)
  with a dimension-free absolute constant `c > 0`.
- `Papers.arxiv_2506_17745.corollary_1_2_wasserstein_unit_ball`:
  eq. `(1.2)` for probability measures supported on the closed unit ball `B_1 ⊆ ℝ^d` with
  exponent `2 / (2 + d)`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 1
  (lines 165–179): Theorem 1.1, eq. `(1.1)`, and eq. `(1.2)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators Convolution Topology
open MeasureTheory Set Filter

/-! ### `C¹` mollification, radial cutoff gradient bound, and Plancherel estimate -/

private theorem norm_fderiv_le_one_of_lipschitzWith {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ (1 : ℕ∞) u)
    (hu_lip : LipschitzWith 1 u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ u x‖ ≤ 1 := by
  have hfd := (hu_cd.differentiable (by decide) x).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hline : HasDerivAt (fun t : ℝ ↦ u (x + t • v)) (fderiv ℝ u x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by simpa using hfd
    exact hfd'.comp_hasDerivAt 0 h1
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (u (x + t • v) - u x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ u x v)) := by
    simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, div_eq_inv_mul,
      zero_smul, add_zero] using hline.tendsto_slope_zero
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  have hlip := hu_lip.dist_le_mul (x + t • v) x
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs] at hlip
  calc |t|⁻¹ * |u (x + t • v) - u x|
      ≤ |t|⁻¹ * (|t| * ‖v‖) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
    _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

private theorem exists_c1_lipschitz_approx {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_lip : LipschitzWith 1 u) (hu0 : u 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (1 : ℕ∞) v ∧ LipschitzWith 1 v ∧ v 0 = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin d), |v x - u x| ≤ 2 * δ := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hg_cd : ContDiff ℝ (1 : ℕ∞) g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := 1)) hu_lip.continuous.locallyIntegrable
  have hφ_int : Integrable (φ.normed volume) volume :=
    (φ.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed
  have hg_int : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ φ.normed volume t * u (x - t)) volume :=
    fun x ↦ ((φ.contDiff_normed (n := 0)).continuous.mul
      (hu_lip.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hg_apply : ∀ x : EuclideanSpace ℝ (Fin d),
      g x = ∫ t : EuclideanSpace ℝ (Fin d), φ.normed volume t * u (x - t) := fun x ↦ by
    simp only [g, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hnorm_zero : ∀ t : EuclideanSpace ℝ (Fin d), δ ≤ ‖t‖ → φ.normed volume t = 0 :=
    fun t ht ↦ by
      rw [ContDiffBump.normed_def, φ.zero_of_le_dist (by simpa [φ, dist_zero_right] using ht),
        zero_div]
  have hg_close : ∀ x : EuclideanSpace ℝ (Fin d), |g x - u x| ≤ δ := fun x ↦ by
    have hconst : u x = ∫ t : EuclideanSpace ℝ (Fin d), φ.normed volume t * u x := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
    rw [hg_apply x]; conv_lhs => rw [hconst]
    rw [← integral_sub (hg_int x) (hφ_int.mul_const (u x))]
    calc |∫ t, (φ.normed volume t * u (x - t) - φ.normed volume t * u x)|
        ≤ ∫ t, |φ.normed volume t * u (x - t) - φ.normed volume t * u x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t, φ.normed volume t * δ :=
          integral_mono ((hg_int x).sub (hφ_int.mul_const (u x))).abs (hφ_int.mul_const δ)
            fun t ↦ by
              rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
              by_cases ht : ‖t‖ < δ
              · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
                have hlip := hu_lip.dist_le_mul (x - t) x
                simp only [NNReal.coe_one, one_mul, dist_eq_norm,
                  sub_sub_cancel_left, norm_neg] at hlip
                exact hlip.trans ht.le
              · push Not at ht; rw [hnorm_zero t ht, zero_mul, zero_mul]
      _ = δ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g x - g 0
  refine ⟨v, hg_cd.sub contDiff_const, ?_, by simp [v], fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [v, NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right]
    rw [hg_apply x, hg_apply y, ← integral_sub (hg_int x) (hg_int y)]
    calc |∫ t, (φ.normed volume t * u (x - t) - φ.normed volume t * u (y - t))|
        ≤ ∫ t, |φ.normed volume t * u (x - t) - φ.normed volume t * u (y - t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t, φ.normed volume t * dist x y :=
          integral_mono ((hg_int x).sub (hg_int y)).abs (hφ_int.mul_const (dist x y)) fun t ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
            refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
            simpa [Real.dist_eq, dist_eq_norm] using hu_lip.dist_le_mul (x - t) (y - t)
      _ = dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · have h0 : |g 0| ≤ δ := by simpa [hu0] using hg_close 0
    rw [show v x - u x = (g x - u x) - g 0 by simp [v]; ring]
    calc |(g x - u x) - g 0| ≤ |g x - u x| + |g 0| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hg_close x) h0
      _ = 2 * δ := by ring

private theorem cutoff_c1_grad_bound {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ (1 : ℕ∞) u)
    (hu_lip : LipschitzWith 1 u) (hu0 : u 0 = 0) :
    let u_r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x * cutoffPsi d 1 (r⁻¹ • x)
    ContDiff ℝ (1 : ℕ∞) u_r ∧
      (∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u_r x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ u_r x‖ ≤ 5) := by
  intro u_r
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u_r x = 0 := fun x hx ↦ by
    have h1 : 1 ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
        one_le_div hr]
      exact hx.le
    simp only [u_r, cutoffPsi_eq_zero d 1 h1, mul_zero]
  refine ⟨hu_cd.mul ((contDiff_cutoffPsi d 1 le_rfl).comp L.contDiff), hsupp, fun x ↦ ?_⟩
  by_cases hx : r < ‖x‖
  · have hev : u_r =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hsupp y hy
    rw [hev.fderiv_eq]; simp
  · push Not at hx
    have hdu : HasFDerivAt u (fderiv ℝ u x) x := (hu_cd.differentiable (by decide) x).hasFDerivAt
    have hdpsi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ cutoffPsi d 1 (r⁻¹ • y))
        ((fderiv ℝ (cutoffPsi d 1) (r⁻¹ • x)).comp L) x :=
      (((contDiff_cutoffPsi d 1 le_rfl).differentiable (by decide) (r⁻¹ • x)).hasFDerivAt).comp x
        L.hasFDerivAt
    change ‖fderiv ℝ (u * fun y ↦ cutoffPsi d 1 (r⁻¹ • y)) x‖ ≤ 5
    rw [(hdu.mul hdpsi).fderiv]
    have hux : |u x| ≤ r := by
      have h := hu_lip.dist_le_mul x 0
      simp only [hu0, NNReal.coe_one, one_mul, dist_zero_right, Real.norm_eq_abs] at h
      exact h.trans hx
    have hpsi_bd : |cutoffPsi d 1 (r⁻¹ • x)| ≤ 1 := by
      have hmem := cutoffPsi_mem_Icc d 1 (r⁻¹ • x)
      rw [abs_of_nonneg hmem.1]; exact hmem.2
    have hL_norm : ‖L‖ ≤ r⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun v ↦ by
        simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hcomp_norm : ‖(fderiv ℝ (cutoffPsi d 1) (r⁻¹ • x)).comp L‖ ≤ 4 * r⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_fderiv_cutoffPsi_one_le d _) hL_norm (norm_nonneg _) (by norm_num))
    calc ‖u x • (fderiv ℝ (cutoffPsi d 1) (r⁻¹ • x)).comp L +
            cutoffPsi d 1 (r⁻¹ • x) • fderiv ℝ u x‖
        ≤ |u x| * ‖(fderiv ℝ (cutoffPsi d 1) (r⁻¹ • x)).comp L‖ +
            |cutoffPsi d 1 (r⁻¹ • x)| * ‖fderiv ℝ u x‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
            (u x • (fderiv ℝ (cutoffPsi d 1) (r⁻¹ • x)).comp L)
            (cutoffPsi d 1 (r⁻¹ • x) • fderiv ℝ u x)
      _ ≤ r * (4 * r⁻¹) + 1 * 1 :=
          add_le_add (mul_le_mul hux hcomp_norm (norm_nonneg _) hr.le)
            (mul_le_mul hpsi_bd (norm_fderiv_le_one_of_lipschitzWith hu_cd hu_lip x)
              (norm_nonneg _) zero_le_one)
      _ = 5 := by rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]; norm_num

private theorem tail_diff_smoothed_le {d : ℕ} {q r ε : ℝ} (hq : 1 < q) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q 1 μ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_lip : LipschitzWith 1 u) (hu0 : u 0 = 0)
    (hu_sm_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      u x * smoothedDensity ε μ x) volume) :
    let u_r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x * cutoffPsi d 1 (r⁻¹ • x)
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u_r x * smoothedDensity ε μ x) volume ∧
      |(∫ x : EuclideanSpace ℝ (Fin d), u x * smoothedDensity ε μ x) -
          (∫ x : EuclideanSpace ℝ (Fin d), u_r x * smoothedDensity ε μ x)| ≤
        2 * (4 / r) ^ (q - 1) := by
  intro u_r
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q 1 μ).mp hμ).1
  obtain ⟨hq_int, hq_le⟩ := smoothedDensity_q_moment_le hq hε0 hε1 hμ
  have hur_cont : Continuous u_r :=
    hu_lip.continuous.mul ((contDiff_cutoffPsi d 1 le_rfl).continuous.comp
      (continuous_const_smul r⁻¹))
  have hur_sm_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      u_r x * smoothedDensity ε μ x) volume :=
    hu_sm_int.norm.mono'
      (hur_cont.aestronglyMeasurable.mul
        (stronglyMeasurable_smoothedDensity ε μ).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        have hmem := cutoffPsi_mem_Icc d 1 (r⁻¹ • x)
        have hsm_nn := smoothedDensity_nonneg hε0 μ x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hmem.1, abs_of_nonneg hsm_nn]
        calc |u x| * cutoffPsi d 1 (r⁻¹ • x) * smoothedDensity ε μ x
            ≤ (|u x| * 1) * smoothedDensity ε μ x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg _)) hsm_nn
          _ = |u x| * smoothedDensity ε μ x := by rw [mul_one])
  refine ⟨hur_sm_int, ?_⟩
  rw [← integral_sub hu_sm_int hur_sm_int]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |u x * smoothedDensity ε μ x - u_r x * smoothedDensity ε μ x| ≤
        (2 / r) ^ (q - 1) * (‖x‖ ^ q * smoothedDensity ε μ x) := fun x ↦ by
    have hsm_nn := smoothedDensity_nonneg hε0 μ x
    have hmem := cutoffPsi_mem_Icc d 1 (r⁻¹ • x)
    rw [show u x * smoothedDensity ε μ x - u_r x * smoothedDensity ε μ x =
        u x * (1 - cutoffPsi d 1 (r⁻¹ • x)) * smoothedDensity ε μ x by simp only [u_r]; ring,
      abs_mul, abs_mul, abs_of_nonneg hsm_nn, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
    by_cases hx : ‖x‖ ≤ r / 2
    · have hhalf : ‖r⁻¹ • x‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
          div_le_iff₀ hr]; linarith
      rw [cutoffPsi_eq_one d 1 hhalf, sub_self, mul_zero, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q) hsm_nn)
    · push Not at hx
      have hux : |u x| ≤ ‖x‖ := by
        simpa [hu0, Real.dist_eq, dist_zero_right] using hu_lip.dist_le_mul x 0
      have hpow1 : 1 ≤ ((2 / r) * ‖x‖) ^ (q - 1) :=
        Real.one_le_rpow (by rw [div_mul_eq_mul_div, one_le_div hr]; linarith) (by linarith)
      rw [Real.mul_rpow (by positivity) (norm_nonneg x)] at hpow1
      have hx_le : ‖x‖ ≤ (2 / r) ^ (q - 1) * ‖x‖ ^ q := by
        have hmul := mul_le_mul_of_nonneg_right hpow1 (norm_nonneg x)
        rwa [one_mul, mul_assoc, ← Real.rpow_add_one (by linarith : ‖x‖ ≠ 0),
          sub_add_cancel] at hmul
      calc |u x| * (1 - cutoffPsi d 1 (r⁻¹ • x)) * smoothedDensity ε μ x
          ≤ (‖x‖ * 1) * smoothedDensity ε μ x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hux (by linarith [hmem.1]) (by linarith [hmem.2]) (norm_nonneg x))
              hsm_nn
        _ = ‖x‖ * smoothedDensity ε μ x := by rw [mul_one]
        _ ≤ ((2 / r) ^ (q - 1) * ‖x‖ ^ q) * smoothedDensity ε μ x :=
            mul_le_mul_of_nonneg_right hx_le hsm_nn
        _ = (2 / r) ^ (q - 1) * (‖x‖ ^ q * smoothedDensity ε μ x) := by ring
  calc |∫ x, (u x * smoothedDensity ε μ x - u_r x * smoothedDensity ε μ x)|
      ≤ ∫ x, |u x * smoothedDensity ε μ x - u_r x * smoothedDensity ε μ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 / r) ^ (q - 1) * (‖x‖ ^ q * smoothedDensity ε μ x) :=
        integral_mono (hu_sm_int.sub hur_sm_int).abs (hq_int.const_mul _) hpt
    _ = (2 / r) ^ (q - 1) * ∫ x, ‖x‖ ^ q * smoothedDensity ε μ x := integral_const_mul _ _
    _ ≤ (2 / r) ^ (q - 1) * 2 ^ q :=
        mul_le_mul_of_nonneg_left hq_le (Real.rpow_nonneg (by positivity) _)
    _ = 2 * (4 / r) ^ (q - 1) := by
        have h2q : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring]
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [h2q, ← mul_assoc, mul_comm ((2 / r) ^ (q - 1)) 2, mul_assoc,
          ← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring

private theorem integral_mul_le_sqrt_mul_sqrt {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf2 : Integrable (fun t ↦ (f t) ^ 2) volume)
    (hg2 : Integrable (fun t ↦ (g t) ^ 2) volume) :
    Integrable (fun t ↦ f t * g t) volume ∧
      ∫ t, f t * g t ≤ Real.sqrt (∫ t, (f t) ^ 2) * Real.sqrt (∫ t, (g t) ^ 2) := by
  have hfg_int : Integrable (fun t ↦ f t * g t) volume :=
    ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf_meas.mul hg_meas) (ae_of_all _ fun t ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t) (hg_nn t))]
      nlinarith [sq_nonneg (f t - g t)])
  refine ⟨hfg_int, ?_⟩
  set A := ∫ t, (f t) ^ 2
  set B := ∫ t, (g t) ^ 2
  rcases eq_or_lt_of_le (integral_nonneg fun t ↦ sq_nonneg (f t) : 0 ≤ A) with hA0 | hA_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun t ↦ sq_nonneg (f t)) hf2).mp hA0.symm
    have hprod0 : (fun t ↦ f t * g t) =ᵐ[volume] 0 := by
      filter_upwards [hae] with t ht
      simp only [Pi.zero_apply, sq_eq_zero_iff] at ht ⊢; rw [ht, zero_mul]
    rw [integral_congr_ae hprod0]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · rcases eq_or_lt_of_le (integral_nonneg fun t ↦ sq_nonneg (g t) : 0 ≤ B) with hB0 | hB_pos
    · have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun t ↦ sq_nonneg (g t)) hg2).mp hB0.symm
      have hprod0 : (fun t ↦ f t * g t) =ᵐ[volume] 0 := by
        filter_upwards [hae] with t ht
        simp only [Pi.zero_apply, sq_eq_zero_iff] at ht ⊢; rw [ht, mul_zero]
      rw [integral_congr_ae hprod0]
      simp only [Pi.zero_apply, integral_zero]
      positivity
    · set α := Real.sqrt (B / A)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hpt : ∀ t, f t * g t ≤ (α / 2) * (f t) ^ 2 + (1 / (2 * α)) * (g t) ^ 2 := fun t ↦ by
        have hle : 2 * α * (f t * g t) ≤ α ^ 2 * (f t) ^ 2 + (g t) ^ 2 := by
          nlinarith [sq_nonneg (α * f t - g t)]
        calc f t * g t = (2 * α * (f t * g t)) / (2 * α) := by field_simp [hα_pos.ne']
          _ ≤ (α ^ 2 * (f t) ^ 2 + (g t) ^ 2) / (2 * α) :=
              div_le_div_of_nonneg_right hle (by linarith)
          _ = (α / 2) * (f t) ^ 2 + (1 / (2 * α)) * (g t) ^ 2 := by field_simp [hα_pos.ne']
      calc ∫ t, f t * g t
          ≤ ∫ t, ((α / 2) * (f t) ^ 2 + (1 / (2 * α)) * (g t) ^ 2) :=
            integral_mono hfg_int ((hf2.const_mul _).add (hg2.const_mul _)) hpt
        _ = (α / 2) * A + (1 / (2 * α)) * B := by
            rw [integral_add (hf2.const_mul _) (hg2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = Real.sqrt A * Real.sqrt B := by
            have hAs_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
            have hBs_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
            rw [show α = Real.sqrt B / Real.sqrt A from Real.sqrt_div hB_pos.le A]
            field_simp [hAs_ne, hBs_ne]
            nlinarith [Real.mul_self_sqrt hA_pos.le, Real.mul_self_sqrt hB_pos.le]

private theorem memLp_two_fourierTransformCW {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    AEStronglyMeasurable (fourierTransformCW u) volume ∧
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW u t‖ ^ 2) volume := by
  have hlp : MemLp (bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ))) 2 volume :=
    (Complex.ofRealCLM.integrable_comp hu).memLp_bochnerFourier_two
      (Complex.ofRealCLM.comp_memLp' hu₂)
  have hfun : fourierTransformCW u = fun t ↦
      ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
        bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ)) (-t) := funext fun t ↦ by
    rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg]
  refine ⟨by rw [hfun]; exact (hlp.aestronglyMeasurable.comp_measurePreserving
    (Measure.measurePreserving_neg volume)).const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ), ?_⟩
  have hsq : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖bochnerFourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (u x : ℂ)) (-t)‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp).comp_neg
  refine (hsq.const_mul ((2 * Real.pi) ^ d)).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only; symm
  rw [hfun, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity),
    show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]

private theorem fourier_plancherel_diff_bound {d : ℕ} {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≠ ⊤)
    {u_r : EuclideanSpace ℝ (Fin d) → ℝ} (hur_cd : ContDiff ℝ (1 : ℕ∞) u_r)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u_r x = 0)
    (hgrad : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ u_r x‖ ≤ 5) :
    |(∫ x : EuclideanSpace ℝ (Fin d), u_r x * smoothedDensity ε μ x) -
        (∫ x : EuclideanSpace ℝ (Fin d), u_r x * smoothedDensity ε ν x)| ≤
      10 * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal * (r / ε) ^ ((d : ℝ) / 2) := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ smoothedDensity ε μ x - smoothedDensity ε ν x
  have hp_int : Integrable p volume :=
    (integrable_smoothedDensity hε μ).sub (integrable_smoothedDensity hε ν)
  have hp_l2 : MemLp p 2 volume :=
    (memLp_two_smoothedDensity hε μ).sub (memLp_two_smoothedDensity hε ν)
  have hcs : HasCompactSupport u_r :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) fun x hx ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt; exact hx (hsupp x hlt)
  have hur_int : Integrable u_r volume := hur_cd.continuous.integrable_of_hasCompactSupport hcs
  have hur_l2 : MemLp u_r 2 volume := hur_cd.continuous.memLp_of_hasCompactSupport hcs
  obtain ⟨C, hC_bd⟩ := hur_cd.continuous.bounded_above_of_compact_support hcs
  have hur_mul_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u_r x * smoothedDensity ε ρ x) volume :=
    fun ρ _ ↦ ((integrable_smoothedDensity hε ρ).const_mul C).mono'
      (hur_cd.continuous.aestronglyMeasurable.mul
        (stronglyMeasurable_smoothedDensity ε ρ).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothedDensity_nonneg hε ρ x)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC_bd x)
          (smoothedDensity_nonneg hε ρ x))
  have hdiff_eq : (∫ x, u_r x * smoothedDensity ε μ x) - (∫ x, u_r x * smoothedDensity ε ν x) =
      ∫ x, u_r x * p x := by
    rw [← integral_sub (hur_mul_int μ) (hur_mul_int ν)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [p]; ring)
  have hup_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u_r x * p x) volume := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ u_r x * p x) =
      fun x ↦ u_r x * smoothedDensity ε μ x - u_r x * smoothedDensity ε ν x from
      funext fun x ↦ by simp only [p]; ring]
    exact (hur_mul_int μ).sub (hur_mul_int ν)
  have hparseval := integral_mul_conj_fourierTransformCW_eq hur_int hur_l2 hp_int hp_l2
  have hcomm_c := Complex.ofRealCLM.integral_comp_comm hup_int
  simp only [Complex.ofRealCLM_apply] at hcomm_c
  rw [hcomm_c] at hparseval
  have hp_ft : ∀ t : EuclideanSpace ℝ (Fin d),
      fourierTransformCW p t =
        (charFun μ t - charFun ν t) * fourierTransformCW (ballDensity d ε) t := fun t ↦ by
    have hft_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (smoothedDensity ε ρ x : ℂ)) volume :=
      fun ρ _ ↦ (integrable_smoothedDensity hε ρ).mono'
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (stronglyMeasurable_smoothedDensity ε ρ).aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (smoothedDensity_nonneg hε ρ x)])
    have hsub_ft : fourierTransformCW p t =
        fourierTransformCW (smoothedDensity ε μ) t -
          fourierTransformCW (smoothedDensity ε ν) t := by
      rw [fourierTransformCW_def, fourierTransformCW_def, fourierTransformCW_def,
        ← integral_sub (hft_int μ) (hft_int ν)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [p, Complex.ofReal_sub]; ring)
    rw [hsub_ft, fourierTransformCW_smoothedDensity hε μ t,
      fourierTransformCW_smoothedDensity hε ν t, sub_mul]
  set M : ℝ := (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal
  have hcf_bd : ∀ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t - charFun ν t‖ ≤ 2 * ‖t‖ * M :=
    fun t ↦ by
      have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
        (charFun_sub_le_wasserstein_edist μ ν t)
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hle
  obtain ⟨hu_asm, _⟩ := memLp_two_fourierTransformCW hur_int hur_l2
  obtain ⟨hb_asm, hb_sq_int⟩ :=
    memLp_two_fourierTransformCW (integrable_ballDensity (d := d) (ε := ε))
      (memLp_two_ballDensity hε)
  obtain ⟨hgrad_int, hgrad_le⟩ :=
    fourier_l2_grad_bound hr.le hur_cd hsupp hgrad
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ ‖fourierTransformCW u_r t‖ * ‖t‖
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ ‖fourierTransformCW (ballDensity d ε) t‖
  have hf_sq_eq : (fun t : EuclideanSpace ℝ (Fin d) ↦ (f t) ^ 2) =
      fun t ↦ ‖fourierTransformCW u_r t‖ ^ 2 * ‖t‖ ^ 2 := funext fun t ↦ by simp only [f, mul_pow]
  have hcs_fg := integral_mul_le_sqrt_mul_sqrt
    (hu_asm.norm.mul continuous_norm.aestronglyMeasurable) hb_asm.norm
    (fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun t ↦ norm_nonneg _)
    (by change Integrable (fun t ↦ f t ^ 2) volume; rw [hf_sq_eq]; exact hgrad_int) hb_sq_int
  have hnorm_lhs : ‖((2 * Real.pi) ^ d : ℂ) * ((∫ x, u_r x * p x : ℝ) : ℂ)‖ =
      (2 * Real.pi) ^ d * |∫ x, u_r x * p x| := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpt_ft : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖fourierTransformCW u_r t * starRingEnd ℂ (fourierTransformCW p t)‖ ≤
        (2 * M) * (f t * g t) := fun t ↦ by
    rw [norm_mul, RCLike.norm_conj, hp_ft t, norm_mul]
    calc ‖fourierTransformCW u_r t‖ *
          (‖charFun μ t - charFun ν t‖ * ‖fourierTransformCW (ballDensity d ε) t‖)
        ≤ ‖fourierTransformCW u_r t‖ *
            ((2 * ‖t‖ * M) * ‖fourierTransformCW (ballDensity d ε) t‖) := by
          gcongr; exact hcf_bd t
      _ = (2 * M) * (f t * g t) := by simp only [f, g]; ring
  have hft_int_norm : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierTransformCW u_r t * starRingEnd ℂ (fourierTransformCW p t)‖) volume := by
    obtain ⟨hp_asm, _⟩ := memLp_two_fourierTransformCW hp_int hp_l2
    refine (hcs_fg.1.const_mul (2 * M)).mono'
      ((hu_asm.mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable hp_asm)).norm)
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_ft t)
  have hsqrt_prod : Real.sqrt (∫ t, (f t) ^ 2) * Real.sqrt (∫ t, (g t) ^ 2) ≤
      5 * (2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2) := by
    have hg_eq : ∫ t, (g t) ^ 2 = (2 * Real.pi) ^ d * (ε ^ d * unitBallVol d)⁻¹ := by
      have h := integral_norm_sq_fourierTransformCW_eq
        (integrable_ballDensity (d := d) (ε := ε)) (memLp_two_ballDensity hε)
      rwa [integral_ballDensity_sq hε] at h
    have hvol_pos := unitBallVol_pos d
    calc Real.sqrt (∫ t, (f t) ^ 2) * Real.sqrt (∫ t, (g t) ^ 2)
        ≤ Real.sqrt (5 ^ 2 * unitBallVol d * (2 * Real.pi * r) ^ d) *
            Real.sqrt ((2 * Real.pi) ^ d * (ε ^ d * unitBallVol d)⁻¹) := by
          rw [hf_sq_eq, hg_eq]; gcongr
      _ = Real.sqrt ((5 ^ 2 * unitBallVol d * (2 * Real.pi * r) ^ d) *
            ((2 * Real.pi) ^ d * (ε ^ d * unitBallVol d)⁻¹)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((5 * (2 * Real.pi) ^ d) ^ 2 * (r / ε) ^ d) := by
          congr 1; rw [mul_pow (2 * Real.pi) r d, div_pow]; field_simp [hvol_pos.ne', hε.ne']
      _ = 5 * (2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (r / ε) d, ← Real.rpow_mul (by positivity), mul_one_div]
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  rw [hdiff_eq]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ d)
  calc (2 * Real.pi) ^ d * |∫ x, u_r x * p x|
      = ‖∫ t, fourierTransformCW u_r t * starRingEnd ℂ (fourierTransformCW p t)‖ := by
        rw [hparseval, hnorm_lhs]
    _ ≤ ∫ t, ‖fourierTransformCW u_r t * starRingEnd ℂ (fourierTransformCW p t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2 * M) * (f t * g t) := integral_mono hft_int_norm (hcs_fg.1.const_mul _) hpt_ft
    _ = (2 * M) * ∫ t, f t * g t := integral_const_mul _ _
    _ ≤ (2 * M) * (Real.sqrt (∫ t, (f t) ^ 2) * Real.sqrt (∫ t, (g t) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_fg.2 (by positivity)
    _ ≤ (2 * M) * (5 * (2 * Real.pi) ^ d * (r / ε) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
    _ = (2 * Real.pi) ^ d * (10 * M * (r / ε) ^ ((d : ℝ) / 2)) := by ring

private theorem wasserstein_unit_scale_param_bound {d : ℕ} {q r ε : ℝ}
    (hq : 1 < q) (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasMomentBound q 1 μ) (hν : HasMomentBound q 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      10 * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal * (r / ε) ^ ((d : ℝ) / 2) +
        4 * (4 / r) ^ (q - 1) + 2 * ε := by
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q 1 μ).mp hμ).1
  have : IsProbabilityMeasure ν := ((hasMomentBound_iff q 1 ν).mp hν).1
  have hμ1 := hasFiniteMoment_one_of_hasMomentBound hq hμ
  have hν1 := hasFiniteMoment_one_of_hasMomentBound hq hν
  have hfin := maxSlicedWassersteinEDist_ne_top_of_hasMomentBound hq zero_le_one hμ hν
  set B : ℝ := 10 * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal *
    (r / ε) ^ ((d : ℝ) / 2) + 4 * (4 / r) ^ (q - 1) + 2 * ε
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal := ENNReal.toReal_nonneg
    positivity
  have hed : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal B := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ1 hν1 0]
    refine iSup_le fun u ↦ iSup_le fun hu_lip ↦ iSup_le fun hu0 ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hu_sm_μ, hsm_err_μ⟩ := abs_integral_mul_smoothedDensity_sub_le hε0
      (integrable_norm_of_hasMomentBound hq hμ) hu_lip hu0
    obtain ⟨hu_sm_ν, hsm_err_ν⟩ := abs_integral_mul_smoothedDensity_sub_le hε0
      (integrable_norm_of_hasMomentBound hq hν) hu_lip hu0
    have hsm_diff : |(∫ x, u x * smoothedDensity ε μ x) -
        (∫ x, u x * smoothedDensity ε ν x)| ≤
        10 * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal * (r / ε) ^ ((d : ℝ) / 2) +
          4 * (4 / r) ^ (q - 1) := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨v, hv_cd, hv_lip, hv0, hv_close⟩ :=
        exists_c1_lipschitz_approx hu_lip hu0 (by linarith : 0 < η / 4)
      obtain ⟨hv_sm_μ, _⟩ := abs_integral_mul_smoothedDensity_sub_le hε0
        (integrable_norm_of_hasMomentBound hq hμ) hv_lip hv0
      obtain ⟨hv_sm_ν, _⟩ := abs_integral_mul_smoothedDensity_sub_le hε0
        (integrable_norm_of_hasMomentBound hq hν) hv_lip hv0
      have huv_err : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
          Integrable (fun x ↦ u x * smoothedDensity ε ρ x) volume →
          Integrable (fun x ↦ v x * smoothedDensity ε ρ x) volume →
          |(∫ x, u x * smoothedDensity ε ρ x) - (∫ x, v x * smoothedDensity ε ρ x)| ≤ η / 2 :=
        fun ρ _ hu_i hv_i ↦ by
          rw [← integral_sub hu_i hv_i]
          calc |∫ x, (u x * smoothedDensity ε ρ x - v x * smoothedDensity ε ρ x)|
              ≤ ∫ x, |u x * smoothedDensity ε ρ x - v x * smoothedDensity ε ρ x| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ x, (η / 2) * smoothedDensity ε ρ x :=
                integral_mono (hu_i.sub hv_i).abs
                  ((integrable_smoothedDensity hε0 ρ).const_mul (η / 2)) fun x ↦ by
                    rw [← sub_mul, abs_mul, abs_of_nonneg (smoothedDensity_nonneg hε0 ρ x),
                      abs_sub_comm]
                    exact mul_le_mul_of_nonneg_right (by linarith [hv_close x])
                      (smoothedDensity_nonneg hε0 ρ x)
            _ = η / 2 := by rw [integral_const_mul, integral_smoothedDensity hε0 ρ, mul_one]
      have hμ_uv := huv_err μ hu_sm_μ hv_sm_μ
      have hν_uv := huv_err ν hu_sm_ν hv_sm_ν
      obtain ⟨_, htail_μ⟩ := tail_diff_smoothed_le hq hr hε0 hε1 hμ hv_lip hv0 hv_sm_μ
      obtain ⟨_, htail_ν⟩ := tail_diff_smoothed_le hq hr hε0 hε1 hν hv_lip hv0 hv_sm_ν
      obtain ⟨hvr_cd, hvr_supp, hvr_grad⟩ := cutoff_c1_grad_bound hr hv_cd hv_lip hv0
      have hfour := fourier_plancherel_diff_bound hr hε0 hfin hvr_cd hvr_supp hvr_grad
      set a1 := ∫ x, u x * smoothedDensity ε μ x
      set a2 := ∫ x, v x * smoothedDensity ε μ x
      set a3 := ∫ x, (v x * cutoffPsi d 1 (r⁻¹ • x)) * smoothedDensity ε μ x
      set a4 := ∫ x, (v x * cutoffPsi d 1 (r⁻¹ • x)) * smoothedDensity ε ν x
      set a5 := ∫ x, v x * smoothedDensity ε ν x
      set a6 := ∫ x, u x * smoothedDensity ε ν x
      have h12 : |a1 - a6| ≤ |a1 - a2| + |a2 - a3| + |a3 - a4| + |a4 - a5| + |a5 - a6| := by
        calc |a1 - a6| = |(a1 - a2) + (a2 - a6)| := by ring_nf
          _ ≤ |a1 - a2| + |a2 - a6| := abs_add_le _ _
          _ = |a1 - a2| + |(a2 - a3) + (a3 - a6)| := by ring_nf
          _ ≤ |a1 - a2| + (|a2 - a3| + |a3 - a6|) := by linarith [abs_add_le (a2 - a3) (a3 - a6)]
          _ = |a1 - a2| + |a2 - a3| + |(a3 - a4) + (a4 - a6)| := by ring_nf
          _ ≤ |a1 - a2| + |a2 - a3| + (|a3 - a4| + |a4 - a6|) := by
              linarith [abs_add_le (a3 - a4) (a4 - a6)]
          _ = |a1 - a2| + |a2 - a3| + |a3 - a4| + |(a4 - a5) + (a5 - a6)| := by ring_nf
          _ ≤ _ := by linarith [abs_add_le (a4 - a5) (a5 - a6)]
      rw [abs_sub_comm a4 a5, abs_sub_comm a5 a6] at h12
      linarith
    set x1 := ∫ x, u x ∂μ
    set x2 := ∫ x, u x * smoothedDensity ε μ x
    set x3 := ∫ x, u x * smoothedDensity ε ν x
    set x4 := ∫ x, u x ∂ν
    have htri : |x1 - x4| ≤ |x2 - x1| + |x2 - x3| + |x3 - x4| := by
      calc |x1 - x4| = |(x1 - x2) + (x2 - x4)| := by ring_nf
        _ ≤ |x1 - x2| + |x2 - x4| := abs_add_le _ _
        _ = |x2 - x1| + |(x2 - x3) + (x3 - x4)| := by rw [abs_sub_comm x1 x2]; ring_nf
        _ ≤ _ := by linarith [abs_add_le (x2 - x3) (x3 - x4)]
    calc x1 - x4 ≤ |x1 - x4| := le_abs_self _
      _ ≤ B := by linarith
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rwa [ENNReal.toReal_ofReal hB_nn] at htoReal

/-! ### Parameter optimization, Theorem 1.1, and unit-ball specialization (1.2) -/

private theorem wasserstein_unit_scale_bound {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasMomentBound q 1 μ) (hν : HasMomentBound q 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      30 * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ (wassersteinBeta d q) := by
  set W : ℝ := (TauCeti.wassersteinEDist 1 μ ν).toReal
  set M : ℝ := (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hW_le_two : W ≤ 2 := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (wassersteinEDist_le_of_hasMomentBound hq zero_le_one hμ hν)
    simpa [W] using hto
  have hβ_pos : 0 < wassersteinBeta d q := by
    rw [wassersteinBeta_eq_zolotarevBeta_one]
    exact zolotarevBeta_pos le_rfl (by exact_mod_cast hq)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · rw [← hM0, Real.zero_rpow hβ_pos.ne', mul_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    set ε : ℝ := min (η / 4) 1
    set α : ℝ := q - 1
    have hα : 0 < α := sub_pos.mpr hq
    set r : ℝ := 4 * (8 / η) ^ α⁻¹
    have hε0 : 0 < ε := lt_min (by linarith) zero_lt_one
    have hparam := wasserstein_unit_scale_param_bound hq (by positivity : 0 < r)
      hε0 (min_le_right _ _) hμ hν
    change W ≤ 10 * M * (r / ε) ^ ((d : ℝ) / 2) + 4 * (4 / r) ^ α + 2 * ε at hparam
    rw [← hM0, mul_zero, zero_mul, zero_add] at hparam
    have h4r : 4 * (4 / r) ^ α = η / 2 := by
      have hdiv : 4 / r = ((8 / η) ^ α⁻¹)⁻¹ := by simp only [r]; field_simp
      rw [hdiv, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hα.ne', Real.rpow_one, inv_div]; ring
    linarith [min_le_left (η / 4) 1]
  · set α : ℝ := q - 1
    set γ : ℝ := (d : ℝ) / 2
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hα : 0 < α := sub_pos.mpr hq
    have hγ : 0 < γ := by positivity
    have hαγ : 0 < α + γ := by linarith
    set A : ℝ := M ^ (α / (α + γ))
    set σ : ℝ := α * γ / (α + γ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hM_pos _
    have hσ_pos : 0 < σ := by positivity
    set δ : ℝ := A ^ (σ + 1)⁻¹
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hA_pos _
    have hδ_eq : δ = M ^ (wassersteinBeta d q) := by
      simp only [δ, A]; rw [← Real.rpow_mul hM_pos.le]; congr 1
      rw [wassersteinBeta_def]; simp only [σ, α, γ]
      have h1 : q - 1 ≠ 0 := hα.ne'
      have h2 : q - 1 + (d : ℝ) / 2 ≠ 0 := hαγ.ne'
      have h3 : (q - 1) * ((d : ℝ) / 2) / (q - 1 + (d : ℝ) / 2) + 1 ≠ 0 := by positivity
      have h4 : 2 + (d : ℝ) * q / (q - 1) ≠ 0 := by
        have hq0 : 0 < q := by linarith
        have hqp : 0 < q - 1 := hα
        positivity
      field_simp [h1, h2, h3, h4]; ring
    by_cases hδ_le : δ ≤ 1 / 4
    · set s : ℝ := (δ ^ γ / M) ^ (α + γ)⁻¹
      have hs_pos : 0 < s :=
        Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hδ_pos γ) hM_pos) _
      set r : ℝ := 4 * s
      set ε : ℝ := 4 * δ
      have hparam := wasserstein_unit_scale_param_bound hq (by positivity : 0 < r)
        (by positivity : 0 < ε) (by linarith : ε ≤ 1) hμ hν
      change W ≤ 10 * M * (r / ε) ^ γ + 4 * (4 / r) ^ α + 2 * ε at hparam
      have hre : r / ε = s / δ := by simp only [r, ε]; field_simp
      have h4r : 4 / r = s⁻¹ := by simp only [r]; field_simp
      have hs_pow_αγ : s ^ (α + γ) = δ ^ γ / M := by
        simp only [s]
        rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le),
          inv_mul_cancel₀ hαγ.ne', Real.rpow_one]
      have hs_neg_α : (s⁻¹) ^ α = δ := by
        have h1 : (s⁻¹) ^ α = (M / δ ^ γ) ^ (α / (α + γ)) := by
          simp only [s]
          rw [← Real.rpow_neg (div_nonneg (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le),
            ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le),
            show -(α + γ)⁻¹ * α = -(α / (α + γ)) by ring,
            Real.rpow_neg (div_nonneg (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le),
            ← Real.inv_rpow (div_nonneg (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le), inv_div]
        have h2 : (M / δ ^ γ) ^ (α / (α + γ)) = A * δ ^ (-σ) := by
          rw [Real.div_rpow hM_pos.le (Real.rpow_nonneg hδ_pos.le γ),
            ← Real.rpow_mul hδ_pos.le, show γ * (α / (α + γ)) = σ by simp only [σ]; ring,
            div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le]
        have h3 : A = δ ^ (σ + 1) := by
          simp only [δ]
          rw [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ (by linarith : σ + 1 ≠ 0), Real.rpow_one]
        rw [h1, h2, h3, ← Real.rpow_add hδ_pos, show σ + 1 + -σ = 1 by ring, Real.rpow_one]
      have hM_term : M * (s / δ) ^ γ = δ := by
        rw [Real.div_rpow hs_pos.le hδ_pos.le]
        conv_rhs => rw [← hs_neg_α]
        rw [Real.inv_rpow hs_pos.le]
        have hmul_s : s ^ α * s ^ γ = δ ^ γ / M := by rw [← Real.rpow_add hs_pos, hs_pow_αγ]
        have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
        have hδγ_pos : 0 < δ ^ γ := Real.rpow_pos_of_pos hδ_pos γ
        have hcross : M * s ^ γ * s ^ α = δ ^ γ := by
          calc M * s ^ γ * s ^ α = M * (s ^ α * s ^ γ) := by ring
            _ = M * (δ ^ γ / M) := by rw [hmul_s]
            _ = δ ^ γ := mul_div_cancel₀ _ hM_pos.ne'
        field_simp [hδγ_pos.ne', hsα_pos.ne']
        exact hcross
      rw [hre, h4r, mul_assoc 10 M ((s / δ) ^ γ), hM_term, hs_neg_α] at hparam
      rw [← hδ_eq]
      have h2ε : 2 * ε = 8 * δ := by simp only [ε]; ring
      linarith
    · push Not at hδ_le; rw [← hδ_eq]; linarith

/-- Theorem 1.1 (`Cramer-Wold.for.Zolotarev.distance.4.tex:165-172`, eq. `(1.1)`):
for all `d : ℕ`, `q > 1`, `b ≥ 0`, and probability measures `μ, ν ∈ 𝔓_q(b)` on `ℝ^d`,
`W₁(μ, ν) ≤ c · b^{1 - β} · (maxSlicedWassersteinEDist 1 μ ν)^β`, where
`β = 2 / (2 + d q / (q - 1))` and `c > 0` is an absolute constant independent of `d, q, b`. -/
theorem theorem_1_1_wasserstein_cramer_wold :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ} {q b : ℝ}, 1 < q → 0 ≤ b →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))},
        HasMomentBound q b μ → HasMomentBound q b ν →
        (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
          c * b ^ (1 - wassersteinBeta d q) *
            (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ (wassersteinBeta d q) := by
  refine ⟨30, by norm_num, fun {d} {q b} hq hb {μ ν} hμ hν ↦ ?_⟩
  have : IsProbabilityMeasure μ := ((hasMomentBound_iff q b μ).mp hμ).1
  have : IsProbabilityMeasure ν := ((hasMomentBound_iff q b ν).mp hν).1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hμν : μ = ν := by
      ext s _
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
      · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
          simpa [Subsingleton.elim x 0] using h0
        simp [hs]
      · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (by simpa [Subsingleton.elim x 0] using hx)
        simp [hs]
    subst hμν
    rw [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hb _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hed := wassersteinEDist_le_of_hasMomentBound hq le_rfl hμ hν
    rw [mul_zero, ENNReal.ofReal_zero] at hed
    rw [le_antisymm hed bot_le, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · set μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := μ.map (fun x ↦ b⁻¹ • x)
    set ν₁ : Measure (EuclideanSpace ℝ (Fin d)) := ν.map (fun x ↦ b⁻¹ • x)
    have hunit := wasserstein_unit_scale_bound hd hq
      (hasMomentBound_map_smul_inv hq hb_pos hμ) (hasMomentBound_map_smul_inv hq hb_pos hν)
    have hμ_m1 := hasFiniteMoment_one_of_hasMomentBound hq hμ
    have hν_m1 := hasFiniteMoment_one_of_hasMomentBound hq hν
    rw [wassersteinEDist_map_smul hμ_m1 hν_m1 (inv_pos.mpr hb_pos),
      maxSlicedWassersteinEDist_map_smul hμ_m1 hν_m1 (inv_pos.mpr hb_pos),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hb_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hb_pos.le) ENNReal.toReal_nonneg] at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit hb_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul] at hmul
    have hpow_b : b * (b⁻¹) ^ (wassersteinBeta d q) = b ^ (1 - wassersteinBeta d q) := by
      rw [Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos, sub_eq_add_neg]
    calc (TauCeti.wassersteinEDist 1 μ ν).toReal
        ≤ b * (30 * ((b⁻¹) ^ (wassersteinBeta d q) *
            (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ (wassersteinBeta d q))) :=
          hmul
      _ = 30 * (b * (b⁻¹) ^ (wassersteinBeta d q)) *
            (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ (wassersteinBeta d q) := by
          ring
      _ = 30 * b ^ (1 - wassersteinBeta d q) *
            (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ (wassersteinBeta d q) := by
          rw [hpow_b]

/-- Compactly supported specialization of Theorem 1.1
(`Cramer-Wold.for.Zolotarev.distance.4.tex:175-179`, eq. `(1.2)`): for probability measures
`μ, ν` supported on the closed unit Euclidean ball `B_1 ⊆ ℝ^d`,
`W₁(μ, ν) ≤ c · (maxSlicedWassersteinEDist 1 μ ν)^{2 / (2 + d)}`. -/
theorem corollary_1_2_wasserstein_unit_ball :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ},
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))},
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
        ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
        (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
          c * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^
            ((2 : ℝ) / (2 + (d : ℝ))) := by
  obtain ⟨c, hc, hthm⟩ := theorem_1_1_wasserstein_cramer_wold
  refine ⟨c, hc, fun {d} {μ ν} hμ_prob hν_prob hμ_supp hν_supp ↦ ?_⟩
  have hmb : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      ρ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
      ∀ {q : ℝ}, 1 < q → HasMomentBound q 1 ρ := fun ρ _ hsupp q hq ↦ by
    rw [hasMomentBound_iff]
    have hae : ∀ᵐ x ∂ρ, ‖x‖ ≤ 1 := by
      rw [ae_iff]
      exact measure_mono_null
        (fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hsupp
    have hbd_ae : ∀ᵐ x ∂ρ, ‖‖x‖ ^ q‖ ≤ 1 := by
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
      exact (Real.rpow_le_rpow (norm_nonneg x) hx (by linarith)).trans_eq (Real.one_rpow q)
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) ρ :=
      Integrable.of_bound
        (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable 1 hbd_ae
    refine ⟨inferInstance, hint, ?_⟩
    rw [Real.one_rpow]
    calc ∫ x, ‖x‖ ^ q ∂ρ
        ≤ ∫ _x, (1 : ℝ) ∂ρ := integral_mono_ae hint (integrable_const 1) (by
          filter_upwards [hbd_ae] with x hx
          rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)] at hx)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  set M : ℝ := (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal
  have hbound_all : ∀ q : ℝ, 1 < q →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ c * M ^ (wassersteinBeta d q) := fun q hq ↦ by
    simpa [Real.one_rpow, M] using hthm hq zero_le_one (hmb μ hμ_supp hq) (hmb ν hν_supp hq)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ M) with hM0 | hM_pos
  · have h2 := hbound_all 2 (by norm_num)
    have hβ2 : 0 < wassersteinBeta d 2 := by
      rw [wassersteinBeta_eq_zolotarevBeta_one]; exact zolotarevBeta_pos le_rfl (by norm_num)
    change 0 = M at hM0
    rw [← hM0, Real.zero_rpow hβ2.ne', mul_zero] at h2
    rw [← hM0, Real.zero_rpow (by positivity : ((2 : ℝ) / (2 + (d : ℝ))) ≠ 0), mul_zero]
    exact h2
  · have htend_ratio : Tendsto (fun q : ℝ ↦ q / (q - 1)) atTop (𝓝 (1 : ℝ)) := by
      have hsub : Tendsto (fun q : ℝ ↦ 1 - q⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at hsub
      refine (by simpa using hsub.inv₀ one_ne_zero :
        Tendsto (fun q : ℝ ↦ (1 - q⁻¹)⁻¹) atTop (𝓝 (1 : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hq0 : q ≠ 0 := by linarith
      have hq1 : q - 1 ≠ 0 := by linarith
      field_simp [hq0, hq1]
    have htend_beta : Tendsto (fun q : ℝ ↦ wassersteinBeta d q) atTop
        (𝓝 ((2 : ℝ) / (2 + (d : ℝ)))) := by
      have hden : Tendsto (fun q : ℝ ↦ 2 + (d : ℝ) * (q / (q - 1))) atTop
          (𝓝 (2 + (d : ℝ) * 1)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul htend_ratio)
      rw [mul_one] at hden
      have hdiv : Tendsto (fun q : ℝ ↦ (2 : ℝ) / (2 + (d : ℝ) * (q / (q - 1)))) atTop
          (𝓝 ((2 : ℝ) / (2 + (d : ℝ)))) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hden (by positivity)
      exact hdiv.congr fun q ↦ by rw [wassersteinBeta_def, mul_div_assoc]
    have hcont_rhs : Continuous (fun x : ℝ ↦ c * M ^ x) :=
      continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hM_pos.ne')
    refine ge_of_tendsto ((hcont_rhs.tendsto _).comp htend_beta) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    exact hbound_all q hq

end Papers.arxiv_2506_17745
