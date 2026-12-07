module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14172.Defs

import Papers.arxiv_2508_14172.QuadraticIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Appendix Dilogarithm Evaluations for Unitary and Symplectic Wigner Ratio Averages

Formalizes Appendix Eqs. (27)–(29) of `arXiv:2508.14172v2`: the contour representation of
$\mathrm{Li}_2(z)$ for all $z \in \mathbb{C}$, unit normalization of $P_{W,2}(r)$ and
$P_{W,4}(r)$ on $(0, \infty)$, the dilogarithm integral
$\int_0^\infty \frac{\ln(1+r)}{1+r+r^2}\,dr$, and the exact unitary and symplectic Wigner
surmise-inspired average weighted ratios both in terms of `TauCeti.Polylog.polylog 2` and directly
in terms of `dilogContourIntegral`.

## Source correspondence

Corresponds to `average-ratio.tex` (`arXiv:2508.14172v2`),
Appendix (`\appendix*`), Eqs. (8) and (27)–(29).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set
open scoped Topology

/-! ### Contour Integral Representation of the Complex Dilogarithm -/

/-- For every $z \in \mathbb{C}$, the straight-line contour integral `dilogContourIntegral z`
(Appendix Eq. 29 of `arXiv:2508.14172v2`) coincides with the principal complex dilogarithm
`TauCeti.Polylog.polylog 2 z`. -/
theorem dilogContourIntegral_eq_polylog_two (z : ℂ) :
    dilogContourIntegral z = TauCeti.Polylog.polylog 2 z := by
  by_cases hz : z = 0
  · subst hz
    simp [dilogContourIntegral_def]
  · rw [dilogContourIntegral_def, TauCeti.Polylog.polylog_two_eq_integral,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    field_simp [ht0, hz]

/-! ### Unit Normalization of Unitary and Symplectic Wigner Ratio Densities -/

/-- Unit normalization $\int_0^\infty P_{W,2}(r)\,dr = 1$ of the unitary ($\beta = 2$) Wigner
surmise-inspired ratio density on $(0, \infty)$. -/
theorem wignerRatioDensity_two_integral_eq_one :
    ∫ r in Set.Ioi (0 : ℝ), wignerRatioDensity 2 wignerRatioNormConstTwo r = 1 := by
  simp_rw [wignerRatioDensity_def, integral_const_mul]
  rw [show (∫ r in Set.Ioi (0 : ℝ),
      (r + r ^ 2) ^ (2 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 2)) =
      ∫ r in Set.Ioi (0 : ℝ),
        (1 : ℝ) * ((r + r ^ 2) ^ (2 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 2)) by
      simp_rw [one_mul],
    integral_wignerWeight_two (w := fun _ ↦ 1)
      (fun k hk ↦ integrableOn_Ioi_inv_quadDenom_pow (by omega))]
  obtain ⟨h2, h3, h4, _, _, _⟩ := J_int_table
  change (1 / wignerRatioNormConstTwo) * (J_int 2 - 2 * J_int 3 + J_int 4) = 1
  rw [h2, h3, h4, wignerRatioNormConstTwo_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, hsqrt3_ne]; ring

/-- Unit normalization $\int_0^\infty P_{W,4}(r)\,dr = 1$ of the symplectic ($\beta = 4$) Wigner
surmise-inspired ratio density on $(0, \infty)$. -/
theorem wignerRatioDensity_four_integral_eq_one :
    ∫ r in Set.Ioi (0 : ℝ), wignerRatioDensity 4 wignerRatioNormConstFour r = 1 := by
  simp_rw [wignerRatioDensity_def, integral_const_mul]
  rw [show (∫ r in Set.Ioi (0 : ℝ),
      (r + r ^ 2) ^ (4 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 4)) =
      ∫ r in Set.Ioi (0 : ℝ),
        (1 : ℝ) * ((r + r ^ 2) ^ (4 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 4)) by
      simp_rw [one_mul],
    integral_wignerWeight_four (w := fun _ ↦ 1)
      (fun k hk ↦ integrableOn_Ioi_inv_quadDenom_pow (by omega))]
  obtain ⟨_, h3, h4, h5, h6, h7⟩ := J_int_table
  change (1 / wignerRatioNormConstFour) *
    (J_int 3 - 4 * J_int 4 + 6 * J_int 5 - 4 * J_int 6 + J_int 7) = 1
  rw [h3, h4, h5, h6, h7, wignerRatioNormConstFour_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, hsqrt3_ne]; ring

/-! ### Dilogarithm Evaluation of $\int_0^\infty \frac{\ln(1 + r)}{1 + r + r^2}\,dr$ -/

private noncomputable def omega : ℂ := -(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ) / 2
private noncomputable def omegaConj : ℂ := -(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ) / 2

private lemma conj_omega : starRingEnd ℂ omega = omegaConj := by
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  unfold omega omegaConj; simp [h2, sub_eq_add_neg]; ring

private lemma sub_omega_mul_sub_omegaConj (z : ℂ) :
    (z - omega) * (z - omegaConj) = 1 + z + z ^ 2 := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hprod : omega * omegaConj = 1 := by
    unfold omega omegaConj
    calc
      (-(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ) / 2) *
          (-(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 : ℂ) / 2) =
        1 / 4 - (Complex.I ^ 2) * (((Real.sqrt 3 : ℂ)) ^ 2) / 4 := by ring
      _ = 1 := by rw [Complex.I_sq, hsq3]; norm_num
  have hsum : omega + omegaConj = -1 := by unfold omega omegaConj; ring
  calc
    (z - omega) * (z - omegaConj) = z ^ 2 - (omega + omegaConj) * z + omega * omegaConj := by ring
    _ = 1 + z + z ^ 2 := by rw [hsum, hprod]; ring

private noncomputable def dilogArg (c : ℂ) (r : ℝ) : ℂ := ((r : ℂ) - c) / (1 + (r : ℂ))

private lemma one_sub_dilogArg (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    1 - dilogArg c r = (1 + c) * (((1 + r)⁻¹ : ℝ) : ℂ) := by
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
  unfold dilogArg; rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h1rC]; ring

private lemma dilogArg_conj (r : ℝ) :
    dilogArg omegaConj r = starRingEnd ℂ (dilogArg omega r) := by
  unfold dilogArg
  rw [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal, conj_omega]

private lemma slitPlane_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    starRingEnd ℂ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simpa using hre
  · right; simp [him]

private lemma one_sub_dilogArg_omega_mem_slitPlane {r : ℝ} (hr : 0 ≤ r) :
    1 - dilogArg omega r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, one_sub_dilogArg omega hr]; right
  have him : (1 + omega).im = Real.sqrt 3 / 2 := by unfold omega; simp
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_add]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1r_pos : 0 < 1 + r := by linarith
  have hpos : 0 < Real.sqrt 3 / 2 * (1 + r)⁻¹ := by positivity
  exact hpos.ne'

private lemma dilogArg_omega_mem_slitPlane {r : ℝ} (hr : 0 ≤ r) :
    dilogArg omega r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  have him : (dilogArg omega r).im = -(1 - dilogArg omega r).im := by simp
  have himo : (1 + omega).im = Real.sqrt 3 / 2 := by unfold omega; simp
  rw [him, one_sub_dilogArg omega hr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, himo]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1r_pos : 0 < 1 + r := by linarith
  have him_pos : 0 < Real.sqrt 3 / 2 * (1 + r)⁻¹ := by positivity
  linarith

private lemma norm_dilogArg_omega_le_one {r : ℝ} (hr : 0 ≤ r) : ‖dilogArg omega r‖ ≤ 1 := by
  have h1r_pos : 0 < 1 + r := by linarith
  have hden : ‖(1 : ℂ) + (r : ℂ)‖ = 1 + r := by
    rw [show (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1r_pos.le]
  have hnum_sq : Complex.normSq ((r : ℂ) - omega) ≤ (1 + r) ^ 2 := by
    have hre : ((r : ℂ) - omega).re = r + 1 / 2 := by unfold omega; simp
    have him : ((r : ℂ) - omega).im = -(Real.sqrt 3 / 2) := by unfold omega; simp
    rw [Complex.normSq_apply, hre, him]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg r]
  unfold dilogArg
  rw [norm_div, hden, div_le_one h1r_pos, ← Real.sqrt_sq h1r_pos.le, Complex.norm_def]
  exact Real.sqrt_le_sqrt hnum_sq

private lemma hasDerivAt_dilogArg (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (dilogArg c) ((1 + c) / (1 + (r : ℂ)) ^ 2) r := by
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
  have hnum : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - c) 1 r :=
    (Complex.ofRealCLM.hasDerivAt).sub_const c
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ)) 1 r :=
    (Complex.ofRealCLM.hasDerivAt).const_add 1
  refine (hnum.div hden h1rC).congr_deriv ?_
  field_simp [h1rC]; ring

private lemma hasDerivAt_dilogBranch (c : ℂ)
    (hc_slit : 1 + c ∈ Complex.slitPlane)
    (harg_slit : ∀ {r : ℝ}, 0 ≤ r → dilogArg c r ∈ Complex.slitPlane)
    (h1sub_slit : ∀ {r : ℝ}, 0 ≤ r → 1 - dilogArg c r ∈ Complex.slitPlane)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 (dilogArg c x) +
        Complex.log (1 + c) * Complex.log (dilogArg c x))
      ((1 + c) * ((Real.log (1 + r) : ℝ) : ℂ) / ((1 + (r : ℂ)) * ((r : ℂ) - c))) r := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have h1r_pos : 0 < 1 + r := by linarith
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1r_pos.ne'
  have h1 := ((TauCeti.Polylog.hasDerivAt_polylog_two (h1sub_slit hr0)
    (Complex.slitPlane_ne_zero (harg_slit hr0))).comp r (hasDerivAt_dilogArg c hr0)).add
    (((Complex.hasDerivAt_log (harg_slit hr0)).comp r (hasDerivAt_dilogArg c hr0)).const_mul
      (Complex.log (1 + c)))
  refine h1.congr_deriv ?_
  have hlog_inv : Complex.log (((1 + r)⁻¹ : ℝ) : ℂ) = -((Real.log (1 + r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (inv_nonneg.mpr h1r_pos.le), Real.log_inv, Complex.ofReal_neg]
  have hlog : Complex.log (1 - dilogArg c r) =
      Complex.log (1 + c) - ((Real.log (1 + r) : ℝ) : ℂ) := by
    rw [one_sub_dilogArg c hr0, Complex.log_mul (Complex.slitPlane_ne_zero hc_slit)
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero h1r_pos.ne')) ?_, hlog_inv, sub_eq_add_neg]
    rw [Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr h1r_pos.le), add_zero]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hrc_ne : (r : ℂ) - c ≠ 0 := by
    intro h; have h0 := Complex.slitPlane_ne_zero (harg_slit hr0)
    unfold dilogArg at h0; rw [h, zero_div] at h0; exact h0 rfl
  rw [hlog]; unfold dilogArg; field_simp [h1rC, hrc_ne]; ring

private noncomputable def dilogAntideriv (r : ℝ) : ℂ :=
  (TauCeti.Polylog.polylog 2 (dilogArg omega r) +
      Complex.log (1 + omega) * Complex.log (dilogArg omega r)) -
    (TauCeti.Polylog.polylog 2 (dilogArg omegaConj r) +
      Complex.log (1 + omegaConj) * Complex.log (dilogArg omegaConj r))

private lemma tendsto_polylog_dilogArg {c : ℂ}
    (hnorm : ∀ {r : ℝ}, 0 ≤ r → ‖dilogArg c r‖ ≤ 1)
    (ht : Tendsto (dilogArg c) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ TauCeti.Polylog.polylog 2 (dilogArg c r))
      atTop (𝓝 (TauCeti.Polylog.polylog 2 1)) := by
  refine (TauCeti.Polylog.continuousOn_polylog_two_closedBall 1 (by simp)).tendsto.comp ?_
  rw [tendsto_nhdsWithin_iff]; refine ⟨ht, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm hr

private lemma tendsto_log_dilogArg {c : ℂ} (ht : Tendsto (dilogArg c) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ Complex.log (dilogArg c r)) atTop (𝓝 0) := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  simpa only [Function.comp_def, Complex.log_one] using
    (Complex.differentiableAt_log h1).continuousAt.tendsto.comp ht

/-- Dilogarithm evaluation (Appendix Eq. 27 of `arXiv:2508.14172v2`):
$\int_0^\infty \frac{\ln(1 + r)}{1 + r + r^2}\,dr = \frac{i}{\sqrt{3}}
\bigl[\mathrm{Li}_2(\frac{1}{2} - \frac{i\sqrt{3}}{2}) -
\mathrm{Li}_2(\frac{1}{2} + \frac{i\sqrt{3}}{2})\bigr]$. -/
theorem integral_log_one_add_div_quadratic :
    ((∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / (1 + r + r ^ 2) : ℝ) : ℂ) =
      (Complex.I / Real.sqrt 3) *
        (TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
          TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  have hnorm_conj : ∀ {r : ℝ}, 0 ≤ r → ‖dilogArg omegaConj r‖ ≤ 1 := fun hr ↦ by
    rw [dilogArg_conj, Complex.norm_conj]; exact norm_dilogArg_omega_le_one hr
  have hcont0 : ContinuousWithinAt dilogAntideriv (Set.Ici 0) 0 := by
    have hp_c : ContinuousWithinAt (dilogArg omega) (Set.Ici 0) 0 :=
      (hasDerivAt_dilogArg omega le_rfl).continuousAt.continuousWithinAt
    have hm_c : ContinuousWithinAt (dilogArg omegaConj) (Set.Ici 0) 0 :=
      (hasDerivAt_dilogArg omegaConj le_rfl).continuousAt.continuousWithinAt
    have hp_m : Set.MapsTo (dilogArg omega) (Set.Ici 0) (Metric.closedBall 0 1) := fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_dilogArg_omega_le_one hr
    have hm_m : Set.MapsTo (dilogArg omegaConj) (Set.Ici 0) (Metric.closedBall 0 1) :=
      fun r hr ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_conj hr
    have hm_slit0 : dilogArg omegaConj 0 ∈ Complex.slitPlane := by
      rw [dilogArg_conj]; exact slitPlane_conj (dilogArg_omega_mem_slitPlane le_rfl)
    exact (((TauCeti.Polylog.continuousOn_polylog_two_closedBall _
        (hp_m self_mem_Ici)).comp hp_c hp_m).add
      (continuousWithinAt_const.mul ((Complex.differentiableAt_log
        (dilogArg_omega_mem_slitPlane le_rfl)).continuousAt.comp_continuousWithinAt hp_c))).sub
      (((TauCeti.Polylog.continuousOn_polylog_two_closedBall _
        (hm_m self_mem_Ici)).comp hm_c hm_m).add
      (continuousWithinAt_const.mul ((Complex.differentiableAt_log
        hm_slit0).continuousAt.comp_continuousWithinAt hm_c)))
  have ht_plus : Tendsto (dilogArg omega) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ ↦ (((1 + r)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [Function.comp_apply, id_eq, Complex.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hlim : Tendsto (fun r : ℝ ↦ 1 - (1 + omega) * (((1 + r)⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (1 + omega))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [← one_sub_dilogArg omega hr, sub_sub_cancel]
  have ht_minus : Tendsto (dilogArg omegaConj) atTop (𝓝 1) := by
    rw [show dilogArg omegaConj = fun r : ℝ ↦ starRingEnd ℂ (dilogArg omega r) from
      funext dilogArg_conj]
    simpa only [Function.comp_def, map_one] using
      (Complex.continuous_conj.tendsto 1).comp ht_plus
  have ht_top : Tendsto dilogAntideriv atTop (𝓝 0) := by
    have hlim : Tendsto dilogAntideriv atTop
        (𝓝 ((TauCeti.Polylog.polylog 2 1 + Complex.log (1 + omega) * 0) -
          (TauCeti.Polylog.polylog 2 1 + Complex.log (1 + omegaConj) * 0))) :=
      ((tendsto_polylog_dilogArg norm_dilogArg_omega_le_one ht_plus).add
        ((tendsto_log_dilogArg ht_plus).const_mul _)).sub
        ((tendsto_polylog_dilogArg hnorm_conj ht_minus).add
          ((tendsto_log_dilogArg ht_minus).const_mul _))
    simpa only [mul_zero, add_zero, sub_self] using hlim
  have h1o_slit : 1 + omega ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    have him : (1 + omega).im = Real.sqrt 3 / 2 := by unfold omega; simp
    rw [him]; exact (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).ne'
  have h1oc_slit : 1 + omegaConj ∈ Complex.slitPlane := by
    rw [← conj_omega, ← map_one (starRingEnd ℂ), ← map_add]; exact slitPlane_conj h1o_slit
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt dilogAntideriv
      (Complex.I * (Real.sqrt 3 : ℂ) * ((Real.log (1 + r) / quadDenom r : ℝ) : ℂ)) r := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
    have hro_ne : (r : ℂ) - omega ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; unfold omega at him; simp at him
    have hroc_ne : (r : ℂ) - omegaConj ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; unfold omegaConj at him; simp at him
    refine ((hasDerivAt_dilogBranch omega h1o_slit dilogArg_omega_mem_slitPlane
        one_sub_dilogArg_omega_mem_slitPlane hr).sub
      (hasDerivAt_dilogBranch omegaConj h1oc_slit
        (fun hr' ↦ by rw [dilogArg_conj]; exact slitPlane_conj (dilogArg_omega_mem_slitPlane hr'))
        (fun hr' ↦ by
          rw [dilogArg_conj, ← map_one (starRingEnd ℂ), ← map_sub]
          exact slitPlane_conj (one_sub_dilogArg_omega_mem_slitPlane hr')) hr)).congr_deriv ?_
    have hqC : ((Real.log (1 + r) / quadDenom r : ℝ) : ℂ) =
        ((Real.log (1 + r) : ℝ) : ℂ) / (1 + (r : ℂ) + (r : ℂ) ^ 2) := by
      rw [quadDenom_def]; push_cast; rfl
    have hom_diff : omega - omegaConj = Complex.I * (Real.sqrt 3 : ℂ) := by
      unfold omega omegaConj; ring
    rw [hqC, ← sub_omega_mul_sub_omegaConj (r : ℂ), ← hom_diff]
    field_simp [h1rC, hro_ne, hroc_ne]; ring
  have hint_real : IntegrableOn (fun r : ℝ ↦ Real.log (1 + r) / quadDenom r) (Set.Ioi 0) := by
    simpa using integrableOn_Ioi_log_one_add_div_quadDenom_pow (k := 1) le_rfl
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    ((Complex.ofRealCLM.integrable_comp hint_real).const_mul _) ht_top
  have h0 : dilogAntideriv 0 =
      TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
        TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2) := by
    have hp0 : dilogArg omega 0 = 1 / 2 - Complex.I * Real.sqrt 3 / 2 := by
      unfold dilogArg omega; simp; ring
    have hm0 : dilogArg omegaConj 0 = 1 / 2 + Complex.I * Real.sqrt 3 / 2 := by
      unfold dilogArg omegaConj; simp; ring
    have ho : 1 + omega = 1 / 2 + Complex.I * Real.sqrt 3 / 2 := by unfold omega; ring
    have hoc : 1 + omegaConj = 1 / 2 - Complex.I * Real.sqrt 3 / 2 := by unfold omegaConj; ring
    unfold dilogAntideriv; rw [hp0, hm0, ho, hoc]; ring
  have hcast_int : (∫ a : ℝ in Set.Ioi (0 : ℝ), ((Real.log (1 + a) / quadDenom a : ℝ) : ℂ)) =
      ((∫ a : ℝ in Set.Ioi (0 : ℝ), Real.log (1 + a) / quadDenom a : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_const_mul, h0, zero_sub, hcast_int] at hftc
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcoeff : (Complex.I / Real.sqrt 3) * (Complex.I * (Real.sqrt 3 : ℂ)) = -1 := by
    field_simp [hsqrt3_ne]; rw [Complex.I_sq]
  have hval : ((∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / quadDenom r : ℝ) : ℂ) =
      (Complex.I / Real.sqrt 3) *
        (TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
          TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
    calc
      ((∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / quadDenom r : ℝ) : ℂ) =
          -((Complex.I / Real.sqrt 3) * ((Complex.I * (Real.sqrt 3 : ℂ)) *
            ((∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / quadDenom r : ℝ) : ℂ))) := by
        rw [← mul_assoc, hcoeff]; ring
      _ = _ := by rw [hftc]; ring
  simpa [quadDenom_def] using hval

/-! ### Exact Wigner Ratio Averages (Appendix Eqs. 27–29) -/

private lemma expectedWeightedRatio_complex_of_real {P_r : ℝ → ℝ} {c : ℝ}
    (hreal : expectedWeightedRatioFromRatioDensity P_r =
      -(c * Real.sqrt 3 / Real.pi) +
        (3 * Real.sqrt 3 / (2 * Real.pi)) *
          (∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / (1 + r + r ^ 2))) :
    ((expectedWeightedRatioFromRatioDensity P_r : ℝ) : ℂ) =
      -(c * Real.sqrt 3 / Real.pi : ℂ) +
        (3 * Complex.I / (2 * Real.pi)) *
          (TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
            TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  rw [hreal]; push_cast; rw [integral_log_one_add_div_quadratic]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, hsqrt3_ne]

/-- Wigner surmise-inspired average weighted ratio for unitary ($\beta = 2$) random matrices
(Appendix Eq. 27 of `arXiv:2508.14172v2`):
$\langle q \rangle_r(\beta = 2) = -\frac{3\sqrt{3}}{8\pi} + \frac{3i}{2\pi}
\bigl[\mathrm{Li}_2(\frac{1}{2} - \frac{i\sqrt{3}}{2}) -
\mathrm{Li}_2(\frac{1}{2} + \frac{i\sqrt{3}}{2})\bigr]$. -/
theorem expectedWeightedRatio_wignerRatio_unitary :
    ((expectedWeightedRatioFromRatioDensity
        (wignerRatioDensity 2 wignerRatioNormConstTwo) : ℝ) : ℂ) =
      -(3 * Real.sqrt 3 / (8 * Real.pi) : ℂ) +
        (3 * Complex.I / (2 * Real.pi)) *
          (TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
            TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  have hcoeff : (-(3 * Real.sqrt 3 / (8 * Real.pi) : ℂ)) =
      -(((3 / 8 : ℝ) : ℂ) * Real.sqrt 3 / Real.pi) := by push_cast; ring
  rw [hcoeff]
  refine expectedWeightedRatio_complex_of_real (c := 3 / 8) ?_
  rw [expectedWeightedRatioFromRatioDensity_def]
  simp_rw [wignerRatioDensity_def, ← mul_assoc, mul_comm _ (1 / wignerRatioNormConstTwo),
    mul_assoc, integral_const_mul]
  rw [integral_wignerWeight_two (w := fun r ↦ Real.log (1 + r))
    (fun k hk ↦ integrableOn_Ioi_log_one_add_div_quadDenom_pow (by omega))]
  obtain ⟨hK2, hK3, hK4, _, _, _⟩ := K_int_table
  have hK1 : K_int 1 = ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / (1 + r + r ^ 2) := by
    rw [K_int_def]; simp_rw [quadDenom_def, pow_one]
  change (1 / wignerRatioNormConstTwo) * (K_int 2 - 2 * K_int 3 + K_int 4) = _
  rw [hK2, hK3, hK4, hK1, wignerRatioNormConstTwo_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, hsqrt3_ne]; ring

/-- Wigner surmise-inspired average weighted ratio for symplectic ($\beta = 4$) random matrices
(Appendix Eq. 28 of `arXiv:2508.14172v2`):
$\langle q \rangle_r(\beta = 4) = -\frac{69\sqrt{3}}{160\pi} + \frac{3i}{2\pi}
\bigl[\mathrm{Li}_2(\frac{1}{2} - \frac{i\sqrt{3}}{2}) -
\mathrm{Li}_2(\frac{1}{2} + \frac{i\sqrt{3}}{2})\bigr]$. -/
theorem expectedWeightedRatio_wignerRatio_symplectic :
    ((expectedWeightedRatioFromRatioDensity
        (wignerRatioDensity 4 wignerRatioNormConstFour) : ℝ) : ℂ) =
      -(69 * Real.sqrt 3 / (160 * Real.pi) : ℂ) +
        (3 * Complex.I / (2 * Real.pi)) *
          (TauCeti.Polylog.polylog 2 (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
            TauCeti.Polylog.polylog 2 (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  have hcoeff : (-(69 * Real.sqrt 3 / (160 * Real.pi) : ℂ)) =
      -(((69 / 160 : ℝ) : ℂ) * Real.sqrt 3 / Real.pi) := by push_cast; ring
  rw [hcoeff]
  refine expectedWeightedRatio_complex_of_real (c := 69 / 160) ?_
  rw [expectedWeightedRatioFromRatioDensity_def]
  simp_rw [wignerRatioDensity_def, ← mul_assoc, mul_comm _ (1 / wignerRatioNormConstFour),
    mul_assoc, integral_const_mul]
  rw [integral_wignerWeight_four (w := fun r ↦ Real.log (1 + r))
    (fun k hk ↦ integrableOn_Ioi_log_one_add_div_quadDenom_pow (by omega))]
  obtain ⟨_, hK3, hK4, hK5, hK6, hK7⟩ := K_int_table
  have hK1 : K_int 1 = ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / (1 + r + r ^ 2) := by
    rw [K_int_def]; simp_rw [quadDenom_def, pow_one]
  change (1 / wignerRatioNormConstFour) *
    (K_int 3 - 4 * K_int 4 + 6 * K_int 5 - 4 * K_int 6 + K_int 7) = _
  rw [hK3, hK4, hK5, hK6, hK7, hK1, wignerRatioNormConstFour_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, hsqrt3_ne]; ring

/-- Contour-integral form of the unitary ($\beta = 2$) Wigner surmise-inspired average weighted
ratio (Appendix Eqs. 27 and 29 of `arXiv:2508.14172v2`):
$\langle q \rangle_r(\beta = 2) = -\frac{3\sqrt{3}}{8\pi} + \frac{3i}{2\pi}
\bigl[\mathrm{Li}_2(\frac{1}{2} - \frac{i\sqrt{3}}{2}) -
\mathrm{Li}_2(\frac{1}{2} + \frac{i\sqrt{3}}{2})\bigr]$ with $\mathrm{Li}_2(z)$ given by
`dilogContourIntegral z`. -/
theorem expectedWeightedRatio_wignerRatio_unitary_contour :
    ((expectedWeightedRatioFromRatioDensity
        (wignerRatioDensity 2 wignerRatioNormConstTwo) : ℝ) : ℂ) =
      -(3 * Real.sqrt 3 / (8 * Real.pi) : ℂ) +
        (3 * Complex.I / (2 * Real.pi)) *
          (dilogContourIntegral (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
            dilogContourIntegral (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  simp only [dilogContourIntegral_eq_polylog_two]
  exact expectedWeightedRatio_wignerRatio_unitary

/-- Contour-integral form of the symplectic ($\beta = 4$) Wigner surmise-inspired average weighted
ratio (Appendix Eqs. 28 and 29 of `arXiv:2508.14172v2`):
$\langle q \rangle_r(\beta = 4) = -\frac{69\sqrt{3}}{160\pi} + \frac{3i}{2\pi}
\bigl[\mathrm{Li}_2(\frac{1}{2} - \frac{i\sqrt{3}}{2}) -
\mathrm{Li}_2(\frac{1}{2} + \frac{i\sqrt{3}}{2})\bigr]$ with $\mathrm{Li}_2(z)$ given by
`dilogContourIntegral z`. -/
theorem expectedWeightedRatio_wignerRatio_symplectic_contour :
    ((expectedWeightedRatioFromRatioDensity
        (wignerRatioDensity 4 wignerRatioNormConstFour) : ℝ) : ℂ) =
      -(69 * Real.sqrt 3 / (160 * Real.pi) : ℂ) +
        (3 * Complex.I / (2 * Real.pi)) *
          (dilogContourIntegral (1 / 2 - Complex.I * Real.sqrt 3 / 2) -
            dilogContourIntegral (1 / 2 + Complex.I * Real.sqrt 3 / 2)) := by
  simp only [dilogContourIntegral_eq_polylog_two]
  exact expectedWeightedRatio_wignerRatio_symplectic

end Papers.arxiv_2508_14172
