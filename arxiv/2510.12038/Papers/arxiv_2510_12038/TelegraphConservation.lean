module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.TelegraphCurrent

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Unconditional `L²` Norm Conservation and Normalized Gaussian Witness

This file completes the conservation law of Proposition 4.3 for `quantumScalingSol` across all
square-integrable `C₀(ℝ, ℂ)` profiles via smooth compact-support Steklov approximation, proves unit
probability conservation whenever the initial profile has unit `L²` norm, and constructs a concrete
normalized Gaussian `C₀ ∩ C¹ ∩ L²` witness whose lattice samplings belong to `ℓ²(ℤ × ℤˣ)` at every
scale `ε > 0`, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».integral_norm_sq_sum_quantumScalingSol`,
  `Papers.«arxiv-2510.12038».quantumScalingSol_conservation_law`: exact `L²` norm preservation and
  unit probability conservation for arbitrary square-integrable `f : ℤˣ → C₀(ℝ, ℂ)`.
* `Papers.«arxiv-2510.12038».gaussianProfileC0`,
  `Papers.«arxiv-2510.12038».contDiff_gaussianProfileC0`,
  `Papers.«arxiv-2510.12038».memℓp_rescaledInitFun_gaussianProfileC0`,
  `Papers.«arxiv-2510.12038».integral_norm_sq_sum_gaussianProfileC0`: concrete normalized Gaussian
  profile jointly satisfying `C₀`, `C¹`, unit `L²` norm, and `ℓ²` lattice-sampling summability.

## Source correspondence

Formalizes the conservation law `\label{conservationlaw}` of Proposition 4.3 in Section 4 of
`arXiv:2510.12038v2` (with pointwise probability-current identities in `TelegraphCurrent.lean`):
* Section 4, Proposition (`\label{prop: 4.3}`, `\label{conservationlaw}`, `Section4.tex`,
  lines 75–80 and 124–137): `integral_norm_sq_sum_quantumScalingSol`,
  `quantumScalingSol_conservation_law`, `gaussianProfileC0`,
  `integral_norm_sq_sum_gaussianProfileC0`.

## Formalization notes

None (while the intermediate differential identity `∂_t (‖ψ_+‖² + ‖ψ_-‖²) = ∂_y (‖ψ_-‖² - ‖ψ_+‖²)`
uses `C¹` regularity of `f`, `L²` norm conservation `\label{conservationlaw}` itself holds for
all `f : ℤˣ → C₀(ℝ, ℂ)` with unit `L²` norm by `C¹` compact-support Steklov approximation).
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_12038

/-! ### Smooth compact-support Steklov approximation and unconditional `L²` conservation -/

private def cutoffTent (R y : ℝ) : ℝ := max 0 (min 1 (R + 1 - |y|))

private lemma cutoffTent_nonneg (R y : ℝ) : 0 ≤ cutoffTent R y := le_max_left _ _

private lemma cutoffTent_le_one (R y : ℝ) : cutoffTent R y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoffTent_eq_one {R y : ℝ} (hy : |y| ≤ R) : cutoffTent R y = 1 := by
  dsimp only [cutoffTent]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffTent_eq_zero {R y : ℝ} (hy : R + 1 ≤ |y|) : cutoffTent R y = 0 := by
  dsimp only [cutoffTent]
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private noncomputable def steklovC0 (g : C₀(ℝ, ℂ)) (R δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    C₀(ℝ, ℂ) where
  toFun y := (δ : ℂ)⁻¹ * ∫ u in y..(y + δ), (cutoffTent R u : ℂ) * g u
  continuous_toFun := by
    let gR : ℝ → ℂ := fun u ↦ (cutoffTent R u : ℂ) * g u
    have hgR : Continuous gR := by dsimp only [gR, cutoffTent]; fun_prop
    have heq : (fun y : ℝ ↦ (δ : ℂ)⁻¹ * ∫ u in y..(y + δ), gR u) =
        fun y ↦ (δ : ℂ)⁻¹ * ((∫ u in (0 : ℝ)..(y + δ), gR u) - (∫ u in (0 : ℝ)..y, gR u)) := by
      ext y; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hgR.intervalIntegrable 0 y)
        (hgR.intervalIntegrable y (y + δ)), add_sub_cancel_left]
    rw [heq]
    have hprim : Continuous (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, gR u) :=
      continuous_iff_continuousAt.mpr fun w ↦
        (hgR.integral_hasStrictDerivAt 0 w).hasDerivAt.continuousAt
    exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub hprim)
  zero_at_infty' := by
    have hzero_out : ∀ y : ℝ, max 0 R + 2 ≤ |y| →
        (δ : ℂ)⁻¹ * (∫ u in y..(y + δ), (cutoffTent R u : ℂ) * g u) = 0 := fun y hy ↦ by
      have hcongr : EqOn (fun u : ℝ ↦ (cutoffTent R u : ℂ) * g u) (fun _ ↦ 0)
          (uIcc y (y + δ)) := fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        have hu_abs : R + 1 ≤ |u| := by
          have htri := abs_sub_abs_le_abs_sub y (y - u)
          rw [sub_sub_cancel] at htri
          have hdu : |y - u| ≤ δ := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
          linarith [le_max_right 0 R]
        simp [cutoffTent_eq_zero hu_abs]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]
    rw [tendsto_nhds]; intro U _ h0U
    filter_upwards [(isCompact_Icc (a := -(max 0 R + 2)) (b := max 0 R + 2)).compl_mem_cocompact]
      with y hy
    have habs : max 0 R + 2 ≤ |y| := by by_contra hlt; exact hy (abs_le.mp (le_of_not_ge hlt))
    change (δ : ℂ)⁻¹ * (∫ u in y..(y + δ), (cutoffTent R u : ℂ) * g u) ∈ U
    rw [hzero_out y habs]; exact h0U

private lemma hasDerivAt_steklovC0 (g : C₀(ℝ, ℂ)) (R δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (y : ℝ) :
    HasDerivAt (steklovC0 g R δ hδ hδ1)
      ((δ : ℂ)⁻¹ * ((cutoffTent R (y + δ) : ℂ) * g (y + δ) - (cutoffTent R y : ℂ) * g y)) y := by
  let gR : ℝ → ℂ := fun u ↦ (cutoffTent R u : ℂ) * g u
  have hgR : Continuous gR := by dsimp only [gR, cutoffTent]; fun_prop
  have hd1 : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, gR u) (gR y) y :=
    (hgR.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hd2 : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..(w + δ), gR u) (gR (y + δ)) y := by
    have hc := (hgR.integral_hasStrictDerivAt 0 (y + δ)).hasDerivAt.scomp y
      ((hasDerivAt_id' y).add_const δ)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ _)
  have hd_sub := (hd2.sub hd1).const_mul (δ : ℂ)⁻¹
  refine hd_sub.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  dsimp only [steklovC0, ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.coe_mk, Pi.sub_apply]
  congr 1
  change (∫ u in w..(w + δ), gR u) = (∫ u in (0 : ℝ)..(w + δ), gR u) - ∫ u in (0 : ℝ)..w, gR u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgR.intervalIntegrable 0 w)
    (hgR.intervalIntegrable w (w + δ)), add_sub_cancel_left]

private lemma contDiff_steklovC0 (g : C₀(ℝ, ℂ)) (R δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ContDiff ℝ 1 (steklovC0 g R δ hδ hδ1) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_steklovC0 g R δ hδ hδ1 y).differentiableAt, ?_⟩
  have hder : deriv (steklovC0 g R δ hδ hδ1) = fun y ↦
      (δ : ℂ)⁻¹ * ((cutoffTent R (y + δ) : ℂ) * g (y + δ) - (cutoffTent R y : ℂ) * g y) :=
    funext fun y ↦ (hasDerivAt_steklovC0 g R δ hδ hδ1 y).deriv
  rw [hder]; dsimp only [cutoffTent]; fun_prop

private lemma steklovC0_eq_zero_of_le_abs (g : C₀(ℝ, ℂ)) {R : ℝ} (_hR : 0 ≤ R) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : ℝ} (hy : R + 2 ≤ |y|) :
    steklovC0 g R δ hδ hδ1 y = 0 := by
  dsimp only [steklovC0, ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.coe_mk]
  have hcongr : EqOn (fun u : ℝ ↦ (cutoffTent R u : ℂ) * g u) (fun _ ↦ 0)
      (uIcc y (y + δ)) := fun u hu ↦ by
    rw [uIcc_of_le (by linarith)] at hu
    have hu_abs : R + 1 ≤ |u| := by
      have htri := abs_sub_abs_le_abs_sub y (y - u)
      rw [sub_sub_cancel] at htri
      have hdu : |y - u| ≤ δ := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      linarith
    simp [cutoffTent_eq_zero hu_abs]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

private lemma exists_contDiff_support_l2_approx (g : C₀(ℝ, ℂ))
    (hg_int : Integrable (fun y : ℝ ↦ ‖g y‖ ^ 2) volume) {η : ℝ} (hη : 0 < η) :
    ∃ (h : C₀(ℝ, ℂ)) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 1 h ∧ (∀ y, M ≤ |y| → h y = 0) ∧
      Integrable (fun y : ℝ ↦ ‖g y - h y‖ ^ 2) volume ∧
      (∫ y : ℝ, ‖g y - h y‖ ^ 2) < η := by
  let gCut : ℕ → ℝ → ℂ := fun n y ↦ (cutoffTent (n : ℝ) y : ℂ) * g y
  have hgCut_cont : ∀ n, Continuous (gCut n) := fun n ↦ by dsimp only [gCut, cutoffTent]; fun_prop
  have hdiff_le : ∀ n y, ‖g y - gCut n y‖ ^ 2 ≤ ‖g y‖ ^ 2 := fun n y ↦ by
    dsimp only [gCut]
    have h1 : g y - (cutoffTent (n : ℝ) y : ℂ) * g y =
        ((1 - cutoffTent (n : ℝ) y : ℝ) : ℂ) * g y := by push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (cutoffTent_le_one _ _))]
    have hle1 : 1 - cutoffTent (n : ℝ) y ≤ 1 := sub_le_self _ (cutoffTent_nonneg _ _)
    exact pow_le_pow_left₀
      (mul_nonneg (sub_nonneg.mpr (cutoffTent_le_one _ _)) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hle1) 2
  have hlim_cut : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖g y - gCut n y‖ ^ 2) atTop (𝓝 0) := by
    have htd := tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖ ^ 2)
      (F := fun n y ↦ ‖g y - gCut n y‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (Continuous.pow (Continuous.norm
        ((map_continuous g).sub (hgCut_cont n))) 2).aestronglyMeasurable)
      hg_int
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdiff_le n y)
      (Eventually.of_forall fun y ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop ⌈|y|⌉₊] with n hn
        have hy_le : |y| ≤ (n : ℝ) := Nat.le_ceil |y| |>.trans (Nat.cast_le.mpr hn)
        simp [gCut, cutoffTent_eq_one hy_le])
    simpa only [integral_zero] using htd
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_cut) (η / 4) (by positivity)
  let R : ℝ := (N₀ : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg N₀
  have hcut_lt : (∫ y : ℝ, ‖g y - gCut N₀ y‖ ^ 2) < η / 4 := by
    specialize hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hN₀
    exact hN₀
  have huc : UniformContinuousOn (gCut N₀) (Icc (-(R + 3)) (R + 3)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hgCut_cont N₀).continuousOn
  let r : ℝ := Real.sqrt ((η / 16) / (R + 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc r hr
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let h : C₀(ℝ, ℂ) := steklovC0 g R δ hδ hδ1
  have hh_supp : ∀ y, R + 2 ≤ |y| → h y = 0 := fun y hy ↦
    steklovC0_eq_zero_of_le_abs g hR hδ hδ1 hy
  have hgCut_supp : ∀ y, R + 2 ≤ |y| → gCut N₀ y = 0 := fun y hy ↦ by
    dsimp only [gCut]; rw [cutoffTent_eq_zero (by dsimp only [R] at hy; linarith)]; simp
  have hpt_stek : ∀ y, ‖gCut N₀ y - h y‖ ≤ r := fun y ↦ by
    by_cases hy : R + 2 ≤ |y|
    · rw [hgCut_supp y hy, hh_supp y hy, sub_self, norm_zero]; exact hr.le
    · replace hy : |y| ≤ R + 2 := le_of_not_ge hy
      dsimp only [h, steklovC0, ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.coe_mk]
      have hconst : gCut N₀ y = (δ : ℂ)⁻¹ * ∫ _ in y..(y + δ), gCut N₀ y := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
        field_simp [hδ.ne']
      have hdiff : gCut N₀ y - (δ : ℂ)⁻¹ * (∫ u in y..(y + δ), gCut N₀ u) =
          (δ : ℂ)⁻¹ * ∫ u in y..(y + δ), (gCut N₀ y - gCut N₀ u) := by
        nth_rw 1 [hconst]
        rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
          ((hgCut_cont N₀).intervalIntegrable _ _)]
      change ‖gCut N₀ y - (δ : ℂ)⁻¹ * ∫ u in y..(y + δ), gCut N₀ u‖ ≤ r
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have hint_le : ‖∫ u in y..(y + δ), (gCut N₀ y - gCut N₀ u)‖ ≤ r * δ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := r) fun u hu ↦ ?_).trans
          (by rw [add_sub_cancel_left, abs_of_pos hδ])
        rw [uIoc_of_le (by linarith)] at hu
        rw [← dist_eq_norm]
        refine (huc_δ y ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
          u ⟨by linarith [(abs_le.mp hy).1, hu.1], by linarith [(abs_le.mp hy).2, hu.2, hδ1]⟩ ?_).le
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]
        linarith [hu.2, min_le_left (δ₀ / 2) 1, half_lt_self hδ₀]
      calc δ⁻¹ * ‖∫ u in y..(y + δ), (gCut N₀ y - gCut N₀ u)‖
        _ ≤ δ⁻¹ * (r * δ) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ.le)
        _ = r := by field_simp [hδ.ne']
  have hstek_eq : (fun y : ℝ ↦ ‖gCut N₀ y - h y‖ ^ 2) =
      (Icc (-(R + 2)) (R + 2)).indicator (fun y ↦ ‖gCut N₀ y - h y‖ ^ 2) := by
    ext y; simp only [indicator, mem_Icc]
    split_ifs with hy
    · rfl
    · have habs : R + 2 ≤ |y| := by by_contra hlt; exact hy (abs_le.mp (le_of_not_ge hlt))
      simp [hgCut_supp y habs, hh_supp y habs]
  have hstek_int : Integrable (fun y : ℝ ↦ ‖gCut N₀ y - h y‖ ^ 2) volume := by
    rw [hstek_eq, integrable_indicator_iff measurableSet_Icc]
    exact (((hgCut_cont N₀).sub (map_continuous h)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  have hstek_lt : (∫ y : ℝ, ‖gCut N₀ y - h y‖ ^ 2) < η / 4 := by
    rw [hstek_eq, integral_indicator measurableSet_Icc]
    have hle : (∫ y in Icc (-(R + 2)) (R + 2), ‖gCut N₀ y - h y‖ ^ 2) ≤
        r ^ 2 * (2 * (R + 2)) := by
      have hm : volume.real (Icc (-(R + 2)) (R + 2)) = 2 * (R + 2) := by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      refine (setIntegral_mono_on hstek_int.integrableOn
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt_stek y) 2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, hm, mul_comm]
    have hr2 : r ^ 2 * (2 * (R + 2)) = η / 8 := by
      dsimp only [r]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : R + 2 ≠ 0)]; ring
    linarith
  have hcut_int : Integrable (fun y : ℝ ↦ ‖g y - gCut N₀ y‖ ^ 2) volume :=
    hg_int.mono' ((((map_continuous g).sub (hgCut_cont N₀)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdiff_le N₀ y)
  have hgh_le : ∀ y, ‖g y - h y‖ ^ 2 ≤ 2 * ‖g y - gCut N₀ y‖ ^ 2 + 2 * ‖gCut N₀ y - h y‖ ^ 2 :=
    fun y ↦ by
      have htri : ‖g y - h y‖ ≤ ‖g y - gCut N₀ y‖ + ‖gCut N₀ y - h y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖g y - gCut N₀ y‖ - ‖gCut N₀ y - h y‖)]
  have hmaj_int : Integrable (fun y : ℝ ↦
      2 * ‖g y - gCut N₀ y‖ ^ 2 + 2 * ‖gCut N₀ y - h y‖ ^ 2) volume :=
    Integrable.add (hcut_int.const_mul 2) (hstek_int.const_mul 2)
  have hgh_int : Integrable (fun y : ℝ ↦ ‖g y - h y‖ ^ 2) volume :=
    hmaj_int.mono' ((((map_continuous g).sub (map_continuous h)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgh_le y)
  refine ⟨h, R + 2, by positivity, contDiff_steklovC0 g R δ hδ hδ1, hh_supp, hgh_int, ?_⟩
  have hint_le := integral_mono hgh_int hmaj_int hgh_le
  rw [integral_add (hcut_int.const_mul 2) (hstek_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hint_le
  linarith

private lemma norm_sq_le_one_add_mul (u v : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖u‖ ^ 2 ≤ (1 + r) * ‖v‖ ^ 2 + (1 + r⁻¹) * ‖u - v‖ ^ 2 := by
  have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa [sub_add_cancel] using norm_add_le v (u - v)
  have hsq : ‖u‖ ^ 2 ≤ (‖v‖ + ‖u - v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ r⁻¹ * (r * ‖v‖ - ‖u - v‖) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _)
  have hid : (1 + r) * ‖v‖ ^ 2 + (1 + r⁻¹) * ‖u - v‖ ^ 2 =
      (‖v‖ + ‖u - v‖) ^ 2 + r⁻¹ * (r * ‖v‖ - ‖u - v‖) ^ 2 := by field_simp [hr.ne']; ring
  linarith

private lemma integral_norm_sq_pair_le {u v : ℤˣ → ℝ → ℂ}
    (hu : Integrable (fun y : ℝ ↦ ‖u 1 y‖ ^ 2 + ‖u (-1) y‖ ^ 2) volume)
    (hv : Integrable (fun y : ℝ ↦ ‖v 1 y‖ ^ 2 + ‖v (-1) y‖ ^ 2) volume)
    (hd : Integrable (fun y : ℝ ↦ ‖u 1 y - v 1 y‖ ^ 2 + ‖u (-1) y - v (-1) y‖ ^ 2) volume)
    {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ, (‖u 1 y‖ ^ 2 + ‖u (-1) y‖ ^ 2)) ≤
      (1 + r) * (∫ y : ℝ, (‖v 1 y‖ ^ 2 + ‖v (-1) y‖ ^ 2)) +
        (1 + r⁻¹) * ∫ y : ℝ, (‖u 1 y - v 1 y‖ ^ 2 + ‖u (-1) y - v (-1) y‖ ^ 2) := by
  have hmaj : Integrable (fun y : ℝ ↦
      (1 + r) * (‖v 1 y‖ ^ 2 + ‖v (-1) y‖ ^ 2) +
        (1 + r⁻¹) * (‖u 1 y - v 1 y‖ ^ 2 + ‖u (-1) y - v (-1) y‖ ^ 2)) volume :=
    Integrable.add (hv.const_mul (1 + r)) (hd.const_mul (1 + r⁻¹))
  have hle := integral_mono hu hmaj fun y ↦ by
    have h1 := norm_sq_le_one_add_mul (u 1 y) (v 1 y) hr
    have h2 := norm_sq_le_one_add_mul (u (-1) y) (v (-1) y) hr
    linarith
  rwa [integral_add (hv.const_mul (1 + r)) (hd.const_mul (1 + r⁻¹)), integral_const_mul,
    integral_const_mul] at hle

/-- Exact `L²` norm preservation for `quantumScalingSol`: for every `t : ℝ≥0` and every
`f : ℤˣ → C₀(ℝ, ℂ)` with `Integrable (fun y ↦ ‖f 1 y‖² + ‖f (-1) y‖²) volume`,
`∫ (‖ψ_+(t, y)‖² + ‖ψ_-(t, y)‖²) dy = ∫ (‖f 1 y‖² + ‖f (-1) y‖²) dy`. -/
theorem integral_norm_sq_sum_quantumScalingSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ))
    (hf_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) volume) (t : ℝ≥0) :
    ∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) =
      ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := by
  have hf1_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2) volume :=
    hf_int.mono' (((map_continuous (f 1)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖f (-1) y‖])
  have hf2_int : Integrable (fun y : ℝ ↦ ‖f (-1) y‖ ^ 2) volume :=
    hf_int.mono' (((map_continuous (f (-1))).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ‖f 1 y‖])
  let E_t : ℝ := ∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
    ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2)
  let E_0 : ℝ := ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2)
  have hpsi_f_int := (integrable_norm_sq_sum_quantumScalingSol hN f hf_int t).1
  let K : ℝ := Real.exp (2 * (t : ℝ) * (lam : ℝ))
  have hK_pos : 0 < K := Real.exp_pos _
  have hbound : ∀ {r : ℝ}, 0 < r →
      E_t ≤ (1 + r) ^ 2 * E_0 ∧ E_0 ≤ (1 + r) ^ 2 * E_t := fun {r} hr ↦ by
    let C_r : ℝ := (1 + r) * (1 + r⁻¹) * K + (1 + r) * (1 + r⁻¹) + (1 + r⁻¹) * K + (1 + r⁻¹)
    have hCr : 0 < C_r := by dsimp only [C_r]; positivity
    have hboth : ∀ {ε : ℝ}, 0 < ε → E_t < (1 + r) ^ 2 * E_0 + ε ∧ E_0 < (1 + r) ^ 2 * E_t + ε :=
      fun {ε} hε ↦ by
        let η : ℝ := ε / (2 * C_r)
        have hη : 0 < η := div_pos hε (by positivity)
        obtain ⟨h₁, M₁, hM₁, hc₁, hs₁, hi₁, hlt₁⟩ :=
          exists_contDiff_support_l2_approx (f 1) hf1_int hη
        obtain ⟨h₂, M₂, _hM₂, hc₂, hs₂, hi₂, hlt₂⟩ :=
          exists_contDiff_support_l2_approx (f (-1)) hf2_int hη
        let g : ℤˣ → C₀(ℝ, ℂ) := fun z ↦ if z = 1 then h₁ else h₂
        let d : ℤˣ → C₀(ℝ, ℂ) := fun z ↦ f z - g z
        have hg_cd : ∀ z, ContDiff ℝ 1 (g z) := fun z ↦ by
          rcases unitsInt_cases z with rfl | rfl <;> simp [g, hc₁, hc₂]
        have hg_supp : ∀ z u, max M₁ M₂ ≤ |u| → g z u = 0 := fun z u hu ↦ by
          rcases unitsInt_cases z with rfl | rfl
          · simp [g, hs₁ u ((le_max_left _ _).trans hu)]
          · simp [g, hs₂ u ((le_max_right _ _).trans hu)]
        have hd_apply : ∀ z y, d z y = f z y - g z y := fun _ _ ↦ rfl
        have hd_int : Integrable (fun y : ℝ ↦ ‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2) volume := by
          have h12 : Integrable (fun y : ℝ ↦
              ‖f 1 y - h₁ y‖ ^ 2 + ‖f (-1) y - h₂ y‖ ^ 2) volume := Integrable.add hi₁ hi₂
          exact h12.congr (Eventually.of_forall fun y ↦ by simp [hd_apply, g])
        have hd_lt : (∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2)) < ε / C_r := by
          have heq : (∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2)) =
              (∫ y : ℝ, ‖f 1 y - h₁ y‖ ^ 2) + ∫ y : ℝ, ‖f (-1) y - h₂ y‖ ^ 2 := by
            rw [← integral_add hi₁ hi₂]
            exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [hd_apply, g])
          rw [heq]
          have hsum : η + η = ε / C_r := by dsimp only [η]; field_simp [hCr.ne']; ring
          linarith
        have hg_int : Integrable (fun y : ℝ ↦ ‖g 1 y‖ ^ 2 + ‖g (-1) y‖ ^ 2) volume := by
          have hmaj : Integrable (fun y : ℝ ↦
              (1 + r) * (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) +
                (1 + r⁻¹) * (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2)) volume :=
            Integrable.add (hf_int.const_mul (1 + r)) (hd_int.const_mul (1 + r⁻¹))
          refine hmaj.mono'
            ((((map_continuous (g 1)).norm.pow 2).add
              ((map_continuous (g (-1))).norm.pow 2)).aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := norm_sq_le_one_add_mul (g 1 y) (f 1 y) hr
          have h2 := norm_sq_le_one_add_mul (g (-1) y) (f (-1) y) hr
          rw [norm_sub_rev, ← hd_apply] at h1 h2; linarith
        have hg_cons := integral_norm_sq_sum_quantumScalingSol_of_contDiff_support hN hg_cd
          (le_max_of_le_left hM₁) hg_supp t
        have hpsi_g_int := (integrable_norm_sq_sum_quantumScalingSol hN g hg_int t).1
        have hpsi_d := integrable_norm_sq_sum_quantumScalingSol hN d hd_int t
        have hlin_sol : ∀ y z, quantumScalingSol P N lam f t y z -
            quantumScalingSol P N lam g t y z = quantumScalingSol P N lam d t y z := fun y z ↦ by
          simp only [quantumScalingSol_def, ← mul_sub]
          congr 1
          rw [← integral_sub (integrable_quantumScalingIntegrand hN f t y z)
            (integrable_quantumScalingIntegrand hN g t y z)]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [hd_apply, mul_sub])
        have hpsi_diff_fg : Integrable (fun y : ℝ ↦
            ‖quantumScalingSol P N lam f t y 1 - quantumScalingSol P N lam g t y 1‖ ^ 2 +
              ‖quantumScalingSol P N lam f t y (-1) -
                quantumScalingSol P N lam g t y (-1)‖ ^ 2) volume :=
          hpsi_d.1.congr (Eventually.of_forall fun y ↦ by
            dsimp only; rw [hlin_sol y 1, hlin_sol y (-1)])
        have hpsi_diff_gf : Integrable (fun y : ℝ ↦
            ‖quantumScalingSol P N lam g t y 1 - quantumScalingSol P N lam f t y 1‖ ^ 2 +
              ‖quantumScalingSol P N lam g t y (-1) -
                quantumScalingSol P N lam f t y (-1)‖ ^ 2) volume :=
          hpsi_diff_fg.congr (Eventually.of_forall fun y ↦ by simp [norm_sub_rev])
        have hd_gf_int : Integrable (fun y : ℝ ↦
            ‖g 1 y - f 1 y‖ ^ 2 + ‖g (-1) y - f (-1) y‖ ^ 2) volume :=
          hd_int.congr (Eventually.of_forall fun y ↦ by simp [hd_apply, norm_sub_rev])
        have hb1 := integral_norm_sq_pair_le (u := fun z y ↦ quantumScalingSol P N lam f t y z)
          (v := fun z y ↦ quantumScalingSol P N lam g t y z) hpsi_f_int hpsi_g_int hpsi_diff_fg hr
        have hb2 := integral_norm_sq_pair_le (u := fun z y ↦ g z y) (v := fun z y ↦ f z y)
          hg_int hf_int hd_gf_int hr
        have hb3 := integral_norm_sq_pair_le (u := fun z y ↦ f z y) (v := fun z y ↦ g z y)
          hf_int hg_int (hd_int.congr (Eventually.of_forall fun _ ↦ rfl)) hr
        have hb4 := integral_norm_sq_pair_le (u := fun z y ↦ quantumScalingSol P N lam g t y z)
          (v := fun z y ↦ quantumScalingSol P N lam f t y z) hpsi_g_int hpsi_f_int hpsi_diff_gf hr
        have heq_pfg : (∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1 -
              quantumScalingSol P N lam g t y 1‖ ^ 2 +
            ‖quantumScalingSol P N lam f t y (-1) -
              quantumScalingSol P N lam g t y (-1)‖ ^ 2)) =
            ∫ y : ℝ, (‖quantumScalingSol P N lam d t y 1‖ ^ 2 +
              ‖quantumScalingSol P N lam d t y (-1)‖ ^ 2) :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [hlin_sol y 1, hlin_sol y (-1)])
        have heq_pgf : (∫ y : ℝ, (‖quantumScalingSol P N lam g t y 1 -
              quantumScalingSol P N lam f t y 1‖ ^ 2 +
            ‖quantumScalingSol P N lam g t y (-1) -
              quantumScalingSol P N lam f t y (-1)‖ ^ 2)) =
            ∫ y : ℝ, (‖quantumScalingSol P N lam d t y 1‖ ^ 2 +
              ‖quantumScalingSol P N lam d t y (-1)‖ ^ 2) :=
          (integral_congr_ae (Eventually.of_forall fun y ↦ by simp [norm_sub_rev])).trans heq_pfg
        have heq_gf : (∫ y : ℝ, (‖g 1 y - f 1 y‖ ^ 2 + ‖g (-1) y - f (-1) y‖ ^ 2)) =
            ∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2) :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by simp [hd_apply, norm_sub_rev])
        have heq_fg : (∫ y : ℝ, (‖f 1 y - g 1 y‖ ^ 2 + ‖f (-1) y - g (-1) y‖ ^ 2)) =
            ∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2) := rfl
        rw [hg_cons, heq_pfg] at hb1
        rw [heq_gf] at hb2
        rw [← hg_cons, heq_fg] at hb3
        rw [heq_pgf] at hb4
        have hd_nn : 0 ≤ ∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2) :=
          integral_nonneg fun _ ↦ by positivity
        have hCr_lt : C_r * (∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2)) < ε :=
          (mul_lt_mul_of_pos_left hd_lt hCr).trans_eq (mul_div_cancel₀ ε hCr.ne')
        have hr1 : 0 ≤ 1 + r := by positivity
        have hr2 : 0 ≤ 1 + r⁻¹ := by positivity
        have hKd : 0 ≤ K * ∫ y : ℝ, (‖d 1 y‖ ^ 2 + ‖d (-1) y‖ ^ 2) := mul_nonneg hK_pos.le hd_nn
        refine ⟨?_, ?_⟩
        · dsimp only [C_r, E_t, E_0, K] at hCr_lt hb1 hb2 ⊢
          nlinarith [mul_le_mul_of_nonneg_left hb2 hr1, mul_le_mul_of_nonneg_left hpsi_d.2 hr2,
            mul_nonneg hr1 (mul_nonneg hr2 hKd), mul_nonneg hr2 hd_nn]
        · dsimp only [C_r, E_t, E_0, K] at hCr_lt hb3 hb4 ⊢
          nlinarith [mul_le_mul_of_nonneg_left hb4 hr1, mul_le_mul_of_nonneg_left hpsi_d.2 hr2,
            mul_nonneg hr1 (mul_nonneg hr2 hd_nn), mul_nonneg hr2 hKd]
    exact ⟨le_of_forall_pos_lt_add fun ε hε ↦ (hboth hε).1,
      le_of_forall_pos_lt_add fun ε hε ↦ (hboth hε).2⟩
  have hlim1 : Tendsto (fun r : ℝ ↦ (1 + r) ^ 2 * E_0) (𝓝[>] 0) (𝓝 E_0) := by
    have hc : Continuous (fun r : ℝ ↦ (1 + r) ^ 2 * E_0) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun r : ℝ ↦ (1 + r) ^ 2 * E_t) (𝓝[>] 0) (𝓝 E_t) := by
    have hc : Continuous (fun r : ℝ ↦ (1 + r) ^ 2 * E_t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto hlim1
      (by filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with r hr using
        (hbound (mem_Ioi.mp hr)).1)
  · exact ge_of_tendsto hlim2
      (by filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with r hr using
        (hbound (mem_Ioi.mp hr)).2)

/-- Unit probability conservation law: if `f : ℤˣ → C₀(ℝ, ℂ)` has unit `L²` norm
`∫ (‖f 1 y‖² + ‖f (-1) y‖²) dy = 1`, then `∫ (‖ψ_+(t, y)‖² + ‖ψ_-(t, y)‖²) dy = 1` for every
`t : ℝ≥0`. -/
theorem quantumScalingSol_conservation_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ))
    (hf_norm : ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) = 1) (t : ℝ≥0) :
    ∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) = 1 := by
  have hf_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) volume := by
    by_contra hni
    rw [integral_undef hni] at hf_norm
    norm_num at hf_norm
  rw [integral_norm_sq_sum_quantumScalingSol hN f hf_int t, hf_norm]

/-! ### Normalized Gaussian `C₀ ∩ C¹ ∩ L² ∩ ℓ²_ε` witness -/

/-- Normalized Gaussian initial profile
`f(z, y) = (2 √π)⁻¹/² exp(-y² / 2)` jointly belonging to `C₀(ℝ, ℂ)`, `C¹(ℝ, ℂ)`, and unit-sphere
`L²(ℝ × ℤˣ)` with `ℓ²` lattice samplings at every `ε > 0`. -/
noncomputable def gaussianProfileC0 : ℤˣ → C₀(ℝ, ℂ) := fun _ ↦
  { toFun := fun y : ℝ ↦ (((Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)
    continuous_toFun := by fun_prop
    zero_at_infty' := by
      have h1 : Tendsto (fun y : ℝ ↦ |y|) (cocompact ℝ) atTop := by
        convert tendsto_norm_cocompact_atTop (E := ℝ) using 1
      have hsq1 : Tendsto (fun y : ℝ ↦ y ^ 2) (cocompact ℝ) atTop := by
        simpa only [Function.comp_def, sq_abs] using
          (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1
      have hsq : Tendsto (fun y : ℝ ↦ y ^ 2 / 2) (cocompact ℝ) atTop :=
        hsq1.atTop_div_const zero_lt_two
      have hexp : Tendsto (fun y : ℝ ↦
          (Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
          (cocompact ℝ) (𝓝 0) := by
        simp_rw [show ∀ y : ℝ, -y ^ 2 / 2 = -(y ^ 2 / 2) from fun y ↦ by ring]
        simpa only [Function.comp_def, mul_zero] using
          tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq))
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hexp }

theorem gaussianProfileC0_def (z : ℤˣ) (y : ℝ) :
    gaussianProfileC0 z y =
      (((Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := by rfl

@[simp]
theorem gaussianProfileC0_apply (z : ℤˣ) (y : ℝ) :
    gaussianProfileC0 z y =
      (((Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) := by rfl

/-- `gaussianProfileC0 z` is `C¹` on `ℝ` for each chirality `z : ℤˣ`. -/
theorem contDiff_gaussianProfileC0 (z : ℤˣ) : ContDiff ℝ 1 (gaussianProfileC0 z) := by
  change ContDiff ℝ 1 (fun y : ℝ ↦
    (((Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ))
  have hreal : ContDiff ℝ 1 (fun y : ℝ ↦
      (Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2))
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- For every `0 < ε`, the lattice sampling of `gaussianProfileC0` belongs to `ℓ²(ℤ × ℤˣ, ℂ)`. -/
theorem memℓp_rescaledInitFun_gaussianProfileC0 {ε : ℝ} (hε : 0 < ε) :
    Memℓp (rescaledInitFun gaussianProfileC0 ε) 2 := by
  let c : ℝ := (Real.sqrt (2 * Real.sqrt Real.pi))⁻¹
  have hc : 0 < c :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)))
  refine memℓp_rescaledInitFun_of_le_one_add_abs (C := 2 * c) (by positivity) (fun z y ↦ ?_) hε
  rw [gaussianProfileC0_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_ge : 1 + y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 2)]
  have habs_le : 1 + |y| ≤ 2 * (1 + y ^ 2 / 2) := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  rw [show Real.exp (-y ^ 2 / 2) = (Real.exp (y ^ 2 / 2))⁻¹ by rw [neg_div, Real.exp_neg],
    ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_left hc.le (by positivity) hexp_ge).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The Gaussian profile `gaussianProfileC0` satisfies the unit `L²` normalization
`∫ y, (‖gaussianProfileC0 1 y‖² + ‖gaussianProfileC0 (-1) y‖²) = 1`. -/
theorem integral_norm_sq_sum_gaussianProfileC0 :
    ∫ y : ℝ, (‖gaussianProfileC0 1 y‖ ^ 2 + ‖gaussianProfileC0 (-1) y‖ ^ 2) = 1 := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.sqrt Real.pi := mul_pos zero_lt_two hpi_pos
  have hcongr : (fun y : ℝ ↦ ‖gaussianProfileC0 1 y‖ ^ 2 + ‖gaussianProfileC0 (-1) y‖ ^ 2) =
      fun y : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * y ^ 2) := by
    ext y
    simp only [gaussianProfileC0_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), mul_pow, inv_pow, Real.sq_sqrt h2pi_pos.le,
      ← Real.exp_nat_mul]
    have hexp_eq : ((2 : ℕ) : ℝ) * (-y ^ 2 / 2) = -1 * y ^ 2 := by push_cast; ring
    rw [hexp_eq]
    field_simp [hpi_pos.ne']; ring
  rw [hcongr, integral_const_mul, integral_gaussian 1, div_one, inv_mul_cancel₀ hpi_pos.ne']

end Papers.arxiv_2510_12038
