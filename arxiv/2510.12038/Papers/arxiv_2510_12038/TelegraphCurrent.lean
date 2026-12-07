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

public import Papers.arxiv_2510_12038.TelegraphPDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Pointwise Probability Current and `L²` Stability for Quantum Transport

This file formalizes the differential probability-current conservation identity
`∂_t (‖ψ_+‖² + ‖ψ_-‖²) = ∂_y (‖ψ_-‖² - ‖ψ_+‖²)` for `C¹` profiles, exact `L²` norm conservation for
compactly supported `C¹` profiles via finite propagation speed, and general `L²` integrability and
exponential `L²` stability for arbitrary square-integrable `C₀(ℝ, ℂ)` profiles, all proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».hasDerivAt_norm_sq_diff_quantumScalingSol_space`,
  `Papers.«arxiv-2510.12038».hasDerivAt_norm_sq_sum_quantumScalingSol`: pointwise conservation law
  `∂_t (‖ψ_+‖² + ‖ψ_-‖²) = ∂_y (‖ψ_-‖² - ‖ψ_+‖²)` for `C¹` profiles.
* `Papers.«arxiv-2510.12038».integral_norm_sq_sum_quantumScalingSol_of_contDiff_support`: exact
  `L²` norm conservation for compactly supported `C¹` profiles.
* `Papers.«arxiv-2510.12038».integrable_norm_sq_sum_quantumScalingSol`: `L²` integrability and
  exponential stability bound `∫ (‖ψ_+‖² + ‖ψ_-‖²) ≤ exp(2 t λ) ∫ (‖f 1‖² + ‖f (-1)‖²)` for
  arbitrary square-integrable `f : ℤˣ → C₀(ℝ, ℂ)`.

## Source correspondence

Formalizes the differential probability-current conservation step and `L²` stability ingredients in
the proof of Proposition 4.3 in Section 4 of `arXiv:2510.12038v2` (with general `C₀ ∩ L²`
conservation completed in `TelegraphConservation.lean`):
* Section 4, Proposition (`\label{prop: 4.3}`, `Section4.tex`, lines 124–137):
  `hasDerivAt_norm_sq_diff_quantumScalingSol_space`, `hasDerivAt_norm_sq_sum_quantumScalingSol`,
  `integral_norm_sq_sum_quantumScalingSol_of_contDiff_support`,
  `integrable_norm_sq_sum_quantumScalingSol`.

## Formalization notes

None.
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_12038

/-! ### Pointwise probability-current conservation law for `C¹` profiles -/

private lemma complex_norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma hasDerivAt_complex_norm_sq {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s : ℝ ↦ ‖g s‖ ^ 2) (2 * (g x).re * g'.re + 2 * (g x).im * g'.im) x := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hg
  have hre : HasDerivAt (fun s : ℝ ↦ (g s).re) g'.re x :=
    hasDerivAt_iff_tendsto_slope.mpr <| ((Complex.continuous_re.tendsto g').comp hsl).congr
      fun s ↦ by simp only [Function.comp_apply, slope_def_module, Complex.smul_re,
        Complex.sub_re, smul_eq_mul]
  have him : HasDerivAt (fun s : ℝ ↦ (g s).im) g'.im x :=
    hasDerivAt_iff_tendsto_slope.mpr <| ((Complex.continuous_im.tendsto g').comp hsl).congr
      fun s ↦ by simp only [Function.comp_apply, slope_def_module, Complex.smul_im,
        Complex.sub_im, smul_eq_mul]
  have hsq : HasDerivAt (fun s : ℝ ↦ (g s).re ^ 2 + (g s).im ^ 2)
      (2 * (g x).re ^ (2 - 1) * g'.re + 2 * (g x).im ^ (2 - 1) * g'.im) x :=
    (hre.pow 2).add (him.pow 2)
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  exact complex_norm_sq_eq_re_sq_add_im_sq (g s)

/-- Spatial derivative of the probability current `u ↦ ‖ψ(t, u, -1)‖² - ‖ψ(t, u, 1)‖²` for `C¹`
profiles `f`. -/
theorem hasDerivAt_norm_sq_diff_quantumScalingSol_space {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) (t : ℝ≥0) (y : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ‖quantumScalingSol P N lam f t u (-1)‖ ^ 2 -
        ‖quantumScalingSol P N lam f t u 1‖ ^ 2)
      ((2 * (quantumScalingSol P N lam f t y (-1)).re *
          (deriv (fun u ↦ quantumScalingSol P N lam f t u (-1)) y).re +
        2 * (quantumScalingSol P N lam f t y (-1)).im *
          (deriv (fun u ↦ quantumScalingSol P N lam f t u (-1)) y).im) -
       (2 * (quantumScalingSol P N lam f t y 1).re *
          (deriv (fun u ↦ quantumScalingSol P N lam f t u 1) y).re +
        2 * (quantumScalingSol P N lam f t y 1).im *
          (deriv (fun u ↦ quantumScalingSol P N lam f t u 1) y).im)) y := by
  have hd_neg := hasDerivAt_quantumScalingSol_space hN hf t y (-1)
  have hd_pos := hasDerivAt_quantumScalingSol_space hN hf t y 1
  have hd_neg' : HasDerivAt (fun u ↦ quantumScalingSol P N lam f t u (-1))
      (deriv (fun u ↦ quantumScalingSol P N lam f t u (-1)) y) y := by
    rw [hd_neg.deriv]; exact hd_neg
  have hd_pos' : HasDerivAt (fun u ↦ quantumScalingSol P N lam f t u 1)
      (deriv (fun u ↦ quantumScalingSol P N lam f t u 1) y) y := by
    rw [hd_pos.deriv]; exact hd_pos
  exact (hasDerivAt_complex_norm_sq hd_neg').sub (hasDerivAt_complex_norm_sq hd_pos')

/-- Pointwise probability-current conservation identity
`∂_t (‖ψ_+(t, y)‖² + ‖ψ_-(t, y)‖²) = ∂_y (‖ψ_-(t, y)‖² - ‖ψ_+(t, y)‖²)` for `0 < t` and `C¹`
profiles `f`. -/
theorem hasDerivAt_norm_sq_sum_quantumScalingSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ ‖quantumScalingSol P N lam f τ.toNNReal y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f τ.toNNReal y (-1)‖ ^ 2)
      (deriv (fun u : ℝ ↦ ‖quantumScalingSol P N lam f t u (-1)‖ ^ 2 -
        ‖quantumScalingSol P N lam f t u 1‖ ^ 2) y) (t : ℝ) := by
  have ht_pos := hasDerivAt_complex_norm_sq (hasDerivAt_quantumScalingSol_time_pos hN hf ht y)
  have ht_neg := hasDerivAt_complex_norm_sq (hasDerivAt_quantumScalingSol_time_neg hN hf ht y)
  have hcur := (hasDerivAt_norm_sq_diff_quantumScalingSol_space hN hf t y).deriv
  refine (ht_pos.add ht_neg).congr_deriv ?_
  rw [hcur, Real.toNNReal_coe]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Conservation for compactly supported `C¹` profiles -/

private lemma quantumScalingSol_eq_zero_of_support_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} {f : ℤˣ → C₀(ℝ, ℂ)} {R : ℝ}
    (hsupp : ∀ z u, R ≤ |u| → f z u = 0) (s : ℝ≥0) {y : ℝ} (hy : R + (s : ℝ) ≤ |y|) (z : ℤˣ) :
    quantumScalingSol P N lam f s y z = 0 := by
  rw [quantumScalingSol_def]
  have hzero : (fun ω ↦ Complex.I ^ (N s ω) *
      f (maDirContinuous N z s ω) (telegraphPos N y z s ω)) = fun _ ↦ 0 := by
    ext ω
    have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
    have hmul : |((z : ℤ) : ℝ) * telegraphProcess N s ω| ≤ (s : ℝ) := by
      rw [abs_mul, hz_abs, one_mul]; exact abs_telegraphProcess_le N s ω
    have hu : R ≤ |telegraphPos N y z s ω| := by
      rw [telegraphPos_def]
      have htri := abs_sub_abs_le_abs_sub y (((z : ℤ) : ℝ) * telegraphProcess N s ω)
      linarith [le_abs_self (|y| - |((z : ℤ) : ℝ) * telegraphProcess N s ω|)]
    rw [hsupp _ _ hu, mul_zero]
  rw [hzero, integral_zero, mul_zero]

private noncomputable def derivProfileC0 (f : ℤˣ → C₀(ℝ, ℂ)) (hf : ∀ z, ContDiff ℝ 1 (f z))
    {R : ℝ} (_hR : 0 ≤ R) (hsupp : ∀ z u, R ≤ |u| → f z u = 0) (z : ℤˣ) : C₀(ℝ, ℂ) where
  toFun := deriv (f z)
  continuous_toFun := (hf z).continuous_deriv le_rfl
  zero_at_infty' := by
    have hzero_out : ∀ u : ℝ, R + 1 ≤ |u| → deriv (f z) u = 0 := fun u hu ↦ by
      have hev : (f z : ℝ → ℂ) =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds u zero_lt_one] with v hv
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hv
        have htri := abs_sub_abs_le_abs_sub u (u - v)
        rw [sub_sub_cancel] at htri
        exact hsupp z v (by linarith)
      rw [hev.deriv_eq]; simp
    rw [tendsto_nhds]; intro U _ h0U
    filter_upwards [(isCompact_Icc (a := -(R + 1)) (b := R + 1)).compl_mem_cocompact] with u hu
    have habs : R + 1 ≤ |u| := by by_contra hlt; exact hu (abs_le.mp (le_of_not_ge hlt))
    change deriv (f z) u ∈ U
    rw [hzero_out u habs]; exact h0U

private lemma deriv_quantumScalingSol_space_eq_derivProfileC0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ z u, R ≤ |u| → f z u = 0) (s : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    deriv (fun u : ℝ ↦ quantumScalingSol P N lam f s u z) y =
      quantumScalingSol P N lam (derivProfileC0 f hf hR hsupp) s y z := by
  rw [(hasDerivAt_quantumScalingSol_space hN hf s y z).deriv, quantumScalingSol_def]; rfl

private lemma norm_quantumScalingSol_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (h : ℤˣ → C₀(ℝ, ℂ)) {s : ℝ≥0} {T : ℝ} (hs : (s : ℝ) ≤ T) (y : ℝ) (z : ℤˣ) :
    ‖quantumScalingSol P N lam h s y z‖ ≤
      Real.exp (T * (lam : ℝ)) * max ‖h 1‖ ‖h (-1)‖ := by
  have _ := hN.isProbabilityMeasure
  rw [quantumScalingSol_def, norm_mul,
    show ((s : ℂ) * (lam : ℂ)) = (((s : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  have hexp : Real.exp ((s : ℝ) * (lam : ℝ)) ≤ Real.exp (T * (lam : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (NNReal.coe_nonneg lam))
  have hint : ‖∫ ω, Complex.I ^ (N s ω) *
      h (maDirContinuous N z s ω) (telegraphPos N y z s ω) ∂P‖ ≤ max ‖h 1‖ ‖h (-1)‖ := by
    refine (norm_integral_le_of_norm_le_const (C := max ‖h 1‖ ‖h (-1)‖)
      (Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rcases unitsInt_cases (maDirContinuous N z s ω) with hw | hw <;> rw [hw]
    · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (h 1) _).trans (le_max_left _ _)
    · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (h (-1)) _).trans (le_max_right _ _)
  exact mul_le_mul hexp hint (norm_nonneg _) (Real.exp_pos _).le

/-- Exact `L²` norm conservation for `C¹` profiles supported inside `[-R, R]`. -/
theorem integral_norm_sq_sum_quantumScalingSol_of_contDiff_support {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0}
    (hN : IsCadlagPoissonProcess P N lam) {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z))
    {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ z u, R ≤ |u| → f z u = 0) (t : ℝ≥0) :
    ∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) =
      ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := by
  have _ := hN.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp [quantumScalingSol_zero P hN.zero_at_zero]
  let M : ℝ := R + (t : ℝ) + 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hle_M : -M ≤ M := by linarith
  let f' : ℤˣ → C₀(ℝ, ℂ) := derivProfileC0 f hf hR hsupp
  let ρ : ℝ≥0 → ℝ → ℝ := fun s y ↦
    ‖quantumScalingSol P N lam f s y 1‖ ^ 2 + ‖quantumScalingSol P N lam f s y (-1)‖ ^ 2
  have hρ_cont_space : ∀ s : ℝ≥0, Continuous (ρ s) := fun s ↦
    ((continuous_quantumScalingSol_space hN f s 1).norm.pow 2).add
      ((continuous_quantumScalingSol_space hN f s (-1)).norm.pow 2)
  have hfull_eq : ∀ {s : ℝ≥0}, (s : ℝ) ≤ (t : ℝ) + 1 →
      (∫ y : ℝ, ρ s y) = ∫ y in (-M)..M, ρ s y := fun {s} hs ↦ by
    rw [intervalIntegral.integral_of_le hle_M, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [indicator, mem_Ioc]
    split_ifs with hy
    · rfl
    · have habs : R + (s : ℝ) ≤ |y| := by
        by_contra hlt
        rcases abs_le.mp (le_of_not_ge hlt) with ⟨h1, h2⟩
        exact hy ⟨by dsimp only [M]; linarith, by dsimp only [M]; linarith⟩
      dsimp only [ρ]
      rw [quantumScalingSol_eq_zero_of_support_bound hsupp s habs 1,
        quantumScalingSol_eq_zero_of_support_bound hsupp s habs (-1)]; simp
  let E : ℝ → ℝ := fun τ ↦ ∫ y in (-M)..M, ρ τ.toNNReal y
  have hρ_joint : Continuous (fun p : ℝ × ℝ ↦ ρ p.1.toNNReal p.2) := by
    have hc1 := (continuous_quantumScalingSol_uncurry hN f 1).comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
    have hc2 := (continuous_quantumScalingSol_uncurry hN f (-1)).comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
    exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
  let C₀ : ℝ := Real.exp (((t : ℝ) + 1) * (lam : ℝ)) * max ‖f 1‖ ‖f (-1)‖
  let C₁ : ℝ := Real.exp (((t : ℝ) + 1) * (lam : ℝ)) * max ‖f' 1‖ ‖f' (-1)‖
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (le_max_left _ _))
  have hE_cont_zero : ContinuousAt E 0 := by
    dsimp only [E]
    simp_rw [intervalIntegral.integral_of_le hle_M]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * C₀ ^ 2)
      (Eventually.of_forall fun τ ↦
        ((hρ_cont_space τ.toNNReal).integrableOn_Ioc (a := -M) (b := M)).aestronglyMeasurable)
      ?_ (integrableOn_const (by simp))
      (Eventually.of_forall fun y ↦
        (hρ_joint.comp (continuous_id.prodMk continuous_const)).tendsto 0)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    refine Eventually.of_forall fun y ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    have hs_le : (τ.toNNReal : ℝ) ≤ (t : ℝ) + 1 := by
      by_cases hτ0 : 0 ≤ τ
      · rw [Real.coe_toNNReal _ hτ0]; linarith [(le_abs_self τ).trans hτ.le, NNReal.coe_nonneg t]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hτ0)]; positivity
    dsimp only [ρ]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_quantumScalingSol_le_of_le hN f hs_le y 1) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_quantumScalingSol_le_of_le hN f hs_le y (-1)) 2
    linarith
  have hE_deriv : ∀ τ ∈ Ioo (0 : ℝ) ((t : ℝ) + 1), HasDerivAt E 0 τ := fun τ ⟨hτ0, hτ1⟩ ↦ by
    let δ : ℝ := min (τ / 2) (((t : ℝ) + 1 - τ) / 2)
    have hδ : 0 < δ := lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1))
    let μI : Measure ℝ := volume.restrict (Ioc (-M) M)
    have _ : IsFiniteMeasure μI :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let J : ℝ → ℝ → ℝ := fun s y ↦
      deriv (fun u : ℝ ↦ ‖quantumScalingSol P N lam f s.toNNReal u (-1)‖ ^ 2 -
        ‖quantumScalingSol P N lam f s.toNNReal u 1‖ ^ 2) y
    have hJ_cont : ∀ s : ℝ≥0, Continuous (fun y : ℝ ↦
        deriv (fun u : ℝ ↦ ‖quantumScalingSol P N lam f s u (-1)‖ ^ 2 -
          ‖quantumScalingSol P N lam f s u 1‖ ^ 2) y) := fun s ↦ by
      have hfun : (fun y : ℝ ↦ deriv (fun u : ℝ ↦
          ‖quantumScalingSol P N lam f s u (-1)‖ ^ 2 -
            ‖quantumScalingSol P N lam f s u 1‖ ^ 2) y) =
          fun y ↦ (2 * (quantumScalingSol P N lam f s y (-1)).re *
              (quantumScalingSol P N lam f' s y (-1)).re +
            2 * (quantumScalingSol P N lam f s y (-1)).im *
              (quantumScalingSol P N lam f' s y (-1)).im) -
           (2 * (quantumScalingSol P N lam f s y 1).re *
              (quantumScalingSol P N lam f' s y 1).re +
            2 * (quantumScalingSol P N lam f s y 1).im *
              (quantumScalingSol P N lam f' s y 1).im) := by
        ext y
        rw [(hasDerivAt_norm_sq_diff_quantumScalingSol_space hN hf s y).deriv,
          deriv_quantumScalingSol_space_eq_derivProfileC0 hN hf hR hsupp s y (-1),
          deriv_quantumScalingSol_space_eq_derivProfileC0 hN hf hR hsupp s y 1]
      rw [hfun]
      have hc_m := continuous_quantumScalingSol_space hN f s (-1)
      have hc_p := continuous_quantumScalingSol_space hN f s 1
      have hc_m' := continuous_quantumScalingSol_space hN f' s (-1)
      have hc_p' := continuous_quantumScalingSol_space hN f' s 1
      fun_prop
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
      (F := fun s y ↦ ρ s.toNNReal y) (F' := J) (s := Metric.ball τ δ)
      (bound := fun _ ↦ 8 * C₀ * C₁) (Metric.ball_mem_nhds τ hδ)
      (Eventually.of_forall fun s ↦
        ((hρ_cont_space s.toNNReal).integrableOn_Ioc (a := -M) (b := M)).aestronglyMeasurable)
      ((hρ_cont_space τ.toNNReal).integrableOn_Ioc (a := -M) (b := M))
      ((hJ_cont τ.toNNReal).integrableOn_Ioc (a := -M) (b := M)).aestronglyMeasurable
      (Eventually.of_forall fun y s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_pos : 0 < s := by
          linarith [(abs_lt.mp hs).1, min_le_left (τ / 2) (((t : ℝ) + 1 - τ) / 2)]
        have hs_le : (s.toNNReal : ℝ) ≤ (t : ℝ) + 1 := by
          rw [Real.coe_toNNReal _ hs_pos.le]
          linarith [(abs_lt.mp hs).2, min_le_right (τ / 2) (((t : ℝ) + 1 - τ) / 2)]
        dsimp only [J]
        rw [(hasDerivAt_norm_sq_diff_quantumScalingSol_space hN hf s.toNNReal y).deriv]
        have hterm : ∀ z : ℤˣ, |2 * (quantumScalingSol P N lam f s.toNNReal y z).re *
            (deriv (fun u ↦ quantumScalingSol P N lam f s.toNNReal u z) y).re +
            2 * (quantumScalingSol P N lam f s.toNNReal y z).im *
            (deriv (fun u ↦ quantumScalingSol P N lam f s.toNNReal u z) y).im| ≤ 4 * C₀ * C₁ :=
          fun z ↦ by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              deriv_quantumScalingSol_space_eq_derivProfileC0 hN hf hR hsupp s.toNNReal y z]
            have ha := mul_le_mul ((Complex.abs_re_le_norm _).trans
              (norm_quantumScalingSol_le_of_le hN f hs_le y z))
              ((Complex.abs_re_le_norm _).trans (norm_quantumScalingSol_le_of_le hN f' hs_le y z))
              (abs_nonneg _) hC₀_nn
            have hb := mul_le_mul ((Complex.abs_im_le_norm _).trans
              (norm_quantumScalingSol_le_of_le hN f hs_le y z))
              ((Complex.abs_im_le_norm _).trans (norm_quantumScalingSol_le_of_le hN f' hs_le y z))
              (abs_nonneg _) hC₀_nn
            linarith
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hterm (-1), hterm 1]))
      (integrable_const _)
      (Eventually.of_forall fun y s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_pos : 0 < s := by
          linarith [(abs_lt.mp hs).1, min_le_left (τ / 2) (((t : ℝ) + 1 - τ) / 2)]
        have hd := hasDerivAt_norm_sq_sum_quantumScalingSol hN hf
          (Real.toNNReal_pos.mpr hs_pos) y
        rwa [Real.coe_toNNReal _ hs_pos.le] at hd)).2
    have hftc : ∫ y, J τ y ∂μI = 0 := by
      dsimp only [μI, J]
      rw [← intervalIntegral.integral_of_le hle_M]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ ‖quantumScalingSol P N lam f τ.toNNReal u (-1)‖ ^ 2 -
          ‖quantumScalingSol P N lam f τ.toNNReal u 1‖ ^ 2)
        (fun u _ ↦ by
          have hd := hasDerivAt_norm_sq_diff_quantumScalingSol_space hN hf τ.toNNReal u
          rw [hd.deriv]; exact hd)
        ((hJ_cont τ.toNNReal).intervalIntegrable _ _)]
      have hs_le : (τ.toNNReal : ℝ) ≤ (t : ℝ) + 1 := by
        rw [Real.coe_toNNReal _ hτ0.le]; linarith
      have hm1 := quantumScalingSol_eq_zero_of_support_bound (P := P) (N := N) (lam := lam)
        hsupp τ.toNNReal (y := M) (by rw [abs_of_pos hM_pos]; dsimp only [M]; linarith) (-1)
      have hp1 := quantumScalingSol_eq_zero_of_support_bound (P := P) (N := N) (lam := lam)
        hsupp τ.toNNReal (y := M) (by rw [abs_of_pos hM_pos]; dsimp only [M]; linarith) 1
      have hm2 := quantumScalingSol_eq_zero_of_support_bound (P := P) (N := N) (lam := lam)
        hsupp τ.toNNReal (y := -M) (by rw [abs_neg, abs_of_pos hM_pos]; dsimp only [M]; linarith)
        (-1)
      have hp2 := quantumScalingSol_eq_zero_of_support_bound (P := P) (N := N) (lam := lam)
        hsupp τ.toNNReal (y := -M) (by rw [abs_neg, abs_of_pos hM_pos]; dsimp only [M]; linarith) 1
      simp [hm1, hp1, hm2, hp2]
    rw [hftc] at hd_int
    simpa only [E, μI, intervalIntegral.integral_of_le hle_M] using hd_int
  have hE_const : ∀ s ∈ Ioo (0 : ℝ) ((t : ℝ) + 1), E s = E (t : ℝ) := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hE_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hE_deriv u hu).deriv) hs ⟨NNReal.coe_pos.mpr ht_pos, by linarith⟩
  have hE_lim : Tendsto E (𝓝[>] 0) (𝓝 (E (t : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (t : ℝ) + 1)] with s hs
    exact (hE_const s hs).symm
  have hE_eq : E (t : ℝ) = E 0 :=
    tendsto_nhds_unique hE_lim (hE_cont_zero.tendsto.mono_left nhdsWithin_le_nhds)
  have ht_eq := hfull_eq (s := t) (by linarith)
  have h0_eq := hfull_eq (s := 0) (by positivity)
  dsimp only [E] at hE_eq
  rw [Real.toNNReal_coe, Real.toNNReal_zero] at hE_eq
  rw [ht_eq, hE_eq, ← h0_eq]
  simp [ρ, quantumScalingSol_zero P hN.zero_at_zero]

/-! ### `L²` integrability and exponential stability estimate -/

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) {B : ℝ}
    (hbd : ∀ ω, |g ω| ≤ B) : (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂P := by
  let m : ℝ := ∫ ω, g ω ∂P
  have hg_int : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hbd)
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) P :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (max B 0 ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hbd ω).trans (le_max_left _ _)) 2)
  have hnn : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : ∫ ω, (g ω - m) ^ 2 ∂P = (∫ ω, (g ω) ^ 2 ∂P) - m ^ 2 := by
    have h1 : (fun ω ↦ (g ω - m) ^ 2) =
        fun ω ↦ ((g ω) ^ 2 - 2 * m * g ω) + m ^ 2 := funext fun ω ↦ by ring
    have hdiff_int : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * g ω) P :=
      hg2_int.sub (hg_int.const_mul (2 * m))
    rw [h1, integral_add hdiff_int (integrable_const _),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    dsimp only [m]; ring
  linarith

/-- For any square-integrable `f : ℤˣ → C₀(ℝ, ℂ)`, the total spatial density
`y ↦ ‖ψ(t, y, 1)‖² + ‖ψ(t, y, -1)‖²` is integrable on `ℝ` and satisfies the `L²` stability bound
`∫ (‖ψ_+‖² + ‖ψ_-‖²) ≤ exp(2 t λ) ∫ (‖f 1‖² + ‖f (-1)‖²)`. -/
theorem integrable_norm_sq_sum_quantumScalingSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ))
    (hf_int : Integrable (fun y : ℝ ↦ ‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) volume) (t : ℝ≥0) :
    Integrable
      (fun y : ℝ ↦ ‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) volume ∧
      (∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
          ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2)) ≤
        Real.exp (2 * (t : ℝ) * (lam : ℝ)) *
          ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := by
  have _ := hN.isProbabilityMeasure
  let C : ℝ := max ‖f 1‖ ‖f (-1)‖
  let K : ℤˣ → ℝ × Ω → ℝ≥0∞ := fun z q ↦
    ENNReal.ofReal (‖f (maDirContinuous N z t q.2) (telegraphPos N q.1 z t q.2)‖ ^ 2)
  have hK_meas : ∀ z, Measurable (K z) := fun z ↦ by
    have hcont : Continuous (fun p : ℕ × ℝ ↦ ‖f ((-1 : ℤˣ) ^ p.1 * z) p.2‖ ^ 2) := by
      rw [continuous_prod_of_discrete_left]; intro k; dsimp only; fun_prop
    have hm : Measurable (fun q : ℝ × Ω ↦ (N t q.2, telegraphPos N q.1 z t q.2)) := by
      refine (hN.measurable_eval t).comp measurable_snd |>.prodMk ?_
      rw [show (fun q : ℝ × Ω ↦ telegraphPos N q.1 z t q.2) =
        fun q ↦ q.1 - ((z : ℤ) : ℝ) * telegraphProcess N t q.2 from
          funext fun q ↦ telegraphPos_def N q.1 z t q.2]
      exact measurable_fst.sub
        (measurable_const.mul ((measurable_telegraphProcess hN t).comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (by
      simpa only [Function.comp_def, maDirContinuous_def] using hcont.measurable.comp hm)
  have hpt : ∀ y : ℝ, ∀ z : ℤˣ,
      ENNReal.ofReal (‖quantumScalingSol P N lam f t y z‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * (t : ℝ) * (lam : ℝ))) * ∫⁻ ω, K z (y, ω) ∂P := fun y z ↦ by
    have hm_g : Measurable (fun ω ↦ ‖f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖) := by
      have hcont : Continuous (fun p : ℕ × ℝ ↦ ‖f ((-1 : ℤˣ) ^ p.1 * z) p.2‖) := by
        rw [continuous_prod_of_discrete_left]; intro k; dsimp only; fun_prop
      have hpos_m : Measurable (telegraphPos N y z t) := by
        rw [funext (telegraphPos_def N y z t)]
        exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN t))
      simpa only [Function.comp_def, maDirContinuous_def] using
        hcont.measurable.comp ((hN.measurable_eval t).prodMk hpos_m)
    have hbd_g : ∀ ω, ‖f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖ ≤ C := fun ω ↦ by
      rcases unitsInt_cases (maDirContinuous N z t ω) with hw | hw <;> rw [hw]
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) _).trans (le_max_left _ _)
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) _).trans (le_max_right _ _)
    have hsq_le : ‖quantumScalingSol P N lam f t y z‖ ^ 2 ≤
        Real.exp (2 * (t : ℝ) * (lam : ℝ)) *
          ∫ ω, ‖f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖ ^ 2 ∂P := by
      rw [quantumScalingSol_def, norm_mul,
        show ((t : ℂ) * (lam : ℂ)) = (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal, mul_pow, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * ((t : ℝ) * (lam : ℝ)) = 2 * (t : ℝ) * (lam : ℝ) by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hnorm_int : ‖∫ ω, Complex.I ^ (N t ω) *
          f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P‖ ≤
          ∫ ω, ‖f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖ ∂P := by
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
          (Eventually.of_forall fun ω ↦ ?_))
        dsimp only; rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans
        (sq_integral_le_integral_sq P hm_g fun ω ↦ by rw [abs_norm]; exact hbd_g ω)
    have hint_sq : Integrable (fun ω ↦
        ‖f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖ ^ 2) P :=
      Integrable.of_bound (hm_g.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd_g ω) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have htrans : ∀ ω : Ω,
      (∫⁻ y : ℝ, K 1 (y, ω)) + (∫⁻ y : ℝ, K (-1) (y, ω)) =
        ∫⁻ y : ℝ, ENNReal.ofReal (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := fun ω ↦ by
    have hsh : ∀ z : ℤˣ, (∫⁻ y : ℝ, K z (y, ω)) =
        ∫⁻ y : ℝ, ENNReal.ofReal (‖f (maDirContinuous N z t ω) y‖ ^ 2) := fun z ↦ by
      dsimp only [K]
      simp_rw [telegraphPos_def, sub_eq_add_neg]
      exact lintegral_add_right_eq_self
        (fun u : ℝ ↦ ENNReal.ofReal (‖f (maDirContinuous N z t ω) u‖ ^ 2)) _
    rw [hsh 1, hsh (-1)]
    have hperm : (∫⁻ y : ℝ, ENNReal.ofReal (‖f (maDirContinuous N 1 t ω) y‖ ^ 2)) +
        (∫⁻ y : ℝ, ENNReal.ofReal (‖f (maDirContinuous N (-1) t ω) y‖ ^ 2)) =
        (∫⁻ y : ℝ, ENNReal.ofReal (‖f 1 y‖ ^ 2)) +
          (∫⁻ y : ℝ, ENNReal.ofReal (‖f (-1) y‖ ^ 2)) := by
      simp only [maDirContinuous_def, mul_one, mul_neg_one]
      rcases unitsInt_cases ((-1 : ℤˣ) ^ (N t ω)) with hw | hw
      · rw [hw]
      · rw [hw, neg_neg, add_comm]
    rw [hperm, ← lintegral_add_left (f := fun y ↦ ENNReal.ofReal (‖f 1 y‖ ^ 2)) (by fun_prop)]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  have htonelli : ∀ z : ℤˣ,
      (∫⁻ y : ℝ, ∫⁻ ω, K z (y, ω) ∂P) = ∫⁻ ω, (∫⁻ y : ℝ, K z (y, ω)) ∂P := fun z ↦ by
    rw [← lintegral_prod _ (hK_meas z).aemeasurable, lintegral_prod_symm' _ (hK_meas z)]
  have hlin_le : (∫⁻ y : ℝ, ENNReal.ofReal
      (‖quantumScalingSol P N lam f t y 1‖ ^ 2 + ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (2 * (t : ℝ) * (lam : ℝ))) *
        ∫⁻ y : ℝ, ENNReal.ofReal (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2) := by
    have h1 : (∫⁻ y : ℝ, ENNReal.ofReal
        (‖quantumScalingSol P N lam f t y 1‖ ^ 2 + ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (2 * (t : ℝ) * (lam : ℝ))) *
          ((∫⁻ y : ℝ, ∫⁻ ω, K 1 (y, ω) ∂P) + (∫⁻ y : ℝ, ∫⁻ ω, K (-1) (y, ω) ∂P)) := by
      have hcongr : ∀ y : ℝ, ENNReal.ofReal
          (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
            ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) ≤
          ENNReal.ofReal (Real.exp (2 * (t : ℝ) * (lam : ℝ))) *
            ((∫⁻ ω, K 1 (y, ω) ∂P) + (∫⁻ ω, K (-1) (y, ω) ∂P)) := fun y ↦ by
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), mul_add]
        exact add_le_add (hpt y 1) (hpt y (-1))
      have hm1 : Measurable (fun y : ℝ ↦ ∫⁻ ω, K 1 (y, ω) ∂P) :=
        (hK_meas 1).lintegral_prod_right'
      have hm2 : Measurable (fun y : ℝ ↦ ∫⁻ ω, K (-1) (y, ω) ∂P) :=
        (hK_meas (-1)).lintegral_prod_right'
      have hm12 : Measurable (fun y : ℝ ↦ (∫⁻ ω, K 1 (y, ω) ∂P) + ∫⁻ ω, K (-1) (y, ω) ∂P) :=
        Measurable.add hm1 hm2
      refine (lintegral_mono hcongr).trans_eq ?_
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    refine h1.trans_eq ?_
    have hm1' : Measurable (fun ω : Ω ↦ ∫⁻ y : ℝ, K 1 (y, ω)) :=
      (hK_meas 1).lintegral_prod_left'
    rw [htonelli 1, htonelli (-1), ← lintegral_add_left hm1']
    simp_rw [htrans]
    rw [lintegral_const, measure_univ, mul_one]
  have hf_lin : (∫⁻ y : ℝ, ENNReal.ofReal (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2)) =
      ENNReal.ofReal (∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ ↦ by positivity)).symm
  have hcont_sum : Continuous (fun y : ℝ ↦
      ‖quantumScalingSol P N lam f t y 1‖ ^ 2 + ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) :=
    ((continuous_quantumScalingSol_space hN f t 1).norm.pow 2).add
      ((continuous_quantumScalingSol_space hN f t (-1)).norm.pow 2)
  have hint_out : Integrable (fun y : ℝ ↦
      ‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2) volume := by
    refine ⟨hcont_sum.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
    exact hlin_le.trans_lt
      (by rw [hf_lin]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨hint_out, ?_⟩
  have hout_lin := ofReal_integral_eq_lintegral_ofReal hint_out
    (Eventually.of_forall fun _ ↦ by positivity)
  have hof : ENNReal.ofReal (∫ y : ℝ, (‖quantumScalingSol P N lam f t y 1‖ ^ 2 +
        ‖quantumScalingSol P N lam f t y (-1)‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (2 * (t : ℝ) * (lam : ℝ)) *
        ∫ y : ℝ, (‖f 1 y‖ ^ 2 + ‖f (-1) y‖ ^ 2)) := by
    rw [hout_lin, ENNReal.ofReal_mul (Real.exp_pos _).le, ← hf_lin]
    exact hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ ↦ by positivity))).mp hof

end Papers.arxiv_2510_12038
