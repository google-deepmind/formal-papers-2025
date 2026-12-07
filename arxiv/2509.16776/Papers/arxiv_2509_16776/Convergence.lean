module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16776.Defs
public import Papers.arxiv_2509_16776.GaussianZO
public import Papers.arxiv_2509_16776.MoreauDescent

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2509_16776.SumrateRegularity

/-!
# Finite-Horizon Trajectory Measure and One-Step Moreau Descent for iZoSGA

Finite-horizon i.i.d. trajectory measure, Borel measurability and feasibility invariance of the
Algorithm 1 (`iZoSGA-WMMSE`) iterates, Moreau envelope bounds and gradient measurability under
on-$\Theta$ weak convexity, and the single-iteration expected Moreau envelope ascent bound
supporting Theorem 1 of `arXiv:2509.16776v1`.

## Main declarations

- `izosgaStepMeasure`, `izosgaTrajMeasure`: single-step product measure
  $\mathbb{P}_\Omega \otimes \mathcal{N}(\mathbf{0}, \mathbf{I}_S)$ and finite-horizon i.i.d.
  trajectory product measure.
- `izosgaTrajIterate`, `izosgaTrajIterate_mem`, `izosgaTrajIterate_update_of_le`,
  `measurable_izosgaStep_uncurry`, `measurable_izosgaTrajIterate`: finite-horizon iterate sequence
  $\{\boldsymbol{\theta}_t\}_{t=0}^{T+1}$ with feasibility invariance, causal update invariance,
  and joint Borel measurability.
- `exists_compact_diameter_bound`, `moreauObj_bounds_of_secondStageVal_le`,
  `measurable_gradient_moreauObj`: diameter bound, Moreau envelope bounds, and measurability of
  $\nabla \phi^{1/(2\rho)}$ under on-$\Theta$ weak convexity.
- `one_point_expected_moreauObj_step_le`: single-iteration expected Moreau envelope ascent bound
  $\mathbb{E}_{\omega, \mathbf{U}}[\phi^{1/(2\rho)}(\boldsymbol{\theta}_{\mathrm{next}}) -
  \phi^{1/(2\rho)}(\boldsymbol{\theta})] \le
  -\frac{\eta}{8}\|\nabla \phi^{1/(2\rho)}(\boldsymbol{\theta})\|^2 + \dots$ using a single-point
  measurable optimal second-stage precoder selector $\mathbf{W}^*$.

## Source correspondence

- `izosga_icassp.tex` (`sec:conv_anal`, `thm: convergence analysis`, lines 286–293): trajectory
  product measure, iterate measurability, and single-iteration expected Moreau envelope ascent
  inequality supporting Theorem 1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2509_16776

/-! ### Private Auxiliary Lemmas for Frozen-Channel Exact Gradients -/

private lemma norm_fderiv_le_of_lip {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin S) → E} {L : ℝ} (hL : 0 < L)
    (hdiff : Differentiable ℝ f) (hlip : LipschitzWith (Real.toNNReal L) f)
    (u : EuclideanSpace ℝ (Fin S)) :
    ‖fderiv ℝ f u‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ f (u + t • v)) (fderiv ℝ f u v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    simpa [Function.comp_def] using
      (hdiff u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (u + t • v) - f u)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ f u v‖) := by
    have hslope := hline.tendsto_slope_zero
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
    simpa [slope_def_field] using (hslope.mono_left hmono).norm
  refine le_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  have ht' : 0 < t := ht
  have h0 := hlip.dist_le_mul (u + t • v) u
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg ht'.le] at h0
  calc ‖t⁻¹ • (f (u + t • v) - f u)‖
      = t⁻¹ * ‖f (u + t • v) - f u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
    _ ≤ t⁻¹ * (L * (t * ‖v‖)) := by gcongr
    _ = L * ‖v‖ := by field_simp [ne_of_gt ht']

private lemma integral_inner_smul_stdGaussian {S : ℕ} (v : EuclideanSpace ℝ (Fin S)) :
    (∫ U : EuclideanSpace ℝ (Fin S), ⟪v, U⟫ • U
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) = v := by
  have hmap := Optimization.map_add_smul_stdGaussian_eq_withDensity
    (ι := Fin S) (σ := (1 : ℝ)) zero_lt_one (0 : EuclideanSpace ℝ (Fin S))
  have hmap_id :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))).map
        (fun ε : EuclideanSpace ℝ (Fin S) ↦ (0 : EuclideanSpace ℝ (Fin S)) + (1 : ℝ) • ε) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) := by
    simp
  rw [hmap_id] at hmap
  let dens : EuclideanSpace ℝ (Fin S) → ℝ := fun w ↦
    (Real.sqrt (2 * Real.pi) * (1 : ℝ)) ^ (-(Fintype.card (Fin S) : ℝ)) *
      Real.exp (-‖w - (0 : EuclideanSpace ℝ (Fin S))‖ ^ 2 / (2 * (1 : ℝ) ^ 2))
  have hdens_nn : ∀ w, 0 ≤ dens w := fun w ↦ by
    dsimp [dens]
    positivity
  have hstein := Optimization.gaussianSmoothGrad_eq_stein_integral
    (ι := Fin S) (σ := (1 : ℝ)) (B₀ := ‖v‖) (h := fun x ↦ ⟪v, x⟫)
    (g := fun _ ↦ v) zero_lt_one
    (fun w ↦ by simpa [innerSL_apply_apply] using (innerSL ℝ v).hasFDerivAt (x := w))
    (fun _ ↦ le_rfl) (0 : EuclideanSpace ℝ (Fin S))
  rw [Optimization.gaussianSmoothGrad_const] at hstein
  rw [show ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (dens w)) from hmap,
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hdens_nn _)]
  conv_rhs => rw [hstein]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [dens]
  simp only [sub_zero, mul_one, one_pow, Real.one_rpow, smul_smul]
  refine congr_arg (fun c : ℝ ↦ c • w) ?_
  ring

private lemma frozenChannelGrad_self_eq {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH LgradH GFH : ℝ} (hLH : 0 < LH) (hLgradH : 0 < LgradH) (hGFH : 0 < GFH)
    {omega : Ω}
    (hH_diff : Differentiable ℝ (fun t ↦ H t omega))
    (hH_lip : LipschitzWith (Real.toNNReal LH) (fun t ↦ H t omega))
    (hH_grad_lip : ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun t ↦ H t omega) theta₁ - fderiv ℝ (fun t ↦ H t omega) theta₂‖ ≤
        LgradH * ‖theta₁ - theta₂‖)
    {theta : EuclideanSpace ℝ (Fin S)} {W : PrecoderSpace M K}
    (hfderiv_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ ≤ GFH) :
    frozenChannelGrad alpha sigmaSq H theta omega W theta =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
        ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)).comp
          (fderiv ℝ (fun t ↦ H t omega) theta)) := by
  let μU := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  let L := fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
  let v : EuclideanSpace ℝ (Fin S) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      (L.comp (fderiv ℝ (fun t ↦ H t omega) theta))
  let muSeq : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹)
  have hmu_pos : ∀ n : ℕ, 0 < muSeq n := fun n ↦ by dsimp [muSeq]; positivity
  have hmu_tend : Tendsto muSeq atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
  have hlim_frozen : Tendsto
      (fun n ↦ zoCompoundGrad alpha sigmaSq H (muSeq n) theta omega W) atTop
      (𝓝 (frozenChannelGrad alpha sigmaSq H theta omega W theta)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      norm_zoCompoundGrad_sub_exact_grad_le alpha sigmaSq hLH hLgradH hGFH (hmu_pos n)
        hH_diff hH_lip hH_grad_lip hfderiv_bd) ?_
    have h0 : Tendsto (fun n ↦ GFH * LgradH * muSeq n * Real.sqrt S) atTop (𝓝 0) := by
      simpa using ((hmu_tend.const_mul (GFH * LgradH)).mul_const (Real.sqrt S))
    exact h0
  have hlim_exact : Tendsto
      (fun n ↦ zoCompoundGrad alpha sigmaSq H (muSeq n) theta omega W) atTop (𝓝 v) := by
    have hseq_eq : (fun n ↦ zoCompoundGrad alpha sigmaSq H (muSeq n) theta omega W) =
        fun n ↦ ∫ U, zoSampleGrad alpha sigmaSq H (muSeq n) theta omega U W ∂μU :=
      funext fun n ↦ zoCompoundGrad_def alpha sigmaSq H (muSeq n) theta omega W
    rw [hseq_eq, ← integral_inner_smul_stdGaussian v]
    refine tendsto_integral_of_dominated_convergence
      (fun U : EuclideanSpace ℝ (Fin S) ↦ (GFH * LH) * ‖U‖ ^ 2) ?_ ?_ ?_ ?_
    · intro n
      have hHc : Continuous (fun t ↦ H t omega) := hH_diff.continuous
      have hdH_c : Continuous (fun U : EuclideanSpace ℝ (Fin S) ↦
          channelTwoPointDiff H (muSeq n) theta omega U) := by
        simp_rw [channelTwoPointDiff_def]
        exact ((hHc.comp ((continuous_id.const_smul (muSeq n)).const_add theta)).sub
          (hHc.comp (continuous_const.sub (continuous_id.const_smul (muSeq n))))).const_smul
          (1 / (2 * muSeq n))
      have hzo_c : Continuous (fun U : EuclideanSpace ℝ (Fin S) ↦
          zoSampleGrad alpha sigmaSq H (muSeq n) theta omega U W) := by
        simp_rw [zoSampleGrad_def]
        exact (L.continuous.comp hdH_c).smul continuous_id
      exact hzo_c.aestronglyMeasurable
    · exact Optimization.integrable_norm_sq_stdGaussian.const_mul (GFH * LH)
    · intro n
      refine Filter.Eventually.of_forall fun U ↦ ?_
      simpa [mul_assoc] using
        (norm_zoSampleGrad_sq_le alpha sigmaSq hLH hGFH (hmu_pos n) hH_lip hfderiv_bd (U := U)).1
    · refine Filter.Eventually.of_forall fun U ↦ ?_
      have hline : HasDerivAt (fun s : ℝ ↦ H (theta + s • U) omega)
          (fderiv ℝ (fun t ↦ H t omega) theta U) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ theta + s • U) U 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U).const_add theta
        simpa [Function.comp_def] using
          (hH_diff theta).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      have hsl := hline.tendsto_slope_zero
      have hpos_tend : Tendsto muSeq atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hmu_tend, Filter.Eventually.of_forall fun n ↦ ne_of_gt (hmu_pos n)⟩
      have hneg_tend : Tendsto (fun n ↦ -muSeq n) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa using hmu_tend.neg,
          Filter.Eventually.of_forall fun n ↦ neg_ne_zero.mpr (ne_of_gt (hmu_pos n))⟩
      have h1 := hsl.comp hpos_tend
      have h2 := hsl.comp hneg_tend
      have havg : Tendsto (fun n ↦ channelTwoPointDiff H (muSeq n) theta omega U) atTop
          (𝓝 (fderiv ℝ (fun t ↦ H t omega) theta U)) := by
        have hcomb := (h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (1 / 2 : ℝ))
        have hhalf : (1 / 2 : ℝ) • fderiv ℝ (fun t ↦ H t omega) theta U +
            (1 / 2 : ℝ) • fderiv ℝ (fun t ↦ H t omega) theta U =
            fderiv ℝ (fun t ↦ H t omega) theta U := by
          rw [← add_smul]
          norm_num
        rw [hhalf] at hcomb
        refine hcomb.congr fun n ↦ ?_
        have hne : muSeq n ≠ 0 := ne_of_gt (hmu_pos n)
        simp only [Function.comp_apply, channelTwoPointDiff_def,
          zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg,
          smul_smul, inv_neg, smul_neg]
        have hmul : (1 / 2 : ℝ) * (muSeq n)⁻¹ = 1 / (2 * muSeq n) := by field_simp [hne]
        rw [hmul, ← smul_sub]
        congr 1
        abel
      have hzo_lim := (L.continuous.tendsto _ |>.comp havg).smul (tendsto_const_nhds (x := U))
      have hinner_eq : L (fderiv ℝ (fun t ↦ H t omega) theta U) = ⟪v, U⟫ := by
        dsimp only [v]
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
        simp only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
      simpa only [Function.comp_apply, L, zoSampleGrad_def, hinner_eq] using hzo_lim
  exact tendsto_nhds_unique hlim_frozen hlim_exact

private lemma continuous_fderiv_weightedSumrate_snd {M K : ℕ}
    (alpha : Fin K → ℝ) {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    Continuous (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq p.1 z) p.2) := by
  let DF := fderiv ℝ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
    weightedSumrate alpha sigmaSq p.1 p.2)
  have hDF_cont : Continuous DF :=
    ((contDiff_weightedSumrate M alpha hσ).fderiv_right (m := 1) le_top).continuous
  let preR : (PrecoderSpace M K × PrecoderSpace M K →L[ℝ] ℝ) →L[ℝ]
      (PrecoderSpace M K →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (PrecoderSpace M K)
      (PrecoderSpace M K × PrecoderSpace M K) ℝ).flip
      (ContinuousLinearMap.inr ℝ (PrecoderSpace M K) (PrecoderSpace M K))
  have heq : (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq p.1 z) p.2) = fun p ↦ preR (DF p) := by
    ext p v
    have hF : DifferentiableAt ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
        weightedSumrate alpha sigmaSq q.1 q.2) p :=
      (contDiff_weightedSumrate M alpha hσ).differentiable (by decide) p
    have hslice : (fun z ↦ weightedSumrate alpha sigmaSq p.1 z) =
        (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
          weightedSumrate alpha sigmaSq q.1 q.2) ∘ (fun z ↦ (p.1, z)) := rfl
    dsimp only [preR, DF]
    rw [hslice,
      fderiv_comp p.2 hF (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt,
      (hasFDerivAt_prodMk_right p.1 p.2).fderiv]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [heq]
  exact preR.continuous.comp hDF_cont

private lemma measurable_fderiv_weightedSumrate_apply {M K : ℕ} {X : Type*} [MeasurableSpace X]
    (alpha : Fin K → ℝ) {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {fW fH fdH : X → PrecoderSpace M K}
    (hfW : Measurable fW) (hfH : Measurable fH) (hfdH : Measurable fdH) :
    Measurable (fun x ↦ (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (fW x) z) (fH x))
      (fdH x)) := by
  let evalFn : (PrecoderSpace M K × PrecoderSpace M K) × PrecoderSpace M K → ℝ :=
    fun p ↦ (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq p.1.1 z) p.1.2) p.2
  have heval_cont : Continuous evalFn := by
    let g1 : (PrecoderSpace M K × PrecoderSpace M K) × PrecoderSpace M K →
        (PrecoderSpace M K →L[ℝ] ℝ) × PrecoderSpace M K :=
      fun p ↦ (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq p.1.1 z) p.1.2, p.2)
    have hg1 : Continuous g1 :=
      ((continuous_fderiv_weightedSumrate_snd alpha hσ).comp continuous_fst).prodMk continuous_snd
    change Continuous ((fun q : (PrecoderSpace M K →L[ℝ] ℝ) × PrecoderSpace M K ↦ q.1 q.2) ∘ g1)
    exact (ContinuousLinearMap.id ℝ (PrecoderSpace M K →L[ℝ] ℝ)).continuous₂.comp hg1
  change Measurable (evalFn ∘ fun x ↦ ((fW x, fH x), fdH x))
  exact heval_cont.measurable.comp ((hfW.prodMk hfH).prodMk hfdH)

/-! ### Finite-Horizon Trajectory Measure and One-Step Moreau Descent -/

section ConvergenceAnalysis

/-- Single-iteration i.i.d. product measure $\mathbb{P}_\Omega \otimes \mathcal{N}(\mathbf{0},
\mathbf{I}_S)$. -/
@[expose]
noncomputable def izosgaStepMeasure (S : ℕ) {Ω : Type*} [MeasureSpace Ω] :
    Measure (Ω × EuclideanSpace ℝ (Fin S)) :=
  volume.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))

/-- Unfolding lemma for `izosgaStepMeasure`. -/
theorem izosgaStepMeasure_def (S : ℕ) {Ω : Type*} [MeasureSpace Ω] :
    izosgaStepMeasure (Ω := Ω) S =
      volume.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := rfl

/-- Finite-horizon i.i.d. trajectory product measure
$\bigotimes_{t=0}^T (\mathbb{P}_\Omega \otimes \mathcal{N}(\mathbf{0}, \mathbf{I}_S))$. -/
@[expose]
noncomputable def izosgaTrajMeasure (S : ℕ) {Ω : Type*} [MeasureSpace Ω] (T : ℕ) :
    Measure (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) :=
  Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S

/-- Unfolding lemma for `izosgaTrajMeasure`. -/
theorem izosgaTrajMeasure_def (S : ℕ) {Ω : Type*} [MeasureSpace Ω] (T : ℕ) :
    izosgaTrajMeasure (Ω := Ω) S T =
      Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S := rfl

/-- Finite-horizon iterate sequence $\{\boldsymbol{\theta}_t\}_{t=0}^{T+1}$ of Algorithm 1. -/
noncomputable def izosgaTrajIterate {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (T : ℕ) (xi : Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) :
    ℕ → EuclideanSpace ℝ (Fin S)
  | 0 => theta0
  | t + 1 =>
    if h : t < T + 1 then
      izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t)
        (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t)
        (xi ⟨t, h⟩).1 (xi ⟨t, h⟩).2
    else
      izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t

/-- Base case $\boldsymbol{\theta}_0$ of `izosgaTrajIterate`. -/
@[simp, grind =]
theorem izosgaTrajIterate_zero {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (T : ℕ) (xi : Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) :
    izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi 0 = theta0 := by
  simp [izosgaTrajIterate]

/-- Step formula $\boldsymbol{\theta}_{t+1} = \mathrm{izosgaStep}(\boldsymbol{\theta}_t,
\omega_t, \mathbf{U}_t)$ for $t < T + 1$. -/
theorem izosgaTrajIterate_succ_of_lt {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (T : ℕ) (xi : Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S))
    {t : ℕ} (ht : t < T + 1) :
    izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi (t + 1) =
      izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t)
        (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t)
        (xi ⟨t, ht⟩).1 (xi ⟨t, ht⟩).2 := by
  simp [izosgaTrajIterate, ht]

/-- Feasibility invariance $\boldsymbol{\theta}_t(\xi) \in \Theta$ along every trajectory when
$\Theta$ is closed and convex and $\boldsymbol{\theta}_0 \in \Theta$. -/
theorem izosgaTrajIterate_mem {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    (T : ℕ) (xi : Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) (t : ℕ) :
    izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t ∈ Theta := by
  induction t with
  | zero => exact htheta0
  | succ t ih =>
    by_cases ht : t < T + 1
    · rw [izosgaTrajIterate_succ_of_lt alpha sigmaSq H Theta eta mu Wtilde theta0 T xi ht,
        izosgaStep_def]
      exact Optimization.metricProj_mem ⟨theta0, htheta0⟩ hclosed hconv _
    · simp [izosgaTrajIterate, ht, ih]

/-- Causal invariance of $\boldsymbol{\theta}_t(\xi)$ under updating coordinate $i \ge t$ of
the trajectory $\xi$. -/
theorem izosgaTrajIterate_update_of_le {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta0 : EuclideanSpace ℝ (Fin S))
    (T : ℕ) (xi : Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S))
    (i : Fin (T + 1)) (y : Ω × EuclideanSpace ℝ (Fin S))
    {t : ℕ} (ht : t ≤ i.val) :
    izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
      (Function.update xi i y) t =
    izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t := by
  induction t with
  | zero => simp [izosgaTrajIterate_zero]
  | succ t ih =>
    have ht_lt : t < T + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (ht.trans i.isLt.le)
    have hne : (⟨t, ht_lt⟩ : Fin (T + 1)) ≠ i := by
      intro heq
      have : t = i.val := congr_arg Fin.val heq
      omega
    rw [izosgaTrajIterate_succ_of_lt alpha sigmaSq H Theta eta mu Wtilde theta0 T _ ht_lt,
      izosgaTrajIterate_succ_of_lt alpha sigmaSq H Theta eta mu Wtilde theta0 T _ ht_lt,
      ih (Nat.le_of_succ_le ht), Function.update_of_ne hne]

/-- Joint Borel measurability of the single-iteration `izosgaStep` transition map in
$(\boldsymbol{\theta}, (\omega, \mathbf{U}))$. -/
theorem measurable_izosgaStep_uncurry {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alpha : Fin K → ℝ) {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hH_meas : Measurable (Function.uncurry H))
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    {W : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hW_meas : Measurable (Function.uncurry W)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      izosgaStep alpha sigmaSq H Theta eta mu W q.1 q.2.1 q.2.2) := by
  have hfst : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      q.1) := measurable_fst
  have hsnd1 : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      q.2.1) := measurable_fst.comp measurable_snd
  have hsnd2 : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      q.2.2) := measurable_snd.comp measurable_snd
  have h_eval : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      (q.1, q.2.1)) := hfst.prodMk hsnd1
  have hH0 : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      H q.1 q.2.1) := hH_meas.comp h_eval
  have hH_plus : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      H (q.1 + mu • q.2.2) q.2.1) :=
    hH_meas.comp ((hfst.add (hsnd2.const_smul mu)).prodMk hsnd1)
  have hH_minus : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      H (q.1 - mu • q.2.2) q.2.1) :=
    hH_meas.comp ((hfst.sub (hsnd2.const_smul mu)).prodMk hsnd1)
  have hW0 : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      W q.1 q.2.1) := hW_meas.comp h_eval
  have hdH : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      channelTwoPointDiff H mu q.1 q.2.1 q.2.2) := by
    simp_rw [channelTwoPointDiff_def]
    exact (hH_plus.sub hH_minus).const_smul (1 / (2 * mu))
  have hscalar : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (W q.1 q.2.1) z) (H q.1 q.2.1))
        (channelTwoPointDiff H mu q.1 q.2.1 q.2.2)) :=
    measurable_fderiv_weightedSumrate_apply alpha hσ hW0 hH0 hdH
  have hzo : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      zoSampleGrad alpha sigmaSq H mu q.1 q.2.1 q.2.2 (W q.1 q.2.1)) := by
    simp_rw [zoSampleGrad_def]
    exact hscalar.smul hsnd2
  simp_rw [izosgaStep_def]
  exact (Optimization.continuous_metricProj Theta).measurable.comp
    (hfst.add (hzo.const_smul eta))

/-- Measurability of the $t$-th trajectory iterate $\xi \mapsto \boldsymbol{\theta}_t(\xi)$. -/
theorem measurable_izosgaTrajIterate {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (alpha : Fin K → ℝ) {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hH_meas : Measurable (Function.uncurry H))
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (eta mu : ℝ)
    {Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hW_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (theta0 : EuclideanSpace ℝ (Fin S)) (T : ℕ) (t : ℕ) :
    Measurable (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T · t) := by
  induction t with
  | zero =>
    simp_rw [izosgaTrajIterate_zero]
    exact measurable_const
  | succ t ih =>
    by_cases ht : t < T + 1
    · have hstep_eq :
          (fun xi ↦ izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi (t + 1)) =
            (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
              izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t) q.1 q.2.1 q.2.2) ∘
              (fun xi ↦ (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t,
                xi (⟨t, ht⟩ : Fin (T + 1)))) :=
        funext fun xi ↦
          izosgaTrajIterate_succ_of_lt alpha sigmaSq H Theta eta mu Wtilde theta0 T xi ht
      rw [hstep_eq]
      exact (measurable_izosgaStep_uncurry alpha hσ hH_meas Theta eta mu (hW_meas t)).comp
        (ih.prodMk (measurable_pi_apply (⟨t, ht⟩ : Fin (T + 1))))
    · have hstep_eq :
          (fun xi ↦ izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi (t + 1)) =
            fun xi ↦ izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t := by
        ext xi
        simp [izosgaTrajIterate, ht]
      rw [hstep_eq]
      exact ih

/-- Positive Euclidean diameter bound $D_\Theta > 0$ for any nonempty compact set $\Theta$. -/
theorem exists_compact_diameter_bound {S : ℕ}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (_hne : Theta.Nonempty) (hcomp : IsCompact Theta) :
    ∃ DTheta > 0, ∀ x ∈ Theta, ∀ y ∈ Theta, ‖x - y‖ ≤ DTheta := by
  rcases hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin S)) with ⟨R, hR⟩
  refine ⟨max 1 (2 * R), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by
    rw [← dist_zero_right]
    exact Metric.mem_closedBall.mp (hR hx)
  have hyR : ‖y‖ ≤ R := by
    rw [← dist_zero_right]
    exact Metric.mem_closedBall.mp (hR hy)
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ R + R := add_le_add hxR hyR
    _ = 2 * R := by ring
    _ ≤ max 1 (2 * R) := le_max_right _ _

/-- Uniform lower and upper bounds on the composite Moreau envelope $\phi^{1/(2\rho)}$ when the
second-stage value function is uniformly bounded by $M_F$. -/
theorem moreauObj_bounds_of_secondStageVal_le {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} {P rho MF : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hrho : 0 < rho)
    (_hint : ∀ z ∈ Theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H z omega)))
    (hval_bd : ∀ᵐ omega, ∀ z, |secondStageVal alpha sigmaSq P (H z omega)| ≤ MF) :
    (∀ u : EuclideanSpace ℝ (Fin S), -MF ≤ moreauObj alpha sigmaSq P H Theta (2 * rho) u) ∧
    (∀ theta₀ ∈ Theta, moreauObj alpha sigmaSq P H Theta (2 * rho) theta₀ ≤ MF) := by
  have hf_bd : ∀ z : EuclideanSpace ℝ (Fin S),
      |firstStageObj alpha sigmaSq P H z| ≤ MF := fun z ↦ by
    rw [firstStageObj_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := MF) ?_).trans_eq (by simp)
    filter_upwards [hval_bd] with omega hω
    simpa [Real.norm_eq_abs] using hω z
  refine ⟨fun u ↦ ?_, fun theta₀ htheta₀ ↦ ?_⟩
  · obtain ⟨_, _, _, _, heq_u, _⟩ :=
      existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho u
    set p := TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
      (Real.toNNReal (1 / (2 * rho))) u
    have hfp : firstStageObj alpha sigmaSq P H p ≤ MF := (abs_le.mp (hf_bd p)).2
    have hsq : 0 ≤ rho * ‖u - p‖ ^ 2 := mul_nonneg hrho.le (sq_nonneg _)
    linarith
  · obtain ⟨_, _, _, _, _, hle_u⟩ :=
      existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho theta₀
    have h0 := hle_u theta₀ htheta₀
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at h0
    have hf0 : -MF ≤ firstStageObj alpha sigmaSq P H theta₀ := (abs_le.mp (hf_bd theta₀)).1
    linarith

/-- Borel measurability of the Moreau envelope gradient $\nabla \phi^{1/(2\rho)}$. -/
theorem measurable_gradient_moreauObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hrho : 0 < rho) :
    Measurable (gradient (moreauObj alpha sigmaSq P H Theta (2 * rho))) := by
  let φ := moreauObj alpha sigmaSq P H Theta (2 * rho)
  have hdiff : ∀ u, DifferentiableAt ℝ φ u := fun u ↦
    (hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho u).differentiableAt
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun u ↦ (hdiff u).continuousAt
  let b := EuclideanSpace.basisFun (Fin S) ℝ
  have hdecomp : fderiv ℝ φ = fun u ↦ ∑ i : Fin S,
      (innerSL ℝ (b i)).smulRight (fderiv ℝ φ u (b i)) := by
    ext u x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ← b.repr_apply_apply x]
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hfderiv_meas : Measurable (fderiv ℝ φ) := by
    rw [hdecomp]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    let q : ℕ → EuclideanSpace ℝ (Fin S) → ℝ := fun n u ↦
      ((n + 1 : ℝ)) * (φ (u + ((n + 1 : ℝ)⁻¹) • b i) - φ u)
    have hq_meas : ∀ n : ℕ, Measurable (q n) := fun n ↦
      measurable_const.mul
        ((hφ_cont.comp (continuous_id.add continuous_const)).measurable.sub hφ_cont.measurable)
    have hq_lim : ∀ u, Tendsto (fun n ↦ q n u) atTop (𝓝 (fderiv ℝ φ u (b i))) := fun u ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ φ (u + s • b i)) (fderiv ℝ φ u (b i)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ u + s • b i) (b i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add u
        simpa [Function.comp_def] using
          (hdiff u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      have hsl := hline.tendsto_slope_zero
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div _),
          Filter.Eventually.of_forall fun n ↦ ?_⟩
        exact ne_of_gt (by positivity)
      refine (hsl.comp ht_tend).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, q, slope_def_field, smul_eq_mul]
      have hinv : ((n + 1 : ℝ)⁻¹)⁻¹ = (n + 1 : ℝ) := inv_inv _
      simp [hinv]
    have hdir_meas : Measurable (fun u ↦ fderiv ℝ φ u (b i)) :=
      measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.2 hq_lim)
    let post := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin S)) ℝ (innerSL ℝ (b i))
    exact post.continuous.measurable.comp hdir_meas
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm.continuous.measurable.comp
    hfderiv_meas

private lemma aestronglyMeasurable_fderiv_channel {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hH_meas : ∀ theta, Measurable (H theta))
    (hH_ae : ∀ᵐ omega, ContDiff ℝ 2 (fun t ↦ H t omega))
    (theta : EuclideanSpace ℝ (Fin S)) :
    AEStronglyMeasurable (fun omega ↦ fderiv ℝ (fun t ↦ H t omega) theta) volume := by
  let b := EuclideanSpace.basisFun (Fin S) ℝ
  have hdecomp : (fun omega ↦ fderiv ℝ (fun t ↦ H t omega) theta) =
      fun omega ↦ ∑ i : Fin S,
        (innerSL ℝ (b i)).smulRight (fderiv ℝ (fun t ↦ H t omega) theta (b i)) := by
    ext omega x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ← b.repr_apply_apply x]
    have hx : x = ∑ i : Fin S, b.repr x i • b i := (b.sum_repr x).symm
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul]
  have hterm : ∀ i : Fin S, AEStronglyMeasurable
      (fun omega ↦ (innerSL ℝ (b i)).smulRight (fderiv ℝ (fun t ↦ H t omega) theta (b i)))
      volume := fun i ↦ by
    set v : EuclideanSpace ℝ (Fin S) := b i
    let q : ℕ → Ω → PrecoderSpace M K := fun n omega ↦
      ((n + 1 : ℝ)) • (H (theta + ((n + 1 : ℝ)⁻¹) • v) omega - H theta omega)
    have hq_meas : ∀ n : ℕ, Measurable (q n) := fun n ↦
      ((hH_meas _).sub (hH_meas _)).const_smul ((n + 1 : ℝ))
    have hq_lim : ∀ᵐ omega, Tendsto (fun n ↦ q n omega) atTop
        (𝓝 (fderiv ℝ (fun t ↦ H t omega) theta v)) := by
      filter_upwards [hH_ae] with omega hHc2
      have hdiff : DifferentiableAt ℝ (fun t ↦ H t omega) theta :=
        (hHc2.differentiable (by decide)) theta
      have hline : HasDerivAt (fun s : ℝ ↦ H (theta + s • v) omega)
          (fderiv ℝ (fun t ↦ H t omega) theta v) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ theta + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add theta
        simpa [Function.comp_def] using
          hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      have hsl := hline.tendsto_slope_zero
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div _),
          Filter.Eventually.of_forall fun n ↦ ?_⟩
        exact ne_of_gt (by positivity)
      have hcomp := hsl.comp ht_tend
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, q, slope_def_field]
      have hinv : ((n + 1 : ℝ)⁻¹)⁻¹ = (n + 1 : ℝ) := inv_inv _
      simp [hinv]
    have hae_dir : AEStronglyMeasurable
        (fun omega ↦ fderiv ℝ (fun t ↦ H t omega) theta v) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hq_meas n).aestronglyMeasurable) hq_lim
    let post := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin S))
      (PrecoderSpace M K) (innerSL ℝ (b i))
    exact post.continuous.comp_aestronglyMeasurable hae_dir
  rw [hdecomp]
  have hsum : ∀ s : Finset (Fin S), AEStronglyMeasurable
      (fun omega ↦ ∑ i ∈ s,
        (innerSL ℝ (b i)).smulRight (fderiv ℝ (fun t ↦ H t omega) theta (b i))) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin S) →L[ℝ] PrecoderSpace M K))
          volume)
    | @insert i s hi ihs =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ihs
  exact hsum Finset.univ

private lemma integrable_onePointRhs {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P rho eta mu BH LH GFH LFW DTheta : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hrho : 0 < rho) (heta : 0 < eta) (hmu : 0 < mu) (hLH : 0 < LH) (hGFH : 0 < GFH)
    (hDTheta : ∀ x ∈ Theta, ∀ y ∈ Theta, ‖x - y‖ ≤ DTheta)
    {theta thetaHat : EuclideanSpace ℝ (Fin S)}
    (htheta : theta ∈ Theta) (hhat_mem : thetaHat ∈ Theta)
    (hH_uncurry : Measurable (Function.uncurry H))
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hWtilde_meas : Measurable (Wtilde theta))
    (hF_grad_bd : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H'‖ ≤ GFH ∧
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    (hae : ∀ᵐ omega,
      Wtilde theta omega ∈ feasiblePrecoders M K P ∧
      (∀ t, ‖H t omega‖ ≤ BH) ∧
      LipschitzWith (Real.toNNReal LH) (fun t ↦ H t omega))
    (hint_U2 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ ‖U‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
    (hint_U4 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ ‖U‖ ^ 4)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) :
    Integrable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      2 * rho * eta * ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
        theta - thetaHat⟫ +
      rho * eta ^ 2 * ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2)
      (izosgaStepMeasure S) := by
  have htheta_diff : ‖theta - thetaHat‖ ≤ DTheta := hDTheta theta htheta thetaHat hhat_mem
  have hH_meas : ∀ z, Measurable (H z) := fun z ↦
    hH_uncurry.comp (measurable_const.prodMk measurable_id)
  let env : Ω × EuclideanSpace ℝ (Fin S) → ℝ := fun y ↦
    (2 * rho * eta * GFH * LH * DTheta) * ‖y.2‖ ^ 2 +
    (rho * eta ^ 2 * (GFH * LH) ^ 2) * ‖y.2‖ ^ 4
  have henv_int : Integrable env (izosgaStepMeasure S) := by
    dsimp only [env, izosgaStepMeasure]
    exact ((hint_U2.comp_snd (μ := volume)).const_mul _).add
      ((hint_U4.comp_snd (μ := volume)).const_mul _)
  have hH0 : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦ H theta y.1) :=
    (hH_meas theta).comp measurable_fst
  have hH_plus : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      H (theta + mu • y.2) y.1) :=
    hH_uncurry.comp ((measurable_const.add (measurable_snd.const_smul mu)).prodMk measurable_fst)
  have hH_minus : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      H (theta - mu • y.2) y.1) :=
    hH_uncurry.comp ((measurable_const.sub (measurable_snd.const_smul mu)).prodMk measurable_fst)
  have hdH : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      channelTwoPointDiff H mu theta y.1 y.2) := by
    simp_rw [channelTwoPointDiff_def]
    exact (hH_plus.sub hH_minus).const_smul (1 / (2 * mu))
  have hW0 : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦ Wtilde theta y.1) :=
    hWtilde_meas.comp measurable_fst
  have hscalar : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wtilde theta y.1) z) (H theta y.1))
        (channelTwoPointDiff H mu theta y.1 y.2)) :=
    measurable_fderiv_weightedSumrate_apply alpha hσ hW0 hH0 hdH
  have hzo : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)) := by
    simp_rw [zoSampleGrad_def]
    exact hscalar.smul measurable_snd
  have hinner_meas : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1), theta - thetaHat⟫) := by
    have heq_in : (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
        ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1), theta - thetaHat⟫) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) (theta - thetaHat)) ∘
          fun y ↦ zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1) := by
      ext y
      simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
    rw [heq_in]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
      (theta - thetaHat)).continuous.measurable.comp hzo
  have hrhs_meas : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
      2 * rho * eta * ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
        theta - thetaHat⟫ +
      rho * eta ^ 2 * ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2) :=
    (measurable_const.mul hinner_meas).add (measurable_const.mul (hzo.norm.pow_const 2))
  refine Integrable.mono' henv_int hrhs_meas.aestronglyMeasurable ?_
  dsimp only [izosgaStepMeasure]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with y ⟨hWt_mem, hHbd, hHlip⟩
  have hHtheta_ball : H theta y.1 ∈ Metric.closedBall (0 : PrecoderSpace M K) BH := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hHbd theta
  have hWt_grad_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wtilde theta y.1) z)
      (H theta y.1)‖ ≤ GFH :=
    (hF_grad_bd (Wtilde theta y.1) hWt_mem (Wtilde theta y.1) hWt_mem
      (H theta y.1) hHtheta_ball).1
  have hD := norm_zoSampleGrad_sq_le alpha sigmaSq hLH hGFH hmu hHlip hWt_grad_bd (U := y.2)
  have hinner_bd : |⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
      theta - thetaHat⟫| ≤ (GFH * LH * ‖y.2‖ ^ 2) * DTheta := by
    calc |⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
            theta - thetaHat⟫|
        ≤ ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ *
            ‖theta - thetaHat‖ := abs_real_inner_le_norm _ _
      _ ≤ (GFH * LH * ‖y.2‖ ^ 2) * DTheta :=
          mul_le_mul hD.1 htheta_diff (norm_nonneg _) (by positivity)
  dsimp only [env]
  calc ‖2 * rho * eta * ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
            theta - thetaHat⟫ +
          rho * eta ^ 2 * ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2‖
      ≤ ‖2 * rho * eta * ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
            theta - thetaHat⟫‖ +
          ‖rho * eta ^ 2 *
            ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2‖ :=
        norm_add_le _ _
    _ ≤ (2 * rho * eta) * ((GFH * LH * ‖y.2‖ ^ 2) * DTheta) +
          (rho * eta ^ 2) * ((GFH * LH) ^ 2 * ‖y.2‖ ^ 4) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul (2 * rho * eta) _,
          abs_of_pos (by positivity : 0 < 2 * rho * eta),
          abs_of_nonneg (by positivity : 0 ≤ rho * eta ^ 2 *
            ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2)]
        have hD2 := hD.2
        gcongr
    _ = (2 * rho * eta * GFH * LH * DTheta) * ‖y.2‖ ^ 2 +
          (rho * eta ^ 2 * (GFH * LH) ^ 2) * ‖y.2‖ ^ 4 := by ring

/-- Single-iteration expected Moreau envelope ascent bound over $(\omega, \mathbf{U}) \sim
\mathbb{P}_\Omega \otimes \mathcal{N}(\mathbf{0}, \mathbf{I}_S)$ at a fixed iterate
$\boldsymbol{\theta} \in \Theta$ using on-$\Theta$ weak convexity and a single-point measurable
optimal second-stage precoder selector $\mathbf{W}^*$. -/
theorem one_point_expected_moreauObj_step_le {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P rho eta mu MF BH LH LgradH L1 GFH LFW DTheta : ℝ}
    {C : PrecoderSpace M K → ℝ} {xi CH : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hP : 0 ≤ P) (hrho : 0 < rho) (heta : 0 < eta) (hmu : 0 < mu)
    (hLH : 0 < LH) (hLgradH : 0 < LgradH) (hGFH : 0 < GFH) (hLFW : 0 < LFW)
    (hloj : HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xi)
    (hxi : 1 / 2 ≤ xi)
    (hC_bd : ∀ z ∈ Theta, ∀ᵐ omega, C (H z omega) ≤ CH)
    (hDTheta : ∀ x ∈ Theta, ∀ y ∈ Theta, ‖x - y‖ ≤ DTheta)
    (hint_val : ∀ z ∈ Theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H z omega)))
    (hval_bd : ∀ᵐ omega, ∀ z, |secondStageVal alpha sigmaSq P (H z omega)| ≤ MF)
    (hH_uncurry : Measurable (Function.uncurry H))
    (hH_ae : ∀ᵐ omega,
      ContDiff ℝ 2 (fun theta ↦ H theta omega) ∧
      (∀ theta, ‖H theta omega‖ ≤ BH) ∧
      LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega) ∧
      (∀ theta₁ theta₂,
        ‖fderiv ℝ (fun theta ↦ H theta omega) theta₁ -
          fderiv ℝ (fun theta ↦ H theta omega) theta₂‖ ≤ LgradH * ‖theta₁ - theta₂‖))
    (hF_grad_bd : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H'‖ ≤ GFH ∧
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    (hF_comp_lip : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
        L1 * ‖theta₁ - theta₂‖)
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Wstar : Ω → PrecoderSpace M K}
    {eps : EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    {theta : EuclideanSpace ℝ (Fin S)} (htheta : theta ∈ Theta)
    (hWtilde_meas : Measurable (Wtilde theta))
    (hWstar_meas : Measurable Wstar)
    (hWtilde_mem : ∀ᵐ omega, Wtilde theta omega ∈ feasiblePrecoders M K P)
    (hWstar_arg : ∀ᵐ omega,
      Wstar omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega))
    (heps_bound : ∀ᵐ omega,
      0 ≤ eps theta omega ∧ ‖Wtilde theta omega - Wstar omega‖ ≤ eps theta omega)
    (hint_eps : Integrable (fun omega ↦ eps theta omega))
    (hstep_meas : Measurable (fun q : EuclideanSpace ℝ (Fin S) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
      izosgaStep alpha sigmaSq H Theta eta mu Wtilde q.1 q.2.1 q.2.2)) :
    ∫ y : Ω × EuclideanSpace ℝ (Fin S),
        (moreauObj alpha sigmaSq P H Theta (2 * rho)
            (izosgaStep alpha sigmaSq H Theta eta mu Wtilde theta y.1 y.2) -
          moreauObj alpha sigmaSq P H Theta (2 * rho) theta)
      ∂(izosgaStepMeasure S) ≤
      -(eta / 8) *
          ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) theta‖ ^ 2 +
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * (∫ omega, eps theta omega) +
        2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
        3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
  let μU := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))
  let thetaHat := TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
    (Real.toNNReal (1 / (2 * rho))) theta
  have hne : Theta.Nonempty := ⟨theta, htheta⟩
  have hH_meas : ∀ z, Measurable (H z) := fun z ↦
    hH_uncurry.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_, _, _, hhat_mem, _, _⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho theta
  have htheta_diff : ‖theta - thetaHat‖ ≤ DTheta := hDTheta theta htheta thetaHat hhat_mem
  have hmoreau_cont : Continuous (moreauObj alpha sigmaSq P H Theta (2 * rho)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho u).continuousAt
  obtain ⟨hmoreau_lo, hmoreau_hi⟩ := moreauObj_bounds_of_secondStageVal_le
    hne hclosed hconv hcont hwc hrho hint_val hval_bd
  let stepDiff : Ω × EuclideanSpace ℝ (Fin S) → ℝ := fun y ↦
    moreauObj alpha sigmaSq P H Theta (2 * rho)
      (izosgaStep alpha sigmaSq H Theta eta mu Wtilde theta y.1 y.2) -
    moreauObj alpha sigmaSq P H Theta (2 * rho) theta
  let rhs : Ω × EuclideanSpace ℝ (Fin S) → ℝ := fun y ↦
    2 * rho * eta * ⟪zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1),
      theta - thetaHat⟫ +
    rho * eta ^ 2 * ‖zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1)‖ ^ 2
  have hdet : ∀ y : Ω × EuclideanSpace ℝ (Fin S), stepDiff y ≤ rhs y := fun y ↦ by
    simpa [stepDiff, rhs, izosgaStep_def, thetaHat] using
      moreauObj_step_le hclosed hconv hcont hwc hrho htheta eta
        (zoSampleGrad alpha sigmaSq H mu theta y.1 y.2 (Wtilde theta y.1))
  have hae_omega : ∀ᵐ omega,
      Wtilde theta omega ∈ feasiblePrecoders M K P ∧
      Wstar omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega) ∧
      0 ≤ eps theta omega ∧
      ‖Wtilde theta omega - Wstar omega‖ ≤ eps theta omega ∧
      ContDiff ℝ 2 (fun t ↦ H t omega) ∧
      (∀ t, ‖H t omega‖ ≤ BH) ∧
      LipschitzWith (Real.toNNReal LH) (fun t ↦ H t omega) ∧
      (∀ t₁ t₂, ‖fderiv ℝ (fun t ↦ H t omega) t₁ - fderiv ℝ (fun t ↦ H t omega) t₂‖ ≤
        LgradH * ‖t₁ - t₂‖) := by
    filter_upwards [hWtilde_mem, hWstar_arg, heps_bound, hH_ae] with omega h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
  let gStar : Ω → EuclideanSpace ℝ (Fin S) :=
    fun omega ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar omega) z) (H theta omega)).comp
        (fderiv ℝ (fun t ↦ H t omega) theta))
  let innerBound : Ω → ℝ := fun omega ↦
    2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * eps theta omega +
    2 * rho * eta * ⟪gStar omega, theta - thetaHat⟫ +
    2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
    3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2
  have hint_U2 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ ‖U‖ ^ 2) μU :=
    Optimization.integrable_norm_sq_stdGaussian
  have hint_U4 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ ‖U‖ ^ 4) μU := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S)) 4 μU :=
      ProbabilityTheory.IsGaussian.memLp_id μU 4 (by norm_num)
    simpa using hmem.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hU_step : ∀ᵐ omega, (∫ U, rhs (omega, U) ∂μU) ≤ innerBound omega := by
    filter_upwards [hae_omega] with omega
      ⟨hWt_mem, hWs_arg, _heps0, _heps_le, hHc2, hHbd, hHlip, hHglip⟩
    obtain ⟨hWs_mem, _⟩ := mem_secondStageArgmax_iff.mp hWs_arg
    have hHtheta_ball : H theta omega ∈ Metric.closedBall (0 : PrecoderSpace M K) BH := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hHbd theta
    have hWt_grad_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wtilde theta omega) z)
        (H theta omega)‖ ≤ GFH :=
      (hF_grad_bd (Wtilde theta omega) hWt_mem (Wtilde theta omega) hWt_mem
        (H theta omega) hHtheta_ball).1
    have hWs_grad_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar omega) z)
        (H theta omega)‖ ≤ GFH :=
      (hF_grad_bd (Wstar omega) hWs_mem (Wstar omega) hWs_mem
        (H theta omega) hHtheta_ball).1
    have hgrad_diff : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wtilde theta omega) z)
          (H theta omega) -
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar omega) z)
          (H theta omega)‖ ≤ LFW * ‖Wtilde theta omega - Wstar omega‖ :=
      (hF_grad_bd (Wtilde theta omega) hWt_mem (Wstar omega) hWs_mem
        (H theta omega) hHtheta_ball).2
    let Dtilde : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
      fun U ↦ zoSampleGrad alpha sigmaSq H mu theta omega U (Wtilde theta omega)
    let Dstar : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
      fun U ↦ zoSampleGrad alpha sigmaSq H mu theta omega U (Wstar omega)
    have hDtilde_bd : ∀ U, ‖Dtilde U‖ ≤ GFH * LH * ‖U‖ ^ 2 ∧
        ‖Dtilde U‖ ^ 2 ≤ (GFH * LH) ^ 2 * ‖U‖ ^ 4 :=
      fun U ↦ norm_zoSampleGrad_sq_le alpha sigmaSq hLH hGFH hmu hHlip hWt_grad_bd
    have hDstar_bd : ∀ U, ‖Dstar U‖ ≤ GFH * LH * ‖U‖ ^ 2 :=
      fun U ↦ (norm_zoSampleGrad_sq_le alpha sigmaSq hLH hGFH hmu hHlip hWs_grad_bd).1
    have hDdiff_bd : ∀ U, ‖Dtilde U - Dstar U‖ ≤ LFW * LH * eps theta omega * ‖U‖ ^ 2 := fun U ↦ by
      have h1 := norm_zoSampleGrad_sub_le alpha sigmaSq hLH hLFW hmu hHlip hgrad_diff (U := U)
      calc ‖Dtilde U - Dstar U‖
          ≤ LFW * LH * ‖U‖ ^ 2 * ‖Wtilde theta omega - Wstar omega‖ := h1
        _ ≤ LFW * LH * ‖U‖ ^ 2 * eps theta omega := by gcongr
        _ = LFW * LH * eps theta omega * ‖U‖ ^ 2 := by ring
    have hdiff_c : Continuous (fun U : EuclideanSpace ℝ (Fin S) ↦
        channelTwoPointDiff H mu theta omega U) := by
      have hHc : Continuous (fun t ↦ H t omega) := hHc2.continuous
      simp_rw [channelTwoPointDiff_def]
      exact ((hHc.comp ((continuous_id.const_smul mu).const_add theta)).sub
        (hHc.comp (continuous_const.sub (continuous_id.const_smul mu)))).const_smul
        (1 / (2 * mu))
    have hDtilde_cont : Continuous Dtilde := by
      dsimp only [Dtilde]
      simp_rw [zoSampleGrad_def]
      exact ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wtilde theta omega) z)
        (H theta omega)).continuous.comp hdiff_c).smul continuous_id
    have hDstar_cont : Continuous Dstar := by
      dsimp only [Dstar]
      simp_rw [zoSampleGrad_def]
      exact ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar omega) z)
        (H theta omega)).continuous.comp hdiff_c).smul continuous_id
    have hint_Dtilde : Integrable Dtilde μU :=
      Integrable.mono' (hint_U2.const_mul (GFH * LH)) hDtilde_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun U ↦ by simpa [mul_assoc] using (hDtilde_bd U).1)
    have hint_Dstar : Integrable Dstar μU :=
      Integrable.mono' (hint_U2.const_mul (GFH * LH)) hDstar_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun U ↦ by simpa [mul_assoc] using hDstar_bd U)
    have hint_Dtilde_sq : Integrable (fun U ↦ ‖Dtilde U‖ ^ 2) μU :=
      Integrable.mono' (hint_U4.const_mul ((GFH * LH) ^ 2))
        (hDtilde_cont.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Dtilde U‖), mul_assoc] using
            (hDtilde_bd U).2)
    have hint_inner : Integrable (fun U ↦ ⟪Dtilde U, theta - thetaHat⟫) μU := by
      have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
        (theta - thetaHat)).integrable_comp hint_Dtilde
      simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h1
    have h_int_Dtilde : (∫ U, ⟪Dtilde U, theta - thetaHat⟫ ∂μU) =
        ⟪∫ U, Dtilde U ∂μU, theta - thetaHat⟫ := by
      calc (∫ U, ⟪Dtilde U, theta - thetaHat⟫ ∂μU)
          = ∫ U, ⟪theta - thetaHat, Dtilde U⟫ ∂μU :=
              integral_congr_ae (Filter.Eventually.of_forall fun U ↦ real_inner_comm _ _)
        _ = ⟪theta - thetaHat, ∫ U, Dtilde U ∂μU⟫ := integral_inner hint_Dtilde _
        _ = ⟪∫ U, Dtilde U ∂μU, theta - thetaHat⟫ := real_inner_comm _ _
    rw [show (fun U ↦ rhs (omega, U)) = fun U ↦
        (2 * rho * eta) * ⟪Dtilde U, theta - thetaHat⟫ +
          (rho * eta ^ 2) * ‖Dtilde U‖ ^ 2 from rfl,
      integral_add (hint_inner.const_mul _) (hint_Dtilde_sq.const_mul _),
      integral_const_mul, integral_const_mul, h_int_Dtilde]
    have h1_norm : ‖(∫ U, Dtilde U ∂μU) - (∫ U, Dstar U ∂μU)‖ ≤
        LFW * LH * eps theta omega * (S : ℝ) := by
      rw [← integral_sub hint_Dtilde hint_Dstar]
      calc ‖∫ U, (Dtilde U - Dstar U) ∂μU‖
          ≤ ∫ U, (LFW * LH * eps theta omega) * ‖U‖ ^ 2 ∂μU :=
            norm_integral_le_of_norm_le (hint_U2.const_mul _)
              (Filter.Eventually.of_forall fun U ↦ by simpa [mul_assoc] using hDdiff_bd U)
        _ = (LFW * LH * eps theta omega) * ∫ U, ‖U‖ ^ 2 ∂μU := integral_const_mul _ _
        _ = LFW * LH * eps theta omega * (S : ℝ) := by
            have hsq := Optimization.integral_norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin S))
            rw [finrank_euclideanSpace, Fintype.card_fin] at hsq
            rw [hsq]
    have h2_norm : ‖(∫ U, Dstar U ∂μU) - gStar omega‖ ≤ GFH * LgradH * mu * Real.sqrt S := by
      have hg_eq : frozenChannelGrad alpha sigmaSq H theta omega (Wstar omega) theta =
          gStar omega :=
        frozenChannelGrad_self_eq alpha sigmaSq hLH hLgradH hGFH
          (hHc2.differentiable (by decide)) hHlip hHglip hWs_grad_bd
      rw [← hg_eq]
      simpa [Dstar, zoCompoundGrad_def] using
        norm_zoCompoundGrad_sub_exact_grad_le alpha sigmaSq hLH hLgradH hGFH hmu
          (hHc2.differentiable (by decide)) hHlip hHglip hWs_grad_bd
    have h_inner_split : ⟪∫ U, Dtilde U ∂μU, theta - thetaHat⟫ ≤
        LFW * LH * (S : ℝ) * DTheta * eps theta omega +
        ⟪gStar omega, theta - thetaHat⟫ +
        GFH * LgradH * mu * Real.sqrt S * DTheta := by
      have hid : ∫ U, Dtilde U ∂μU =
          ((∫ U, Dtilde U ∂μU) - (∫ U, Dstar U ∂μU)) +
            ((∫ U, Dstar U ∂μU) - gStar omega) + gStar omega := by abel
      rw [hid, inner_add_left, inner_add_left]
      have hb1 : ⟪(∫ U, Dtilde U ∂μU) - (∫ U, Dstar U ∂μU), theta - thetaHat⟫ ≤
          LFW * LH * (S : ℝ) * DTheta * eps theta omega := by
        calc ⟪(∫ U, Dtilde U ∂μU) - (∫ U, Dstar U ∂μU), theta - thetaHat⟫
            ≤ ‖(∫ U, Dtilde U ∂μU) - (∫ U, Dstar U ∂μU)‖ * ‖theta - thetaHat‖ :=
              real_inner_le_norm _ _
          _ ≤ (LFW * LH * eps theta omega * (S : ℝ)) * DTheta :=
              mul_le_mul h1_norm htheta_diff (norm_nonneg _) (by positivity)
          _ = LFW * LH * (S : ℝ) * DTheta * eps theta omega := by ring
      have hb2 : ⟪(∫ U, Dstar U ∂μU) - gStar omega, theta - thetaHat⟫ ≤
          GFH * LgradH * mu * Real.sqrt S * DTheta := by
        calc ⟪(∫ U, Dstar U ∂μU) - gStar omega, theta - thetaHat⟫
            ≤ ‖(∫ U, Dstar U ∂μU) - gStar omega‖ * ‖theta - thetaHat‖ := real_inner_le_norm _ _
          _ ≤ (GFH * LgradH * mu * Real.sqrt S) * DTheta :=
              mul_le_mul h2_norm htheta_diff (norm_nonneg _) (by positivity)
      linarith
    have h_sq_int : (∫ U, ‖Dtilde U‖ ^ 2 ∂μU) ≤ 3 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
      calc (∫ U, ‖Dtilde U‖ ^ 2 ∂μU)
          ≤ ∫ U, ((GFH * LH) ^ 2) * ‖U‖ ^ 4 ∂μU :=
            integral_mono hint_Dtilde_sq (hint_U4.const_mul _) fun U ↦ (hDtilde_bd U).2
        _ = (GFH * LH) ^ 2 * ∫ U, ‖U‖ ^ 4 ∂μU := integral_const_mul _ _
        _ ≤ (GFH * LH) ^ 2 * (3 * (S : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_norm_pow_four_stdGaussian_le S) (sq_nonneg _)
        _ = 3 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by ring
    dsimp [innerBound]
    nlinarith [mul_pos hrho heta, mul_pos hrho (sq_pos_of_pos heta)]
  -- Integrability and variational bound for `gStar`
  have hgStar_aesm : AEStronglyMeasurable gStar volume := by
    let comb : (PrecoderSpace M K × PrecoderSpace M K) ×
        (EuclideanSpace ℝ (Fin S) →L[ℝ] PrecoderSpace M K) →
        EuclideanSpace ℝ (Fin S) :=
      fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
        ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq q.1.1 z) q.1.2).comp q.2)
    have hcomb_cont : Continuous comb :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm.continuous.comp
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin S)) (PrecoderSpace M K)
          ℝ).continuous₂.comp
          (((continuous_fderiv_weightedSumrate_snd alpha hσ).comp continuous_fst).prodMk
            continuous_snd))
    have h_pair : AEStronglyMeasurable
        (fun omega ↦ ((Wstar omega, H theta omega), fderiv ℝ (fun t ↦ H t omega) theta)) volume :=
      (hWstar_meas.prodMk (hH_meas theta)).aestronglyMeasurable.prodMk
        (aestronglyMeasurable_fderiv_channel hH_meas (hH_ae.mono fun _ h ↦ h.1) theta)
    change AEStronglyMeasurable
      (comb ∘ fun omega ↦ ((Wstar omega, H theta omega), fderiv ℝ (fun t ↦ H t omega) theta))
      volume
    exact hcomb_cont.comp_aestronglyMeasurable h_pair
  have hgStar_int : Integrable gStar volume := by
    refine Integrable.of_bound hgStar_aesm (GFH * LH) ?_
    filter_upwards [hae_omega] with omega ⟨_, hWs_arg, _, _, hHc2, hHbd, hHlip, _⟩
    obtain ⟨hWs_mem, _⟩ := mem_secondStageArgmax_iff.mp hWs_arg
    have hHtheta_ball : H theta omega ∈ Metric.closedBall (0 : PrecoderSpace M K) BH := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hHbd theta
    have h1 := (hF_grad_bd (Wstar omega) hWs_mem (Wstar omega) hWs_mem
      (H theta omega) hHtheta_ball).1
    have h2 := norm_fderiv_le_of_lip hLH (hHc2.differentiable (by decide)) hHlip theta
    dsimp only [gStar]
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hGFH.le)
  have hstar_cond : ∀ᵐ omega,
      Wstar omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega) ∧
        gStar omega = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
          (fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq (Wstar omega) (H y omega)) theta) := by
    filter_upwards [hae_omega] with omega ⟨_, hWs_arg, _, _, hHc2, _, _, _⟩
    refine ⟨hWs_arg, ?_⟩
    have hF_diff : DifferentiableAt ℝ
        (fun z : PrecoderSpace M K ↦ weightedSumrate alpha sigmaSq (Wstar omega) z)
        (H theta omega) :=
      ((contDiff_weightedSumrate M alpha hσ).differentiable (by decide)
        (Wstar omega, H theta omega)).comp (H theta omega)
        ((differentiableAt_const (Wstar omega)).prodMk differentiableAt_id)
    have hH_diff : DifferentiableAt ℝ (fun t ↦ H t omega) theta :=
      (hHc2.differentiable (by decide)) theta
    have hcomp : (fun y ↦ weightedSumrate alpha sigmaSq (Wstar omega) (H y omega)) =
        (fun z : PrecoderSpace M K ↦ weightedSumrate alpha sigmaSq (Wstar omega) z) ∘
          (fun t ↦ H t omega) := rfl
    dsimp only [gStar]
    rw [hcomp, fderiv_comp theta hF_diff hH_diff]
  have h_inner_var : ⟪∫ omega, gStar omega, theta - thetaHat⟫ ≤
      -(rho / 2) * ‖theta - thetaHat‖ ^ 2 := by
    simpa [thetaHat] using
      inner_exact_grad_sub_prox_le hσ hP hrho hclosed hconv hcont hwc hLH hLFW hloj hxi hC_bd
        hint_val (hH_ae.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun W hW W' hW' H' hH' ↦ (hF_grad_bd W hW W' hW' H' hH').2)
        hF_comp_lip hgStar_int htheta hstar_cond
  have h_grad_sq := norm_gradient_moreauObj_sq hne hclosed hconv hcont hwc hrho theta
  change ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) theta‖ ^ 2 =
    4 * rho ^ 2 * ‖theta - thetaHat‖ ^ 2 at h_grad_sq
  have hint_inner_gStar : Integrable (fun omega ↦ ⟪gStar omega, theta - thetaHat⟫) volume := by
    have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
      (theta - thetaHat)).integrable_comp hgStar_int
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h1
  have hint_innerBound : Integrable innerBound volume := by
    have h1 : Integrable (fun omega ↦
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * eps theta omega) volume :=
      hint_eps.const_mul _
    have h2 : Integrable (fun omega ↦ 2 * rho * eta * ⟪gStar omega, theta - thetaHat⟫) volume :=
      hint_inner_gStar.const_mul _
    exact ((h1.add h2).add (integrable_const _)).add (integrable_const _)
  have : IsFiniteMeasure (izosgaStepMeasure (Ω := Ω) S) := by
    refine ⟨?_⟩
    dsimp only [izosgaStepMeasure]
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top volume Set.univ) (measure_lt_top μU Set.univ)
  have hstepDiff_int : Integrable stepDiff (izosgaStepMeasure S) := by
    have hmeas : Measurable stepDiff :=
      (hmoreau_cont.measurable.comp
        (hstep_meas.comp (measurable_const.prodMk measurable_id))).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * MF) ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hmem_step : izosgaStep alpha sigmaSq H Theta eta mu Wtilde theta y.1 y.2 ∈ Theta := by
      rw [izosgaStep_def]
      exact Optimization.metricProj_mem hne hclosed hconv _
    have h1 := hmoreau_lo (izosgaStep alpha sigmaSq H Theta eta mu Wtilde theta y.1 y.2)
    have h2 := hmoreau_hi _ hmem_step
    have h3 := hmoreau_lo theta
    have h4 := hmoreau_hi theta htheta
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [stepDiff]
    constructor <;> linarith
  have hrhs_int : Integrable rhs (izosgaStepMeasure S) :=
    integrable_onePointRhs hσ hrho heta hmu hLH hGFH hDTheta htheta hhat_mem hH_uncurry
      hWtilde_meas hF_grad_bd (hae_omega.mono fun _ h ↦ ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
      hint_U2 hint_U4
  have h_int_innerBound : (∫ omega, innerBound omega) =
      2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * (∫ omega, eps theta omega) +
      2 * rho * eta * ⟪∫ omega, gStar omega, theta - thetaHat⟫ +
      2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
      3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
    have h1 : Integrable (fun omega ↦
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * eps theta omega) volume :=
      hint_eps.const_mul _
    have h2 : Integrable (fun omega ↦ 2 * rho * eta * ⟪gStar omega, theta - thetaHat⟫) volume :=
      hint_inner_gStar.const_mul _
    have h12 : Integrable (fun omega ↦
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * eps theta omega +
          2 * rho * eta * ⟪gStar omega, theta - thetaHat⟫) volume := h1.add h2
    set c₃ : ℝ := 2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
      3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2
    have heq_f : innerBound = fun omega ↦
        (2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * eps theta omega +
          2 * rho * eta * ⟪gStar omega, theta - thetaHat⟫) + c₃ :=
      funext fun omega ↦ by dsimp only [innerBound, c₃]; ring
    have h_inner_eq : (∫ omega, ⟪gStar omega, theta - thetaHat⟫) =
        ⟪∫ omega, gStar omega, theta - thetaHat⟫ := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _),
        integral_inner hgStar_int _, real_inner_comm]
    rw [heq_f, integral_add h12 (integrable_const c₃), integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      h_inner_eq]
    dsimp only [c₃]
    ring
  calc ∫ y : Ω × EuclideanSpace ℝ (Fin S), stepDiff y ∂(izosgaStepMeasure S)
      ≤ ∫ y : Ω × EuclideanSpace ℝ (Fin S), rhs y ∂(izosgaStepMeasure S) :=
        integral_mono hstepDiff_int hrhs_int hdet
    _ = ∫ omega, ∫ U, rhs (omega, U) ∂μU := MeasureTheory.integral_prod rhs hrhs_int
    _ ≤ ∫ omega, innerBound omega :=
        integral_mono_ae hrhs_int.integral_prod_left hint_innerBound hU_step
    _ = 2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * (∫ omega, eps theta omega) +
          2 * rho * eta * ⟪∫ omega, gStar omega, theta - thetaHat⟫ +
          2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
          3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := h_int_innerBound
    _ ≤ -(eta / 8) *
          ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) theta‖ ^ 2 +
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * (∫ omega, eps theta omega) +
        2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
        3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h_inner_var (by positivity : 0 ≤ 2 * rho * eta)
        have hstep_grad : 2 * rho * eta * (-(rho / 2) * ‖theta - thetaHat‖ ^ 2) ≤
            -(eta / 8) * (4 * rho ^ 2 * ‖theta - thetaHat‖ ^ 2) := by
          have hnonneg : 0 ≤ rho ^ 2 * eta * ‖theta - thetaHat‖ ^ 2 := by positivity
          nlinarith
        rw [← h_grad_sq] at hstep_grad
        linarith
end ConvergenceAnalysis
end Papers.arxiv_2509_16776
