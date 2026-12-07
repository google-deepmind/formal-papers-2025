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

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import Papers.arxiv_2509_16776.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Two-Point Zeroth-Order Estimator Moments, Wirtinger Form, and Stein Identity

Fourth-moment bound for standard Gaussian perturbations, Wirtinger real-and-imaginary coordinate
representation of the sample zeroth-order compositional gradient `zoSampleGrad`, precoder
sensitivity and norm-squared envelopes, Stein identity equating `zoCompoundGrad` with the
Gaussian-smoothed frozen-channel gradient, and $\mathcal{O}(\mu \sqrt{S})$ bias bound for
`arXiv:2509.16776v1`.

## Main declarations

- `integral_norm_pow_four_stdGaussian_le`: fourth-moment bound
  $\mathbb{E}_{\mathbf{U} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_S)}[\|\mathbf{U}\|^4] \le
  3 S^2$.
- `norm_channelTwoPointDiff_le`: Lipschitz bound
  $\|\delta \mathbf{H}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U})\| \le L_H \|\mathbf{U}\|$.
- `fderiv_weightedSumrate_channelTwoPointDiff`, `zoSampleGrad_eq_real_imag_inner`: explicit
  real-and-imaginary Wirtinger inner-product decomposition of
  $D_{\mathbf{z}} F(\mathbf{W}, \mathbf{H})(\delta \mathbf{H}_\mu)$ and
  $\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$.
- `norm_zoSampleGrad_sub_le`: pointwise sensitivity of
  $\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$ with respect to
  inexact precoding error $\|\widetilde{\mathbf{W}} - \mathbf{W}^*\|$.
- `norm_zoSampleGrad_sq_le`: pointwise Lipschitz and fourth-moment envelopes for
  $\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$.
- `frozenChannelGrad`, `zoCompoundGrad_eq_gaussianSmoothGrad`,
  `norm_zoCompoundGrad_sub_exact_grad_le`: Stein identity and $\mathcal{O}(\mu \sqrt{S})$ bias
  bound for $\nabla_{\boldsymbol{\theta}}^\mu F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta},
  \omega))$.

## Source correspondence

- `izosga_icassp.tex` (`sec:prob_formulation`,
  `eqn: ZO gradient of the compositional function`,
  `eqn: ZO gradient sample of the compositional function`): Wirtinger real-and-imaginary
  representation `zoSampleGrad_eq_real_imag_inner`.
- `izosga_icassp.tex` (`sec:conv_anal`, `thm: convergence analysis`, lines 286–293): Gaussian
  two-point gradient moment, sensitivity, Stein identity, and smoothing bias bounds.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2509_16776

/-! ### Gaussian Two-Point Zeroth-Order Estimator Moments and Stein Identity -/

section GaussianTwoPointBounds

/-- Fourth-moment bound $\mathbb{E}_{\mathbf{U} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_S)}
[\|\mathbf{U}\|^4] \le 3 S^2$ on $\mathbb{R}^S$. -/
theorem integral_norm_pow_four_stdGaussian_le (S : ℕ) :
    ∫ U : EuclideanSpace ℝ (Fin S), ‖U‖ ^ 4
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) ≤ 3 * (S : ℝ) ^ 2 := by
  let μG : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ ProbabilityTheory.gaussianReal 0 1
  have htoLp : Measurable (WithLp.toLp 2 : (Fin S → ℝ) → EuclideanSpace ℝ (Fin S)) :=
    (MeasurableEquiv.toLp 2 (Fin S → ℝ)).measurable
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    integral_map htoLp.aemeasurable (by fun_prop)]
  have hpoint : ∀ x : Fin S → ℝ,
      ‖WithLp.toLp 2 x‖ ^ 4 ≤ (S : ℝ) * ∑ i : Fin S, (x i) ^ 4 := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin S, (x i) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    calc ‖WithLp.toLp 2 x‖ ^ 4
        = (‖WithLp.toLp 2 x‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin S, (x i) ^ 2) ^ 2 := by rw [hsq]
      _ ≤ ((Finset.univ : Finset (Fin S)).card : ℝ) * ∑ i : Fin S, ((x i) ^ 2) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (S : ℝ) * ∑ i : Fin S, (x i) ^ 4 := by
          simp only [Finset.card_univ, Fintype.card_fin]
          refine congr_arg ((S : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hint_coord : ∀ i : Fin S, Integrable (fun x : Fin S → ℝ ↦ (x i) ^ 4) μG := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin S ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hmem : MemLp (id : ℝ → ℝ) 4 (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.IsGaussian.memLp_id (ProbabilityTheory.gaussianReal 0 1) 4 (by norm_num)
    have h4 : Integrable (fun z : ℝ ↦ z ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
      have hpow4 : (fun z : ℝ ↦ z ^ 4) = fun z : ℝ ↦ |z| ^ 4 := funext fun z ↦ by
        calc z ^ 4 = (z ^ 2) ^ 2 := by ring
          _ = (|z| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |z| ^ 4 := by ring
      rw [hpow4]
      simpa using hmem.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
    exact hmp.integrable_comp_of_integrable h4
  have hint_lhs : Integrable (fun x : Fin S → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 4) μG := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S)) 4
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
      ProbabilityTheory.IsGaussian.memLp_id
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) 4 (by norm_num)
    have h4 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ ‖U‖ ^ 4)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
      simpa using hmem.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian] at h4
    exact (integrable_map_measure (by fun_prop) htoLp.aemeasurable).1 h4
  have hint_sum : ∀ s : Finset (Fin S),
      Integrable (fun x : Fin S → ℝ ↦ ∑ i ∈ s, (x i) ^ 4) μG := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hint_coord a).add ih
  have hint_sum_eq : ∀ s : Finset (Fin S),
      (∫ x : Fin S → ℝ, (∑ i ∈ s, (x i) ^ 4) ∂μG) =
        ∑ i ∈ s, ∫ x : Fin S → ℝ, (x i) ^ 4 ∂μG := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_coord a) (hint_sum s), ih]
  have hmono := integral_mono hint_lhs ((hint_sum Finset.univ).const_mul (S : ℝ)) hpoint
  rw [integral_const_mul, hint_sum_eq Finset.univ] at hmono
  have heval4 : ∀ i : Fin S, ∫ x : Fin S → ℝ, (x i) ^ 4 ∂μG = 3 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin S ↦ ProbabilityTheory.gaussianReal 0 1) i
    have haesm : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 4) (μG.map (Function.eval i)) := by
      rw [hmp.map_eq]
      exact (continuous_pow 4).aestronglyMeasurable
    calc ∫ x : Fin S → ℝ, (x i) ^ 4 ∂μG
        = ∫ z : ℝ, z ^ 4 ∂(μG.map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable haesm).symm
      _ = ∫ z : ℝ, z ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1) := by rw [hmp.map_eq]
      _ = 3 := by
          simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simp only [heval4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmono
  linarith [show (S : ℝ) * ((S : ℝ) * 3) = 3 * (S : ℝ) ^ 2 by ring]

/-- Pointwise norm bound on the two-point finite-difference channel perturbation
$\|\delta \mathbf{H}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U})\| \le L_H \|\mathbf{U}\|$
under $L_H$-Lipschitz continuity of $\mathbf{H}(\cdot, \omega)$. -/
theorem norm_channelTwoPointDiff_le {M K S : ℕ} {Ω : Type*}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH mu : ℝ} (hLH : 0 < LH) (hmu : 0 < mu)
    {omega : Ω}
    (hlip : LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega))
    (theta U : EuclideanSpace ℝ (Fin S)) :
    ‖channelTwoPointDiff H mu theta omega U‖ ≤ LH * ‖U‖ := by
  rw [channelTwoPointDiff_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdist : ‖H (theta + mu • U) omega - H (theta - mu • U) omega‖ ≤
      LH * ‖(theta + mu • U) - (theta - mu • U)‖ := by
    have h0 := hlip.dist_le_mul (theta + mu • U) (theta - mu • U)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLH.le] at h0
    exact h0
  have hdiff : (theta + mu • U) - (theta - mu • U) = (2 * mu) • U := by module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at hdist
  calc (1 / (2 * mu)) * ‖H (theta + mu • U) omega - H (theta - mu • U) omega‖
      ≤ (1 / (2 * mu)) * (LH * (2 * mu * ‖U‖)) := by gcongr
    _ = LH * ‖U‖ := by
        field_simp [ne_of_gt hmu]

private lemma precoderSpace_eq_sum_single_re_im {M K : ℕ} (V : PrecoderSpace M K) :
    V = ∑ p : Fin K × Fin M,
      ((V p).re • EuclideanSpace.single p (1 : ℂ) +
        (V p).im • EuclideanSpace.single p Complex.I) := by
  ext q
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, PiLp.single_apply, Complex.real_smul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (Complex.re_add_im (V q)).symm

/-- Real-and-imaginary Wirtinger inner-product expansion of the channel directional derivative
$D_{\mathbf{z}} F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))
(\delta \mathbf{H}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}))$. -/
theorem fderiv_weightedSumrate_channelTwoPointDiff {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) (W : PrecoderSpace M K) :
    fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
        (channelTwoPointDiff H mu theta omega U) =
      ∑ p : Fin K × Fin M,
        (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
            (EuclideanSpace.single p (1 : ℂ)) *
          (channelTwoPointDiff H mu theta omega U p).re +
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
            (EuclideanSpace.single p Complex.I) *
          (channelTwoPointDiff H mu theta omega U p).im) := by
  set dH := channelTwoPointDiff H mu theta omega U
  set L := fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
  conv_lhs => rw [precoderSpace_eq_sum_single_re_im dH]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (dH p).im]

/-- Explicit real-and-imaginary Wirtinger co-gradient sample estimator form (eq. (3) of
`arXiv:2509.16776v1`) for the zeroth-order compositional sample gradient
$\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$. -/
theorem zoSampleGrad_eq_real_imag_inner {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (mu : ℝ) (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω)
    (U : EuclideanSpace ℝ (Fin S)) (W : PrecoderSpace M K) :
    zoSampleGrad alpha sigmaSq H mu theta omega U W =
      (∑ p : Fin K × Fin M,
        (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
            (EuclideanSpace.single p (1 : ℂ)) *
          (channelTwoPointDiff H mu theta omega U p).re +
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
            (EuclideanSpace.single p Complex.I) *
          (channelTwoPointDiff H mu theta omega U p).im)) • U := by
  rw [zoSampleGrad_def, fderiv_weightedSumrate_channelTwoPointDiff]

/-- Sensitivity of the zeroth-order sample gradient
$\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$ to the precoder argument
$\mathbf{W}$:
$\|\mathbf{D}_\mu(\dots; \mathbf{W}) - \mathbf{D}_\mu(\dots; \mathbf{W}')\| \le
L_{FW} L_H \|\mathbf{U}\|^2 \|\mathbf{W} - \mathbf{W}'\|$. -/
theorem norm_zoSampleGrad_sub_le {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH LFW mu : ℝ} (hLH : 0 < LH) (hLFW : 0 < LFW) (hmu : 0 < mu)
    {omega : Ω}
    (hlip : LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega))
    {theta U : EuclideanSpace ℝ (Fin S)} {W W' : PrecoderSpace M K}
    (hfderiv_lip :
      ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) -
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) (H theta omega)‖ ≤
        LFW * ‖W - W'‖) :
    ‖zoSampleGrad alpha sigmaSq H mu theta omega U W -
        zoSampleGrad alpha sigmaSq H mu theta omega U W'‖ ≤
      LFW * LH * ‖U‖ ^ 2 * ‖W - W'‖ := by
  rw [zoSampleGrad_def, zoSampleGrad_def, ← sub_smul, ← sub_apply,
    norm_smul, Real.norm_eq_abs]
  set dH := channelTwoPointDiff H mu theta omega U
  have h1 : |((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) -
      fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) (H theta omega)) dH)| ≤
      (LFW * ‖W - W'‖) * (LH * ‖U‖) := by
    calc |((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) -
            fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) (H theta omega)) dH)|
        ≤ ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) -
            fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) (H theta omega)‖ * ‖dH‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (LFW * ‖W - W'‖) * (LH * ‖U‖) :=
          mul_le_mul hfderiv_lip (norm_channelTwoPointDiff_le hLH hmu hlip theta U)
            (norm_nonneg _) (mul_nonneg hLFW.le (norm_nonneg _))
  calc |((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) (H theta omega)) dH)| * ‖U‖
      ≤ ((LFW * ‖W - W'‖) * (LH * ‖U‖)) * ‖U‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = LFW * LH * ‖U‖ ^ 2 * ‖W - W'‖ := by ring

/-- Pointwise norm and squared-norm bounds for the zeroth-order sample gradient
$\mathbf{D}_\mu(\boldsymbol{\theta}, \omega, \mathbf{U}; \mathbf{W})$:
$\|\mathbf{D}_\mu\| \le G_{FH} L_H \|\mathbf{U}\|^2$ and
$\|\mathbf{D}_\mu\|^2 \le (G_{FH} L_H)^2 \|\mathbf{U}\|^4$. -/
theorem norm_zoSampleGrad_sq_le {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH GFH mu : ℝ} (hLH : 0 < LH) (hGFH : 0 < GFH) (hmu : 0 < mu)
    {omega : Ω}
    (hlip : LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega))
    {theta U : EuclideanSpace ℝ (Fin S)} {W : PrecoderSpace M K}
    (hfderiv_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ ≤ GFH) :
    ‖zoSampleGrad alpha sigmaSq H mu theta omega U W‖ ≤ GFH * LH * ‖U‖ ^ 2 ∧
    ‖zoSampleGrad alpha sigmaSq H mu theta omega U W‖ ^ 2 ≤ (GFH * LH) ^ 2 * ‖U‖ ^ 4 := by
  rw [zoSampleGrad_def, norm_smul, Real.norm_eq_abs]
  set dH := channelTwoPointDiff H mu theta omega U
  have h1 : |fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) dH| ≤
      GFH * (LH * ‖U‖) := by
    calc |fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) dH|
        ≤ ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ * ‖dH‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ GFH * (LH * ‖U‖) :=
          mul_le_mul hfderiv_bd (norm_channelTwoPointDiff_le hLH hmu hlip theta U)
            (norm_nonneg _) hGFH.le
  have hnorm : |fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) dH| * ‖U‖ ≤
      GFH * LH * ‖U‖ ^ 2 := by
    calc |fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) dH| * ‖U‖
        ≤ (GFH * (LH * ‖U‖)) * ‖U‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = GFH * LH * ‖U‖ ^ 2 := by ring
  refine ⟨hnorm, ?_⟩
  calc (|fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega) dH| * ‖U‖) ^ 2
      ≤ (GFH * LH * ‖U‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
    _ = (GFH * LH) ^ 2 * ‖U‖ ^ 4 := by ring

/-- Exact Riesz gradient $\nabla_{\boldsymbol{\theta}} F(\mathbf{W}, \mathbf{H}(\cdot, \omega))(u)$
with the channel sensitivity functional frozen at $\boldsymbol{\theta}_0$. -/
noncomputable def frozenChannelGrad {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (theta₀ : EuclideanSpace ℝ (Fin S)) (omega : Ω) (W : PrecoderSpace M K)
    (u : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℝ (Fin S) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
    ((fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta₀ omega)).comp
      (fderiv ℝ (fun t ↦ H t omega) u))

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

private lemma integral_add_smul_stdGaussian_eq_stein {S : ℕ} {h : EuclideanSpace ℝ (Fin S) → ℝ}
    {g : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S)} {B₀ mu : ℝ}
    (hmu : 0 < mu)
    (hh : ∀ u : EuclideanSpace ℝ (Fin S), HasFDerivAt h (innerSL ℝ (g u)) u)
    (hg : ∀ u : EuclideanSpace ℝ (Fin S), ‖g u‖ ≤ B₀)
    (theta : EuclideanSpace ℝ (Fin S)) :
    (∫ U : EuclideanSpace ℝ (Fin S), (mu⁻¹ * h (theta + mu • U)) • U
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) =
      Optimization.gaussianSmoothGrad mu g theta := by
  let e : EuclideanSpace ℝ (Fin S) ≃ₜ EuclideanSpace ℝ (Fin S) :=
    (Homeomorph.smul (Units.mk0 mu (ne_of_gt hmu))).trans (Homeomorph.addLeft theta)
  have he_apply : ∀ U : EuclideanSpace ℝ (Fin S), e U = theta + mu • U := fun _ ↦ rfl
  have he_symm : ∀ w : EuclideanSpace ℝ (Fin S), e.symm w = mu⁻¹ • (w - theta) := fun w ↦ by
    rw [e.symm_apply_eq, he_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hmu), one_smul,
      add_sub_cancel]
  have hmap := Optimization.map_add_smul_stdGaussian_eq_withDensity (ι := Fin S) hmu theta
  let dens : EuclideanSpace ℝ (Fin S) → ℝ := fun w ↦
    (Real.sqrt (2 * Real.pi) * mu) ^ (-(Fintype.card (Fin S) : ℝ)) *
      Real.exp (-‖w - theta‖ ^ 2 / (2 * mu ^ 2))
  have hdens_nn : ∀ w, 0 ≤ dens w := fun w ↦ by
    dsimp [dens]
    positivity
  have hφ : ∀ U : EuclideanSpace ℝ (Fin S),
      (mu⁻¹ * h (theta + mu • U)) • U =
        (mu⁻¹ * h (e U)) • e.symm (e U) := fun U ↦ by
    rw [e.symm_apply_apply, he_apply]
  simp_rw [hφ]
  rw [← e.measurableEmbedding.integral_map (g := fun w ↦ (mu⁻¹ * h w) • e.symm w),
    show (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))).map e =
      volume.withDensity (fun w ↦ ENNReal.ofReal (dens w)) from hmap,
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hdens_nn _), he_symm]
  rw [Optimization.gaussianSmoothGrad_eq_stein_integral hmu hh hg theta, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hpow : (Real.sqrt (2 * Real.pi) * mu) ^ (-(Fintype.card (Fin S) : ℝ)) =
      (Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card (Fin S) : ℝ)) *
        mu ^ (-(Fintype.card (Fin S) : ℝ)) :=
    Real.mul_rpow (by positivity) hmu.le
  have hmu_pow : mu ^ (-((Fintype.card (Fin S) : ℝ) + 2)) =
      mu ^ (-(Fintype.card (Fin S) : ℝ)) * mu⁻¹ * mu⁻¹ := by
    rw [show -((Fintype.card (Fin S) : ℝ) + 2) =
        -(Fintype.card (Fin S) : ℝ) + (-1) + (-1) by ring,
      Real.rpow_add hmu, Real.rpow_add hmu, Real.rpow_neg_one]
  dsimp [dens]
  rw [hpow, hmu_pow]
  simp only [smul_smul]
  refine congr_arg (fun c : ℝ ↦ c • (w - theta)) ?_
  ring

/-- Stein identity equating the expected compound zeroth-order gradient
`zoCompoundGrad alpha sigmaSq H mu theta omega W` with the Gaussian-smoothed frozen-channel
gradient `Optimization.gaussianSmoothGrad mu (frozenChannelGrad alpha sigmaSq H theta omega W)
theta`. -/
theorem zoCompoundGrad_eq_gaussianSmoothGrad {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH GFH mu : ℝ} (hLH : 0 < LH) (hGFH : 0 < GFH) (hmu : 0 < mu)
    {omega : Ω}
    (hH_diff : Differentiable ℝ (fun t ↦ H t omega))
    (hH_lip : LipschitzWith (Real.toNNReal LH) (fun t ↦ H t omega))
    {theta : EuclideanSpace ℝ (Fin S)} {W : PrecoderSpace M K}
    (hfderiv_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ ≤ GFH) :
    zoCompoundGrad alpha sigmaSq H mu theta omega W =
      Optimization.gaussianSmoothGrad mu
        (frozenChannelGrad alpha sigmaSq H theta omega W) theta := by
  let L := fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)
  let h : EuclideanSpace ℝ (Fin S) → ℝ := fun u ↦ L (H u omega)
  let g := frozenChannelGrad alpha sigmaSq H theta omega W
  have hh : ∀ u, HasFDerivAt h (innerSL ℝ (g u)) u := fun u ↦ by
    have hcomp : HasFDerivAt h (L.comp (fderiv ℝ (fun t ↦ H t omega) u)) u :=
      L.hasFDerivAt.comp u (hH_diff u).hasFDerivAt
    convert hcomp using 1
    ext v
    simp [g, L, frozenChannelGrad, innerSL_apply_apply]
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun u ↦ (hh u).continuousAt
  have hg_bd : ∀ u, ‖g u‖ ≤ GFH * LH := fun u ↦ by
    dsimp [g, frozenChannelGrad]
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hfderiv_bd (norm_fderiv_le_of_lip hLH hH_diff hH_lip u)
        (norm_nonneg _) hGFH.le)
  have hplus := integral_add_smul_stdGaussian_eq_stein hmu hh hg_bd theta
  let negIso : EuclideanSpace ℝ (Fin S) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin S) :=
    LinearIsometryEquiv.neg ℝ
  have hneg_map : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))).map negIso =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) :=
    ProbabilityTheory.stdGaussian_map negIso
  let fplus : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
    fun U ↦ (mu⁻¹ * h (theta + mu • U)) • U
  let fminus : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
    fun U ↦ (-(mu⁻¹ * h (theta - mu • U))) • U
  have hfplus_cont : Continuous fplus := by
    dsimp [fplus]
    exact (continuous_const.mul
      (hh_cont.comp ((continuous_id.const_smul mu).const_add theta))).smul continuous_id
  have hfminus_eq : fminus = fplus ∘ negIso := by
    ext U
    have hsub : theta + mu • negIso U = theta - mu • U := by
      simp [negIso, sub_eq_add_neg]
    dsimp [fminus, fplus, Function.comp_apply]
    rw [hsub]
    simp [negIso]
  have hminus :
      (∫ U : EuclideanSpace ℝ (Fin S), fminus U
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) =
        Optimization.gaussianSmoothGrad mu g theta := by
    rw [hfminus_eq]
    simp_rw [Function.comp_apply]
    rw [← integral_map negIso.continuous.measurable.aemeasurable hfplus_cont.aestronglyMeasurable,
      hneg_map]
    exact hplus
  have hint_plus : Integrable fplus
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
    have hint1 : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦
        (mu⁻¹ * |h theta|) * ‖U‖ + (GFH * LH) * ‖U‖ ^ 2)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
      (Optimization.integrable_norm_stdGaussian.const_mul _).add
        (Optimization.integrable_norm_sq_stdGaussian.const_mul _)
    refine Integrable.mono' hint1 hfplus_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U ↦ ?_)
    have h0 := hH_lip.dist_le_mul (theta + mu • U) theta
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLH.le, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hmu.le] at h0
    have hlip1 : |h (theta + mu • U) - h theta| ≤ GFH * LH * mu * ‖U‖ := by
      calc |h (theta + mu • U) - h theta|
          = |L (H (theta + mu • U) omega - H theta omega)| := by simp [h, map_sub]
        _ ≤ ‖L‖ * ‖H (theta + mu • U) omega - H theta omega‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ GFH * (LH * (mu * ‖U‖)) := mul_le_mul hfderiv_bd h0 (norm_nonneg _) hGFH.le
        _ = GFH * LH * mu * ‖U‖ := by ring
    have hU_bound : |h (theta + mu • U)| ≤ |h theta| + GFH * LH * mu * ‖U‖ := by
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hlip1]
    dsimp [fplus]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hmu)]
    calc mu⁻¹ * |h (theta + mu • U)| * ‖U‖
        ≤ mu⁻¹ * (|h theta| + GFH * LH * mu * ‖U‖) * ‖U‖ := by gcongr
      _ = (mu⁻¹ * |h theta|) * ‖U‖ + (GFH * LH) * ‖U‖ ^ 2 := by
          field_simp [ne_of_gt hmu]
  have hint_minus : Integrable fminus
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
    rw [hfminus_eq]
    have h1 : Integrable fplus
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))).map negIso) := by
      rwa [hneg_map]
    exact (integrable_map_measure hfplus_cont.aestronglyMeasurable
      negIso.continuous.measurable.aemeasurable).1 h1
  have hdecomp : (fun U ↦ zoSampleGrad alpha sigmaSq H mu theta omega U W) =
      fun U ↦ ((1 / 2 : ℝ) • fplus U) + ((1 / 2 : ℝ) • fminus U) := by
    refine funext fun U ↦ ?_
    simp only [zoSampleGrad_def, channelTwoPointDiff_def, fplus, fminus, h, L, map_smul,
      map_sub, smul_eq_mul, smul_smul]
    rw [← add_smul]
    refine congr_arg (fun c : ℝ ↦ c • U) ?_
    field_simp [ne_of_gt hmu]
    ring
  have hint_p2 : Integrable (fun U ↦ (1 / 2 : ℝ) • fplus U)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    hint_plus.smul (1 / 2 : ℝ)
  have hint_m2 : Integrable (fun U ↦ (1 / 2 : ℝ) • fminus U)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    hint_minus.smul (1 / 2 : ℝ)
  rw [zoCompoundGrad_def, hdecomp, integral_add hint_p2 hint_m2,
    integral_smul, integral_smul, hplus, hminus, ← add_smul]
  norm_num
  dsimp only [g]

/-- Gaussian smoothing bias bound:
$\|\nabla_{\boldsymbol{\theta}}^\mu F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega)) -
\nabla_{\boldsymbol{\theta}} F(\mathbf{W}, \mathbf{H}(\cdot, \omega))(\boldsymbol{\theta})\| \le
G_{FH} L_{\nabla H} \mu \sqrt{S}$. -/
theorem norm_zoCompoundGrad_sub_exact_grad_le {M K S : ℕ} {Ω : Type*}
    (alpha sigmaSq : Fin K → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {LH LgradH GFH mu : ℝ} (hLH : 0 < LH) (hLgradH : 0 < LgradH) (hGFH : 0 < GFH) (hmu : 0 < mu)
    {omega : Ω}
    (hH_diff : Differentiable ℝ (fun t ↦ H t omega))
    (hH_lip : LipschitzWith (Real.toNNReal LH) (fun t ↦ H t omega))
    (hH_grad_lip : ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun t ↦ H t omega) theta₁ - fderiv ℝ (fun t ↦ H t omega) theta₂‖ ≤
        LgradH * ‖theta₁ - theta₂‖)
    {theta : EuclideanSpace ℝ (Fin S)} {W : PrecoderSpace M K}
    (hfderiv_bd : ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ ≤ GFH) :
    ‖zoCompoundGrad alpha sigmaSq H mu theta omega W -
        frozenChannelGrad alpha sigmaSq H theta omega W theta‖ ≤
      GFH * LgradH * mu * Real.sqrt S := by
  let g := frozenChannelGrad alpha sigmaSq H theta omega W
  have hg_lip : ∀ u₁ u₂, ‖g u₁ - g u₂‖ ≤ (GFH * LgradH) * ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
    dsimp [g, frozenChannelGrad]
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← ContinuousLinearMap.comp_sub]
    calc ‖(fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)).comp
            (fderiv ℝ (fun t ↦ H t omega) u₁ - fderiv ℝ (fun t ↦ H t omega) u₂)‖
        ≤ ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) (H theta omega)‖ *
            ‖fderiv ℝ (fun t ↦ H t omega) u₁ - fderiv ℝ (fun t ↦ H t omega) u₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ GFH * (LgradH * ‖u₁ - u₂‖) :=
          mul_le_mul hfderiv_bd (hH_grad_lip u₁ u₂) (norm_nonneg _) hGFH.le
      _ = (GFH * LgradH) * ‖u₁ - u₂‖ := by ring
  have hint_g : Integrable (fun U : EuclideanSpace ℝ (Fin S) ↦ g (theta + mu • U))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    Optimization.integrable_comp_add_smul_stdGaussian_of_lipschitz hg_lip mu theta
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin S) ↦ g theta)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    integrable_const _
  rw [zoCompoundGrad_eq_gaussianSmoothGrad alpha sigmaSq hLH hGFH hmu hH_diff hH_lip hfderiv_bd,
    Optimization.gaussianSmoothGrad_def]
  change ‖(∫ U : EuclideanSpace ℝ (Fin S), g (theta + mu • U)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) - g theta‖ ≤
    GFH * LgradH * mu * Real.sqrt S
  rw [show g theta = ∫ _U : EuclideanSpace ℝ (Fin S), g theta
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) by simp,
    ← integral_sub hint_g hint_const]
  calc ‖∫ U : EuclideanSpace ℝ (Fin S), (g (theta + mu • U) - g theta)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))‖
      ≤ ∫ U : EuclideanSpace ℝ (Fin S), (GFH * LgradH * mu) * ‖U‖
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
        refine norm_integral_le_of_norm_le
          (Optimization.integrable_norm_stdGaussian.const_mul _)
          (Filter.Eventually.of_forall fun U ↦ ?_)
        have h1 := hg_lip (theta + mu • U) theta
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hmu.le] at h1
        linarith [show (GFH * LgradH) * (mu * ‖U‖) = (GFH * LgradH * mu) * ‖U‖ by ring]
    _ = (GFH * LgradH * mu) * ∫ U : EuclideanSpace ℝ (Fin S), ‖U‖
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) :=
        integral_const_mul _ _
    _ ≤ (GFH * LgradH * mu) * Real.sqrt S := by
        have hsqrt := Optimization.integral_norm_stdGaussian_le_sqrt_finrank
          (E := EuclideanSpace ℝ (Fin S))
        rw [finrank_euclideanSpace, Fintype.card_fin] at hsqrt
        exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

end GaussianTwoPointBounds

end Papers.arxiv_2509_16776
