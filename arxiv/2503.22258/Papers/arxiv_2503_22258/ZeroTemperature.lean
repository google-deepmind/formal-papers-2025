/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22258.MoreauRegularity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Zero-Temperature Limit and Relation to Diffusion Models (`arXiv:2503.22258v3`, §4.3)

Formalizes Section 4.3 of Habring, Falk, Zach, and Pock (*Diffusion at Absolute Zero: Langevin
Sampling using Successive Moreau Envelopes*, `arXiv:2503.22258v3`), connecting the
Boltzmann-annealed diffusion potential $G_T^t$ (`diffusionPotential`) to the Moreau envelope $M_G^t$
(`moreauEnv`) in the zero-temperature limit $T \to 0^+$.

## Main declarations

* `Papers.«arxiv-2503.22258».integral_exp_neg_sub_norm_sq_div`,
  `Papers.«arxiv-2503.22258».integrable_diffusionKernel`,
  `Papers.«arxiv-2503.22258».integral_diffusionKernel_pos`,
  `Papers.«arxiv-2503.22258».continuous_diffusionPotential`: Gaussian kernel normalization,
  integrability, positivity, and spatial continuity of $G_T^t$.
* `Papers.«arxiv-2503.22258».tendsto_diffusionPotential`,
  `Papers.«arxiv-2503.22258».tendstoUniformlyOn_diffusionPotential`: pointwise and
  compact-uniform convergence $G_T^t \to M_G^t$ as $T \to 0^+$ (`prop:diffusion_potential`).
* `Papers.«arxiv-2503.22258».integrable_exp_neg_diffusionPotential`,
  `Papers.«arxiv-2503.22258».isProbabilityMeasure_diffusionGibbsMeasure`,
  `Papers.«arxiv-2503.22258».tendsto_tvDist_diffusionGibbsMeasure`: Gibbs measure integrability,
  probability normalization, and total-variation convergence $\pi_T^t \to \pi^t$ as $T \to 0^+$
  (`prop:zero_temp_TV`).
* `Papers.«arxiv-2503.22258».hasGradientAt_diffusionPotential`,
  `Papers.«arxiv-2503.22258».tendsto_gradient_diffusionPotential`,
  `Papers.«arxiv-2503.22258».tendstoUniformlyOn_gradient_diffusionPotential`: Tweedie gradient
  formula and pointwise / compact-uniform convergence $\nabla G_T^t \to \nabla M_G^t$ under the
  repaired weak-convexity time-step hypothesis $0 < t < 1 / \rho_G$ (`prop:diffusion_gradient`).

## Source correspondence

* `main.tex:957-1072` (Eq. (4.24), Proposition 4.24)
* `main.tex:1074-1129` (Proposition 4.25)
* `main.tex:1132-1178` (Proposition 4.26)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Gaussian Kernel, Integrability, and Continuity of `diffusionPotential` -/

section GaussianKernel

private lemma exp_neg_norm_sq_div_toLp {d : ℕ} (a : ℝ) (v : Fin d → ℝ) :
    Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / a) = ∏ i : Fin d, Real.exp (-a⁻¹ * (v i) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : (-∑ i : Fin d, ‖(WithLp.toLp 2 v) i‖ ^ 2) / a =
      ∑ i : Fin d, (-a⁻¹ * (v i) ^ 2) := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    change -((v i) ^ 2 / a) = -a⁻¹ * (v i) ^ 2
    ring
  rw [hsum, Real.exp_sum]

private lemma integrable_exp_neg_sub_norm_sq_div {d : ℕ} {t T : ℝ} (ht : 0 < t) (hT : 0 < T)
    (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * T * t))) volume := by
  have hb : 0 < (2 * T * t)⁻¹ := by positivity
  have hpi : Integrable (fun v : Fin d → ℝ ↦
      ∏ i : Fin d, Real.exp (-(2 * T * t)⁻¹ * (v i) ^ 2)) volume :=
    Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq hb)
  have heuc : Integrable (fun z : Euc(d) ↦ Real.exp (-‖z‖ ^ 2 / (2 * T * t))) volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine hpi.congr (.of_forall fun v ↦ ?_)
    exact (exp_neg_norm_sq_div_toLp (2 * T * t) v).symm
  rw [← (volume.measurePreserving_sub_left x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding] at heuc
  exact heuc

/-- Exact multivariate Gaussian kernel integral on `Euc(d)` (including `d = 0`):
$\int_{\mathbb{R}^d} \exp(-\|x - y\|^2 / (2 T t))\,\mathrm{d}y = (2 \pi T t)^{d/2}$. -/
theorem integral_exp_neg_sub_norm_sq_div {d : ℕ} {t T : ℝ} (ht : 0 < t) (hT : 0 < T)
    (x : Euc(d)) :
    ∫ y : Euc(d), Real.exp (-‖x - y‖ ^ 2 / (2 * T * t)) =
      (2 * Real.pi * T * t) ^ ((d : ℝ) / 2) := by
  calc ∫ y : Euc(d), Real.exp (-‖x - y‖ ^ 2 / (2 * T * t))
      = ∫ z : Euc(d), Real.exp (-‖z‖ ^ 2 / (2 * T * t)) :=
        integral_sub_left_eq_self (fun z : Euc(d) ↦ Real.exp (-‖z‖ ^ 2 / (2 * T * t))) volume x
    _ = ∫ v : Fin d → ℝ, Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * T * t)) :=
        ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
          (fun z : Euc(d) ↦ Real.exp (-‖z‖ ^ 2 / (2 * T * t)))).symm
    _ = ∫ v : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(2 * T * t)⁻¹ * (v i) ^ 2) :=
        integral_congr_ae (.of_forall fun v ↦ exp_neg_norm_sq_div_toLp (2 * T * t) v)
    _ = (∫ r : ℝ, Real.exp (-(2 * T * t)⁻¹ * r ^ 2)) ^ Fintype.card (Fin d) :=
        integral_fintype_prod_volume_eq_pow (fun r : ℝ ↦ Real.exp (-(2 * T * t)⁻¹ * r ^ 2))
    _ = (√(Real.pi / (2 * T * t)⁻¹)) ^ d := by rw [integral_gaussian, Fintype.card_fin]
    _ = (2 * Real.pi * T * t) ^ ((d : ℝ) / 2) := by
        have hpi_eq : Real.pi / (2 * T * t)⁻¹ = 2 * Real.pi * T * t := by rw [div_inv_eq_mul]; ring
        have hnonneg : 0 ≤ 2 * Real.pi * T * t := by positivity
        rw [hpi_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hnonneg]
        congr 1; ring

/-- Integrability of the Boltzmann-annealed diffusion kernel
$y \mapsto \exp(-G(y)/T - \|x - y\|^2/(2 T t))$ when $G$ is continuous and nonnegative. -/
theorem integrable_diffusionKernel {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ} (hG_cont : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : Euc(d) ↦ Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))) volume :=
    (Real.continuous_exp.comp
      ((hG_cont.neg.div_const T).sub (((continuous_const.sub continuous_id).norm.pow 2).div_const
        (2 * T * t)))).aestronglyMeasurable
  refine (integrable_exp_neg_sub_norm_sq_div ht hT x).mono' hmeas (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ?_
  have hGy : -G y / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hG0 y)) hT.le
  rw [show -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) = -G y / T + -‖x - y‖ ^ 2 / (2 * T * t) by ring]
  linarith

/-- Strict positivity of the normalizing integral for `diffusionPotential`. -/
theorem integral_diffusionKernel_pos {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ} (hG_cont : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d)) :
    0 < ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) := by
  refine ProbabilityTheory.integral_pos_of_continuous_pos ?_ (fun _ ↦ Real.exp_pos _)
    (integrable_diffusionKernel hG_cont hG0 ht hT x)
  exact Real.continuous_exp.comp
    ((hG_cont.neg.div_const T).sub (((continuous_const.sub continuous_id).norm.pow 2).div_const
      (2 * T * t)))

private lemma half_norm_sq_sub_one_le {d : ℕ} {x₀ x : Euc(d)} (hx : x ∈ Metric.closedBall x₀ 1)
    (y : Euc(d)) : ‖x₀ - y‖ ^ 2 / 2 - 1 ≤ ‖x - y‖ ^ 2 := by
  have hx_norm : ‖x₀ - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hx
  have htri : ‖x₀ - y‖ ≤ 1 + ‖x - y‖ := by
    calc ‖x₀ - y‖ = ‖(x₀ - x) + (x - y)‖ := by abel_nf
      _ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ 1 + ‖x - y‖ := add_le_add hx_norm le_rfl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (1 - ‖x - y‖)]

/-- Spatial continuity of `diffusionPotential G t T` for continuous nonnegative $G$ and
$t, T > 0$. -/
theorem continuous_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ} (hG_cont : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) :
    Continuous (diffusionPotential G t T) := by
  rw [show diffusionPotential G t T = fun x ↦
      -T * Real.log (((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
        ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))) from
      funext fun x ↦ diffusionPotential_def G t T x]
  refine continuous_const.mul (Continuous.log (continuous_const.mul ?_) fun x ↦ ?_)
  · refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    let bound : Euc(d) → ℝ := fun y ↦
      Real.exp (1 / (2 * T * t)) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * T * t))
    have hbound_int : Integrable bound volume := by
      simpa [bound, show 4 * T * t = 2 * T * (2 * t) by ring] using
        (integrable_exp_neg_sub_norm_sq_div (by positivity : 0 < 2 * t) hT x₀).const_mul
          (Real.exp (1 / (2 * T * t)))
    refine continuousAt_of_dominated (.of_forall fun x ↦ ?_) ?_ hbound_int (.of_forall fun y ↦ ?_)
    · exact (integrable_diffusionKernel hG_cont hG0 ht hT x).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
      refine .of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsq := half_norm_sq_sub_one_le hx y
      have hden : 0 < 2 * T * t := by positivity
      have h1 : -G y / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hG0 y)) hT.le
      have h2 : (‖x₀ - y‖ ^ 2 / 2 - 1) / (2 * T * t) ≤ ‖x - y‖ ^ 2 / (2 * T * t) :=
        div_le_div_of_nonneg_right hsq hden.le
      have hle : -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) ≤
          1 / (2 * T * t) + -‖x₀ - y‖ ^ 2 / (4 * T * t) := by
        rw [show (‖x₀ - y‖ ^ 2 / 2 - 1) / (2 * T * t) =
            ‖x₀ - y‖ ^ 2 / (4 * T * t) - 1 / (2 * T * t) by ring] at h2
        rw [show -‖x₀ - y‖ ^ 2 / (4 * T * t) = -(‖x₀ - y‖ ^ 2 / (4 * T * t)) by ring]
        linarith
      exact (Real.exp_le_exp.2 hle).trans_eq (Real.exp_add _ _)
    · fun_prop
  · refine mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne') ?_
    exact (integral_diffusionKernel_pos hG_cont hG0 ht hT x).ne'

end GaussianKernel

/-! ### 2. Pointwise and Uniform Convergence (`prop:diffusion_potential`) -/

section PotentialConvergence

private lemma diffusionPotential_ge_lower {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (x : Euc(d)) :
    (1 - T) * moreauEnv G t x + (d : ℝ) / 2 * T * Real.log T ≤ diffusionPotential G t T x := by
  let m : ℝ := moreauEnv G t x
  have h1T : 0 ≤ T⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hT0).2 hT1)
  have hint_ker := integrable_diffusionKernel hG_cont hG0 ht hT0 x
  have hint_gauss : Integrable (fun y : Euc(d) ↦
      Real.exp ((T⁻¹ - 1) * (-m)) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))) volume := by
    simpa only [mul_one] using
      (integrable_exp_neg_sub_norm_sq_div ht one_pos x).const_mul (Real.exp ((T⁻¹ - 1) * (-m)))
  have hmono : ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) ≤
      Real.exp ((T⁻¹ - 1) * (-m)) * ∫ y : Euc(d), Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := by
    rw [← integral_const_mul]
    refine integral_mono hint_ker hint_gauss fun y ↦ ?_
    have hm_le : m ≤ G y + ‖x - y‖ ^ 2 / (2 * t) := moreauEnv_le_add_div hG0 ht x y
    have hsplit : -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) =
        (T⁻¹ - 1) * (-(G y + ‖x - y‖ ^ 2 / (2 * t))) + (-(G y + ‖x - y‖ ^ 2 / (2 * t))) := by
      field_simp; ring
    have hmul : (T⁻¹ - 1) * (-(G y + ‖x - y‖ ^ 2 / (2 * t))) ≤ (T⁻¹ - 1) * (-m) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hm_le) h1T
    have hbd : -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) ≤
        (T⁻¹ - 1) * (-m) + (-‖x - y‖ ^ 2 / (2 * t)) := by
      rw [show -‖x - y‖ ^ 2 / (2 * t) = -(‖x - y‖ ^ 2 / (2 * t)) by ring]
      linarith [hG0 y]
    exact (Real.exp_le_exp.2 hbd).trans_eq (Real.exp_add _ _)
  have hgauss_eq : ∫ y : Euc(d), Real.exp (-‖x - y‖ ^ 2 / (2 * t)) =
      (2 * Real.pi * t) ^ ((d : ℝ) / 2) := by
    simpa only [mul_one] using integral_exp_neg_sub_norm_sq_div ht one_pos x
  have hsplit_pow : (2 * Real.pi * T * t) ^ ((d : ℝ) / 2) =
      T ^ ((d : ℝ) / 2) * (2 * Real.pi * t) ^ ((d : ℝ) / 2) := by
    rw [show 2 * Real.pi * T * t = T * (2 * Real.pi * t) by ring,
      Real.mul_rpow hT0.le (by positivity)]
  have hc_pos : 0 < ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ :=
    inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
  have hlog_arg : ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
      ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) ≤
      Real.exp ((T⁻¹ - 1) * (-m)) * Real.exp (-((d : ℝ) / 2) * Real.log T) := by
    have hmul := mul_le_mul_of_nonneg_left hmono hc_pos.le
    have hpow : (T ^ ((d : ℝ) / 2))⁻¹ = Real.exp (-((d : ℝ) / 2) * Real.log T) := by
      rw [← Real.rpow_neg hT0.le, Real.rpow_def_of_pos hT0, mul_comm, neg_mul]
    have hne : (2 * Real.pi * t) ^ ((d : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hrhs_eq : ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
        (Real.exp ((T⁻¹ - 1) * (-m)) * ∫ y : Euc(d), Real.exp (-‖x - y‖ ^ 2 / (2 * t))) =
        Real.exp ((T⁻¹ - 1) * (-m)) * Real.exp (-((d : ℝ) / 2) * Real.log T) := by
      rw [hgauss_eq, hsplit_pow, ← hpow]
      field_simp
    exact hmul.trans_eq hrhs_eq
  have hlhs_pos : 0 < ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
      ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) :=
    mul_pos hc_pos (integral_diffusionKernel_pos hG_cont hG0 ht hT0 x)
  have hlog : Real.log (((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
      ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))) ≤
      (T⁻¹ - 1) * (-m) + (-((d : ℝ) / 2) * Real.log T) :=
    (Real.log_le_log hlhs_pos hlog_arg).trans_eq (by rw [← Real.exp_add, Real.log_exp])
  rw [diffusionPotential_def]
  have hmul_T := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hT0.le)
  have halg : -T * ((T⁻¹ - 1) * (-m) + (-((d : ℝ) / 2) * Real.log T)) =
      (1 - T) * m + (d : ℝ) / 2 * T * Real.log T := by
    calc -T * ((T⁻¹ - 1) * (-m) + (-((d : ℝ) / 2) * Real.log T))
        = (T * T⁻¹ - T) * m + (d : ℝ) / 2 * T * Real.log T := by ring
      _ = (1 - T) * m + (d : ℝ) / 2 * T * Real.log T := by rw [mul_inv_cancel₀ hT0.ne']
  linarith

private lemma integral_diffusionKernel_ge_of_sublevel {d : ℕ} {G : Euc(d) → ℝ} {t T ε : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d))
    {S : Set (Euc(d))} (hSm : MeasurableSet S) (hS_lt : volume S < ⊤)
    (hS_sub : ∀ y ∈ S, G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε) :
    (volume S).toReal * Real.exp (-(moreauEnv G t x + ε) / T) ≤
      ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) := by
  have hint_ker := integrable_diffusionKernel hG_cont hG0 ht hT x
  have hset_le : ∫ _ in S, Real.exp (-(moreauEnv G t x + ε) / T) ≤
      ∫ y in S, Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) := by
    refine setIntegral_mono_on (integrableOn_const hS_lt.ne) hint_ker.integrableOn hSm fun y hy ↦ ?_
    refine Real.exp_le_exp.2 ?_
    have h1 := div_le_div_of_nonneg_right (hS_sub y hy) hT.le
    calc -(moreauEnv G t x + ε) / T
        = -((moreauEnv G t x + ε) / T) := by ring
      _ ≤ -((G y + ‖x - y‖ ^ 2 / (2 * t)) / T) := neg_le_neg h1
      _ = -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) := by ring
  have hconst : ∫ _ in S, Real.exp (-(moreauEnv G t x + ε) / T) =
      (volume S).toReal * Real.exp (-(moreauEnv G t x + ε) / T) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hle_univ := setIntegral_le_integral (s := S) hint_ker
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  linarith

private lemma diffusionPotential_le_of_sublevel {d : ℕ} {G : Euc(d) → ℝ} {t T ε : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d))
    {S : Set (Euc(d))} (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    (hS_sub : ∀ y ∈ S, G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε) :
    diffusionPotential G t T x ≤
      moreauEnv G t x + ε - T * Real.log (volume S).toReal +
        (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) := by
  have hmono := integral_diffusionKernel_ge_of_sublevel hG_cont hG0 ht hT x hSm hS_lt hS_sub
  have hc_pos : 0 < ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ :=
    inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
  have hv_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hlog := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hmono hc_pos.le)
  have hlog_lhs : Real.log (((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
      ((volume S).toReal * Real.exp (-(moreauEnv G t x + ε) / T))) =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi * T * t) + Real.log (volume S).toReal -
        (moreauEnv G t x + ε) / T := by
    rw [Real.log_mul hc_pos.ne' (by positivity), Real.log_inv,
      Real.log_rpow (by positivity : 0 < 2 * Real.pi * T * t),
      Real.log_mul hv_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog_lhs] at hlog
  rw [diffusionPotential_def]
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hT.le)
  have halg : -T * (-((d : ℝ) / 2) * Real.log (2 * Real.pi * T * t) +
      Real.log (volume S).toReal - (moreauEnv G t x + ε) / T) =
      moreauEnv G t x + ε - T * Real.log (volume S).toReal +
        (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) := by
    calc -T * (-((d : ℝ) / 2) * Real.log (2 * Real.pi * T * t) +
          Real.log (volume S).toReal - (moreauEnv G t x + ε) / T)
        = T * ((moreauEnv G t x + ε) / T) - T * Real.log (volume S).toReal +
            (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hT.ne']
  linarith

private lemma sublevel_measure_pos_lt_top {d : ℕ} {G : Euc(d) → ℝ} {t ε : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hε : 0 < ε) (x : Euc(d)) :
    let S := {y : Euc(d) | G y + ‖x - y‖ ^ 2 / (2 * t) < moreauEnv G t x + ε}
    MeasurableSet S ∧ 0 < volume S ∧ volume S < ⊤ ∧
      ∀ y ∈ S, G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε := by
  intro S
  have hopen : IsOpen S := isOpen_lt
    (hG_cont.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)) continuous_const
  obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht x
  have hp_mem : p ∈ S := by
    change G p + ‖x - p‖ ^ 2 / (2 * t) < moreauEnv G t x + ε
    rw [← moreauEnv_eq_of_mem_proxSet ht hp]
    linarith
  let R : ℝ := √(2 * t * max 0 (moreauEnv G t x + ε)) + 1
  have hsub_ball : S ⊆ Metric.ball x R := fun y hy ↦ by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    have hy' : G y + ‖x - y‖ ^ 2 / (2 * t) < moreauEnv G t x + ε := hy
    have h1 : ‖x - y‖ ^ 2 / (2 * t) ≤ max 0 (moreauEnv G t x + ε) :=
      (by linarith [hG0 y, hy'] : ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε).trans
        (le_max_right _ _)
    have hnorm_sq : ‖x - y‖ ^ 2 ≤ 2 * t * max 0 (moreauEnv G t x + ε) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hnorm_le : ‖x - y‖ ≤ √(2 * t * max 0 (moreauEnv G t x + ε)) := by
      calc ‖x - y‖ = √(‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt hnorm_sq
    dsimp [R]; linarith
  exact ⟨hopen.measurableSet, hopen.measure_pos volume ⟨p, hp_mem⟩,
    (measure_mono hsub_ball).trans_lt measure_ball_lt_top, fun _ hy ↦ hy.le⟩

private lemma tendsto_mul_const_nhdsGT_zero (c : ℝ) :
    Tendsto (fun T : ℝ ↦ T * c) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ ↦ T * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.mul continuous_const).tendsto 0
  simpa using h.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun T : ℝ ↦ T * Real.log T) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ ↦ T * Real.log T) (𝓝 0) (𝓝 ((0 : ℝ) * Real.log 0)) :=
    Real.continuous_mul_log.tendsto 0
  rw [zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_log_mul_nhdsGT_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ T * Real.log (c * T)) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ T ∈ Ioi (0 : ℝ), T * Real.log (c * T) = T * Real.log c + T * Real.log T := by
    intro T hT
    rw [Real.log_mul hc.ne' (mem_Ioi.1 hT).ne', mul_add]
  have hlin := (tendsto_mul_const_nhdsGT_zero (Real.log c)).add tendsto_mul_log_nhdsGT_zero
  rw [add_zero] at hlin
  exact hlin.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun T hT ↦ (heq T hT).symm)

private lemma tendsto_upper_corr_nhdsGT_zero {d : ℕ} (v₀ t : ℝ) (ht : 0 < t) :
    Tendsto (fun T : ℝ ↦ -T * Real.log v₀ + (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ -(T * Real.log v₀)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_const_nhdsGT_zero (Real.log v₀)).neg
  have h2 : Tendsto (fun T : ℝ ↦ (d : ℝ) / 2 * (T * Real.log ((2 * Real.pi * t) * T)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_log_mul_nhdsGT_zero (2 * Real.pi * t) (by positivity)).const_mul
      ((d : ℝ) / 2)
  have hadd := h1.add h2
  rw [add_zero] at hadd
  refine hadd.congr fun T ↦ ?_
  ring_nf

/-- **Pointwise zero-temperature convergence of the diffusion potential**
(`prop:diffusion_potential` Part 1, `main.tex:1017-1019, 1022-1059`): for continuous nonnegative
$G$ and $t > 0$, $G_T^t(x) \to M_G^t(x)$ as $T \to 0^+$ at every $x \in \mathbb{R}^d$. -/
theorem tendsto_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ} (hG_cont : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (x : Euc(d)) :
    Tendsto (fun T ↦ diffusionPotential G t T x) (𝓝[>] 0) (𝓝 (moreauEnv G t x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let ε : ℝ := η / 2
  have hε : 0 < ε := half_pos hη
  obtain ⟨hSm, hS_pos, hS_lt, hS_sub⟩ := sublevel_measure_pos_lt_top hG_cont hG0 ht hε x
  let vS : ℝ := (volume {y : Euc(d) | G y + ‖x - y‖ ^ 2 / (2 * t) < moreauEnv G t x + ε}).toReal
  have hlow_tend : Tendsto (fun T : ℝ ↦ T * moreauEnv G t x - (d : ℝ) / 2 * T * Real.log T)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_mul_const_nhdsGT_zero (moreauEnv G t x)
    have h2 : Tendsto (fun T : ℝ ↦ (d : ℝ) / 2 * (T * Real.log T)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_mul_log_nhdsGT_zero.const_mul ((d : ℝ) / 2)
    simpa [mul_assoc] using h1.sub h2
  have hup_tend := tendsto_upper_corr_nhdsGT_zero (d := d) vS t ht
  have hev_all := Filter.inter_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
    (Filter.inter_mem (hlow_tend.eventually (Iio_mem_nhds hη))
      (hup_tend.eventually (Iio_mem_nhds (half_pos hη))))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev_all
  refine ⟨δ, hδ_pos, fun T hT_pos hT_dist ↦ ?_⟩
  obtain ⟨⟨hT0, hT1⟩, hlo, hup⟩ := hδ ⟨hT_dist, hT_pos⟩
  change T * moreauEnv G t x - (d : ℝ) / 2 * T * Real.log T < η at hlo
  change -T * Real.log vS + (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) < η / 2 at hup
  have h1 := diffusionPotential_ge_lower hG_cont hG0 ht hT0 hT1 x
  have h2 := diffusionPotential_le_of_sublevel hG_cont hG0 ht hT0 x hSm hS_pos hS_lt hS_sub
  change diffusionPotential G t T x ≤ moreauEnv G t x + ε - T * Real.log vS +
    (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) at h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by dsimp [ε] at h2; linarith, by linarith⟩

private lemma lipschitzOnWith_innerSL_gradient {d : ℕ} {G : Euc(d) → ℝ} {L : ℝ≥0}
    {s : Set (Euc(d))} (hLip : LipschitzOnWith L (gradient G) s) :
    LipschitzOnWith L (fun z ↦ innerSL ℝ (gradient G z)) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rw [dist_eq_norm, dist_eq_norm,
    show innerSL ℝ (gradient G a) - innerSL ℝ (gradient G b) =
      innerSL ℝ (gradient G a - gradient G b) by ext w; simp]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (NNReal.coe_nonneg L)
    (norm_nonneg _)) fun w ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  have hdist : ‖gradient G a - gradient G b‖ ≤ (L : ℝ) * ‖a - b‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul a ha b hb
  calc |⟪gradient G a - gradient G b, w⟫|
      ≤ ‖gradient G a - gradient G b‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ((L : ℝ) * ‖a - b‖) * ‖w‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg w)

private lemma sublevel_ball_of_lipschitzOn {d : ℕ} {G : Euc(d) → ℝ} {t ε : ℝ} {L : ℝ≥0}
    {s : Set (Euc(d))} (hs : Convex ℝ s) (ht : 0 < t)
    (hG_grad : ∀ x, HasGradientAt G (gradient G x) x) (hLip : LipschitzOnWith L (gradient G) s)
    {x p y : Euc(d)} (hp : p ∈ proxSet G t x) (hps : p ∈ s) (hys : y ∈ s)
    (hy_bd : ((L : ℝ) / 2 + 1 / (2 * t)) * ‖y - p‖ ^ 2 ≤ ε) :
    G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε := by
  have hgrad_fderiv : ∀ z, HasFDerivAt G (innerSL ℝ (gradient G z)) z := fun z ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hG_grad z)
  have hdesc := le_add_fderiv_add_div_two_of_lipschitzOnWith hs
    (fun z _ ↦ (hgrad_fderiv z).hasFDerivWithinAt)
    (lipschitzOnWith_innerSL_gradient hLip) hys hps
  simp only [innerSL_apply_apply] at hdesc
  have hgrad_p : gradient G p = t⁻¹ • (x - p) := by
    have hsub : t⁻¹ • (x - p) ∈ regSubdiff G p := smul_sub_mem_regSubdiff_of_mem_proxSet ht hp
    rw [regSubdiff_eq_singleton_of_hasGradientAt (hG_grad p), mem_singleton_iff] at hsub
    exact hsub.symm
  have h1 : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  have hsq : ‖x - y‖ ^ 2 / (2 * t) =
      ‖x - p‖ ^ 2 / (2 * t) - ⟪t⁻¹ • (x - p), y - p⟫ + ‖y - p‖ ^ 2 / (2 * t) := by
    rw [h1, real_inner_smul_left]; field_simp
  rw [hgrad_p] at hdesc
  have hm := moreauEnv_eq_of_mem_proxSet ht hp
  have hadd := add_le_add hdesc (le_of_eq hsq)
  rw [show (L : ℝ) / 2 * ‖y - p‖ ^ 2 = (L : ℝ) * ‖y - p‖ ^ 2 / 2 by ring] at hadd
  have hquad : (L : ℝ) * ‖y - p‖ ^ 2 / 2 + ‖y - p‖ ^ 2 / (2 * t) ≤ ε := by
    linarith [show ((L : ℝ) / 2 + 1 / (2 * t)) * ‖y - p‖ ^ 2 =
      (L : ℝ) * ‖y - p‖ ^ 2 / 2 + ‖y - p‖ ^ 2 / (2 * t) by ring]
  linarith

private lemma exists_uniform_ball_sublevel_of_isCompact {d : ℕ} {G : Euc(d) → ℝ} {t ε : ℝ}
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t)
    (hG_grad : ∀ x, HasGradientAt G (gradient G x) x)
    (hG_lip : LocallyLipschitz (gradient G)) {K : Set (Euc(d))} (hK : IsCompact K)
    (hKne : K.Nonempty) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ x ∈ K, ∀ p ∈ proxSet G t x, ∀ y ∈ Metric.ball p r,
      G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hG_grad x).continuousAt
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Euc(d))
  let RK : ℝ := max R₀ 0
  obtain ⟨xMax, _, hxMax⟩ := hK.exists_isMaxOn hKne hG_cont.continuousOn
  let MK : ℝ := max (G xMax) 0
  let R₁ : ℝ := RK + √(2 * t * MK) + 1
  have hR₁_nn : 0 ≤ R₁ := by positivity
  obtain ⟨L, _, hLip⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      hG_lip (isCompact_closedBall (0 : Euc(d)) (R₁ + 1))
  let C_desc : ℝ := (L : ℝ) / 2 + 1 / (2 * t)
  have hC_pos : 0 < C_desc := by positivity
  let r : ℝ := min 1 (√(ε / C_desc))
  refine ⟨r, lt_min one_pos (Real.sqrt_pos.2 (div_pos hε hC_pos)), fun x hx p hp y hy ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ RK := by
    have hmem := Metric.mem_closedBall.1 (hR₀ hx)
    rw [dist_zero_right] at hmem; exact hmem.trans (le_max_left R₀ 0)
  have hm_le : moreauEnv G t x ≤ MK :=
    (moreauEnv_le_self hG0 t x).trans ((hxMax hx).trans (le_max_left _ 0))
  have hxp_sq : ‖x - p‖ ^ 2 ≤ 2 * t * MK := by
    have hm := moreauEnv_eq_of_mem_proxSet ht hp
    have h1 : ‖x - p‖ ^ 2 / (2 * t) ≤ MK := by linarith [hG0 p]
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hxp_norm : ‖x - p‖ ≤ √(2 * t * MK) := by
    calc ‖x - p‖ = √(‖x - p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hxp_sq
  have hp_norm : ‖p‖ ≤ RK + √(2 * t * MK) := by
    calc ‖p‖ = ‖x - (x - p)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - p‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hx_norm hxp_norm
  have hp_ball : p ∈ Metric.closedBall (0 : Euc(d)) (R₁ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R₁]; linarith
  have hyp_lt : ‖y - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hy_ball : y ∈ Metric.closedBall (0 : Euc(d)) (R₁ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖p + (y - p)‖ := by abel_nf
      _ ≤ ‖p‖ + ‖y - p‖ := norm_add_le _ _
      _ ≤ (RK + √(2 * t * MK)) + 1 := add_le_add hp_norm (hyp_lt.le.trans (min_le_left _ _))
      _ ≤ R₁ + 1 := by dsimp [R₁]; linarith
  have hquad_le : C_desc * ‖y - p‖ ^ 2 ≤ ε := by
    have h1 : ‖y - p‖ ≤ √(ε / C_desc) := hyp_lt.le.trans (min_le_right _ _)
    have h2 : ‖y - p‖ ^ 2 ≤ ε / C_desc :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (div_pos hε hC_pos).le)
    exact (mul_le_mul_of_nonneg_left h2 hC_pos.le).trans_eq (mul_div_cancel₀ _ hC_pos.ne')
  exact sublevel_ball_of_lipschitzOn (convex_closedBall (0 : Euc(d)) (R₁ + 1)) ht hG_grad hLip
    hp hp_ball hy_ball hquad_le

/-- **Uniform convergence on compact sets** (`prop:diffusion_potential` Part 2,
`main.tex:1020, 1061-1072`): if $G \ge 0$ is differentiable with locally Lipschitz gradient
$\nabla G$, then $G_T^t \to M_G^t$ uniformly on every compact set $K \subset \mathbb{R}^d$ as
$T \to 0^+$. -/
theorem tendstoUniformlyOn_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ}
    (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t)
    (hG_grad : ∀ x, HasGradientAt G (gradient G x) x)
    (hG_lip : LocallyLipschitz (gradient G)) {K : Set (Euc(d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun T x ↦ diffusionPotential G t T x) (moreauEnv G t) (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact .of_forall fun _ _ hx ↦ hx.elim
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hG_grad x).continuousAt
  obtain ⟨xMax, _, hxMax⟩ := hK.exists_isMaxOn hKne hG_cont.continuousOn
  let MK : ℝ := max (G xMax) 0
  have hMK_bd : ∀ x ∈ K, 0 ≤ moreauEnv G t x ∧ moreauEnv G t x ≤ MK := fun x hx ↦
    ⟨le_moreauEnv hG0 t x,
      (moreauEnv_le_self hG0 t x).trans ((hxMax hx).trans (le_max_left _ 0))⟩
  let ε : ℝ := η / 2
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_uniform_ball_sublevel_of_isCompact
    hG0 ht hG_grad hG_lip hK hKne (half_pos hη)
  let v₀ : ℝ := (volume (Metric.ball (0 : Euc(d)) r)).toReal
  have hlow_tend : Tendsto (fun T : ℝ ↦ T * MK - (d : ℝ) / 2 * T * Real.log T)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_mul_const_nhdsGT_zero MK
    have h2 : Tendsto (fun T : ℝ ↦ (d : ℝ) / 2 * (T * Real.log T)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_mul_log_nhdsGT_zero.const_mul ((d : ℝ) / 2)
    simpa [mul_assoc] using h1.sub h2
  have hup_tend := tendsto_upper_corr_nhdsGT_zero (d := d) v₀ t ht
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hlow_tend.eventually (Iio_mem_nhds hη),
    hup_tend.eventually (Iio_mem_nhds (half_pos hη))] with T ⟨hT0, hT1⟩ hlo hup
  intro x hx
  obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht x
  have hS_pos : 0 < volume (Metric.ball p r) := Metric.measure_ball_pos volume p hr_pos
  have h1 := diffusionPotential_ge_lower hG_cont hG0 ht hT0 hT1 x
  have h2 := diffusionPotential_le_of_sublevel hG_cont hG0 ht hT0 x measurableSet_ball
    hS_pos measure_ball_lt_top (hr_sub x hx p hp)
  rw [show (volume (Metric.ball p r)).toReal = v₀ by
    dsimp [v₀]; rw [Measure.addHaar_ball_center volume p r]] at h2
  change T * MK - (d : ℝ) / 2 * T * Real.log T < η at hlo
  change -T * Real.log v₀ + (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) < η / 2 at hup
  have hTM : T * moreauEnv G t x ≤ T * MK := mul_le_mul_of_nonneg_left (hMK_bd x hx).2 hT0.le
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end PotentialConvergence

/-! ### 3. Total Variation Convergence (`prop:zero_temp_TV`) -/

section TotalVariationConvergence

private lemma linear_growth_moreauEnv {d : ℕ} {G : Euc(d) → ℝ} {M t : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y)
    (hG_int : Integrable (fun x : Euc(d) ↦ Real.exp (-G x)) volume)
    (hM : 0 < M) (hconv : ConvexOutsideBall M G) (ht : 0 < t) :
    ∃ (C R' : ℝ), 0 < C ∧ 0 < R' ∧ ∀ x : Euc(d), R' ≤ ‖x‖ → C * ‖x‖ ≤ moreauEnv G t x := by
  have hG_bdd : ∀ r : ℝ, BddAbove (G '' Metric.closedBall (0 : Euc(d)) r) := fun r ↦
    (isCompact_closedBall (0 : Euc(d)) r).bddAbove_image hG_cont.continuousOn
  obtain ⟨C, hC, R, _, hGR⟩ := linear_growth_of_convexOutsideBall hM hG_bdd hconv hG_int
  let R' : ℝ := max (2 * R) (4 * t * C)
  refine ⟨C / 2, R', half_pos hC, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht x
  rw [moreauEnv_eq_of_mem_proxSet ht hp]
  by_cases hpn : ‖p‖ ≤ ‖x‖ / 2
  · have hxp : ‖x‖ / 2 ≤ ‖x - p‖ := by linarith [norm_sub_norm_le x p]
    have hsq := pow_le_pow_left₀ (by positivity) hxp 2
    have hdiv : ‖x‖ ^ 2 / (8 * t) ≤ ‖x - p‖ ^ 2 / (2 * t) := by
      rw [show ‖x‖ ^ 2 / (8 * t) = (‖x‖ / 2) ^ 2 / (2 * t) by ring]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hquad : (C / 2) * ‖x‖ ≤ ‖x‖ ^ 2 / (8 * t) := by
      have : 4 * t * C ≤ ‖x‖ := (le_max_right _ _).trans hx
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * t)]; nlinarith [norm_nonneg x]
    linarith [hG0 p]
  · push Not at hpn
    have hGp := hGR p (by linarith [(le_max_left _ _).trans hx])
    have h1 : (C / 2) * ‖x‖ ≤ C * ‖p‖ := by nlinarith
    linarith [show 0 ≤ ‖x - p‖ ^ 2 / (2 * t) by positivity]

private lemma integrable_exp_neg_mul_moreauEnv {d : ℕ} {G : Euc(d) → ℝ} {M t α : ℝ}
    (hStand : StandingPotential 0 G) (hG_cont : Continuous G) (hM : 0 < M)
    (hconv : ConvexOutsideBall M G) (ht : 0 < t) (hα : 0 < α) :
    Integrable (fun x : Euc(d) ↦ Real.exp (-(α * moreauEnv G t x))) volume := by
  rcases hStand with ⟨_, hG0, hG_int⟩
  have hG_int' : Integrable (fun x : Euc(d) ↦ Real.exp (-G x)) volume := by
    simpa only [Pi.zero_apply, zero_add] using hG_int
  obtain ⟨C, R', hC, _, hlin⟩ := linear_growth_moreauEnv hG_cont hG0 hG_int' hM hconv ht
  have hm_cont := continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ Real.exp (-(α * moreauEnv G t x))) volume :=
    (Real.continuous_exp.comp (continuous_const.mul hm_cont).neg).aestronglyMeasurable
  have hexp_int := TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume (mul_pos hα hC)
  refine (hexp_int.const_mul (Real.exp ((α * C) * R'))).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : R' ≤ ‖x‖
  · have h1 : (α * C) * ‖x‖ ≤ α * moreauEnv G t x := by nlinarith [hlin x hx]
    calc Real.exp (-(α * moreauEnv G t x))
        ≤ Real.exp (-((α * C) * ‖x‖)) := Real.exp_le_exp.2 (neg_le_neg h1)
      _ ≤ Real.exp ((α * C) * R') * Real.exp (-((α * C) * ‖x‖)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity))
  · push Not at hx
    calc Real.exp (-(α * moreauEnv G t x))
        ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα.le (le_moreauEnv hG0 t x)))
      _ = Real.exp ((α * C) * ‖x‖) * Real.exp (-((α * C) * ‖x‖)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp ((α * C) * R') * Real.exp (-((α * C) * ‖x‖)) := by gcongr

private lemma neg_one_le_mul_log {T : ℝ} (hT : 0 < T) : -1 ≤ T * Real.log T := by
  linarith [Real.self_sub_one_le_mul_log hT.le]

/-- Integrability of the unnormalized annealed diffusion Gibbs density
$\exp(-G_T^t(x))$ for all $T \in (0, 1/2]$ (`prop:zero_temp_TV`, `main.tex:1114`). -/
theorem integrable_exp_neg_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {M t T : ℝ}
    (hStand : StandingPotential 0 G) (hG_cont : Continuous G) (hM : 0 < M)
    (hconv : ConvexOutsideBall M G) (ht : 0 < t) (hT0 : 0 < T) (hT_half : T ≤ 1 / 2) :
    Integrable (fun x : Euc(d) ↦ Real.exp (-diffusionPotential G t T x)) volume := by
  have hG0 : ∀ y, 0 ≤ G y := hStand.2.1
  have hcont_pot := continuous_diffusionPotential hG_cont hG0 ht hT0
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ Real.exp (-diffusionPotential G t T x))
      volume := (Real.continuous_exp.comp hcont_pot.neg).aestronglyMeasurable
  have hhalf_int := integrable_exp_neg_mul_moreauEnv hStand hG_cont hM hconv ht
    (α := 1 / 2) (by norm_num)
  refine (hhalf_int.const_mul (Real.exp ((d : ℝ) / 2))).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlow := diffusionPotential_ge_lower hG_cont hG0 ht hT0 (hT_half.trans (by norm_num)) x
  have hhalf_le : (1 / 2 : ℝ) * moreauEnv G t x ≤ (1 - T) * moreauEnv G t x :=
    mul_le_mul_of_nonneg_right (by linarith) (le_moreauEnv hG0 t x)
  have hlog_bd : -((d : ℝ) / 2) ≤ (d : ℝ) / 2 * T * Real.log T := by
    nlinarith [neg_one_le_mul_log hT0, show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_add _ _)

/-- `diffusionGibbsMeasure G t T` is a probability measure for all $T \in (0, 1/2]$. -/
theorem isProbabilityMeasure_diffusionGibbsMeasure {d : ℕ} {G : Euc(d) → ℝ} {M t T : ℝ}
    (hStand : StandingPotential 0 G) (hG_cont : Continuous G) (hM : 0 < M)
    (hconv : ConvexOutsideBall M G) (ht : 0 < t) (hT0 : 0 < T) (hT_half : T ≤ 1 / 2) :
    IsProbabilityMeasure (diffusionGibbsMeasure G t T) := by
  rw [diffusionGibbsMeasure_def]
  exact isProbabilityMeasure_gibbsMeasure
    (continuous_diffusionPotential hG_cont hStand.2.1 ht hT0)
    (integrable_exp_neg_diffusionPotential hStand hG_cont hM hconv ht hT0 hT_half)

private lemma tvDist_gibbs_le_four_div {d : ℕ} {U V : Euc(d) → ℝ}
    (hU_cont : Continuous U) (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (hV_cont : Continuous V) (hV_int : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    tvDist (gibbsMeasure U) (gibbsMeasure V) ≤
      4 * (∫ y : Euc(d), Real.exp (-V y))⁻¹ *
        ∫ x : Euc(d), |Real.exp (-U x) - Real.exp (-V x)| := by
  have hprobU : IsProbabilityMeasure (gibbsMeasure U) :=
    isProbabilityMeasure_gibbsMeasure hU_cont hU_int
  have hprobV : IsProbabilityMeasure (gibbsMeasure V) :=
    isProbabilityMeasure_gibbsMeasure hV_cont hV_int
  let ZU : ℝ := ∫ y : Euc(d), Real.exp (-U y)
  let ZV : ℝ := ∫ y : Euc(d), Real.exp (-V y)
  have hZU_pos : 0 < ZU := ProbabilityTheory.integral_pos_of_continuous_pos
    (Real.continuous_exp.comp hU_cont.neg) (fun _ ↦ Real.exp_pos _) hU_int
  have hZV_pos : 0 < ZV := ProbabilityTheory.integral_pos_of_continuous_pos
    (Real.continuous_exp.comp hV_cont.neg) (fun _ ↦ Real.exp_pos _) hV_int
  let I_diff : ℝ := ∫ x : Euc(d), |Real.exp (-U x) - Real.exp (-V x)|
  have hdiff_int : Integrable (fun x : Euc(d) ↦ |Real.exp (-U x) - Real.exp (-V x)|) volume :=
    (hU_int.sub hV_int).norm
  have hnorm_int : Integrable (fun x : Euc(d) ↦ |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)|)
      volume := ((hU_int.const_mul ZU⁻¹).sub (hV_int.const_mul ZV⁻¹)).norm
  have hetv : etvDist (gibbsMeasure U) (gibbsMeasure V) ≤
      2 * ENNReal.ofReal (∫ x : Euc(d), |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)|) := by
    refine (etvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
    rw [gibbsMeasure_def, gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def,
      ProbabilityTheory.lebesgueDensityMeasure_def, withDensity_apply _ hA, withDensity_apply _ hA]
    have hpt : ∀ x : Euc(d),
        ENNReal.ofReal (ZU⁻¹ * Real.exp (-U x)) ≤
          ENNReal.ofReal (ZV⁻¹ * Real.exp (-V x)) +
            ENNReal.ofReal |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)| := fun x ↦ by
      rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hZV_pos.le) (Real.exp_pos _).le)
        (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [le_abs_self (ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x))])
    calc ∫⁻ x in A, ENNReal.ofReal (ZU⁻¹ * Real.exp (-U x))
        ≤ ∫⁻ x in A, (ENNReal.ofReal (ZV⁻¹ * Real.exp (-V x)) +
            ENNReal.ofReal |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)|) :=
          lintegral_mono hpt
      _ = (∫⁻ x in A, ENNReal.ofReal (ZV⁻¹ * Real.exp (-V x))) +
            (∫⁻ x in A, ENNReal.ofReal |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)|) :=
          lintegral_add_left ((ENNReal.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg))).measurable) _
      _ ≤ (∫⁻ x in A, ENNReal.ofReal (ZV⁻¹ * Real.exp (-V x))) +
            (∫⁻ x : Euc(d), ENNReal.ofReal |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)|) :=
          add_le_add le_rfl (setLIntegral_le_lintegral _ _)
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hnorm_int (.of_forall fun _ ↦ abs_nonneg _)]
  have htv_le : tvDist (gibbsMeasure U) (gibbsMeasure V) ≤
      2 * ∫ x : Euc(d), |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)| := by
    rw [tvDist]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
  have hZ_diff : |ZU - ZV| ≤ I_diff := by
    rw [show ZU - ZV = ∫ x : Euc(d), (Real.exp (-U x) - Real.exp (-V x)) from
      (integral_sub hU_int hV_int).symm]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x : Euc(d) ↦ Real.exp (-U x) - Real.exp (-V x))
  have hL1_le : ∫ x : Euc(d), |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)| ≤
      2 * ZV⁻¹ * I_diff := by
    have hpt_bd : ∀ x : Euc(d),
        |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)| ≤
          ZV⁻¹ * |Real.exp (-U x) - Real.exp (-V x)| + |ZU⁻¹ - ZV⁻¹| * Real.exp (-U x) :=
      fun x ↦ by
        rw [show ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x) =
            ZV⁻¹ * (Real.exp (-U x) - Real.exp (-V x)) + (ZU⁻¹ - ZV⁻¹) * Real.exp (-U x) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hZV_pos), abs_of_pos (Real.exp_pos _)]
    have hmono := integral_mono hnorm_int
      ((hdiff_int.const_mul ZV⁻¹).add (hU_int.const_mul |ZU⁻¹ - ZV⁻¹|)) hpt_bd
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hdiff_int.const_mul ZV⁻¹) (hU_int.const_mul |ZU⁻¹ - ZV⁻¹|),
      integral_const_mul, integral_const_mul] at hmono
    have hterm2 : |ZU⁻¹ - ZV⁻¹| * ZU = ZV⁻¹ * |ZU - ZV| := by
      rw [show ZU⁻¹ - ZV⁻¹ = (ZV - ZU) / (ZU * ZV) by field_simp, abs_div,
        abs_sub_comm ZV ZU, abs_of_pos (mul_pos hZU_pos hZV_pos)]
      field_simp
    have hterm2_le : |ZU⁻¹ - ZV⁻¹| * ZU ≤ ZV⁻¹ * I_diff :=
      hterm2 ▸ mul_le_mul_of_nonneg_left hZ_diff (inv_nonneg.2 hZV_pos.le)
    change ∫ x : Euc(d), |ZU⁻¹ * Real.exp (-U x) - ZV⁻¹ * Real.exp (-V x)| ≤
        ZV⁻¹ * I_diff + |ZU⁻¹ - ZV⁻¹| * ZU at hmono
    linarith
  linarith

/-- **Zero-temperature total-variation convergence** (`prop:zero_temp_TV`, `main.tex:1074-1129`):
under `StandingPotential 0 G`, globally Lipschitz gradient $\nabla G$, and convexity outside a
ball $B_M(0)$, the annealed diffusion Gibbs measure converges to the DAZ Gibbs measure
$\pi^t(\mathrm{d}x) \propto \exp(-M_G^t(x))\,\mathrm{d}x$ in total variation as $T \to 0^+$. -/
theorem tendsto_tvDist_diffusionGibbsMeasure {d : ℕ} {G : Euc(d) → ℝ} {LG : ℝ≥0} {M t : ℝ}
    (hStand : StandingPotential 0 G) (hgrad : ∀ x, HasGradientAt G (gradient G x) x)
    (hlip : LipschitzWith LG (gradient G)) (hM : 0 < M) (hconv : ConvexOutsideBall M G)
    (ht : 0 < t) :
    Tendsto (fun T ↦ tvDist (diffusionGibbsMeasure G t T) (gibbsMeasure (moreauEnv G t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hgrad x).continuousAt
  have hG0 : ∀ y, 0 ≤ G y := hStand.2.1
  have hm_cont := continuous_moreauEnv_of_continuous_bddBelow hG_cont hG0 ht
  have hm_int : Integrable (fun x : Euc(d) ↦ Real.exp (-moreauEnv G t x)) volume := by
    simpa only [one_mul] using integrable_exp_neg_mul_moreauEnv hStand hG_cont hM hconv ht one_pos
  have hhalf_int := integrable_exp_neg_mul_moreauEnv hStand hG_cont hM hconv ht
    (α := 1 / 2) (by norm_num)
  let C_desc : ℝ := (LG : ℝ) / 2 + 1 / (2 * t)
  have hC_pos : 0 < C_desc := by positivity
  let r : ℝ := √((1 / 2 : ℝ) / C_desc)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos (by norm_num) hC_pos)
  let v₀ : ℝ := (volume (Metric.ball (0 : Euc(d)) r)).toReal
  let C₀ : ℝ :=
    1 / 2 + (1 / 2) * |Real.log v₀| + (d : ℝ) / 2 * ((1 / 2) * |Real.log (2 * Real.pi * t)| + 1)
  let bound : Euc(d) → ℝ := fun x ↦ (Real.exp C₀ + 1) * Real.exp (-(1 / 2 : ℝ) * moreauEnv G t x)
  have hL1_tend : Tendsto (fun T : ℝ ↦
      ∫ x : Euc(d), |Real.exp (-diffusionPotential G t T x) - Real.exp (-moreauEnv G t x)|)
      (𝓝[>] 0) (𝓝 0) := by
    have hbound_int : Integrable bound volume := by
      simpa only [bound, neg_mul] using hhalf_int.const_mul (Real.exp C₀ + 1)
    suffices Tendsto (fun T : ℝ ↦
        ∫ x : Euc(d), |Real.exp (-diffusionPotential G t T x) - Real.exp (-moreauEnv G t x)|)
        (𝓝[>] 0) (𝓝 (∫ _ : Euc(d), (0 : ℝ))) by
      simpa only [integral_zero] using this
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hcont := continuous_diffusionPotential hG_cont hG0 ht (mem_Ioi.1 hT)
      exact ((Real.continuous_exp.comp hcont.neg).sub
        (Real.continuous_exp.comp hm_cont.neg)).abs.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with T ⟨hT0, hT_half⟩
      refine .of_forall fun x ↦ ?_
      have hT1 : T ≤ 1 := hT_half.trans (by norm_num)
      obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht x
      have hdesc : ∀ y ∈ Metric.ball p r,
          G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + 1 / 2 := fun y hy ↦ by
        have hy_norm : ‖y - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hquad : C_desc * ‖y - p‖ ^ 2 ≤ 1 / 2 := by
          have h1 : ‖y - p‖ ^ 2 ≤ (1 / 2 : ℝ) / C_desc :=
            (pow_le_pow_left₀ (norm_nonneg _) hy_norm.le 2).trans_eq
              (Real.sq_sqrt (div_pos (by norm_num) hC_pos).le)
          exact (mul_le_mul_of_nonneg_left h1 hC_pos.le).trans_eq (mul_div_cancel₀ _ hC_pos.ne')
        exact sublevel_ball_of_lipschitzOn convex_univ ht hgrad
          hlip.lipschitzOnWith hp (mem_univ p) (mem_univ y) hquad
      have hlow := diffusionPotential_ge_lower hG_cont hG0 ht hT0 hT1 x
      have hup := diffusionPotential_le_of_sublevel hG_cont hG0 ht hT0 x measurableSet_ball
        (Metric.measure_ball_pos volume p hr_pos) measure_ball_lt_top hdesc
      rw [show (volume (Metric.ball p r)).toReal = v₀ by
        dsimp [v₀]; rw [Measure.addHaar_ball_center volume p r]] at hup
      have hneg_logT : -(T * Real.log T) ≤ 1 := by linarith [neg_one_le_mul_log hT0]
      have hdiff1 : moreauEnv G t x - diffusionPotential G t T x ≤
          T * moreauEnv G t x + C₀ := by
        have h1 : -((d : ℝ) / 2 * T * Real.log T) ≤ (d : ℝ) / 2 := by
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
        have h2 : (d : ℝ) / 2 ≤ C₀ := by
          dsimp [C₀]
          nlinarith [abs_nonneg (Real.log v₀), abs_nonneg (Real.log (2 * Real.pi * t)),
            show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
        linarith
      have hdiff2 : diffusionPotential G t T x - moreauEnv G t x ≤ C₀ := by
        have h1 : -(T * Real.log v₀) ≤ (1 / 2) * |Real.log v₀| := by
          nlinarith [neg_le_abs (Real.log v₀), abs_nonneg (Real.log v₀)]
        have h2 : T * Real.log (2 * Real.pi * T * t) ≤
            (1 / 2) * |Real.log (2 * Real.pi * t)| + 1 := by
          rw [show 2 * Real.pi * T * t = (2 * Real.pi * t) * T by ring,
            Real.log_mul (by positivity) hT0.ne', mul_add]
          nlinarith [le_abs_self (Real.log (2 * Real.pi * t)),
            abs_nonneg (Real.log (2 * Real.pi * t)),
            mul_nonpos_of_nonneg_of_nonpos hT0.le (Real.log_nonpos hT0.le hT1)]
        have h3 : (d : ℝ) / 2 * T * Real.log (2 * Real.pi * T * t) ≤
            (d : ℝ) / 2 * ((1 / 2) * |Real.log (2 * Real.pi * t)| + 1) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        dsimp [C₀]; linarith
      have habs_diff : |moreauEnv G t x - diffusionPotential G t T x| ≤
          T * moreauEnv G t x + C₀ :=
        abs_le.2 ⟨by linarith [mul_nonneg hT0.le (le_moreauEnv hG0 t x)], hdiff1⟩
      have hrew : |Real.exp (-diffusionPotential G t T x) - Real.exp (-moreauEnv G t x)| =
          |Real.exp (moreauEnv G t x - diffusionPotential G t T x) - 1| *
            Real.exp (-moreauEnv G t x) := by
        conv_rhs =>
          rw [← abs_of_pos (Real.exp_pos (-moreauEnv G t x)), ← abs_mul, sub_mul, one_mul,
            ← Real.exp_add, show moreauEnv G t x - diffusionPotential G t T x + -moreauEnv G t x =
              -diffusionPotential G t T x by ring]
      rw [Real.norm_of_nonneg (abs_nonneg _), hrew]
      have h_sub_le : |Real.exp (moreauEnv G t x - diffusionPotential G t T x) - 1| ≤
          Real.exp (T * moreauEnv G t x + C₀) + 1 := by
        have h_abs := abs_sub_le (Real.exp (moreauEnv G t x - diffusionPotential G t T x)) 0 1
        rw [sub_zero, abs_of_pos (Real.exp_pos _), zero_sub, abs_neg, abs_one] at h_abs
        exact h_abs.trans (add_le_add (Real.exp_le_exp.2 ((le_abs_self _).trans habs_diff))
          le_rfl)
      have h_mul_le := mul_le_mul_of_nonneg_right h_sub_le (Real.exp_pos (-moreauEnv G t x)).le
      have h_exp1 : Real.exp (T * moreauEnv G t x + C₀) * Real.exp (-moreauEnv G t x) ≤
          Real.exp C₀ * Real.exp (-(1 / 2 : ℝ) * moreauEnv G t x) := by
        rw [← Real.exp_add, add_comm (T * moreauEnv G t x) C₀, add_assoc, Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - T)
          (le_moreauEnv hG0 t x)
        linarith
      have h_exp2 : Real.exp (-moreauEnv G t x) ≤ Real.exp (-(1 / 2 : ℝ) * moreauEnv G t x) :=
        Real.exp_le_exp.2 (by linarith [le_moreauEnv hG0 t x])
      dsimp [bound]; linarith
    · refine .of_forall fun x ↦ ?_
      have htend := (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_diffusionPotential hG_cont hG0 ht x).neg).sub
          (tendsto_const_nhds (x := Real.exp (-moreauEnv G t x)))
      simpa using htend.norm
  have hupper_tend : Tendsto (fun T : ℝ ↦
      4 * (∫ y : Euc(d), Real.exp (-moreauEnv G t y))⁻¹ *
        ∫ x : Euc(d), |Real.exp (-diffusionPotential G t T x) - Real.exp (-moreauEnv G t x)|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hL1_tend.const_mul (4 * (∫ y : Euc(d), Real.exp (-moreauEnv G t y))⁻¹)
  refine squeeze_zero' (.of_forall fun _ ↦ tvDist_nonneg) ?_ hupper_tend
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with T ⟨hT0, hT_half⟩
  rw [diffusionGibbsMeasure_def]
  exact tvDist_gibbs_le_four_div (continuous_diffusionPotential hG_cont hG0 ht hT0)
    (integrable_exp_neg_diffusionPotential hStand hG_cont hM hconv ht hT0 hT_half)
    hm_cont hm_int

end TotalVariationConvergence

/-! ### 4. Tweedie Formula and Gradient Convergence (`prop:diffusion_gradient`, Repaired) -/

section GradientConvergence

private lemma norm_add_one_mul_exp_neg_sq_integrable {d : ℕ} {a : ℝ} (ha : 0 < a)
    (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ (‖x - y‖ + 1) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2)) volume := by
  have hbase : Integrable (fun y : Euc(d) ↦ (2 + a⁻¹) * Real.exp (-a * ‖x - y‖ ^ 2)) volume := by
    have ht : 0 < (2 * a)⁻¹ := by positivity
    simpa only [show ∀ y : Euc(d), -‖x - y‖ ^ 2 / (2 * 1 * (2 * a)⁻¹) = -a * ‖x - y‖ ^ 2 by
      intro y; field_simp] using
      (integrable_exp_neg_sub_norm_sq_div ht one_pos x).const_mul (2 + a⁻¹)
  refine hbase.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  have hexp_ge : a * ‖x - y‖ ^ 2 ≤ Real.exp (a * ‖x - y‖ ^ 2) := by
    linarith [Real.add_one_le_exp (a * ‖x - y‖ ^ 2)]
  have hnorm_sq : ‖x - y‖ + 1 ≤ 2 + ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have hmul : ‖x - y‖ ^ 2 ≤ a⁻¹ * Real.exp (a * ‖x - y‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.2 ha.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  have h2_le : 2 ≤ 2 * Real.exp (a * ‖x - y‖ ^ 2) := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ a * ‖x - y‖ ^ 2)]
  have h1 : ‖x - y‖ + 1 ≤ (2 + a⁻¹) * Real.exp (a * ‖x - y‖ ^ 2) := by
    linarith [show (2 + a⁻¹) * Real.exp (a * ‖x - y‖ ^ 2) =
      2 * Real.exp (a * ‖x - y‖ ^ 2) + a⁻¹ * Real.exp (a * ‖x - y‖ ^ 2) by ring]
  calc (‖x - y‖ + 1) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2)
      ≤ ((2 + a⁻¹) * Real.exp (a * ‖x - y‖ ^ 2)) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 + a⁻¹) * Real.exp (-a * ‖x - y‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_diffusionKernel_smul {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦
      Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) • y) volume := by
  have ha : 0 < (8 * T * t)⁻¹ := by positivity
  have hdom := (norm_add_one_mul_exp_neg_sq_integrable ha x).const_mul (‖x‖ + 1)
  have hmeas : AEStronglyMeasurable (fun y : Euc(d) ↦
      Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) • y) volume :=
    ((Real.continuous_exp.comp ((hG_cont.neg.div_const T).sub
      (((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * T * t)))).smul
        continuous_id).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hy_bd : ‖y‖ ≤ (‖x‖ + 1) * (‖x - y‖ + 1) := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have hexp_le : Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) ≤
      Real.exp (-(2 * (8 * T * t)⁻¹) * ‖x - y‖ ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have hGy : -G y / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hG0 y)) hT.le
    have h1 : -(2 * (8 * T * t)⁻¹) * ‖x - y‖ ^ 2 = -(‖x - y‖ ^ 2 / (4 * T * t)) := by ring
    have h2 : ‖x - y‖ ^ 2 / (4 * T * t) ≤ ‖x - y‖ ^ 2 / (2 * T * t) := by gcongr; linarith
    linarith
  calc Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) * ‖y‖
      ≤ Real.exp (-(2 * (8 * T * t)⁻¹) * ‖x - y‖ ^ 2) * ((‖x‖ + 1) * (‖x - y‖ + 1)) :=
        mul_le_mul hexp_le hy_bd (norm_nonneg y) (Real.exp_pos _).le
    _ = (‖x‖ + 1) * ((‖x - y‖ + 1) * Real.exp (-(2 * (8 * T * t)⁻¹) * ‖x - y‖ ^ 2)) := by ring

/-- **Tweedie / MMSE gradient formula** (`prop:diffusion_gradient`, `main.tex:1138-1151`): for
continuous nonnegative $G$ and $t, T > 0$, `diffusionPotential G t T` is Fréchet differentiable
everywhere with gradient
$$\nabla G_T^t(x) = \frac{1}{t}\Bigl(x - \mathbb{E}_{Y \sim \rho_T(\cdot \mid x)}[Y]\Bigr).$$ -/
theorem hasGradientAt_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {t T : ℝ}
    (hG_cont : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t) (hT : 0 < T) (x : Euc(d)) :
    HasGradientAt (diffusionPotential G t T)
      (t⁻¹ • (x - (∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)))⁻¹ •
        ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)) • y)) x := by
  let F : Euc(d) → Euc(d) → ℝ := fun z y ↦ Real.exp (-G y / T - ‖z - y‖ ^ 2 / (2 * T * t))
  let F' : Euc(d) → Euc(d) → (Euc(d) →L[ℝ] ℝ) := fun z y ↦
    innerSL ℝ ((-(T * t)⁻¹ * F z y) • (z - y))
  let a : ℝ := (8 * T * t)⁻¹
  have ha : 0 < a := by positivity
  let bound : Euc(d) → ℝ := fun y ↦
    ((T * t)⁻¹ * Real.exp (1 / (2 * T * t))) *
      ((‖x - y‖ + 1) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2))
  have hdiff : ∀ z y : Euc(d), HasFDerivAt (fun w ↦ F w y) (F' z y) z := fun z y ↦ by
    have hnorm : HasFDerivAt (fun w : Euc(d) ↦ ‖w - y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (z - y))) z := by
      refine ((hasStrictFDerivAt_norm_sq (z - y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)).congr_fderiv ?_
      ext w; simp [innerSL_apply_apply]
    have hexp_arg : HasFDerivAt (fun w : Euc(d) ↦ -G y / T - ‖w - y‖ ^ 2 / (2 * T * t))
        (innerSL ℝ (-(T * t)⁻¹ • (z - y))) z := by
      rw [show (fun w : Euc(d) ↦ -G y / T - ‖w - y‖ ^ 2 / (2 * T * t)) =
          fun w : Euc(d) ↦ -G y / T - (2 * T * t)⁻¹ * ‖w - y‖ ^ 2 by
        funext w; ring]
      refine ((hnorm.const_mul (2 * T * t)⁻¹).const_sub (-G y / T)).congr_fderiv ?_
      ext w; simp only [neg_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]; field_simp
    refine hexp_arg.exp.congr_fderiv ?_
    ext w; simp only [F, F', smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hZ_fderiv : HasFDerivAt (fun z ↦ ∫ y : Euc(d), F z y) (∫ y : Euc(d), F' x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
      (.of_forall fun z ↦ (integrable_diffusionKernel hG_cont hG0 ht hT z).aestronglyMeasurable)
      (integrable_diffusionKernel hG_cont hG0 ht hT x) ?_ ?_
      ((norm_add_one_mul_exp_neg_sq_integrable ha x).const_mul
        ((T * t)⁻¹ * Real.exp (1 / (2 * T * t))))
      (.of_forall fun y z _ ↦ hdiff z y)
    · have hcontF : Continuous (F x) := Real.continuous_exp.comp
        ((hG_cont.neg.div_const T).sub (((continuous_const.sub continuous_id).norm.pow 2).div_const
          (2 * T * t)))
      exact ((InnerProductSpace.toDual ℝ (Euc(d))).continuous.comp
        ((continuous_const.mul hcontF).smul
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine .of_forall fun y z hz ↦ ?_
      have hz_closed : z ∈ Metric.closedBall x 1 := Metric.ball_subset_closedBall hz
      have hz_norm : ‖z - y‖ ≤ ‖x - y‖ + 1 := by
        have hx_dist : ‖z - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_closed
        calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
          _ ≤ 1 + ‖x - y‖ := add_le_add hx_dist le_rfl
          _ = ‖x - y‖ + 1 := add_comm _ _
      have hF_le : F z y ≤ Real.exp (1 / (2 * T * t)) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2) := by
        have hsq := half_norm_sq_sub_one_le hz_closed y
        have hGy : -G y / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hG0 y)) hT.le
        have h2 : (‖x - y‖ ^ 2 / 2 - 1) / (2 * T * t) ≤ ‖z - y‖ ^ 2 / (2 * T * t) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have h3 : (‖x - y‖ ^ 2 / 2 - 1) / (2 * T * t) =
            2 * a * ‖x - y‖ ^ 2 - 1 / (2 * T * t) := by dsimp [a]; field_simp; ring
        have h1 : -G y / T - ‖z - y‖ ^ 2 / (2 * T * t) ≤
            1 / (2 * T * t) + -(2 * a) * ‖x - y‖ ^ 2 := by linarith
        exact (Real.exp_le_exp.2 h1).trans_eq (Real.exp_add _ _)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [show F' z y w = ⟪(-(T * t)⁻¹ * F z y) • (z - y), w⟫ by rfl, Real.norm_eq_abs,
        real_inner_smul_left, abs_mul, abs_mul, abs_neg,
        abs_of_pos (inv_pos.2 (mul_pos hT ht)), abs_of_pos (Real.exp_pos _)]
      calc (T * t)⁻¹ * F z y * |⟪z - y, w⟫|
          ≤ (T * t)⁻¹ * F z y * (‖z - y‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ (T * t)⁻¹ * (Real.exp (1 / (2 * T * t)) * Real.exp (-(2 * a) * ‖x - y‖ ^ 2)) *
              ((‖x - y‖ + 1) * ‖w‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hF_le (by positivity))
              (mul_le_mul_of_nonneg_right hz_norm (norm_nonneg w)) (by positivity) (by positivity)
        _ = bound y * ‖w‖ := by dsimp [bound]; ring
  have h_vec_eq : (fun y : Euc(d) ↦ (-(T * t)⁻¹ * F x y) • (x - y)) =
      fun y : Euc(d) ↦ (-(T * t)⁻¹) • (F x y • x - F x y • y) := by
    funext y; simp only [smul_sub, smul_smul]
  have h_int_sub : Integrable (fun y : Euc(d) ↦ F x y • x - F x y • y) volume :=
    ((integrable_diffusionKernel hG_cont hG0 ht hT x).smul_const x).sub
      (integrable_diffusionKernel_smul hG_cont hG0 ht hT x)
  have hint_vec : Integrable (fun y : Euc(d) ↦ (-(T * t)⁻¹ * F x y) • (x - y)) volume :=
    h_vec_eq ▸ h_int_sub.smul (-(T * t)⁻¹)
  let L_dual : Euc(d) →L[ℝ] (Euc(d) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (Euc(d))).toContinuousLinearMap
  have hcomm : ∫ y : Euc(d), F' x y = L_dual (∫ y : Euc(d), (-(T * t)⁻¹ * F x y) • (x - y)) :=
    L_dual.integral_comp_comm hint_vec
  have hZ_grad : HasFDerivAt (fun z ↦ ∫ y : Euc(d), F z y)
      (InnerProductSpace.toDual ℝ (Euc(d)) (∫ y : Euc(d), (-(T * t)⁻¹ * F x y) • (x - y))) x :=
    hcomm ▸ hZ_fderiv
  let c : ℝ := ((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹
  have hc_pos : 0 < c := inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
  have hZ_pos : 0 < ∫ y : Euc(d), F x y := integral_diffusionKernel_pos hG_cont hG0 ht hT x
  have hlog_fd : HasFDerivAt (fun z ↦ -T * Real.log (c * ∫ y : Euc(d), F z y))
      ((-T * (c * ∫ y : Euc(d), F x y)⁻¹ * c) •
        InnerProductSpace.toDual ℝ (Euc(d)) (∫ y : Euc(d), (-(T * t)⁻¹ * F x y) • (x - y))) x := by
    refine (((hZ_grad.const_mul c).log (mul_pos hc_pos hZ_pos).ne').const_mul (-T)).congr_fderiv ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have hsplit_int : ∫ y : Euc(d), (-(T * t)⁻¹ * F x y) • (x - y) =
      (-(T * t)⁻¹) • ((∫ y : Euc(d), F x y) • x - ∫ y : Euc(d), F x y • y) := by
    rw [h_vec_eq, integral_smul,
      integral_sub ((integrable_diffusionKernel hG_cont hG0 ht hT x).smul_const x)
        (integrable_diffusionKernel_smul hG_cont hG0 ht hT x),
      integral_smul_const]
  have hZne : ∫ y : Euc(d), F x y ≠ 0 := hZ_pos.ne'
  have hcne : c ≠ 0 := hc_pos.ne'
  have hcoef1 : (-T * (c * ∫ y : Euc(d), F x y)⁻¹ * c) * -(T * t)⁻¹ * ∫ y : Euc(d), F x y =
      t⁻¹ := by field_simp
  have hcoef2 : (-T * (c * ∫ y : Euc(d), F x y)⁻¹ * c) * -(T * t)⁻¹ =
      t⁻¹ * (∫ y : Euc(d), F x y)⁻¹ := by field_simp
  rw [show diffusionPotential G t T = fun z ↦ -T * Real.log (c * ∫ y : Euc(d), F z y) from
    funext fun z ↦ diffusionPotential_def G t T z, hasGradientAt_iff_hasFDerivAt]
  refine hlog_fd.congr_fderiv ?_
  rw [← map_smul, hsplit_int, smul_smul]
  congr 1
  conv_lhs => rw [smul_sub, smul_smul, hcoef1, hcoef2, ← smul_smul, ← smul_sub]

private lemma quadratic_coercivity_of_isWeaklyConvex {d : ℕ} {ρG t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht : 0 < t) (hρt : 0 < 1 - ρG * t)
    (x y : Euc(d)) :
    moreauEnv G t x + ((t⁻¹ - ρG) / 2) * ‖y - proxSel G t x‖ ^ 2 ≤
      G y + ‖x - y‖ ^ 2 / (2 * t) := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  have hργ : 0 < 1 - ρG * ((Real.toNNReal t : ℝ≥0) : ℝ) := by
    simpa [Real.coe_toNNReal t ht.le] using hρt
  let p : Euc(d) := proxSel G t x
  have hp_eq : p = TauCeti.proximalMap (fun z ↦ (G z : EReal)) (Real.toNNReal t) x :=
    proxSel_eq_proximalMap_small_t hG ht hρt x
  have hp_mem : p ∈ proxSet G t x := by
    rw [proxSet_eq_singleton_small_t hG ht hρt x]; exact mem_singleton _
  have hcl := NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hG hG_cont htnn hργ x
  rw [← hp_eq, Real.coe_toNNReal t ht.le] at hcl
  have hsub := hG.subgradient_le hG_cont hcl y
  have hsq : ‖x - y‖ ^ 2 / (2 * t) =
      ‖x - p‖ ^ 2 / (2 * t) - ⟪t⁻¹ • (x - p), y - p⟫ + ‖y - p‖ ^ 2 / (2 * t) := by
    have h1 : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
    rw [h1, real_inner_smul_left]; field_simp
  rw [moreauEnv_eq_of_mem_proxSet ht hp_mem]
  linarith [show ‖y - p‖ ^ 2 / (2 * t) - ρG / 2 * ‖y - p‖ ^ 2 =
    ((t⁻¹ - ρG) / 2) * ‖y - p‖ ^ 2 by field_simp]

private lemma tendsto_tail_norm_exp_nhdsGT_zero {d : ℕ} {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    Tendsto (fun T : ℝ ↦ ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
      ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2 + (C * ν ^ 2 / 2)) / T)) (𝓝[>] 0) (𝓝 0) := by
  let ε : ℝ := C * ν ^ 2 / 2
  let bound : Euc(d) → ℝ := fun z ↦ ‖z‖ * Real.exp (-(C / 2) * ‖z‖ ^ 2)
  have hbound_int : IntegrableOn bound (Metric.ball (0 : Euc(d)) ν)ᶜ volume := by
    have hdom := norm_add_one_mul_exp_neg_sq_integrable (a := C / 4) (by positivity) (0 : Euc(d))
    refine (hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)).integrableOn
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    have h1 : ‖z‖ ≤ ‖(0 : Euc(d)) - z‖ + 1 := by rw [zero_sub, norm_neg]; linarith
    rw [show -(2 * (C / 4)) * ‖(0 : Euc(d)) - z‖ ^ 2 = -(C / 2) * ‖z‖ ^ 2 by
      rw [zero_sub, norm_neg]; ring]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  suffices Tendsto (fun T : ℝ ↦ ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
      ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2 + (C * ν ^ 2 / 2)) / T)) (𝓝[>] 0)
      (𝓝 (∫ _ in (Metric.ball (0 : Euc(d)) ν)ᶜ, (0 : ℝ))) by
    simpa only [integral_zero] using this
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine .of_forall fun T ↦ ?_
    exact (continuous_norm.mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).div_const
        T))).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with T ⟨hT0, hT1⟩
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz_ge : ν ≤ ‖z‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hz_sq : ν ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hν.le hz_ge 2
    have hnum_neg : -C * ‖z‖ ^ 2 + ε ≤ -(C / 2) * ‖z‖ ^ 2 := by
      have : ε ≤ (C / 2) * ‖z‖ ^ 2 := by dsimp [ε]; nlinarith
      linarith
    have hdiv_le : (-C * ‖z‖ ^ 2 + ε) / T ≤ -(C / 2) * ‖z‖ ^ 2 := by
      have h2 : (-C * ‖z‖ ^ 2 + ε) / T ≤ -(C / 2) * ‖z‖ ^ 2 / T :=
        div_le_div_of_nonneg_right hnum_neg hT0.le
      have h3 : -(C / 2) * ‖z‖ ^ 2 / T ≤ -(C / 2) * ‖z‖ ^ 2 := by
        have hnn : 0 ≤ (C / 2) * ‖z‖ ^ 2 := mul_nonneg (half_pos hC).le (sq_nonneg ‖z‖)
        rw [div_le_iff₀ hT0]
        linarith [mul_le_mul_of_nonneg_left hT1 hnn]
      exact h2.trans h3
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hdiv_le) (norm_nonneg z)
  · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz_ge : ν ≤ ‖z‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hz_sq : ν ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hν.le hz_ge 2
    have hpos : 0 < (C / 2) * ‖z‖ ^ 2 := mul_pos (half_pos hC) (pow_pos (hν.trans_le hz_ge) 2)
    have hnum_neg : -C * ‖z‖ ^ 2 + ε < 0 := by
      have : ε ≤ (C / 2) * ‖z‖ ^ 2 := by dsimp [ε]; nlinarith
      linarith
    have hdiv_tend : Tendsto (fun T : ℝ ↦ (-C * ‖z‖ ^ 2 + ε) / T) (𝓝[>] 0) atBot := by
      rw [show (fun T : ℝ ↦ (-C * ‖z‖ ^ 2 + ε) / T) =
          fun T : ℝ ↦ (-C * ‖z‖ ^ 2 + ε) * T⁻¹ from rfl]
      exact Tendsto.const_mul_atTop_of_neg hnum_neg tendsto_inv_nhdsGT_zero
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hdiv_tend)

private lemma gradient_diffusionPotential_sub_norm_le {d : ℕ} {G : Euc(d) → ℝ} {ρG t T ν ε : ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hG0 : ∀ y, 0 ≤ G y)
    (ht : 0 < t) (hρt : 0 < 1 - ρG * t) (hT : 0 < T) (hν : 0 < ν)
    (x : Euc(d)) {S : Set (Euc(d))} (hSm : MeasurableSet S) (hS_pos : 0 < volume S)
    (hS_lt : volume S < ⊤)
    (hS_sub : ∀ y ∈ S, G y + ‖x - y‖ ^ 2 / (2 * t) ≤ moreauEnv G t x + ε) :
    ‖gradient (diffusionPotential G t T) x - gradient (moreauEnv G t) x‖ ≤
      ν / t + t⁻¹ * (volume S).toReal⁻¹ * ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
        ‖z‖ * Real.exp ((-((t⁻¹ - ρG) / 2) * ‖z‖ ^ 2 + ε) / T) := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  let p : Euc(d) := proxSel G t x
  let K : Euc(d) → ℝ := fun y ↦ Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))
  let Z : ℝ := ∫ y : Euc(d), K y
  have hZ_pos : 0 < Z := integral_diffusionKernel_pos hG_cont hG0 ht hT x
  have hK_int : Integrable K volume := integrable_diffusionKernel hG_cont hG0 ht hT x
  have hKy_int := integrable_diffusionKernel_smul hG_cont hG0 ht hT x
  have hKp_int : Integrable (fun y : Euc(d) ↦ K y • p) volume := hK_int.smul_const p
  have hgrad_T := (hasGradientAt_diffusionPotential hG_cont hG0 ht hT x).gradient
  have hgrad_M := (hasGradientAt_moreauEnv_small_t hG ht hρt x).gradient
  have hdiff_eq : gradient (diffusionPotential G t T) x - gradient (moreauEnv G t) x =
      (t⁻¹ * Z⁻¹) • ∫ y : Euc(d), K y • (p - y) := by
    rw [hgrad_T, hgrad_M, ← smul_sub, mul_smul]
    congr 1
    have hp_eq : p = Z⁻¹ • ∫ y : Euc(d), K y • p := by
      rw [integral_smul_const, smul_smul, inv_mul_cancel₀ hZ_pos.ne', one_smul]
    calc (x - Z⁻¹ • ∫ y : Euc(d), K y • y) - (x - p)
        = p - Z⁻¹ • ∫ y : Euc(d), K y • y := by abel
      _ = Z⁻¹ • (∫ y : Euc(d), K y • p) - Z⁻¹ • (∫ y : Euc(d), K y • y) := by
          conv_lhs => rw [hp_eq]
      _ = Z⁻¹ • ((∫ y : Euc(d), K y • p) - (∫ y : Euc(d), K y • y)) := by rw [← smul_sub]
      _ = Z⁻¹ • ∫ y : Euc(d), K y • (p - y) := by
          rw [← integral_sub hKp_int hKy_int]
          congr 1
          exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [K]; rw [smul_sub])
  have hnorm_le : ‖gradient (diffusionPotential G t T) x - gradient (moreauEnv G t) x‖ ≤
      t⁻¹ * Z⁻¹ * ∫ y : Euc(d), K y * ‖y - p‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 ht.le)
      (inv_nonneg.2 hZ_pos.le))]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (inv_nonneg.2 ht.le) (inv_nonneg.2 hZ_pos.le))
    calc ‖∫ y : Euc(d), K y • (p - y)‖
        ≤ ∫ y : Euc(d), ‖K y • (p - y)‖ := norm_integral_le_integral_norm _
      _ = ∫ y : Euc(d), K y * ‖y - p‖ := integral_congr_ae (.of_forall fun y ↦ by
          simp only [K, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sub_rev])
  have hKnorm_int : Integrable (fun y : Euc(d) ↦ K y * ‖y - p‖) volume :=
    ((hKy_int.sub hKp_int).norm).congr (.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hsplit := (integral_add_compl (s := Metric.ball p ν) measurableSet_ball hKnorm_int).symm
  have hball_le : ∫ y in Metric.ball p ν, K y * ‖y - p‖ ≤ ν * Z := by
    have h1 : ∫ y in Metric.ball p ν, K y * ‖y - p‖ ≤ ∫ y in Metric.ball p ν, ν * K y := by
      refine setIntegral_mono_on hKnorm_int.integrableOn (hK_int.const_mul ν).integrableOn
        measurableSet_ball fun y hy ↦ ?_
      have hy_lt : ‖y - p‖ < ν := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      rw [mul_comm ν (K y)]
      exact mul_le_mul_of_nonneg_left hy_lt.le (Real.exp_pos _).le
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hK_int (.of_forall fun _ ↦ (Real.exp_pos _).le)) hν.le)
  have hterm1 : t⁻¹ * Z⁻¹ * ∫ y in Metric.ball p ν, K y * ‖y - p‖ ≤ ν / t := by
    calc t⁻¹ * Z⁻¹ * ∫ y in Metric.ball p ν, K y * ‖y - p‖
        ≤ t⁻¹ * Z⁻¹ * (ν * Z) := mul_le_mul_of_nonneg_left hball_le (by positivity)
      _ = ν / t := by field_simp [hZ_pos.ne']
  have hZ_lo := integral_diffusionKernel_ge_of_sublevel hG_cont hG0 ht hT x hSm hS_lt hS_sub
  have hvol_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hZ_inv_le : Z⁻¹ ≤ (volume S).toReal⁻¹ * Real.exp ((moreauEnv G t x + ε) / T) := by
    have h2 := inv_anti₀ (mul_pos hvol_pos (Real.exp_pos _)) hZ_lo
    rw [mul_inv, ← Real.exp_neg, show -(-(moreauEnv G t x + ε) / T) =
      (moreauEnv G t x + ε) / T by ring] at h2
    exact h2
  let C : ℝ := (t⁻¹ - ρG) / 2
  have hC_pos : 0 < C := by
    have h1 : ρG < t⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ ht).mpr (by linarith)
    dsimp [C]; linarith
  have htail_le : ∫ y in (Metric.ball p ν)ᶜ, K y * ‖y - p‖ ≤
      Real.exp (-moreauEnv G t x / T) *
        ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T) := by
    have hcoerc : ∀ y : Euc(d),
        K y * ‖y - p‖ ≤ Real.exp (-moreauEnv G t x / T) *
          (‖y - p‖ * Real.exp ((-C * ‖y - p‖ ^ 2) / T)) := fun y ↦ by
      have hq := quadratic_coercivity_of_isWeaklyConvex hG ht hρt x y
      have harg : -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) ≤
          -moreauEnv G t x / T + (-C * ‖y - p‖ ^ 2) / T := by
        have h1 := div_le_div_of_nonneg_right (neg_le_neg hq) hT.le
        rw [show -(G y + ‖x - y‖ ^ 2 / (2 * t)) / T = -G y / T - ‖x - y‖ ^ 2 / (2 * T * t) by ring,
          show -(moreauEnv G t x + C * ‖y - p‖ ^ 2) / T =
            -moreauEnv G t x / T + (-C * ‖y - p‖ ^ 2) / T by ring] at h1
        exact h1
      have hexp := (Real.exp_le_exp.2 harg).trans_eq (Real.exp_add _ _)
      linarith [mul_le_mul_of_nonneg_right hexp (norm_nonneg (y - p))]
    have hint_rhs : Integrable (fun z : Euc(d) ↦ ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T)) volume := by
      have hdom := norm_add_one_mul_exp_neg_sq_integrable
        (a := C / (2 * T)) (by positivity) (0 : Euc(d))
      refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      have h1 : ‖z‖ ≤ ‖(0 : Euc(d)) - z‖ + 1 := by rw [zero_sub, norm_neg]; linarith
      rw [show -(2 * (C / (2 * T))) * ‖(0 : Euc(d)) - z‖ ^ 2 = (-C * ‖z‖ ^ 2) / T by
        rw [zero_sub, norm_neg]; ring]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hmono := setIntegral_mono_on (s := (Metric.ball p ν)ᶜ) hKnorm_int.integrableOn
      ((hint_rhs.comp_sub_right p).const_mul (Real.exp (-moreauEnv G t x / T))).integrableOn
      measurableSet_ball.compl (fun y _ ↦ hcoerc y)
    rw [integral_const_mul] at hmono
    have hshift_set : ∫ y in (Metric.ball p ν)ᶜ, ‖y - p‖ * Real.exp ((-C * ‖y - p‖ ^ 2) / T) =
        ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T) := by
      rw [← integral_indicator measurableSet_ball.compl,
        ← integral_indicator measurableSet_ball.compl]
      have hind : (fun y : Euc(d) ↦ (Metric.ball p ν)ᶜ.indicator
          (fun w ↦ ‖w - p‖ * Real.exp ((-C * ‖w - p‖ ^ 2) / T)) y) =
          fun y : Euc(d) ↦ (Metric.ball (0 : Euc(d)) ν)ᶜ.indicator
            (fun z ↦ ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T)) (y - p) := by
        funext y
        have hmem : y - p ∈ (Metric.ball (0 : Euc(d)) ν)ᶜ ↔ y ∈ (Metric.ball p ν)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
        by_cases hy : y ∈ (Metric.ball p ν)ᶜ
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
      rw [hind]
      exact integral_sub_right_eq_self _ p
    rwa [hshift_set] at hmono
  have h_move_exp : Real.exp ((moreauEnv G t x + ε) / T) * Real.exp (-moreauEnv G t x / T) *
      ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T) =
      ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2 + ε) / T) := by
    rw [← Real.exp_add, show (moreauEnv G t x + ε) / T + -moreauEnv G t x / T = ε / T by ring,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun z _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hterm2 : t⁻¹ * Z⁻¹ * ∫ y in (Metric.ball p ν)ᶜ, K y * ‖y - p‖ ≤
      t⁻¹ * (volume S).toReal⁻¹ * ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
        ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2 + ε) / T) := by
    have h1 := mul_le_mul hZ_inv_le htail_le
      (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by positivity)
    rw [show ((volume S).toReal⁻¹ * Real.exp ((moreauEnv G t x + ε) / T)) *
        (Real.exp (-moreauEnv G t x / T) *
          ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T)) =
        (volume S).toReal⁻¹ *
          (Real.exp ((moreauEnv G t x + ε) / T) * Real.exp (-moreauEnv G t x / T) *
            ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ, ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2) / T)) by ring,
      h_move_exp] at h1
    calc t⁻¹ * Z⁻¹ * ∫ y in (Metric.ball p ν)ᶜ, K y * ‖y - p‖
        = t⁻¹ * (Z⁻¹ * ∫ y in (Metric.ball p ν)ᶜ, K y * ‖y - p‖) := by ring
      _ ≤ t⁻¹ * ((volume S).toReal⁻¹ * ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
            ‖z‖ * Real.exp ((-C * ‖z‖ ^ 2 + ε) / T)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)
      _ = _ := by ring
  rw [hsplit, mul_add] at hnorm_le
  exact hnorm_le.trans (add_le_add hterm1 hterm2)

/-- **Pointwise zero-temperature score convergence** (`prop:diffusion_gradient`,
`main.tex:1132-1178`, repaired with $\rho_G t < 1$): if $G \ge 0$ is $\rho_G$-weakly convex
($\rho_G > 0$) and $0 < t < 1 / \rho_G$, then $\nabla G_T^t(x) \to \nabla M_G^t(x)$ as
$T \to 0^+$ at every $x \in \mathbb{R}^d$. -/
theorem tendsto_gradient_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {ρG t : ℝ} (hρG : 0 < ρG)
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hG0 : ∀ y, 0 ≤ G y) (ht : 0 < t)
    (hρt : t < 1 / ρG) (x : Euc(d)) :
    Tendsto (fun T ↦ gradient (diffusionPotential G t T) x) (𝓝[>] 0)
      (𝓝 (gradient (moreauEnv G t) x)) := by
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have hρt_pos : 0 < 1 - ρG * t := by
    have : ρG * t < 1 := (lt_div_iff₀' hρG).1 hρt; linarith
  have hC_pos : 0 < (t⁻¹ - ρG) / 2 := by
    have : ρG < t⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ ht).mpr (by linarith)
    linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let ν : ℝ := t * (η / 2)
  have hν : 0 < ν := by positivity
  let ε : ℝ := ((t⁻¹ - ρG) / 2) * ν ^ 2 / 2
  obtain ⟨hSm, hS_pos, hS_lt, hS_sub⟩ :=
    sublevel_measure_pos_lt_top hG_cont hG0 ht (by positivity : 0 < ε) x
  let S := {y : Euc(d) | G y + ‖x - y‖ ^ 2 / (2 * t) < moreauEnv G t x + ε}
  have htail := (tendsto_tail_norm_exp_nhdsGT_zero (d := d) hC_pos hν).const_mul
    (t⁻¹ * (volume S).toReal⁻¹)
  rw [mul_zero] at htail
  have hev := Filter.inter_mem self_mem_nhdsWithin (htail.eventually (Iio_mem_nhds (half_pos hη)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, hδ_pos, fun T hT_pos hT_dist ↦ ?_⟩
  obtain ⟨hT, htail_lt⟩ := hδ ⟨hT_dist, hT_pos⟩
  change t⁻¹ * (volume S).toReal⁻¹ * ∫ z in (Metric.ball (0 : Euc(d)) ν)ᶜ,
      ‖z‖ * Real.exp ((-((t⁻¹ - ρG) / 2) * ‖z‖ ^ 2 + ε) / T) < η / 2 at htail_lt
  dsimp only [S] at htail_lt
  have hbd := gradient_diffusionPotential_sub_norm_le hG hG0 ht hρt_pos hT hν x hSm hS_pos hS_lt
    hS_sub
  rw [dist_eq_norm]
  have hνt : ν / t = η / 2 := by dsimp [ν]; field_simp
  linarith

/-- **Compact-uniform zero-temperature score convergence** (`prop:diffusion_gradient`,
`main.tex:1135, 1176`, repaired with $\rho_G t < 1$): if additionally $G$ is differentiable with
locally Lipschitz gradient $\nabla G$, then $\nabla G_T^t \to \nabla M_G^t$ uniformly on every
compact set $K \subset \mathbb{R}^d$ as $T \to 0^+$. -/
theorem tendstoUniformlyOn_gradient_diffusionPotential {d : ℕ} {G : Euc(d) → ℝ} {ρG t : ℝ}
    (hρG : 0 < ρG) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hG0 : ∀ y, 0 ≤ G y)
    (ht : 0 < t) (hρt : t < 1 / ρG)
    (hG_grad : ∀ x, HasGradientAt G (gradient G x) x)
    (hG_lip : LocallyLipschitz (gradient G)) {K : Set (Euc(d))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun T x ↦ gradient (diffusionPotential G t T) x)
      (gradient (moreauEnv G t)) (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact .of_forall fun _ _ hx ↦ hx.elim
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hG
  have hρt_pos : 0 < 1 - ρG * t := by
    have : ρG * t < 1 := (lt_div_iff₀' hρG).1 hρt; linarith
  have hC_pos : 0 < (t⁻¹ - ρG) / 2 := by
    have : ρG < t⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ ht).mpr (by linarith)
    linarith
  let ν : ℝ := t * (η / 2)
  have hν : 0 < ν := by positivity
  let ε : ℝ := ((t⁻¹ - ρG) / 2) * ν ^ 2 / 2
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_uniform_ball_sublevel_of_isCompact
    hG0 ht hG_grad hG_lip hK hKne (by positivity : 0 < ε)
  let v₀ : ℝ := (volume (Metric.ball (0 : Euc(d)) r)).toReal
  have htail := (tendsto_tail_norm_exp_nhdsGT_zero (d := d) hC_pos hν).const_mul (t⁻¹ * v₀⁻¹)
  rw [mul_zero] at htail
  filter_upwards [self_mem_nhdsWithin,
    htail.eventually (Iio_mem_nhds (half_pos hη))] with T hT htail_lt
  intro x hx
  obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hG0 ht x
  have hbd := gradient_diffusionPotential_sub_norm_le hG hG0 ht hρt_pos hT hν x
    measurableSet_ball (Metric.measure_ball_pos volume p hr_pos) measure_ball_lt_top
    (hr_sub x hx p hp)
  rw [show (volume (Metric.ball p r)).toReal = v₀ by
    dsimp [v₀]; rw [Measure.addHaar_ball_center volume p r]] at hbd
  rw [dist_eq_norm, norm_sub_rev]
  have hνt : ν / t = η / 2 := by dsimp [ν]; field_simp
  linarith

end GradientConvergence

end Papers.arxiv_2503_22258
