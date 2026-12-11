/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.InformationTheory.Entropy.Differential
import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.Probability.Gaussian.MatrixBallBarrier
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Information-Theoretic Distortion Lower Bounds

Formalizes the information-theoretic lower bounds of Section 2.2 (`sec:slb`) and Section 3.3
(`sec:lower_bound`) of `arXiv:2504.19874v1`:

1. **Lemma 2 (`lem_slb`)**: `lemma_slb_pointwise`, `lemma_slb`, and `lemma_slb_uniformBall` prove
   the exact $d$-dimensional Euclidean Shannon Lower Bound
   $D(p_X, B) \ge \frac{d}{2\pi e} 2^{(2/d)(h_2(X) - B)}$ for any absolutely continuous source on
   $\mathbb{R}^d$ with finite differential entropy (via the Gibbs free-energy variational
   principle), together with its exact unit-ball specialization.
2. **Spherical-cap measure bound**: `uniformSphereMeasure_cap_le` establishes that every Euclidean
   ball of radius $\delta \in [0, 1)$ covers at most $\frac{1}{2} \delta^{d-1}$ of the uniform
   measure on $S^{d-1}$ (for every $d \ge 2$).
3. **Repaired Lemma 3 (`lemma_slb_random_sphere_repaired`)**: Because $S^{d-1}$ is
   $(d - 1)$-dimensional and has $d$-dimensional Lebesgue measure zero, literal Lemma 3
   ($D(B) \ge 2^{-2B/d}$) fails at finite $d$ (see `Counterexamples.lean`). We prove the true
   $(d - 1)$-dimensional spherical rate-distortion lower bound
   $D(B) \ge \frac{d - 1}{2e} \Gamma((d + 1)/2)^{-2/(d-1)} 2^{-2B/(d-1)}$ for all $d \ge 2$,
   $B \ge 0$.
4. **Repaired Theorem 3 (`theorem_lower_bound_repaired`, `theorem_lower_bound_zeroBit`)**: For
   every $d \ge 2$, $b \ge 1$, and measurable randomized $b$-bit quantizer on $S^{d-1}$, there
   exist hard vectors $x, y \in S^{d-1}$ with
   $D_{\mathrm{mse}} \ge \frac{d-1}{d+1} 2^{-2(b-1)/(d-1)} 4^{-b}$ and
   $D_{\mathrm{prod}} \ge \frac{1}{d} \frac{d-1}{d+1} 2^{-2(b-1)/(d-1)} 4^{-b}$, whose leading
   dimension-dependent factor converges to $1$ as $d \to \infty$
   (`tendsto_lower_bound_repaired_factor`), recovering the paper's asymptotic constants $4^{-b}$
   and $d^{-1} 4^{-b}$. For $b = 0$, the exact lower bounds $D_{\mathrm{mse}} \ge 1$ and
   $D_{\mathrm{prod}} \ge 1/d$ hold for all $d \ge 1$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_19874

/-! ### Section 1: Lemma 2 — Euclidean Shannon Lower Bound (`lem_slb`) -/

/-- The $d$-dimensional MSE distortion-rate function
$D(p_X, B) := \inf \{ \mathbb{E}[\|X - Y\|_2^2] : I_2(X; Y) \le B \}$
(Lemma 2 of `arXiv:2504.19874v1`). -/
def mseDistortionRate {d : ℕ} (pX : Measure (EuclideanSpace ℝ (Fin d))) (B : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure P ∧ P.fst = pX ∧
      InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B ∧
      Integrable (fun p ↦ ‖p.1 - p.2‖ ^ 2) P ∧
      D = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂P}

/-- **Lemma 2 (`lem_slb`, pointwise coupling form) of `arXiv:2504.19874v1`**:
For every $d \ge 1$, $B \ge 0$, and joint probability law $P$ on $\mathbb{R}^d \times \mathbb{R}^d$
whose first marginal $P_X = P.\mathrm{fst}$ has a Lebesgue density with finite base-2 differential
entropy $h_2(X) = (-\int f_X \log f_X) / \log 2$ and satisfies $I_2(X; Y) \le B$,
$$
\mathbb{E}[\|X - Y\|_2^2] \ge \frac{d}{2\pi e} \cdot 2^{(2/d)(h_2(X) - B)}.
$$ -/
theorem lemma_slb_pointwise {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P]
    (habs : P.fst ≪ volume)
    (hlog_int : Integrable
      (fun x ↦ (P.fst.rnDeriv volume x).toReal * Real.log (P.fst.rnDeriv volume x).toReal)
      volume)
    (hI : InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B)
    (hD_int : Integrable (fun p ↦ ‖p.1 - p.2‖ ^ 2) P) :
    let hNat := -∫ x, (P.fst.rnDeriv volume x).toReal *
      Real.log (P.fst.rnDeriv volume x).toReal ∂volume
    let hBits := hNat / Real.log 2
    ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (2 : ℝ) ^ ((2 / (d : ℝ)) * (hBits - B)) ≤
      ∫ p, ‖p.1 - p.2‖ ^ 2 ∂P := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (P.fst.rnDeriv volume x).toReal
  set hNat : ℝ := -∫ x, f x * Real.log (f x) ∂volume
  set hBits : ℝ := hNat / Real.log 2
  set D : ℝ := ∫ p, ‖p.1 - p.2‖ ^ 2 ∂P
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
  -- Step 1: Convert `bitMutualInfo P ≤ ofReal B` to finite KL bound `klDiv P (P.fst × P.snd)`.
  have hkl_le : klDiv P (P.fst.prod P.snd) ≤ ENNReal.ofReal (B * Real.log 2) := by
    rw [← mutualInfo_def]
    rw [bitMutualInfo_def] at hI
    have hpos : ENNReal.ofReal (Real.log 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlog2_pos).ne'
    have htop : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := mul_le_mul_of_nonneg_right hI (zero_le (a := ENNReal.ofReal (Real.log 2)))
    rw [ENNReal.div_mul_cancel hpos htop, ← ENNReal.ofReal_mul hB] at hmul
    exact hmul
  have hkl_ne_top : klDiv P (P.fst.prod P.snd) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_toReal : (klDiv P (P.fst.prod P.snd)).toReal ≤ B * Real.log 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg hB hlog2_pos.le)] at h1
  -- Density positivity `P.fst`-a.e. and integrability of `log ∘ f` under `P.fst`.
  have hdens_eq : volume.withDensity (P.fst.rnDeriv volume) = P.fst :=
    Measure.withDensity_rnDeriv_eq P.fst volume habs
  have hrn_lt_top : ∀ᵐ x ∂volume, P.fst.rnDeriv volume x < ⊤ :=
    Measure.rnDeriv_lt_top P.fst volume
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv P.fst volume).ennreal_toReal
  have hf_pos_ae : ∀ᵐ x ∂P.fst, 0 < f x := by
    rw [← hdens_eq, ae_withDensity_iff (Measure.measurable_rnDeriv P.fst volume)]
    filter_upwards [hrn_lt_top] with x hx hne
    exact ENNReal.toReal_pos hne hx.ne
  have hlogf_int : Integrable (fun x ↦ Real.log (f x)) P.fst := by
    refine ⟨(Real.measurable_log.comp hf_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← hdens_eq, lintegral_withDensity_eq_lintegral_mul
      (g := fun x ↦ ‖Real.log (f x)‖ₑ) _
      (Measure.measurable_rnDeriv P.fst volume)
      (Real.measurable_log.comp hf_meas).eNorm]
    have heq : (fun x ↦ P.fst.rnDeriv volume x * ‖Real.log (f x)‖ₑ) =ᵐ[volume]
        (fun x ↦ ‖f x * Real.log (f x)‖ₑ) := by
      filter_upwards [hrn_lt_top] with x hx
      rw [eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    simp only [Pi.mul_apply]
    rw [lintegral_congr_ae heq]
    exact hlog_int.2
  have hlogf_val : ∫ x, Real.log (f x) ∂P.fst = -hNat := by
    rw [← hdens_eq, integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv P.fst volume) hrn_lt_top]
    simp only [smul_eq_mul, hNat, neg_neg]
    rfl
  -- Step 2: For every `t > 0`, apply the Gibbs free-energy lower bound to `P.fst × P.snd` and `P`.
  have hgibbs : ∀ t : ℝ, 0 < t →
      0 ≤ (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) + D / (2 * t ^ 2) - hNat +
        B * Real.log 2 := by
    intro t ht
    let C : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      if f p.1 = 0 then 0 else
        (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) + ‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2) +
          Real.log (f p.1)
    have hC_meas : Measurable C := by
      refine Measurable.ite
        (measurableSet_eq_fun (hf_meas.comp measurable_fst) measurable_const)
        measurable_const ?_
      refine (measurable_const.add ?_).add
        (Real.measurable_log.comp (hf_meas.comp measurable_fst))
      exact (((measurable_fst.sub measurable_snd).norm).pow_const 2).div_const _
    have hst_pos : 0 < Real.sqrt (2 * Real.pi) * t :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) ht
    -- Bound `∫⁻ p, ofReal (exp (-C p)) d(P.fst × P.snd) ≤ 1`.
    have hlint_le : ∫⁻ p, ENNReal.ofReal (Real.exp (-C p)) ∂(P.fst.prod P.snd) ≤ 1 := by
      rw [MeasureTheory.lintegral_prod_symm
        (f := fun p ↦ ENNReal.ofReal (Real.exp (-C p)))
        (Real.measurable_exp.comp hC_meas.neg).ennreal_ofReal.aemeasurable]
      have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
          ∫⁻ x, ENNReal.ofReal (Real.exp (-C (x, y))) ∂P.fst ≤ 1 := by
        intro y
        rw [← hdens_eq, lintegral_withDensity_eq_lintegral_mul
          (g := fun x ↦ ENNReal.ofReal (Real.exp (-C (x, y)))) _
          (Measure.measurable_rnDeriv P.fst volume)
          ((Real.measurable_exp.comp hC_meas.neg).ennreal_ofReal.comp
            (measurable_id.prodMk measurable_const))]
        have hgauss_int := PaperLib.ProbabilityTheory.integrable_exp_neg_norm_sq_div d ht
        have hgauss_val := PaperLib.ProbabilityTheory.integral_exp_neg_norm_sq_div d ht
        have hpt : ∀ᵐ x ∂volume,
            P.fst.rnDeriv volume x * ENNReal.ofReal (Real.exp (-C (x, y))) ≤
              ENNReal.ofReal (((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹ *
                Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) := by
          filter_upwards [hrn_lt_top] with x hx
          dsimp only [C]
          by_cases hfx : f x = 0
          · have hrn0 : P.fst.rnDeriv volume x = 0 := by
              have hiff := ENNReal.toReal_eq_zero_iff (x := P.fst.rnDeriv volume x)
              exact (hiff.mp hfx).resolve_right hx.ne
            rw [hrn0, zero_mul]
            exact zero_le
          · rw [ite_eq_right hfx]
            have hfx_pos : 0 < f x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hfx)
            have hrn_eq : P.fst.rnDeriv volume x = ENNReal.ofReal (f x) :=
              (ENNReal.ofReal_toReal hx.ne).symm
            rw [hrn_eq, ← ENNReal.ofReal_mul hfx_pos.le]
            apply le_of_eq
            congr 1
            have hexp_eval : Real.exp (-((d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) +
                ‖x - y‖ ^ 2 / (2 * t ^ 2) + Real.log (f x))) =
                ((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹ *
                  Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (f x)⁻¹ := by
              rw [show -((d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) +
                  ‖x - y‖ ^ 2 / (2 * t ^ 2) + Real.log (f x)) =
                  -((d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t)) +
                  (-‖x - y‖ ^ 2 / (2 * t ^ 2)) + (-Real.log (f x)) by ring,
                Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_nat_mul, Real.exp_log hst_pos, Real.exp_log hfx_pos]
            rw [hexp_eval]
            field_simp [hfx_pos.ne']
        refine (lintegral_mono_ae hpt).trans ?_
        have htrans : ∫⁻ x, ENNReal.ofReal (((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹ *
              Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂volume =
            ∫⁻ z, ENNReal.ofReal (((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹ *
              Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) ∂volume :=
          lintegral_sub_right_eq_self
            (fun z ↦ ENNReal.ofReal (((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹ *
              Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)))) y
        rw [htrans]
        have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hgauss_int.const_mul ((Real.sqrt (2 * Real.pi) * t) ^ d)⁻¹)
          (Eventually.of_forall fun z ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
        rw [← hboch, integral_const_mul, hgauss_val, inv_mul_cancel₀ (pow_pos hst_pos d).ne',
          ENNReal.ofReal_one]
      calc
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (-C (x, y))) ∂P.fst ∂P.snd
          ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂P.snd := lintegral_mono hinner
        _ = 1 := by simp
    have hexp_int : Integrable (fun p ↦ Real.exp (-C p)) (P.fst.prod P.snd) := by
      refine ⟨(Real.measurable_exp.comp hC_meas.neg).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact lt_of_le_of_lt hlint_le ENNReal.one_lt_top
    have hexp_int_pos : 0 < ∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp_int]
      have hsupp : Function.support (fun p ↦ Real.exp (-C p)) = Set.univ := by
        ext p; simp [(Real.exp_pos _).ne']
      rw [hsupp, measure_univ]
      exact zero_lt_one
    have hexp_int_le : ∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd) ≤ 1 := by
      have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hexp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have h1 : ENNReal.ofReal (∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd)) ≤ ENNReal.ofReal 1 := by
        rw [hboch, ENNReal.ofReal_one]; exact hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
    -- Show `C` equals the full sum `P`-a.e., hence is `P`-integrable with exact integral.
    have hf_pos_P : ∀ᵐ p ∂P, 0 < f p.1 := by
      have hmp : MeasurePreserving Prod.fst P P.fst :=
        ⟨measurable_fst, rfl⟩
      exact hmp.quasiMeasurePreserving.ae hf_pos_ae
    have hlogf_P_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.log (f p.1)) P :=
      (integrable_map_measure (Real.measurable_log.comp hf_meas).aestronglyMeasurable
        measurable_fst.aemeasurable).mp hlogf_int
    have hlogf_P_val : ∫ p, Real.log (f p.1) ∂P = -hNat := by
      rw [← hlogf_val, Measure.fst, integral_map (f := fun x ↦ Real.log (f x))
        measurable_fst.aemeasurable
        (Real.measurable_log.comp hf_meas).aestronglyMeasurable]
    have hC_ae : C =ᵐ[P] fun p ↦ (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) +
        ‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2) + Real.log (f p.1) := by
      filter_upwards [hf_pos_P] with p hp
      dsimp only [C]
      rw [ite_eq_right hp.ne']
    have h12_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) +
          ‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) P :=
      (integrable_const _).add (hD_int.div_const _)
    have hsum_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) +
          ‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2) + Real.log (f p.1)) P :=
      h12_int.add hlogf_P_int
    have hC_int : Integrable C P := hsum_int.congr hC_ae.symm
    have hC_val : ∫ p, C p ∂P =
        (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) + D / (2 * t ^ 2) - hNat := by
      rw [integral_congr_ae hC_ae,
        integral_add h12_int hlogf_P_int,
        integral_add (integrable_const _) (hD_int.div_const _),
        integral_const, probReal_univ, one_smul, integral_div, hlogf_P_val]
      ring
    have hfe := neg_log_integral_exp_neg_le_gibbsFreeEnergy (P.fst.prod P.snd) P
      hkl_ne_top hexp_int hC_int
    rw [gibbsFreeEnergy_apply, hC_val] at hfe
    have hneg_log_nn : 0 ≤ -Real.log (∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd)) :=
      neg_nonneg.mpr (Real.log_nonpos hexp_int_pos.le hexp_int_le)
    linarith
  -- Step 3: Rule out `D = 0` and optimize `t = √(D / d)`.
  have hD_pos : 0 < D := by
    rcases hD_nn.eq_or_lt with hD0 | hpos
    · exfalso
      let t₀ : ℝ := Real.exp ((hNat - B * Real.log 2 - 1) / (d : ℝ)) / Real.sqrt (2 * Real.pi)
      have ht₀ : 0 < t₀ := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
      have h0 := hgibbs t₀ ht₀
      have hprod : Real.sqrt (2 * Real.pi) * t₀ =
          Real.exp ((hNat - B * Real.log 2 - 1) / (d : ℝ)) := by
        dsimp only [t₀]
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [← hD0, zero_div, add_zero, hprod, Real.log_exp,
        mul_div_cancel₀ _ hd_pos.ne'] at h0
      linarith
    · exact hpos
  let t : ℝ := Real.sqrt (D / (d : ℝ))
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hD_pos hd_pos)
  have hopt := hgibbs t ht
  have ht2 : t ^ 2 = D / (d : ℝ) := Real.sq_sqrt (div_nonneg hD_pos.le hd_pos.le)
  have hterm : D / (2 * t ^ 2) = (d : ℝ) / 2 := by
    rw [ht2]
    field_simp [hD_pos.ne', hd_pos.ne']
  have hsqrt_prod : Real.sqrt (2 * Real.pi) * t = Real.sqrt (2 * Real.pi * D / (d : ℝ)) := by
    dsimp only [t]
    rw [← Real.sqrt_mul (by positivity), mul_div_assoc]
  have hlog_comb :
      (d : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * t) + D / (2 * t ^ 2) =
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) := by
    rw [hsqrt_prod, hterm, Real.log_sqrt (by positivity)]
    have h1 : Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) =
        Real.log (2 * Real.pi * D / (d : ℝ)) + 1 := by
      have hrew : 2 * Real.pi * Real.exp 1 * D / (d : ℝ) =
          (2 * Real.pi * D / (d : ℝ)) * Real.exp 1 := by ring
      rw [hrew, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [h1]
    ring
  rw [hlog_comb] at hopt
  have hlog_ge : (2 / (d : ℝ)) * (hNat - B * Real.log 2) ≤
      Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) := by
    have h1 : hNat - B * Real.log 2 ≤
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity)
    refine h2.trans_eq ?_
    field_simp [hd_pos.ne']
  have hexp_ge := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (by positivity)] at hexp_ge
  have hpow2 : Real.exp ((2 / (d : ℝ)) * (hNat - B * Real.log 2)) =
      (2 : ℝ) ^ ((2 / (d : ℝ)) * (hBits - B)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [hBits]
    field_simp [hlog2_pos.ne']
  rw [hpow2] at hexp_ge
  have hscale : (0 : ℝ) < (d : ℝ) / (2 * Real.pi * Real.exp 1) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hexp_ge hscale.le
  refine hfin.trans_eq ?_
  field_simp [hd_pos.ne', Real.pi_pos.ne', (Real.exp_pos 1).ne']

/-- **Lemma 2 (`lem_slb`) of `arXiv:2504.19874v1`**:
For every $d \ge 1$, $B \ge 0$, and probability distribution $p_X$ on $\mathbb{R}^d$ with a
Lebesgue density, finite differential entropy $h_2(X)$, and finite second moment
$\mathbb{E}[\|X\|_2^2] < \infty$,
$$
D(p_X, B) \ge \frac{d}{2\pi e} \cdot 2^{(2/d)(h_2(X) - B)}.
$$ -/
theorem lemma_slb {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (pX : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pX]
    (habs : pX ≪ volume)
    (hlog_int : Integrable
      (fun x ↦ (pX.rnDeriv volume x).toReal * Real.log (pX.rnDeriv volume x).toReal) volume)
    (hsq_int : Integrable (fun x ↦ ‖x‖ ^ 2) pX) :
    let hNat := -∫ x, (pX.rnDeriv volume x).toReal * Real.log (pX.rnDeriv volume x).toReal ∂volume
    let hBits := hNat / Real.log 2
    ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (2 : ℝ) ^ ((2 / (d : ℝ)) * (hBits - B)) ≤
      mseDistortionRate pX B := by
  dsimp only
  unfold mseDistortionRate
  refine le_csInf ?_ ?_
  · -- Nonemptiness via the trivial independent coupling `pX × δ₀` (mutual information `0 ≤ B`).
    let P₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      pX.prod (Measure.dirac 0)
    have hfst : P₀.fst = pX := Measure.fst_prod
    have hI0 : bitMutualInfo P₀ ≤ ENNReal.ofReal B := by
      simp [P₀]
    have hD0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - p.2‖ ^ 2) P₀ := by
      have hae : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2)
          =ᵐ[P₀] fun p ↦ ‖p.1‖ ^ 2 := by
        have hdir : ∀ᵐ y ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin d))), y = 0 := by
          rw [ae_iff]; simp
        have hprod : ∀ᵐ p ∂P₀, p.2 = 0 := by
          have hmp : MeasurePreserving Prod.snd P₀ (Measure.dirac 0) :=
            ⟨measurable_snd, Measure.snd_prod⟩
          exact hmp.quasiMeasurePreserving.ae hdir
        filter_upwards [hprod] with p hp
        rw [hp, sub_zero]
      exact (hsq_int.comp_fst (Measure.dirac 0)).congr hae.symm
    exact ⟨∫ p, ‖p.1 - p.2‖ ^ 2 ∂P₀, P₀, inferInstance, hfst, hI0, hD0, rfl⟩
  · rintro D ⟨P, hprob, hfst, hI, hD_int, rfl⟩
    have h1 := lemma_slb_pointwise hd hB P (hfst ▸ habs) (hfst ▸ hlog_int) hI hD_int
    simpa only [hfst] using h1

/-- Uniform probability measure on the open Euclidean unit ball `Metric.ball 0 1 ⊆ ℝ^d`. -/
def uniformUnitBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem uniformUnitBallMeasure_eq (d : ℕ) :
    uniformUnitBallMeasure d =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rfl

instance instIsProbabilityMeasureUniformUnitBall (d : ℕ) :
    IsProbabilityMeasure (uniformUnitBallMeasure d) := by
  constructor
  rw [uniformUnitBallMeasure_eq, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul]
  have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := by
    have h : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Metric.volume_real_unitBall_euclideanSpace]; exact Metric.unitBallVolume_pos d
    intro h0; simp [Measure.real, h0] at h
  have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  exact ENNReal.inv_mul_cancel hpos htop

/-- **Unit-ball corollary of Lemma 2**:
Unlike the zero-volume sphere $S^{d-1}$, the $d$-dimensional Euclidean unit ball $B^d$ has
positive volume $\omega_d = \mathrm{Metric.unitBallVolume}\ d$ and finite differential entropy
$h_2(X) = \log_2 \omega_d$, so Lemma 2 yields
$$
D(\mathrm{Unif}(B^d), B) \ge \frac{d}{2\pi e} \cdot \omega_d^{2/d} \cdot 2^{-2B/d}.
$$ -/
theorem lemma_slb_uniformBall {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B) :
    ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Metric.unitBallVolume d) ^ (2 / (d : ℝ)) *
        (2 : ℝ) ^ (-(2 * B / (d : ℝ))) ≤
      mseDistortionRate (uniformUnitBallMeasure d) B := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hvol_real : volume.real S = Metric.unitBallVolume d :=
    Metric.volume_real_unitBall_euclideanSpace d
  have hvol_pos : 0 < Metric.unitBallVolume d := Metric.unitBallVolume_pos d
  have hvol_lt_top : volume S < ⊤ := measure_ball_lt_top
  have hvol_eq : volume S = ENNReal.ofReal (Metric.unitBallVolume d) := by
    rw [← hvol_real, Measure.real, ENNReal.ofReal_toReal hvol_lt_top.ne]
  have hvol_ne0 : volume S ≠ 0 := by
    rw [hvol_eq]; exact (ENNReal.ofReal_pos.mpr hvol_pos).ne'
  have hμ_dens : uniformUnitBallMeasure d =
      volume.withDensity (S.indicator fun _ ↦ (volume S)⁻¹) := by
    rw [uniformUnitBallMeasure_eq, withDensity_indicator measurableSet_ball,
      withDensity_const]
  have habs : uniformUnitBallMeasure d ≪ volume := by
    rw [hμ_dens]; exact withDensity_absolutelyContinuous _ _
  have hrn_ae : (uniformUnitBallMeasure d).rnDeriv volume =ᵐ[volume]
      S.indicator fun _ ↦ (volume S)⁻¹ := by
    rw [hμ_dens]
    exact Measure.rnDeriv_withDensity volume
      (measurable_const.indicator measurableSet_ball)
  have htoReal_ae : (fun x ↦ ((uniformUnitBallMeasure d).rnDeriv volume x).toReal) =ᵐ[volume]
      S.indicator fun _ ↦ (Metric.unitBallVolume d)⁻¹ := by
    filter_upwards [hrn_ae] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, hvol_eq, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hvol_pos.le]
    · simp only [Set.indicator_of_notMem hxS, ENNReal.toReal_zero]
  have hprod_ae :
      (fun x ↦ ((uniformUnitBallMeasure d).rnDeriv volume x).toReal *
        Real.log ((uniformUnitBallMeasure d).rnDeriv volume x).toReal) =ᵐ[volume]
      S.indicator (fun _ ↦ (Metric.unitBallVolume d)⁻¹ * Real.log (Metric.unitBallVolume d)⁻¹) := by
    filter_upwards [htoReal_ae] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_mem hxS]
    · simp [Set.indicator_of_notMem hxS]
  have hlog_int : Integrable
      (fun x ↦ ((uniformUnitBallMeasure d).rnDeriv volume x).toReal *
        Real.log ((uniformUnitBallMeasure d).rnDeriv volume x).toReal) volume := by
    refine Integrable.congr ?_ hprod_ae.symm
    exact (integrableOn_const hvol_lt_top.ne).integrable_indicator measurableSet_ball
  have hlog_val :
      -∫ x, ((uniformUnitBallMeasure d).rnDeriv volume x).toReal *
          Real.log ((uniformUnitBallMeasure d).rnDeriv volume x).toReal ∂volume =
        Real.log (Metric.unitBallVolume d) := by
    rw [integral_congr_ae hprod_ae, integral_indicator measurableSet_ball,
      setIntegral_const, smul_eq_mul, hvol_real, Real.log_inv]
    field_simp [hvol_pos.ne']
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (uniformUnitBallMeasure d) := by
    refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
    have hae_S : ∀ᵐ x ∂(uniformUnitBallMeasure d), x ∈ S := by
      rw [ae_iff, uniformUnitBallMeasure_eq, FunLike.coe_smul, Pi.smul_apply,
        Measure.restrict_apply' measurableSet_ball]
      have h0 : {a | a ∉ S} ∩ Metric.ball 0 1 = ∅ := by ext x; simp [S]
      rw [h0, measure_empty, smul_zero]
    filter_upwards [hae_S] with x hx
    have hx1 : ‖x‖ < 1 := by simpa [S, Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hslb := lemma_slb hd hB (uniformUnitBallMeasure d) habs hlog_int hsq_int
  dsimp only at hslb
  rw [hlog_val] at hslb
  refine le_trans ?_ hslb
  apply le_of_eq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_assoc]
  congr 1
  rw [Real.rpow_def_of_pos hvol_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  congr 1
  field_simp [hd_pos.ne', hlog2_pos.ne']
  ring

/-! ### Section 2: Sharp Spherical-Cap Measure Upper Bound -/

/-- Exact trigonometric cap integral upper bound: for every `d ≥ 2` and `0 < δ < 1`,
`∫_0^{arcsin δ} (sin θ)^(d - 2) dθ ≤ δ^(d - 1) * ∫_0^{π/2} (sin θ)^(d - 2) dθ`. -/
private lemma integral_sin_pow_arcsin_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ θ in (0 : ℝ)..Real.arcsin δ, Real.sin θ ^ (d - 2) ≤
      δ ^ (d - 1) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (d - 2) := by
  let φ : ℝ → ℝ := fun t ↦ Real.arcsin (δ * Real.sin t)
  let φ' : ℝ → ℝ := fun t ↦ δ * Real.cos t / Real.sqrt (1 - (δ * Real.sin t) ^ 2)
  have hdenom_pos : ∀ t : ℝ, 0 < 1 - (δ * Real.sin t) ^ 2 := fun t ↦ by
    have hsin : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
    have hδ2 : δ ^ 2 < 1 := by nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.sin t)]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ δ * Real.sin s) (δ * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul δ
    have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (δ * Real.sin t) ^ 2)) (δ * Real.sin t) :=
      Real.hasDerivAt_arcsin (by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t])
        (by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t])
    have hc : HasDerivAt φ (1 / Real.sqrt (1 - (δ * Real.sin t) ^ 2) * (δ * Real.cos t)) t := by
      simpa only [φ, Function.comp_def] using h2.comp t h1
    rwa [show 1 / Real.sqrt (1 - (δ * Real.sin t) ^ 2) * (δ * Real.cos t) = φ' t by
      dsimp only [φ']; ring] at hc
  have hφ_cont : ContinuousOn φ (uIcc 0 (Real.pi / 2)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_half : φ (Real.pi / 2) = Real.arcsin δ := by simp [φ]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := φ) (f' := φ') (g := fun θ ↦ Real.sin θ ^ (d - 2)) (a := (0 : ℝ)) (b := Real.pi / 2)
    hφ_cont
    (fun t _ ↦ hφ_deriv t)
    (fun t ht ↦ by
      rw [min_eq_left hpi2, max_eq_right hpi2] at ht
      have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2.le⟩
      dsimp only [φ']
      exact div_nonneg (mul_nonneg hδ0.le hcos) (Real.sqrt_nonneg _))
  rw [hφ_0, hφ_half] at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hpi2 ?_ ?_ fun t ht ↦ ?_
  · have hφ'_cont : Continuous φ' :=
      ((continuous_const.mul Real.continuous_cos).div
        (Real.continuous_sqrt.comp (by fun_prop)) fun t ↦ (Real.sqrt_pos.mpr (hdenom_pos t)).ne')
    have hcomp_cont : Continuous (fun t ↦ φ' t • (Real.sin (φ t)) ^ (d - 2)) :=
      hφ'_cont.smul ((Real.continuous_sin.comp (continuous_iff_continuousAt.mpr fun t ↦
        (hφ_deriv t).continuousAt)).pow (d - 2))
    exact hcomp_cont.intervalIntegrable _ _
  · exact (continuous_const.mul (Real.continuous_sin.pow (d - 2))).intervalIntegrable _ _
  · dsimp only [Function.comp_apply, smul_eq_mul]
    have hsin_φ : Real.sin (φ t) = δ * Real.sin t :=
      Real.sin_arcsin (by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t])
        (by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t])
    rw [hsin_φ, mul_pow]
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    have hcos_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
    have hφ'_le : φ' t ≤ δ := by
      dsimp only [φ']
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (hdenom_pos t))]
      have hcos_le : Real.cos t ≤ Real.sqrt (1 - (δ * Real.sin t) ^ 2) := by
        rw [← Real.sqrt_sq hcos_nn]
        refine Real.sqrt_le_sqrt ?_
        have h1 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
        rw [h1, mul_pow]
        nlinarith [sq_nonneg (Real.sin t)]
      nlinarith
    have hpow : δ * δ ^ (d - 2) = δ ^ (d - 1) := by
      rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
    calc
      φ' t * (δ ^ (d - 2) * Real.sin t ^ (d - 2))
        ≤ δ * (δ ^ (d - 2) * Real.sin t ^ (d - 2)) :=
          mul_le_mul_of_nonneg_right hφ'_le
            (mul_nonneg (pow_nonneg hδ0.le _) (pow_nonneg hsin_nn _))
      _ = (δ * δ ^ (d - 2)) * Real.sin t ^ (d - 2) := by ring
      _ = δ ^ (d - 1) * Real.sin t ^ (d - 2) := by rw [hpow]

/-- **Spherical-cap measure bound**:
For every dimension `d ≥ 2`, every center `c : ℝ^d` (including `c = 0`), and every radius
`δ ∈ [0, 1)`, the uniform sphere measure of `{x ∈ S^{d-1} | ‖x - c‖ ≤ δ}` is at most
`(1 / 2) * δ ^ (d - 1)`. -/
theorem uniformSphereMeasure_cap_le {d : ℕ} (hd : 2 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ δ} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ (d - 1)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hempty : {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - 0‖ ≤ δ} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, sub_zero, not_le]
      rw [mem_sphere_zero_iff_norm.mp x.2]; exact hδ1
    rw [hempty, measure_empty]
    exact zero_le
  · have hr_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖c‖⁻¹ • c, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          inv_mul_cancel₀ hr_pos.ne'])⟩
    -- Every `x ∈ S^{d-1}` with `‖x - c‖ ≤ δ` lies in `closedSphericalCap u (√(1 - δ²))`.
    have hsub : {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ δ} ⊆
        Metric.closedSphericalCap u.1 (Real.sqrt (1 - δ ^ 2)) := by
      intro x hx
      rw [Metric.mem_closedSphericalCap]
      have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      have hsq : ‖x.1 - c‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      rw [norm_sub_sq_real, hxnorm, one_pow] at hsq
      have hinner : ⟪x.1, c⟫ = ‖c‖ * ⟪x.1, u.1⟫ := by
        dsimp only [u]
        rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      rw [hinner] at hsq
      have h1δ : 0 ≤ 1 - δ ^ 2 := by nlinarith
      have ham : 2 * ‖c‖ * Real.sqrt (1 - δ ^ 2) ≤ 1 - δ ^ 2 + ‖c‖ ^ 2 := by
        have hsq' := sq_nonneg (‖c‖ - Real.sqrt (1 - δ ^ 2))
        have hr2 := Real.sq_sqrt h1δ
        nlinarith
      nlinarith
    refine (measure_mono hsub).trans ?_
    rcases hδ0.eq_or_lt with rfl | hδ_pos
    · -- `δ = 0`: `closedSphericalCap u 1 = {u}`, measure `0` since `d ≥ 2`.
      have hsing : Metric.closedSphericalCap u.1 (Real.sqrt (1 - (0 : ℝ) ^ 2)) = {u} := by
        ext x
        simp only [Metric.mem_closedSphericalCap, sq, mul_zero, sub_zero, Real.sqrt_one,
          mem_singleton_iff]
        constructor
        · intro hx
          have hnorm_sub : ‖x.1 - u.1‖ ^ 2 ≤ 0 := by
            rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2,
              mem_sphere_zero_iff_norm.mp u.2]
            linarith
          have hz : ‖x.1 - u.1‖ = 0 := by nlinarith [norm_nonneg (x.1 - u.1)]
          exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hz))
        · rintro rfl
          rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
      rw [hsing, TauCeti.Probability.uniformSphereMeasure_singleton (by
        rw [finrank_euclideanSpace_fin]; exact hd)]
      exact zero_le
    · -- `0 < δ < 1`: use `uniformSphereMeasure_real_closedSphericalCap` at `r = arcsin δ`.
      let r : ℝ := Real.arcsin δ
      have hr_pos' : 0 < r := Real.arcsin_pos.mpr hδ_pos
      have hr_le : r ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two δ
      have hcos_r : Real.cos r = Real.sqrt (1 - δ ^ 2) := Real.cos_arcsin δ
      rw [← hcos_r]
      have hfin : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          (Metric.closedSphericalCap u.1 (Real.cos r)) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
          (Metric.closedSphericalCap u.1 (Real.cos r)) ≤ (1 / 2 : ℝ) * δ ^ (d - 1)
      rw [MeasureTheory.uniformSphereMeasure_real_closedSphericalCap hd u
        ⟨hr_pos'.le, hr_le.trans (by linarith [Real.pi_pos])⟩]
      -- Evaluate `sphereZonalNormConst d * ∫_0^{π/2} sin^{d-2} θ dθ = 1/2` via hemisphere.
      have hhemi : MeasureTheory.sphereZonalNormConst d *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (d - 2) = 1 / 2 := by
        have h1 := MeasureTheory.uniformSphereMeasure_real_closedSphericalCap hd u
          (r := Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [Real.cos_pi_div_two] at h1
        rw [← h1]
        have heq : Metric.closedSphericalCap u.1 0 = Metric.closedHemisphere u.1 := by
          ext x; simp [Metric.mem_closedSphericalCap, Metric.mem_closedHemisphere]
        rw [heq, Measure.real,
          TauCeti.Probability.uniformSphereMeasure_closedHemisphere
            (by rw [finrank_euclideanSpace_fin]; exact hd)
            (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num))]
        norm_num
      have hconst_pos := MeasureTheory.sphereZonalNormConst_pos hd
      calc
        MeasureTheory.sphereZonalNormConst d * ∫ θ in (0 : ℝ)..r, Real.sin θ ^ (d - 2)
          ≤ MeasureTheory.sphereZonalNormConst d *
              (δ ^ (d - 1) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (d - 2)) :=
            mul_le_mul_of_nonneg_left (integral_sin_pow_arcsin_le hd hδ_pos hδ1) hconst_pos.le
        _ = (MeasureTheory.sphereZonalNormConst d *
              ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (d - 2)) * δ ^ (d - 1) := by ring
        _ = (1 / 2 : ℝ) * δ ^ (d - 1) := by rw [hhemi]

/-- Unconditional spherical-cap measure bound for ALL `δ ≥ 0` and `d ≥ 2`:
`uniformSphereMeasure {x | ‖x - c‖ ≤ δ} ≤ ENNReal.ofReal (δ ^ (d - 1))`. -/
theorem uniformSphereMeasure_cap_le_pow {d : ℕ} (hd : 2 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ δ} ≤
      ENNReal.ofReal (δ ^ (d - 1)) := by
  by_cases hδ1 : δ < 1
  · refine (uniformSphereMeasure_cap_le hd c hδ0 hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ δ ^ (d - 1) := pow_nonneg hδ0 _
    linarith
  · push Not at hδ1
    have : NeZero d := ⟨by omega⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    calc
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ δ}
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (δ ^ (d - 1)) :=
          ENNReal.ofReal_le_ofReal (one_le_pow₀ hδ1)

/-! ### Section 3: Repaired Lemma 3 — Spherical Rate-Distortion Lower Bound -/

/-- **Repaired Lemma 3 (`lem_slb_random_sphere`)**:
For every dimension `d ≥ 2`, bit budget `B ≥ 0`, and joint probability measure `P` on
`S^{d-1} × ℝ^d` whose first marginal is `uniformSphereMeasure` and whose base-2 mutual information
satisfies `I_2(X; Y) ≤ B`,
$$
\mathbb{E}[\|X - Y\|_2^2] \ge
  \frac{d - 1}{2e} \cdot \Gamma\!\left(\frac{d + 1}{2}\right)^{-2/(d - 1)} \cdot 2^{-2B / (d - 1)}.
$$
The leading factor `((d - 1) / (2e)) * Γ((d + 1)/2)^{-2/(d-1)}` converges to `1` as `d → ∞`, while
the exponent `-2B / (d - 1)` reflects the true `(d - 1)`-dimensionality of `S^{d-1}` (fixing the
finite-dimensional error in literal Lemma 3; see `Counterexamples.lean`). -/
theorem lemma_slb_random_sphere_repaired {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (P : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P]
    (hfst : P.fst = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hI : InformationTheory.bitMutualInfo P ≤ ENNReal.ofReal B)
    (hD_int : Integrable (fun p ↦ ‖p.1.1 - p.2‖ ^ 2) P) :
    ((d : ℝ) - 1) / (2 * Real.exp 1) *
        (Real.Gamma (((d : ℝ) + 1) / 2)) ^ (-(2 / ((d : ℝ) - 1))) *
        (2 : ℝ) ^ (-(2 * B / ((d : ℝ) - 1))) ≤
      ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set D : ℝ := ∫ p, ‖p.1.1 - p.2‖ ^ 2 ∂P
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
  have hkl_le : klDiv P (P.fst.prod P.snd) ≤ ENNReal.ofReal (B * Real.log 2) := by
    rw [← mutualInfo_def]
    rw [bitMutualInfo_def] at hI
    have hpos : ENNReal.ofReal (Real.log 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlog2_pos).ne'
    have htop : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := mul_le_mul_of_nonneg_right hI (zero_le (a := ENNReal.ofReal (Real.log 2)))
    rw [ENNReal.div_mul_cancel hpos htop, ← ENNReal.ofReal_mul hB] at hmul
    exact hmul
  have hkl_ne_top : klDiv P (P.fst.prod P.snd) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_toReal : (klDiv P (P.fst.prod P.snd)).toReal ≤ B * Real.log 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg hB hlog2_pos.le)] at h1
  -- Laplace transform bound on the sphere: for every `c ∈ ℝ^d` and `lam > 0`,
  -- `∫ x, exp (-lam * ‖x - c‖²) dσ ≤ lam ^ (-(d-1)/2) * Γ((d+1)/2)`.
  have hlaplace : ∀ (lam : ℝ), 0 < lam → ∀ c : EuclideanSpace ℝ (Fin d),
      ∫⁻ x, ENNReal.ofReal (Real.exp (-lam * ‖x.1 - c‖ ^ 2)) ∂σ ≤
        ENNReal.ofReal (lam ^ (-(((d : ℝ) - 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    intro lam hlam c
    -- Write `exp (-a) = ∫_{u > 0} 1_{a ≤ u} exp (-u) du` and swap integrals by Tonelli.
    have hexp_tail : ∀ a : ℝ, 0 ≤ a →
        ENNReal.ofReal (Real.exp (-a)) =
          ∫⁻ u in Ioi (0 : ℝ), if a ≤ u then ENNReal.ofReal (Real.exp (-u)) else 0 := by
      intro a ha
      have hset : (fun u : ℝ ↦ if a ≤ u then ENNReal.ofReal (Real.exp (-u)) else 0) =
          (Ici a).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) := by
        funext u; simp [Set.indicator]
      rw [hset, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hinter : (Ici a ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi a := by
        rw [ae_eq_set]
        constructor
        · have hsub : (Ici a ∩ Ioi (0 : ℝ)) \ Ioi a ⊆ {a} := by
            intro u ⟨⟨hu1, _⟩, hu2⟩
            simp only [mem_Ioi, not_lt] at hu2
            exact mem_singleton_iff.mpr (le_antisymm hu2 hu1)
          exact measure_mono_null hsub (measure_singleton a)
        · have hsub : Ioi a \ (Ici a ∩ Ioi (0 : ℝ)) = ∅ := by
            ext u
            simp only [Set.mem_sdiff, mem_Ioi, mem_inter_iff, mem_Ici, mem_empty_iff_false,
              iff_false]
            rintro ⟨hu, hnot⟩
            exact hnot ⟨hu.le, ha.trans_lt hu⟩
          rw [hsub, measure_empty]
      rw [Measure.restrict_congr_set hinter]
      have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi a) volume := by
        have h1 := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
        simpa using h1
      have hval_exp : ∫ u in Ioi a, Real.exp (-u) = Real.exp (-a) := by
        have h1 := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
        simpa using h1
      rw [← hval_exp, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hpt_eq : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (Real.exp (-lam * ‖x.1 - c‖ ^ 2)) =
          ∫⁻ u in Ioi (0 : ℝ),
            if lam * ‖x.1 - c‖ ^ 2 ≤ u then ENNReal.ofReal (Real.exp (-u)) else 0 := fun x ↦ by
      rw [show -lam * ‖x.1 - c‖ ^ 2 = -(lam * ‖x.1 - c‖ ^ 2) by ring]
      exact hexp_tail (lam * ‖x.1 - c‖ ^ 2) (mul_nonneg hlam.le (sq_nonneg _))
    simp_rw [hpt_eq]
    have hmeas_prod : Measurable
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          if lam * ‖p.1.1 - c‖ ^ 2 ≤ p.2 then ENNReal.ofReal (Real.exp (-p.2)) else 0) :=
      Measurable.ite (measurableSet_le
        (measurable_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2).measurable
          |>.comp measurable_fst) measurable_snd)
        (Real.measurable_exp.comp measurable_snd.neg).ennreal_ofReal measurable_const
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod.aemeasurable]
    -- Inner integral over `x ∈ S^{d-1}` is `exp (-u) * σ {x | ‖x - c‖ ≤ √(u / lam)}`.
    have hinner_le : ∀ u : ℝ, u ∈ Ioi (0 : ℝ) →
        (∫⁻ x, (if lam * ‖x.1 - c‖ ^ 2 ≤ u then ENNReal.ofReal (Real.exp (-u)) else 0) ∂σ) ≤
          ENNReal.ofReal (lam ^ (-(((d : ℝ) - 1) / 2)) *
            (Real.exp (-u) * u ^ (((d : ℝ) - 1) / 2))) := by
      intro u hu
      have hu_pos : 0 < u := hu
      have hset_eq : (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            if lam * ‖x.1 - c‖ ^ 2 ≤ u then ENNReal.ofReal (Real.exp (-u)) else 0) =
          {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ Real.sqrt (u / lam)}.indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-u))) := by
        funext x
        have hiff : lam * ‖x.1 - c‖ ^ 2 ≤ u ↔ ‖x.1 - c‖ ≤ Real.sqrt (u / lam) := by
          rw [Real.le_sqrt (norm_nonneg _) (div_nonneg hu_pos.le hlam.le), le_div_iff₀' hlam]
        simp [Set.indicator, hiff]
      have hms : MeasurableSet
          {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c‖ ≤ Real.sqrt (u / lam)} :=
        measurableSet_le (continuous_subtype_val.measurable.sub measurable_const).norm
          measurable_const
      rw [hset_eq, lintegral_indicator hms, lintegral_const, Measure.restrict_apply_univ]
      have hcap := uniformSphereMeasure_cap_le_pow hd c (Real.sqrt_nonneg (u / lam))
      refine (mul_le_mul_of_nonneg_left hcap zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply le_of_eq
      congr 1
      have hpow_eq : Real.sqrt (u / lam) ^ (d - 1) =
          lam ^ (-(((d : ℝ) - 1) / 2)) * u ^ (((d : ℝ) - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hu_pos.le hlam.le),
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
          show (1 / 2 : ℝ) * ((d : ℝ) - 1) = ((d : ℝ) - 1) / 2 by ring,
          Real.div_rpow hu_pos.le hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le, mul_comm]
      rw [hpow_eq]; ring
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_le)).trans ?_
    have hgamma_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by linarith
    have hgamma_eq : Real.Gamma (((d : ℝ) + 1) / 2) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (((d : ℝ) - 1) / 2) := by
      rw [Real.Gamma_eq_integral hgamma_pos]
      congr 1; funext u; congr 2; ring
    have hgamma_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-u) * u ^ (((d : ℝ) - 1) / 2)) (Ioi 0) volume := by
      have h1 := Real.GammaIntegral_convergent hgamma_pos
      refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      congr 2; ring
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hgamma_int.const_mul (lam ^ (-(((d : ℝ) - 1) / 2))))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_pos_of_pos hlam _).le
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))),
      integral_const_mul, ← hgamma_eq]
  -- Apply Gibbs free-energy lower bound to `P.fst × P.snd` and `P` for every `lam > 0`.
  have hgibbs : ∀ lam : ℝ, 0 < lam →
      ((d : ℝ) - 1) / 2 * Real.log lam - Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) ≤
        lam * D + B * Real.log 2 := by
    intro lam hlam
    let C : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ lam * ‖p.1.1 - p.2‖ ^ 2
    have hC_meas : Measurable C :=
      measurable_const.mul
        (((continuous_subtype_val.comp continuous_fst).sub
          continuous_snd).norm.measurable.pow_const 2)
    have hC_int : Integrable C P := hD_int.const_mul lam
    have hexp_int : Integrable (fun p ↦ Real.exp (-C p)) (P.fst.prod P.snd) :=
      Integrable.of_bound (Real.measurable_exp.comp hC_meas.neg).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le (sq_nonneg _))))
    have hexp_pos : 0 < ∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp_int]
      have hsupp : Function.support (fun p ↦ Real.exp (-C p)) = Set.univ := by
        ext p; simp [(Real.exp_pos _).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    have hZ_le : ∫ p, Real.exp (-C p) ∂(P.fst.prod P.snd) ≤
        lam ^ (-(((d : ℝ) - 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2) := by
      have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hexp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have hrhs_nn : 0 ≤ lam ^ (-(((d : ℝ) - 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2) :=
        mul_nonneg (Real.rpow_pos_of_pos hlam _).le (Real.Gamma_pos_of_pos (by linarith)).le
      refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
      have hmeas_exp : AEMeasurable
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (Real.exp (-C p))) (P.fst.prod P.snd) :=
        ((Real.measurable_exp.comp hC_meas.neg).ennreal_ofReal).aemeasurable
      rw [hboch, MeasureTheory.lintegral_prod_symm
        (f := fun p ↦ ENNReal.ofReal (Real.exp (-C p))) hmeas_exp, hfst]
      calc
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (-C (x, y))) ∂σ ∂P.snd
          ≤ ∫⁻ _y, ENNReal.ofReal (lam ^ (-(((d : ℝ) - 1) / 2)) *
              Real.Gamma (((d : ℝ) + 1) / 2)) ∂P.snd := by
            refine lintegral_mono fun y ↦ ?_
            simpa only [C, neg_mul] using hlaplace lam hlam y
        _ = ENNReal.ofReal (lam ^ (-(((d : ℝ) - 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
            simp
    have hfe := neg_log_integral_exp_neg_le_gibbsFreeEnergy (P.fst.prod P.snd) P
      hkl_ne_top hexp_int hC_int
    rw [gibbsFreeEnergy_apply] at hfe
    have hC_val : ∫ p, C p ∂P = lam * D := integral_const_mul lam _
    rw [hC_val] at hfe
    have hlog_le := Real.log_le_log hexp_pos hZ_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hlam _).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne', Real.log_rpow hlam] at hlog_le
    linarith
  -- Rule out `D = 0` and optimize `lam = (d - 1) / (2 * D)`.
  have hD_pos : 0 < D := by
    rcases hD_nn.eq_or_lt with hD0 | hpos
    · exfalso
      let lam₀ : ℝ := Real.exp (2 * (B * Real.log 2 +
        Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) + 1) / ((d : ℝ) - 1))
      have h0 := hgibbs lam₀ (Real.exp_pos _)
      rw [← hD0, mul_zero, zero_add, Real.log_exp] at h0
      have hcancel : ((d : ℝ) - 1) / 2 *
          (2 * (B * Real.log 2 + Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) + 1) /
            ((d : ℝ) - 1)) =
          B * Real.log 2 + Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) + 1 := by
        field_simp [hd1_pos.ne']
      rw [hcancel] at h0
      linarith
    · exact hpos
  let lam : ℝ := ((d : ℝ) - 1) / (2 * D)
  have hlam : 0 < lam := div_pos hd1_pos (by positivity)
  have hopt := hgibbs lam hlam
  have hlamD : lam * D = ((d : ℝ) - 1) / 2 := by
    dsimp only [lam]; field_simp [hD_pos.ne']
  rw [hlamD] at hopt
  have hlog_bound :
      Real.log (((d : ℝ) - 1) / (2 * Real.exp 1)) -
        (2 / ((d : ℝ) - 1)) * Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) -
        (2 * B / ((d : ℝ) - 1)) * Real.log 2 ≤ Real.log D := by
    have hlog_lam : Real.log lam = Real.log (((d : ℝ) - 1) / 2) - Real.log D := by
      dsimp only [lam]
      rw [show ((d : ℝ) - 1) / (2 * D) = (((d : ℝ) - 1) / 2) / D by ring,
        Real.log_div (by positivity) hD_pos.ne']
    rw [hlog_lam] at hopt
    have hlog_e : Real.log (((d : ℝ) - 1) / (2 * Real.exp 1)) =
        Real.log (((d : ℝ) - 1) / 2) - 1 := by
      rw [show ((d : ℝ) - 1) / (2 * Real.exp 1) = (((d : ℝ) - 1) / 2) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog_e]
    have hmul := mul_le_mul_of_nonneg_left hopt (show (0 : ℝ) ≤ 2 / ((d : ℝ) - 1) by positivity)
    have h1 : 2 / ((d : ℝ) - 1) * (((d : ℝ) - 1) / 2 *
        (Real.log (((d : ℝ) - 1) / 2) - Real.log D) - Real.log (Real.Gamma (((d : ℝ) + 1) / 2))) =
        Real.log (((d : ℝ) - 1) / 2) - Real.log D -
          2 / ((d : ℝ) - 1) * Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) := by
      field_simp [hd1_pos.ne']
    have h2 : 2 / ((d : ℝ) - 1) * (((d : ℝ) - 1) / 2 + B * Real.log 2) =
        1 + 2 * B / ((d : ℝ) - 1) * Real.log 2 := by
      field_simp [hd1_pos.ne']
    rw [h1, h2] at hmul
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log hD_pos] at hexp
  refine le_trans ?_ hexp
  apply le_of_eq
  have hGpos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1pos : (0 : ℝ) < ((d : ℝ) - 1) / (2 * Real.exp 1) := by positivity
  calc
    ((d : ℝ) - 1) / (2 * Real.exp 1) *
        (Real.Gamma (((d : ℝ) + 1) / 2)) ^ (-(2 / ((d : ℝ) - 1))) *
        (2 : ℝ) ^ (-(2 * B / ((d : ℝ) - 1)))
      = Real.exp (Real.log (((d : ℝ) - 1) / (2 * Real.exp 1))) *
          Real.exp (Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) * (-(2 / ((d : ℝ) - 1)))) *
          Real.exp (Real.log 2 * (-(2 * B / ((d : ℝ) - 1)))) := by
        rw [Real.exp_log h1pos, Real.rpow_def_of_pos hGpos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = Real.exp (Real.log (((d : ℝ) - 1) / (2 * Real.exp 1)) -
          (2 / ((d : ℝ) - 1)) * Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) -
          (2 * B / ((d : ℝ) - 1)) * Real.log 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ### Section 4: Repaired Theorem 3 — Randomized Quantizer Lower Bounds -/

/-- For any deterministic `M`-codeword map `f : S^{d-1} → ℝ^d` with `d ≥ 2` and `2 < M`,
its uniform spherical MSE is at least `((d - 1) / (d + 1)) * (2 / M)^(2/(d-1))`. -/
private lemma deterministic_sphere_mse_ge {d M : ℕ} (hd : 2 ≤ d) (hM : 2 < M)
    (c : Fin M → EuclideanSpace ℝ (Fin d))
    (enc : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Fin M)
    (henc : Measurable enc) :
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
    let R := ((2 : ℝ) / (M : ℝ)) ^ (((d : ℝ) - 1)⁻¹)
    ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) + 1) * R ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖x.1 - c (enc x)‖ ^ 2) ∂σ := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hM_gt : (2 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let R : ℝ := ((2 : ℝ) / (M : ℝ)) ^ (((d : ℝ) - 1)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by norm_num) hM_pos) _
  have hR_lt1 : R < 1 :=
    Real.rpow_lt_one (div_nonneg (by norm_num) hM_pos.le) ((div_lt_one hM_pos).mpr hM_gt)
      (inv_pos.mpr hd1_pos)
  have hR_pow : R ^ (d - 1) = 2 / (M : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) hM_pos.le),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, inv_mul_cancel₀ hd1_pos.ne', Real.rpow_one]
  -- Lower bound `‖x - c (enc x)‖²` by `∫_{t ∈ (0, R)} 1_{t < ‖x - c (enc x)‖} * (2t) dt`.
  have htrunc : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫⁻ t in Ioo (0 : ℝ) R,
          if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) ≤
        ENNReal.ofReal (‖x.1 - c (enc x)‖ ^ 2) := by
    intro x
    let a : ℝ := min ‖x.1 - c (enc x)‖ R
    have ha0 : 0 ≤ a := le_min (norm_nonneg _) hR_pos.le
    have haR : a ≤ R := min_le_right _ _
    have hset : (fun t : ℝ ↦ if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) =
        (Iio ‖x.1 - c (enc x)‖).indicator (fun t ↦ ENNReal.ofReal (2 * t)) := by
      funext t; simp [Set.indicator]
    rw [hset, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Iio ‖x.1 - c (enc x)‖ ∩ Ioo (0 : ℝ) R = Ioo 0 a := by
      ext t; simp only [a, mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
      tauto
    rw [hinter]
    have hboch : ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (2 * t) = ENNReal.ofReal (a ^ 2) := by
      have hint : IntegrableOn (fun t : ℝ ↦ 2 * t) (Ioo 0 a) volume :=
        ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ mul_nonneg (by norm_num) ht.1.le),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha0]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t) (a := (0 : ℝ)) (b := a)
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [hftc, zero_pow (by norm_num), sub_zero]
    rw [hboch]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha0 (min_le_left _ _) 2)
  have hf_meas : Measurable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ c (enc x)) :=
    (measurable_of_countable c).comp henc
  have hprod_meas : Measurable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
        if p.2 < ‖p.1.1 - c (enc p.1)‖ then ENNReal.ofReal (2 * p.2) else 0) :=
    Measurable.ite
      (measurableSet_lt measurable_snd
        ((continuous_subtype_val.measurable.comp measurable_fst).sub
          (hf_meas.comp measurable_fst)).norm)
      (measurable_const.mul measurable_snd).ennreal_ofReal measurable_const
  -- Swap integrals via Tonelli and apply the spherical-cap union bound for each `t ∈ (0, R)`.
  have htail : ∀ t ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal (2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1))) ≤
        ∫⁻ x, (if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) ∂σ := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2.trans hR_lt1
    have hset_eq : (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) =
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | t < ‖x.1 - c (enc x)‖}.indicator
          (fun _ ↦ ENNReal.ofReal (2 * t)) := by
      funext x; simp [Set.indicator]
    have hmeas_lt : MeasurableSet
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | t < ‖x.1 - c (enc x)‖} :=
      measurableSet_lt measurable_const (continuous_subtype_val.measurable.sub hf_meas).norm
    rw [hset_eq, lintegral_indicator hmeas_lt, lintegral_const, Measure.restrict_apply_univ]
    -- Union bound on the complement `{x | ‖x - c (enc x)‖ ≤ t}`.
    have hcompl_eq : {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | t < ‖x.1 - c (enc x)‖} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c (enc x)‖ ≤ t}ᶜ := by
      ext x; simp [not_le]
    have hmeas_le : MeasurableSet
        {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c (enc x)‖ ≤ t} :=
      measurableSet_le (continuous_subtype_val.measurable.sub hf_meas).norm measurable_const
    have hcov : {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c (enc x)‖ ≤ t} ⊆
        ⋃ k : Fin M, {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c k‖ ≤ t} := by
      intro x hx; exact mem_iUnion.mpr ⟨enc x, hx⟩
    have hcap_sum : σ {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c (enc x)‖ ≤ t} ≤
        ENNReal.ofReal (((M : ℝ) / 2) * t ^ (d - 1)) := by
      calc
        σ {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖x.1 - c (enc x)‖ ≤ t}
          ≤ σ (⋃ k : Fin M, {x | ‖x.1 - c k‖ ≤ t}) := measure_mono hcov
        _ ≤ ∑ k : Fin M, σ {x | ‖x.1 - c k‖ ≤ t} := measure_iUnion_fintype_le σ _
        _ ≤ ∑ _k : Fin M, ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (d - 1)) :=
            Finset.sum_le_sum fun k _ ↦ uniformSphereMeasure_cap_le hd (c k) ht0.le ht1
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (d - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal (((M : ℝ) / 2) * t ^ (d - 1)) := by
            rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hM_pos.le]
            congr 1; ring
    have htail_ge : ENNReal.ofReal (1 - ((M : ℝ) / 2) * t ^ (d - 1)) ≤
        σ {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | t < ‖x.1 - c (enc x)‖} := by
      rw [hcompl_eq, prob_compl_eq_one_sub hmeas_le, ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub 1 (mul_nonneg (by positivity) (pow_nonneg ht0.le _))]
      exact tsub_le_tsub_left hcap_sum _
    rw [ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_of_nonneg_left htail_ge zero_le
  -- Evaluate `∫_0^R 2t (1 - (M/2) t^(d-1)) dt = ((d - 1) / (d + 1)) * R²`.
  have heval : ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal (2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1))) =
      ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) + 1) * R ^ 2) := by
    have hcont : Continuous (fun t : ℝ ↦ 2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1))) := by
      fun_prop
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1)))
        (Ioo 0 R) volume :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hnn : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ 2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1)) := by
      intro t ht
      have hpow_le : t ^ (d - 1) ≤ R ^ (d - 1) := pow_le_pow_left₀ ht.1.le ht.2.le _
      rw [hR_pow] at hpow_le
      have hsub : 0 ≤ 1 - ((M : ℝ) / 2) * t ^ (d - 1) := by
        have h1 : ((M : ℝ) / 2) * t ^ (d - 1) ≤ ((M : ℝ) / 2) * (2 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have h2 : ((M : ℝ) / 2) * (2 / (M : ℝ)) = 1 := by field_simp [hM_pos.ne']
        linarith
      exact mul_nonneg (by linarith [ht.1]) hsub
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 2 - (M : ℝ) / ((d : ℝ) + 1) * t ^ (d + 1))
      (f' := fun t : ℝ ↦ 2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1))) (a := (0 : ℝ)) (b := R)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun s : ℝ ↦ (M : ℝ) / ((d : ℝ) + 1) * s ^ (d + 1))
            ((M : ℝ) / ((d : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * t ^ d)) t :=
          (hasDerivAt_pow (d + 1) t).const_mul ((M : ℝ) / ((d : ℝ) + 1))
        convert h1.sub h2 using 1
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
        have ht_pow : t * t ^ (d - 1) = t ^ d := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        push_cast
        field_simp [hd1_ne]
        rw [← ht_pow]
        ring)
      (hcont.intervalIntegrable _ _)
    rw [hftc, zero_pow (by norm_num), zero_pow (by omega), mul_zero, sub_zero, sub_zero]
    have hR_d1 : R ^ (d + 1) = R ^ 2 * R ^ (d - 1) := by
      rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]
    rw [hR_d1, hR_pow]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hM_pos.ne', hd1_ne]
    ring
  calc
    ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) + 1) * R ^ 2)
      = ∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * t * (1 - ((M : ℝ) / 2) * t ^ (d - 1))) :=
        heval.symm
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) R,
          ∫⁻ x, (if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) ∂σ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo htail)
    _ = ∫⁻ x, (∫⁻ t in Ioo (0 : ℝ) R,
          if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0) ∂σ :=
        (MeasureTheory.lintegral_lintegral_swap
          (f := fun (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) ↦
            if t < ‖x.1 - c (enc x)‖ then ENNReal.ofReal (2 * t) else 0)
          hprod_meas.aemeasurable).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖x.1 - c (enc x)‖ ^ 2) ∂σ :=
        lintegral_mono htrunc

/-- **Repaired Theorem 3 (`thrm_lower_bound`) for `d ≥ 2`, `b ≥ 1`**:
For every randomized `b`-bit quantizer `(Q, Q⁻¹)` on `S^{d-1}` (with `b * d` bits per vector),
there exist hard unit vectors `x, y ∈ S^{d-1}` such that
$$
D_{\mathrm{mse}}(Q, x) \ge
  \frac{d - 1}{d + 1} \cdot 2^{-\frac{2(b - 1)}{d - 1}} \cdot \frac{1}{4^b},
\qquad
D_{\mathrm{prod}}(Q, x, y) \ge
  \frac{1}{d} \cdot \frac{d - 1}{d + 1} \cdot 2^{-\frac{2(b - 1)}{d - 1}} \cdot \frac{1}{4^b}.
$$
The dimension-dependent prefactor `((d - 1) / (d + 1)) * 2 ^ (-2(b - 1) / (d - 1))` converges to `1`
as `d → ∞` (`tendsto_lower_bound_repaired_factor`), recovering the paper's asymptotic bounds
`1 / 4^b` and `(1 / d) * (1 / 4^b)` while repairing the literal finite-`d` statement (see
`Counterexamples.lean`). -/
theorem theorem_lower_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b)
    (Q : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (Fin (b * d) → Bool))
    (QInv : Ω → (Fin (b * d) → Bool) → EuclideanSpace ℝ (Fin d))
    (hQ_meas : ∀ ω, Measurable (Q ω))
    (hmeas : Measurable fun p : Ω × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      QInv p.1 (Q p.1 p.2))
    (hint : Integrable
      (fun p : Ω × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖p.2.1 - QInv p.1 (Q p.1 p.2)‖ ^ 2)
      (P.prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))) :
    let L := ((d : ℝ) - 1) / ((d : ℝ) + 1) *
      (2 : ℝ) ^ (-(2 * ((b : ℝ) - 1) / ((d : ℝ) - 1))) / (4 : ℝ) ^ b
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      L ≤ ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P ∧
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        L / (d : ℝ) ≤ ∫ ω, (⟪y.1, x.1⟫ - ⟪y.1, QInv ω (Q ω x)⟫) ^ 2 ∂P := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let M : ℕ := 2 ^ (b * d)
  have hM : 2 < M := by
    dsimp only [M]
    have hbd : 2 ≤ b * d := by nlinarith
    calc
      2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (b * d) := Nat.pow_le_pow_right (by norm_num) hbd
  let R : ℝ := ((2 : ℝ) / (M : ℝ)) ^ (((d : ℝ) - 1)⁻¹)
  let L : ℝ := ((d : ℝ) - 1) / ((d : ℝ) + 1) *
    (2 : ℝ) ^ (-(2 * ((b : ℝ) - 1) / ((d : ℝ) - 1))) / (4 : ℝ) ^ b
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- Algebraic identity: `((d - 1) / (d + 1)) * R ^ 2 = L`.
  have hL_eq : ((d : ℝ) - 1) / ((d : ℝ) + 1) * R ^ 2 = L := by
    dsimp only [L, R, M]
    rw [mul_div_assoc]
    congr 1
    have h2M : (2 : ℝ) / ((2 ^ (b * d) : ℕ) : ℝ) = (2 : ℝ) ^ ((1 : ℝ) - (b : ℝ) * (d : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast, Nat.cast_mul, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
    rw [h2M, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_pos_of_pos (by norm_num) _).le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 : ℝ) * (b : ℝ)) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)],
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hd1_pos.ne']
    ring
  -- Step 1: For every `ω` with `σ`-integrable error, `L ≤ ∫ x, ‖x - QInv ω (Q ω x)‖² dσ`.
  let e : (Fin (b * d) → Bool) ≃ Fin M :=
    Fintype.equivFinOfCardEq (by simp [M])
  have hω_ae : ∀ᵐ ω ∂P,
      L ≤ ∫ x, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂σ := by
    filter_upwards [hint.prod_right_ae] with ω hω_int
    have hdet := deterministic_sphere_mse_ge hd hM (fun k ↦ QInv ω (e.symm k))
      (fun x ↦ e (Q ω x)) ((measurable_of_countable e).comp (hQ_meas ω))
    dsimp only at hdet
    have hrew : ∀ x, QInv ω (e.symm (e (Q ω x))) = QInv ω (Q ω x) := fun x ↦ by simp
    simp_rw [hrew] at hdet
    rw [hL_eq] at hdet
    have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hω_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← hboch] at hdet
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hdet
  -- Step 2: Integrate over `ω` and swap via Fubini to get `L ≤ ∫ x, (∫ ω, ... ∂P) ∂σ`.
  have havg_ge : L ≤ ∫ x, (∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P) ∂σ := by
    have hswap : ∫ x, (∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P) ∂σ =
        ∫ ω, (∫ x, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂σ) ∂P := by
      rw [← MeasureTheory.integral_prod_symm _ hint, ← MeasureTheory.integral_prod _ hint]
    rw [hswap]
    have h1 := integral_mono_ae (integrable_const L) hint.integral_prod_left hω_ae
    simpa only [integral_const, probReal_univ, one_smul] using h1
  -- Step 3: Extract `x ∈ S^{d-1}` with `L ≤ D_mse(x)` AND `P`-integrable error.
  have hex_x : ∃ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Integrable (fun ω ↦ ‖x.1 - QInv ω (Q ω x)‖ ^ 2) P ∧
        L ≤ ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P := by
    by_contra hall
    push Not at hall
    have hlt_ae : ∀ᵐ x ∂σ, ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P < L := by
      filter_upwards [hint.prod_left_ae] with x hx_int
      exact hall x hx_int
    have hdiff_int : Integrable (fun x ↦ L - ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P) σ :=
      (integrable_const L).sub hint.integral_prod_right
    have hdiff_pos : 0 < ∫ x, (L - ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P) ∂σ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (hlt_ae.mono fun x hx ↦ sub_nonneg.mpr hx.le) hdiff_int]
      have hsub : {x | ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P < L} ⊆
          Function.support (fun x ↦ L - ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P) := fun x hx ↦ by
        have hx' : ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P < L := hx
        simp [Function.mem_support, sub_ne_zero.mpr (ne_of_gt hx')]
      have hfull : σ {x | ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P < L} = 1 := by
        rw [← measure_univ (μ := σ)]
        exact measure_congr (eventuallyEqSet_univ.mpr hlt_ae)
      exact lt_of_lt_of_le zero_lt_one (hfull ▸ measure_mono hsub)
    rw [integral_sub (integrable_const L) hint.integral_prod_right,
      integral_const, probReal_univ, one_smul] at hdiff_pos
    linarith
  obtain ⟨x, hx_int, hx_mse⟩ := hex_x
  refine ⟨x, hx_mse, ?_⟩
  -- Step 4: Decompose `‖x - QInv ω (Q ω x)‖²` along the standard basis `e_j` + pigeonhole!
  have hsingle_norm : ∀ j : Fin d, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]; simp
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun ω ↦ (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
        ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2) P := by
    intro j
    refine hx_int.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦ QInv ω (Q ω x)) :=
        hmeas.comp (measurable_id.prodMk measurable_const)
      exact ((measurable_const.sub
        ((continuous_const.inner continuous_id).measurable.comp hm)).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← inner_sub_right]
      have h1 := abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) (x.1 - QInv ω (Q ω x))
      rw [hsingle_norm j, one_mul] at h1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum_eq :
      ∑ j : Fin d, ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
          ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P =
        ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  have hex_j : ∃ j : Fin d,
      L / (d : ℝ) ≤ ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
        ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ j : Fin d, ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
            ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P <
          ∑ _j : Fin d, L / (d : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun j _ ↦ hall j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), hsum_eq] at hsum_lt
    linarith
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨⟨EuclideanSpace.single j (1 : ℝ), mem_sphere_zero_iff_norm.mpr (hsingle_norm j)⟩, hj⟩

/-- **Asymptotic recovery of Theorem 3's exact constants**:
For every fixed bit-width `b ≥ 1`, the dimension-dependent prefactor
`((d - 1) / (d + 1)) * 2 ^ (-(2 * (b - 1) / (d - 1)))` in `theorem_lower_bound_repaired`
converges to `1` as `d → ∞`. -/
theorem tendsto_lower_bound_repaired_factor (b : ℕ) :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1) / ((d : ℝ) + 1) *
        (2 : ℝ) ^ (-(2 * ((b : ℝ) - 1) / ((d : ℝ) - 1)))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1) / ((d : ℝ) + 1)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun d : ℕ ↦ (1 : ℝ) - (d : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun d : ℕ ↦ (1 : ℝ) + (d : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    field_simp [hd0, hd1]
  have h2 : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-(2 * ((b : ℝ) - 1) / ((d : ℝ) - 1))))
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun d : ℕ ↦ -(2 * ((b : ℝ) - 1) / ((d : ℝ) - 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := -(2 * ((b : ℝ) - 1)))).mul hinv
    have hpow := (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hexp
    rw [Real.rpow_zero] at hpow
    exact hpow
  simpa using h1.mul h2

/-- **Exact `b = 0` lower bound (all `d ≥ 1`)**:
At `b = 0` (a single codeword per random seed), the paper's literal lower bounds `D_mse ≥ 1` and
`D_prod ≥ 1 / d` hold unconditionally for every dimension `d ≥ 1`! -/
theorem theorem_lower_bound_zeroBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    (Q : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (Fin (0 * d) → Bool))
    (QInv : Ω → (Fin (0 * d) → Bool) → EuclideanSpace ℝ (Fin d))
    (hmeas : Measurable fun ω ↦ QInv ω (fun i ↦ Fin.elim0 (i.cast (zero_mul d))))
    (hint : Integrable (fun ω ↦ ‖QInv ω (fun i ↦ Fin.elim0 (i.cast (zero_mul d)))‖ ^ 2) P) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 : ℝ) ≤ ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P ∧
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (1 : ℝ) / (d : ℝ) ≤ ∫ ω, (⟪y.1, x.1⟫ - ⟪y.1, QInv ω (Q ω x)⟫) ^ 2 ∂P := by
  let zeroCode : Fin (0 * d) → Bool := fun i ↦ Fin.elim0 (i.cast (zero_mul d))
  let c : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ QInv ω zeroCode
  have hc_sq_int : Integrable (fun ω ↦ ‖c ω‖ ^ 2) P := hint
  have hQ_eq : ∀ ω x, Q ω x = zeroCode := fun ω x ↦ by
    ext i; exact Fin.elim0 (i.cast (zero_mul d))
  have hsingle_norm : ∀ j : Fin d, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]; simp
  have hc_int_inner : ∀ v : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ ⟪v, c ω⟫) P := by
    intro v
    have h1 : Integrable (fun ω ↦ ‖c ω‖) P := by
      refine ((integrable_const (1 : ℝ)).add hc_sq_int).mono' hmeas.norm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      change ‖c ω‖ ≤ 1 + ‖c ω‖ ^ 2
      nlinarith [sq_nonneg (‖c ω‖ - 1)]
    refine (h1.const_mul ‖v‖).mono'
      ((continuous_const.inner continuous_id).measurable.comp hmeas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm v (c ω)
  -- Pick `e₀` and choose sign `x ∈ {+e₀, -e₀}` so that `E[⟪x, c⟫] ≤ 0`, giving `D_mse ≥ 1`.
  let e0 : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (hsingle_norm ⟨0, by omega⟩)⟩
  let x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    if 0 ≤ ∫ ω, ⟪e0.1, c ω⟫ ∂P then ⟨-e0.1, by simp [mem_sphere_zero_iff_norm.mp e0.2]⟩ else e0
  have hx_inner : ∫ ω, ⟪x.1, c ω⟫ ∂P ≤ 0 := by
    dsimp only [x]
    split_ifs with h
    · simp only [inner_neg_left, integral_neg]; linarith
    · linarith
  have hx_int : Integrable (fun ω ↦ ‖x.1 - c ω‖ ^ 2) P := by
    have hexp : ∀ ω, ‖x.1 - c ω‖ ^ 2 = 1 - 2 * ⟪x.1, c ω⟫ + ‖c ω‖ ^ 2 := fun ω ↦ by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, one_pow]
    simp_rw [hexp]
    exact ((integrable_const 1).sub ((hc_int_inner x.1).const_mul 2)).add hc_sq_int
  have hx_mse : (1 : ℝ) ≤ ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P := by
    simp_rw [hQ_eq]
    have hexp : ∀ ω, ‖x.1 - c ω‖ ^ 2 = 1 - 2 * ⟪x.1, c ω⟫ + ‖c ω‖ ^ 2 := fun ω ↦ by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, one_pow]
    change (1 : ℝ) ≤ ∫ ω, ‖x.1 - c ω‖ ^ 2 ∂P
    simp_rw [hexp]
    have h12_int : Integrable (fun ω ↦ (1 : ℝ) - 2 * ⟪x.1, c ω⟫) P :=
      (integrable_const 1).sub ((hc_int_inner x.1).const_mul 2)
    rw [integral_add h12_int hc_sq_int,
      integral_sub (integrable_const 1) ((hc_int_inner x.1).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hnn : 0 ≤ ∫ ω, ‖c ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  refine ⟨x, hx_mse, ?_⟩
  -- Coordinate pigeonhole for `D_prod ≥ 1 / d`.
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun ω ↦ (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
        ⟪EuclideanSpace.single j (1 : ℝ), c ω⟫) ^ 2) P := by
    intro j
    refine hx_int.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((measurable_const.sub ((continuous_const.inner continuous_id).measurable.comp
        hmeas)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← inner_sub_right]
      have h1 := abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) (x.1 - c ω)
      rw [hsingle_norm j, one_mul] at h1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum_eq :
      ∑ j : Fin d, ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
          ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P =
        ∫ ω, ‖x.1 - QInv ω (Q ω x)‖ ^ 2 ∂P := by
    simp_rw [hQ_eq]
    change ∑ j : Fin d, ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
        ⟪EuclideanSpace.single j (1 : ℝ), c ω⟫) ^ 2 ∂P = ∫ ω, ‖x.1 - c ω‖ ^ 2 ∂P
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  have hex_j : ∃ j : Fin d,
      (1 : ℝ) / (d : ℝ) ≤ ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
        ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ j : Fin d, ∫ ω, (⟪EuclideanSpace.single j (1 : ℝ), x.1⟫ -
            ⟪EuclideanSpace.single j (1 : ℝ), QInv ω (Q ω x)⟫) ^ 2 ∂P <
          ∑ _j : Fin d, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun j _ ↦ hall j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), hsum_eq] at hsum_lt
    linarith
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨⟨EuclideanSpace.single j (1 : ℝ), mem_sphere_zero_iff_norm.mpr (hsingle_norm j)⟩, hj⟩

end Papers.arxiv_2504_19874
