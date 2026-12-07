/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongwook Kim, "Random Processes with
   Stationary Increments and Intrinsic Random Functions on the Real Line", arXiv:2501.15680,
   https://arxiv.org/abs/2501.15680, DOI: https://doi.org/10.1002/sta4.70128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15680.Equivalence
public import TauCeti.Analysis.Bochner.BochnerTheorem

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Regularization
import TauCeti.Analysis.PositiveDefinite.Kernel.Bounds
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Bochner Spectral Measures, Rapid Correlation Decay, and Yaglom Kernels

This module develops the angular-frequency Bochner spectral measures, `L²(ℝ)` correlation-decay
spectral densities, and Yaglom truncated-exponential kernels on `ℝ` for Jongwook Kim, *Random
Processes with Stationary Increments and Intrinsic Random Functions on the Real Line*
(`arXiv:2501.15680v2`, `arXiv:2501.15680`), under standard Lean axioms:

1. **Bochner angular-frequency spectral and correlation measures**: for a weakly stationary,
   quadratic-mean continuous process `Y` on a probability space, positive semi-definiteness of the
   complexified lag autocovariance, the finite Borel angular-frequency spectral measure
   `stationarySpectralMeasure P Y` representing `cov[Y (t + h), Y t; P]` via `∫ e^{i ω h} dF_Y(ω)`
   (and `∫ cos(ω h) dF_Y(ω)`), uniqueness among finite Borel measures on `ℝ`, and the uncentered
   correlation spectral measure `stationaryCorrelationMeasure P Y` adding the zero-frequency atom
   `P[Y 0] ^ 2 • δ_0`.
2. **Rapid `L²(ℝ)` correlation decay and spectral density**: when `h ↦ |cov[Y h, Y 0; P]| ^ 2` is
   Lebesgue-integrable on `ℝ`, existence of a nonnegative spectral density `f_Y ∈ L¹(ℝ) ∩ L²(ℝ)`
   representing `stationarySpectralMeasure P Y = volume.withDensity (ENNReal.ofReal ∘ f_Y)`,
   confirming `(stationarySpectralMeasure P Y) {0} = 0`.
3. **Yaglom truncated-exponential kernel and admissible spectral measures**: the order-`d`
   truncated-exponential kernel `yaglomKernel`, its `d`-th backward difference identity, allowable
   measure polynomial annihilation, Taylor remainder and high-frequency bounds, and admissible
   Yaglom spectral measures `IsYaglomSpectralMeasure` (together with `L²(F)` membership and
   continuity of `t ↦ toLp (yaglomKernel d t)`).

## Main declarations

* `Papers.arxiv_2501_15680.stationarySpectralMeasure`,
  `Papers.arxiv_2501_15680.stationaryCorrelationMeasure`: angular-frequency Bochner spectral and
  uncentered correlation measures.
* `Papers.arxiv_2501_15680.cov_eq_integral_stationarySpectralMeasure`,
  `Papers.arxiv_2501_15680.eq_stationarySpectralMeasure`,
  `Papers.arxiv_2501_15680.expect_mul_eq_integral_stationaryCorrelationMeasure`: Bochner spectral
  representation, uniqueness, and uncentered second-moment representation.
* `Papers.arxiv_2501_15680.exists_spectralDensity_and_zero_atom_of_sq_integrable_cov`,
  `Papers.arxiv_2501_15680.stationarySpectralMeasure_singleton_zero_of_sq_integrable_cov`:
  existence of a nonnegative `L¹(ℝ) ∩ L²(ℝ)` spectral density and zero atom at `0` under `L²(ℝ)`
  autocovariance decay.
* `Papers.arxiv_2501_15680.yaglomKernel`,
  `Papers.arxiv_2501_15680.backDiff_yaglomKernel`,
  `Papers.arxiv_2501_15680.signedIntegral_yaglomKernel_eq_exp`,
  `Papers.arxiv_2501_15680.norm_yaglomKernel_le`: Yaglom kernel, backward difference, allowable
  annihilation, and Taylor remainder bound.
* `Papers.arxiv_2501_15680.yaglomWeight`,
  `Papers.arxiv_2501_15680.IsYaglomSpectralMeasure`,
  `Papers.arxiv_2501_15680.isYaglomSpectralMeasure_withDensity_inv_pow`,
  `Papers.arxiv_2501_15680.IsYaglomSpectralMeasure.memLp_yaglomKernel`,
  `Papers.arxiv_2501_15680.IsYaglomSpectralMeasure.continuous_toLp_yaglomKernel`: spectral
  weights, admissible Yaglom spectral measures, and `L²(F)` regularity of `yaglomKernel`.

## Source correspondence

* `\label{rmk:spectral_decomp_conti}` and `\eqref{eq:corr_y}` (Section 2.1, lines 138–145):
  `stationarySpectralMeasure`, `stationaryCorrelationMeasure`,
  `cov_eq_integral_stationarySpectralMeasure`, `cov_eq_integral_cos_stationarySpectralMeasure`,
  `eq_stationarySpectralMeasure`, `expect_mul_eq_integral_stationaryCorrelationMeasure`.
* `\label{rmk:spectral_decomp_conti2}` and `\eqref{eq:corr_y_decay}` (Section 2.1, lines 159–165):
  `exists_spectralDensity_and_zero_atom_of_sq_integrable_cov`,
  `stationarySpectralMeasure_singleton_zero_of_sq_integrable_cov`.
* `\eqref{eq:spectra_I(d)}`, `\eqref{eq:spectral_differenced}`, and spectral-measure scaling
  `dF(ω) = ω^{-2d} dF_y(ω)` (Section 2.1, lines 146–154; Section 3, lines 445–448):
  `yaglomKernel`, `backDiff_exp`, `signedIntegral_yaglomKernel_eq_exp`, `backDiff_yaglomKernel`,
  `norm_yaglomKernel_le`, `IsYaglomSpectralMeasure`,
  `isYaglomSpectralMeasure_withDensity_inv_pow`,
  `IsYaglomSpectralMeasure.memLp_yaglomKernel`,
  `IsYaglomSpectralMeasure.continuous_toLp_yaglomKernel`,
  `IsYaglomSpectralMeasure.memLp_diffFactor`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15680

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

/-! ### 0. Compact local helpers -/

private lemma norm_cexp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have heq : Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma even_pow_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x ^ (2 * k) := by
  rw [pow_mul]; positivity

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f))

private lemma tendsto_toLp_of_tendsto_eLpNorm {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → α → E} {g : α → E}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (he : Tendsto (fun i ↦ eLpNorm (f i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hnorm_eq (i : ι) :
      dist ((hf i).toLp (f i)) (hg.toLp g) = (eLpNorm (f i - g) 2 μ).toReal := by
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf i).toLp (f i)) (hg.toLp g),
      (hf i).coeFn_toLp, hg.coeFn_toLp] with x hsub hfi hgx
    rw [hsub, Pi.sub_apply, hfi, hgx, Pi.sub_apply]
  have hreal : Tendsto (fun i ↦ (eLpNorm (f i - g) 2 μ).toReal) l (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp he
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h0
  filter_upwards [Metric.tendsto_nhds.mp hreal δ hδ] with i hi
  rw [hnorm_eq i]
  simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hi

/-! ### 1. Bochner angular-frequency spectral and correlation measures -/

section StationarySpectralMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Angular-frequency Bochner spectral measure of a real-valued stochastic process `Y : ℝ → Ω → ℝ`,
obtained by pushing forward the Bochner measure of `h ↦ (cov[Y h, Y 0; P] : ℂ)` along
`q ↦ -2 * π * q`. -/
def stationarySpectralMeasure (P : Measure Ω) (Y : ℝ → Ω → ℝ) : Measure ℝ :=
  (TauCeti.bochnerMeasure (fun h : ℝ ↦ (cov[Y h, Y 0; P] : ℂ))).map
    (fun q : ℝ ↦ -2 * Real.pi * q)

theorem stationarySpectralMeasure_def (P : Measure Ω) (Y : ℝ → Ω → ℝ) :
    stationarySpectralMeasure P Y =
      (TauCeti.bochnerMeasure (fun h : ℝ ↦ (cov[Y h, Y 0; P] : ℂ))).map
        (fun q : ℝ ↦ -2 * Real.pi * q) := by rfl

@[simp, grind =] theorem stationarySpectralMeasure_apply (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    stationarySpectralMeasure P Y s =
      TauCeti.bochnerMeasure (fun h : ℝ ↦ (cov[Y h, Y 0; P] : ℂ))
        ((fun q : ℝ ↦ -2 * Real.pi * q) ⁻¹' s) := by
  rw [stationarySpectralMeasure_def, Measure.map_apply (by fun_prop) hs]

/-- Finiteness of `stationarySpectralMeasure P Y`. -/
instance instIsFiniteMeasureStationarySpectralMeasure (P : Measure Ω) (Y : ℝ → Ω → ℝ) :
    IsFiniteMeasure (stationarySpectralMeasure P Y) := by
  rw [stationarySpectralMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- Uncentered correlation spectral measure of `Y : ℝ → Ω → ℝ`, adding the zero-frequency atom
`P[Y 0] ^ 2 • δ_0` to `stationarySpectralMeasure P Y`. -/
def stationaryCorrelationMeasure (P : Measure Ω) (Y : ℝ → Ω → ℝ) : Measure ℝ :=
  stationarySpectralMeasure P Y + ENNReal.ofReal (P[Y 0] ^ 2) • Measure.dirac 0

theorem stationaryCorrelationMeasure_def (P : Measure Ω) (Y : ℝ → Ω → ℝ) :
    stationaryCorrelationMeasure P Y =
      stationarySpectralMeasure P Y + ENNReal.ofReal (P[Y 0] ^ 2) • Measure.dirac 0 := by rfl

@[simp, grind =] theorem stationaryCorrelationMeasure_apply (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (s : Set ℝ) :
    stationaryCorrelationMeasure P Y s =
      stationarySpectralMeasure P Y s + ENNReal.ofReal (P[Y 0] ^ 2) * Measure.dirac 0 s := by
  simp [stationaryCorrelationMeasure_def]

/-- Finiteness of `stationaryCorrelationMeasure P Y`. -/
instance instIsFiniteMeasureStationaryCorrelationMeasure (P : Measure Ω) (Y : ℝ → Ω → ℝ) :
    IsFiniteMeasure (stationaryCorrelationMeasure P Y) := by
  rw [stationaryCorrelationMeasure_def]
  have : IsFiniteMeasure (ENNReal.ofReal (P[Y 0] ^ 2) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

/-- When `P[Y 0] = 0`, `stationaryCorrelationMeasure P Y` coincides with
`stationarySpectralMeasure P Y`. -/
theorem stationaryCorrelationMeasure_eq_of_mean_zero {P : Measure Ω} {Y : ℝ → Ω → ℝ}
    (h0 : P[Y 0] = 0) :
    stationaryCorrelationMeasure P Y = stationarySpectralMeasure P Y := by
  simp [stationaryCorrelationMeasure_def, h0]

private lemma fourierAtom_real_eq_exp (h q : ℝ) :
    TauCeti.fourierAtom h q =
      Complex.exp (Complex.I * ((-2 * Real.pi * q : ℝ) : ℂ) * (h : ℂ)) := by
  rw [TauCeti.fourierAtom_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]; push_cast; ring_nf

/-- Positive definiteness of `h ↦ (cov[Y h, Y 0; P] : ℂ)` for a weakly stationary process. -/
theorem isPositiveDefiniteSub_complex_cov {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) :
    TauCeti.IsPositiveDefiniteSub (fun h : ℝ ↦ (cov[Y h, Y 0; P] : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  let Yc : ℝ → Ω → ℝ := fun t ω₀ ↦ Y t ω₀ - P[Y t]
  have hYc_mem (t : ℝ) : MemLp (Yc t) 2 P := (hstat.memLp t).sub (memLp_const _)
  have hcov_eq (a b : ℝ) : cov[Y (a - b), Y 0; P] = ∫ ω₀, Yc a ω₀ * Yc b ω₀ ∂P := by
    rw [← hstat.cov_eq_sub a b]; rfl
  let S : Ω → ℂ := fun ω₀ ↦ ∑ i : Fin n, c i * (Yc (v i) ω₀ : ℂ)
  have hterm_int (i j : Fin n) :
      Integrable (fun ω₀ ↦ c i * starRingEnd ℂ (c j) * ((Yc (v i) ω₀ * Yc (v j) ω₀ : ℝ) : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp
      ((hYc_mem (v i)).integrable_mul (hYc_mem (v j)))).const_mul _
  have hpt (ω₀ : Ω) :
      ((Complex.normSq (S ω₀) : ℝ) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n,
          c i * starRingEnd ℂ (c j) * ((Yc (v i) ω₀ * Yc (v j) ω₀ : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * starRingEnd ℂ (c j) * (cov[Y (v i - v j), Y 0; P] : ℂ)) =
        ((∫ ω₀, Complex.normSq (S ω₀) ∂P : ℝ) : ℂ) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          c i * starRingEnd ℂ (c j) * (cov[Y (v i - v j), Y 0; P] : ℂ))
        = ∑ i : Fin n, ∑ j : Fin n,
            ∫ ω₀, c i * starRingEnd ℂ (c j) * ((Yc (v i) ω₀ * Yc (v j) ω₀ : ℝ) : ℂ) ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcov_eq (v i) (v j), ← integral_complex_ofReal, ← integral_const_mul]
      _ = ∫ ω₀, (∑ i : Fin n, ∑ j : Fin n,
            c i * starRingEnd ℂ (c j) * ((Yc (v i) ω₀ * Yc (v j) ω₀ : ℝ) : ℂ)) ∂P := by
            rw [integral_finsetSum Finset.univ
              (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm_int i j)]
      _ = ∫ ω₀, ((Complex.normSq (S ω₀) : ℝ) : ℂ) ∂P :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω₀ ↦ (hpt ω₀).symm)
      _ = ((∫ ω₀, Complex.normSq (S ω₀) ∂P : ℝ) : ℂ) := integral_complex_ofReal _
  rw [hsum_eq, Complex.zero_le_real]
  exact integral_nonneg fun ω₀ ↦ Complex.normSq_nonneg _

/-- Positive semi-definiteness of `(a, b) ↦ (cov[Y (a - b), Y 0; P] : ℂ)`. -/
theorem posSemidef_complex_cov_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) :
    Matrix.PosSemidef (fun a b : ℝ ↦ (cov[Y (a - b), Y 0; P] : ℂ)) :=
  (isPositiveDefiniteSub_complex_cov hstat).posSemidef

/-- Bochner spectral representation of the autocovariance of a weakly stationary, quadratic-mean
continuous process on a probability space. -/
theorem cov_eq_integral_stationarySpectralMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) (t h : ℝ) :
    (cov[Y (t + h), Y t; P] : ℂ) =
      ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) ∂stationarySpectralMeasure P Y := by
  have hF_cont : Continuous (fun u : ℝ ↦ (cov[Y u, Y 0; P] : ℂ)) :=
    Complex.continuous_ofReal.comp (hstat.continuous_cov_of_continuousInQM hcont)
  have hlag : cov[Y (t + h), Y t; P] = cov[Y h, Y 0; P] := by
    simpa [add_sub_cancel_left] using hstat.cov_eq_sub (t + h) t
  rw [hlag, stationarySpectralMeasure_def,
    integral_map (by fun_prop) (by fun_prop : Continuous _).aestronglyMeasurable]
  simp_rw [← fourierAtom_real_eq_exp]
  exact (TauCeti.integral_fourierAtom_bochnerMeasure hF_cont
    (isPositiveDefiniteSub_complex_cov hstat) h).symm

/-- Real cosine spectral representation of the autocovariance of a weakly stationary,
quadratic-mean continuous process. -/
theorem cov_eq_integral_cos_stationarySpectralMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) (t h : ℝ) :
    cov[Y (t + h), Y t; P] =
      ∫ ω : ℝ, Real.cos (ω * h) ∂stationarySpectralMeasure P Y := by
  have hC := congrArg Complex.re (cov_eq_integral_stationarySpectralMeasure hstat hcont t h)
  have hint : Integrable (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)))
      (stationarySpectralMeasure P Y) :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (norm_cexp_I_mul_real ω h).le)
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hint] at hC
  rw [hC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have heq : Complex.I * (ω : ℂ) * (h : ℂ) = ((ω * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [RCLike.re_eq_complex_re, heq, Complex.exp_ofReal_mul_I_re]

/-- Total real mass of `stationarySpectralMeasure P Y` equals `cov[Y 0, Y 0; P]`. -/
theorem stationarySpectralMeasure_real_univ {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) :
    (stationarySpectralMeasure P Y).real Set.univ = cov[Y 0, Y 0; P] := by
  simpa using (cov_eq_integral_cos_stationarySpectralMeasure hstat hcont 0 0).symm

/-- Uniqueness of the finite angular-frequency Bochner spectral measure on `ℝ`. -/
theorem eq_stationarySpectralMeasure {P : Measure Ω} {Y : ℝ → Ω → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasure μ]
    (hrep : ∀ h : ℝ, (cov[Y h, Y 0; P] : ℂ) =
      ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) ∂μ) :
    μ = stationarySpectralMeasure P Y := by
  let scaleInv : ℝ → ℝ := fun ω ↦ (-2 * Real.pi)⁻¹ * ω
  let scaleFwd : ℝ → ℝ := fun q ↦ -2 * Real.pi * q
  let ν : Measure ℝ := μ.map scaleInv
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ scaleInv
  have hν_rep (h : ℝ) : (cov[Y h, Y 0; P] : ℂ) = ∫ q, TauCeti.fourierAtom h q ∂ν := by
    rw [hrep h, integral_map (by fun_prop : Measurable scaleInv).aemeasurable
      (TauCeti.continuous_fourierAtom h).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [fourierAtom_real_eq_exp]
    have hmul : -2 * Real.pi * scaleInv ω = ω := by
      simp only [scaleInv]; field_simp [Real.pi_ne_zero]
    rw [hmul]
  have hν_eq := TauCeti.eq_bochnerMeasure ν hν_rep
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (scaleFwd ∘ scaleInv) := by
        congr 1; ext ω; simp only [id_eq, Function.comp_apply, scaleFwd, scaleInv]
        field_simp [Real.pi_ne_zero]
    _ = ν.map scaleFwd :=
        (Measure.map_map (by fun_prop : Measurable scaleFwd)
          (by fun_prop : Measurable scaleInv)).symm
    _ = stationarySpectralMeasure P Y := by rw [hν_eq, stationarySpectralMeasure_def]

/-- Existence and uniqueness of the finite angular-frequency Bochner spectral measure. -/
theorem existsUnique_stationarySpectralMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ h : ℝ, (cov[Y h, Y 0; P] : ℂ) =
        ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) ∂μ :=
  ⟨stationarySpectralMeasure P Y,
    ⟨inferInstance,
      fun h ↦ by simpa using cov_eq_integral_stationarySpectralMeasure hstat hcont 0 h⟩,
    fun μ ⟨_, hrep⟩ ↦ eq_stationarySpectralMeasure μ hrep⟩

/-- Uncentered correlation spectral representation:
`∫ Y(t + h) Y(t) dP = ∫ exp(i ω h) d(stationaryCorrelationMeasure P Y)(ω)`. -/
theorem expect_mul_eq_integral_stationaryCorrelationMeasure {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y)
    (hcont : ContinuousInQM P Y) (t h : ℝ) :
    ((∫ ω₀, Y (t + h) ω₀ * Y t ω₀ ∂P : ℝ) : ℂ) =
      ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ))
        ∂stationaryCorrelationMeasure P Y := by
  have hmom : (∫ ω₀, Y (t + h) ω₀ * Y t ω₀ ∂P) = cov[Y (t + h), Y t; P] + P[Y 0] ^ 2 := by
    have hcov := covariance_eq_sub (hstat.memLp (t + h)) (hstat.memLp t)
    change cov[Y (t + h), Y t; P] =
      (∫ ω₀, Y (t + h) ω₀ * Y t ω₀ ∂P) - P[Y (t + h)] * P[Y t] at hcov
    rw [hstat.mean_eq_zero_at (t + h), hstat.mean_eq_zero_at t] at hcov
    linarith
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal (P[Y 0] ^ 2) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hint (ν : Measure ℝ) [IsFiniteMeasure ν] :
      Integrable (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ))) ν :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (norm_cexp_I_mul_real ω h).le)
  rw [hmom, Complex.ofReal_add, stationaryCorrelationMeasure_def,
    integral_add_measure (hint _) (hint _),
    cov_eq_integral_stationarySpectralMeasure hstat hcont t h,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp [Complex.real_smul]

end StationarySpectralMeasure

/-! ### 2. Rapid correlation decay in `L²(ℝ)` implies spectral density and zero atom at `0` -/

section RapidCorrelationDecay

open scoped FourierTransform

/-- Under `L²(ℝ)` lag autocovariance decay `∫ |cov[Y h, Y 0; P]|^2 dh < ∞`, a weakly stationary,
quadratic-mean continuous process `Y` admits a nonnegative spectral density `f_Y ∈ L¹(ℝ) ∩ L²(ℝ)`
such that `stationarySpectralMeasure P Y = volume.withDensity (ENNReal.ofReal ∘ f_Y)`, representing
`cov[Y (t + h), Y t; P]` as `Re ∫ exp(i ω h) f_Y(ω) dω` and forcing
`(stationarySpectralMeasure P Y) {0} = 0`. -/
theorem exists_spectralDensity_and_zero_atom_of_sq_integrable_cov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y)
    (hdecay : Integrable (fun h : ℝ ↦ |cov[Y h, Y 0; P]| ^ 2) volume) :
    ∃ f_Y : ℝ → ℝ,
      (∀ ω : ℝ, 0 ≤ f_Y ω) ∧
        Integrable f_Y volume ∧
        MemLp f_Y 2 volume ∧
        stationarySpectralMeasure P Y = volume.withDensity (fun ω ↦ ENNReal.ofReal (f_Y ω)) ∧
        (∀ t h : ℝ, cov[Y (t + h), Y t; P] =
          (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)).re) ∧
        stationarySpectralMeasure P Y {0} = 0 := by
  let c : ℝ → ℂ := fun h ↦ (cov[Y h, Y 0; P] : ℂ)
  have hc_cont : Continuous c :=
    Complex.continuous_ofReal.comp (hstat.continuous_cov_of_continuousInQM hcont)
  have hc_pd : Matrix.PosSemidef (fun a b : ℝ ↦ c (a - b)) := posSemidef_complex_cov_sub hstat
  have hc_L2 : MemLp c 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hc_cont.aestronglyMeasurable]
    exact hdecay.congr (Filter.Eventually.of_forall fun h ↦ by simp [c, Complex.norm_real])
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  let g : ℕ → ℝ → ℂ := fun n ↦ TauCeti.gaussianRegularize c (ε n)
  have hg_pd (n : ℕ) : Matrix.PosSemidef (fun a b : ℝ ↦ g n (a - b)) :=
    TauCeti.posSemidef_gaussianRegularize hc_pd (hε_pos n).le
  have hg_cont (n : ℕ) : Continuous (g n) := TauCeti.continuous_gaussianRegularize hc_cont (ε n)
  have hg_int (n : ℕ) : Integrable (g n) volume :=
    TauCeti.integrable_gaussianRegularize hc_pd.norm_apply_le_map_zero_re
      hc_cont.aestronglyMeasurable (hε_pos n)
  have hg_norm_le (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ ‖c x‖ := by
    change ‖TauCeti.gaussianRegularize c (ε n) x‖ ≤ ‖c x‖
    rw [TauCeti.gaussianRegularize_apply, norm_mul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hε_pos n, sq_nonneg ‖x‖]))
  have hg_L2 (n : ℕ) : MemLp (g n) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (hg_cont n).aestronglyMeasurable]
    refine ((memLp_two_iff_integrable_sq_norm hc_cont.aestronglyMeasurable).mp hc_L2).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_norm_le n x) 2
  have hg_eLp : Tendsto (fun n ↦ eLpNorm (g n - c) 2 volume) atTop (𝓝 0) := by
    refine _root_.TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Filter.Eventually.of_forall fun n ↦ (hg_cont n).aestronglyMeasurable) hc_L2 (C := 2)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦
        (TauCeti.tendsto_gaussianRegularize c x).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    change ‖g n x - c x‖ ≤ 2 * ‖c x‖
    linarith [norm_sub_le (g n x) (c x), hg_norm_le n x]
  let V : Lp ℂ 2 (volume : Measure ℝ) := (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hc_L2.toLp c)
  have hV_tendsto :
      Tendsto (fun n ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ).symm ((hg_L2 n).toLp (g n)))
        atTop (𝓝 V) :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).symm.continuous.continuousAt.tendsto.comp
      (tendsto_toLp_of_tendsto_eLpNorm hg_L2 hc_L2 hg_eLp)
  let V_fn : ℝ → ℂ := (Lp.aestronglyMeasurable V).mk V
  have hV_ae : (⇑V : ℝ → ℂ) =ᵐ[volume] V_fn := (Lp.aestronglyMeasurable V).ae_eq_mk
  obtain ⟨ns, _, hae_lim⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hV_tendsto).congr
      (fun n ↦ (hg_int n).coeFn_bochnerPlancherelEquiv_symm_toLp (hg_L2 n))
      hV_ae).exists_seq_tendsto_ae
  let κ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)
  have hκ_pos : 0 < κ := by positivity
  have hbf_eq (n : ℕ) (ω : ℝ) :
      bochnerFourierInv (g n) ω = ((κ * (𝓕⁻ (g n) ((2 * Real.pi)⁻¹ • ω)).re : ℝ) : ℂ) := by
    rw [bochnerFourierInv_eq_smul_fourierInv,
      TauCeti.fourierInv_eq_re_of_posSemidef (g n) (hg_pd n), Complex.real_smul]
    push_cast; rfl
  have hbf_re (n : ℕ) (ω : ℝ) :
      (bochnerFourierInv (g n) ω).re = κ * (𝓕⁻ (g n) ((2 * Real.pi)⁻¹ • ω)).re := by
    rw [hbf_eq, Complex.ofReal_re]
  have hbf_nonneg (n : ℕ) (ω : ℝ) : 0 ≤ (bochnerFourierInv (g n) ω).re := by
    rw [hbf_re]
    exact mul_nonneg hκ_pos.le (TauCeti.fourierInv_re_nonneg_of_posSemidef (g n) (hg_pd n)
      (hg_cont n) _)
  have hbf_lint (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (bochnerFourierInv (g n) ω).re ∂volume) =
        ENNReal.ofReal (κ * (2 * Real.pi) * cov[Y 0, Y 0; P]) := by
    have hfinv_int : Integrable (fun ξ : ℝ ↦ (𝓕⁻ (g n) ξ).re) volume :=
      Complex.reCLM.integrable_comp
        (TauCeti.integrable_fourierInv_of_posSemidef (g n) (hg_pd n) (hg_int n) (hg_cont n))
    have hfinv_mass : (∫ ξ : ℝ, (𝓕⁻ (g n) ξ).re) = cov[Y 0, Y 0; P] := by
      have h0 := TauCeti.integral_fourierAtom_withDensity_re_fourierInv
        (g n) (hg_pd n) (hg_int n) (hg_cont n) 0
      rw [integral_withDensity_eq_integral_toReal_smul
        (TauCeti.measurable_ofReal_re_fourierInv (hg_int n))
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h0
      have h0_re := congrArg Complex.re h0
      simp only [TauCeti.fourierAtom_zero_left, Complex.real_smul, mul_one] at h0_re
      rw [integral_complex_ofReal, Complex.ofReal_re] at h0_re
      have hg0 : (g n 0).re = cov[Y 0, Y 0; P] := by
        simp only [g, TauCeti.gaussianRegularize_apply_zero, c, Complex.ofReal_re]
      rw [hg0] at h0_re
      rw [← h0_re]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      exact (ENNReal.toReal_ofReal
        (TauCeti.fourierInv_re_nonneg_of_posSemidef (g n) (hg_pd n) (hg_cont n) ξ)).symm
    have hfn : (fun ω : ℝ ↦ (bochnerFourierInv (g n) ω).re) =
        fun ω : ℝ ↦ κ * (𝓕⁻ (g n) ((2 * Real.pi)⁻¹ * ω)).re := by
      ext ω; rw [hbf_re, smul_eq_mul]
    have hbf_re_int : Integrable (fun ω : ℝ ↦ (bochnerFourierInv (g n) ω).re) volume := by
      rw [hfn]
      exact (hfinv_int.comp_mul_left' (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul κ
    rw [← ofReal_integral_eq_lintegral_ofReal hbf_re_int
      (Filter.Eventually.of_forall (hbf_nonneg n)), hfn, integral_const_mul,
      Measure.integral_comp_mul_left (fun ξ : ℝ ↦ (𝓕⁻ (g n) ξ).re) (2 * Real.pi)⁻¹,
      hfinv_mass, inv_inv, abs_of_pos Real.two_pi_pos, smul_eq_mul]
    congr 1; ring
  let v₀ : ℝ → ℝ := fun ω ↦ max 0 (V_fn ω).re
  have hv₀_meas : Measurable v₀ :=
    measurable_const.max
      (Complex.continuous_re.measurable.comp
        (Lp.aestronglyMeasurable V).stronglyMeasurable_mk.measurable)
  have hv₀_nonneg (ω : ℝ) : 0 ≤ v₀ ω := le_max_left 0 _
  let v₀C : ℝ → ℂ := fun ω ↦ (v₀ ω : ℂ)
  have hv₀C_ae_Vfn : v₀C =ᵐ[volume] V_fn := by
    refine hae_lim.mono fun ω hω ↦ ?_
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hω
    have him := Complex.continuous_im.continuousAt.tendsto.comp hω
    have hre_nn : 0 ≤ (V_fn ω).re := ge_of_tendsto' hre fun k ↦ hbf_nonneg (ns k) ω
    have him_zero : (V_fn ω).im = 0 :=
      tendsto_nhds_unique him (by
        have hzero : (Complex.im ∘ fun k ↦ bochnerFourierInv (g (ns k)) ω) = fun _ ↦ 0 := by
          ext k; simp only [Function.comp_apply]; rw [hbf_eq, Complex.ofReal_im]
        rw [hzero]; exact tendsto_const_nhds)
    exact Complex.ext (by simp only [v₀C, Complex.ofReal_re, v₀, max_eq_right hre_nn])
      (by simp only [v₀C, Complex.ofReal_im, him_zero])
  have hv₀C_ae : v₀C =ᵐ[volume] (⇑V : ℝ → ℂ) := hv₀C_ae_Vfn.trans hV_ae.symm
  have hv₀C_L2 : MemLp v₀C 2 volume := (Lp.memLp V).ae_eq hv₀C_ae.symm
  have hv₀_L2 : MemLp v₀ 2 volume := by
    rw [memLp_two_iff_integrable_sq hv₀_meas.aestronglyMeasurable]
    exact ((memLp_two_iff_integrable_sq_norm hv₀C_L2.aestronglyMeasurable).mp hv₀C_L2).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [v₀C, Complex.norm_real])
  have hv₀_int : Integrable v₀ volume := by
    refine ⟨hv₀_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hv₀_nonneg)).mpr ?_⟩
    have hliminf_ae :
        (fun ω ↦ ENNReal.ofReal (v₀ ω)) =ᵐ[volume]
          fun ω ↦ liminf (fun k ↦ ENNReal.ofReal (bochnerFourierInv (g (ns k)) ω).re) atTop := by
      refine hae_lim.mono fun ω hω ↦ ?_
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hω
      have hre_nn : 0 ≤ (V_fn ω).re := ge_of_tendsto' hre fun k ↦ hbf_nonneg (ns k) ω
      have hcomp : Tendsto (fun k ↦ ENNReal.ofReal (bochnerFourierInv (g (ns k)) ω).re)
          atTop (𝓝 (ENNReal.ofReal (v₀ ω))) := by
        rw [show v₀ ω = (V_fn ω).re from max_eq_right hre_nn]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hre
      exact hcomp.liminf_eq.symm
    calc
      (∫⁻ ω, ENNReal.ofReal (v₀ ω) ∂volume)
        = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (bochnerFourierInv (g (ns k)) ω).re)
            atTop ∂volume := lintegral_congr_ae hliminf_ae
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (bochnerFourierInv (g (ns k)) ω).re ∂volume)
            atTop := by
          refine lintegral_liminf_le' fun k ↦ ?_
          have hfn : (fun ω ↦ ENNReal.ofReal (bochnerFourierInv (g (ns k)) ω).re) =
              fun ω ↦ ENNReal.ofReal κ *
                ENNReal.ofReal (𝓕⁻ (g (ns k)) ((2 * Real.pi)⁻¹ • ω)).re := by
            ext ω; rw [hbf_re, ENNReal.ofReal_mul hκ_pos.le]
          rw [hfn]
          exact (measurable_const.mul
            ((TauCeti.measurable_ofReal_re_fourierInv (hg_int (ns k))).comp
              (measurable_const_smul _))).aemeasurable
      _ = ENNReal.ofReal (κ * (2 * Real.pi) * cov[Y 0, Y 0; P]) := by
          simp_rw [hbf_lint]; exact tendsto_const_nhds.liminf_eq
      _ < ∞ := ENNReal.ofReal_lt_top
  have hBP_eq : Lp.bochnerPlancherelEquiv ℝ ℂ (hv₀C_L2.toLp v₀C) = hc_L2.toLp c := by
    have htoLp : hv₀C_L2.toLp v₀C = V := Lp.ext_iff.mpr (hv₀C_L2.coeFn_toLp.trans hv₀C_ae)
    rw [htoLp]; exact (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply (hc_L2.toLp c)
  have hbf_ae_c : bochnerFourier v₀C =ᵐ[volume] c :=
    ((Complex.ofRealCLM.integrable_comp hv₀_int).coeFn_bochnerPlancherelEquiv_toLp
      hv₀C_L2).symm.trans (hBP_eq ▸ hc_L2.coeFn_toLp)
  let f_Y : ℝ → ℝ := fun ω ↦ κ * v₀ (-ω)
  have hf_Y_meas : Measurable f_Y := measurable_const.mul (hv₀_meas.comp measurable_neg)
  have hf_Y_nonneg (ω : ℝ) : 0 ≤ f_Y ω := mul_nonneg hκ_pos.le (hv₀_nonneg (-ω))
  have hf_Y_int : Integrable f_Y volume := (hv₀_int.comp_neg).const_mul κ
  have hf_Y_L2 : MemLp f_Y 2 volume := by
    rw [memLp_two_iff_integrable_sq hf_Y_meas.aestronglyMeasurable]
    exact (((memLp_two_iff_integrable_sq hv₀_meas.aestronglyMeasurable).mp
      hv₀_L2).comp_neg.const_mul (κ ^ 2)).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [f_Y]; ring)
  have hfour_eq_bf (h : ℝ) :
      (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)) =
        bochnerFourier v₀C h := by
    rw [bochnerFourier_apply, ← integral_neg_eq_self]
    change (∫ ω : ℝ, Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (h : ℂ)) * (f_Y (-ω) : ℂ)) =
      (κ : ℂ) * ∫ x : ℝ, Complex.exp (-(⟪x, h⟫_ℝ : ℂ) * Complex.I) • v₀C x
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f_Y, v₀C]
    rw [neg_neg, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      smul_eq_mul, Complex.ofReal_mul]
    have hexp :
        Complex.I * ((-ω : ℝ) : ℂ) * (h : ℂ) = -(((h * ω : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hexp]; ring
  have hfour_cont :
      Continuous (fun h : ℝ ↦
        ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)) :=
    continuous_of_dominated
      (fun h ↦ (((by fun_prop : Continuous fun ω : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ))).measurable).mul
          (Complex.continuous_ofReal.measurable.comp hf_Y_meas)).aestronglyMeasurable)
      (fun h ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hf_Y_nonneg ω)])
      hf_Y_int (Filter.Eventually.of_forall fun ω ↦ by fun_prop)
  have hfour_ae_bf :
      (fun h : ℝ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)) =ᵐ[volume]
        bochnerFourier v₀C := Filter.Eventually.of_forall hfour_eq_bf
  have hfour_eq_c :
      (fun h : ℝ ↦ ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)) = c :=
    (hfour_cont.ae_eq_iff_eq volume hc_cont).mp (hfour_ae_bf.trans hbf_ae_c)
  let μ_Y : Measure ℝ := volume.withDensity (fun ω ↦ ENNReal.ofReal (f_Y ω))
  have hμ_Y_fin : IsFiniteMeasure μ_Y := isFiniteMeasure_withDensity_ofReal hf_Y_int.2
  have hμ_Y_rep (h : ℝ) :
      (cov[Y h, Y 0; P] : ℂ) =
        ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) ∂μ_Y := by
    have hch : (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) * (f_Y ω : ℂ)) =
        (cov[Y h, Y 0; P] : ℂ) := congrFun hfour_eq_c h
    rw [← hch]
    have hwd := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℝ))
      (f := fun ω ↦ ENNReal.ofReal (f_Y ω))
      (g := fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)))
      (ENNReal.continuous_ofReal.measurable.comp hf_Y_meas)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    rw [hwd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf_Y_nonneg ω), Complex.real_smul, mul_comm]
  have hspec_eq : stationarySpectralMeasure P Y = μ_Y :=
    (eq_stationarySpectralMeasure μ_Y hμ_Y_rep).symm
  refine ⟨f_Y, hf_Y_nonneg, hf_Y_int, hf_Y_L2, hspec_eq, fun t h ↦ ?_, ?_⟩
  · have hlag : cov[Y (t + h), Y t; P] = cov[Y h, Y 0; P] := by
      simpa [add_sub_cancel_left] using hstat.cov_eq_sub (t + h) t
    have hch := congrArg Complex.re (congrFun hfour_eq_c h)
    dsimp only [c] at hch; rw [Complex.ofReal_re] at hch; rw [hlag, ← hch]
  · rw [hspec_eq, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (by simp)]

/-- Under `L²(ℝ)` autocovariance decay, `(stationarySpectralMeasure P Y) {0} = 0`. -/
theorem stationarySpectralMeasure_singleton_zero_of_sq_integrable_cov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y)
    (hdecay : Integrable (fun h : ℝ ↦ |cov[Y h, Y 0; P]| ^ 2) volume) :
    stationarySpectralMeasure P Y {0} = 0 := by
  obtain ⟨_, _, _, _, _, _, hzero⟩ :=
    exists_spectralDensity_and_zero_atom_of_sq_integrable_cov hstat hcont hdecay
  exact hzero

end RapidCorrelationDecay

/-! ### 3. Yaglom truncated-exponential kernel and admissible spectral measures -/

section YaglomKernel

/-- The order-`d` Yaglom truncated-exponential kernel
`K_d(t, ω) = exp(i t ω) - ∑_{m=0}^{d-1} (i t ω)^m / m!`. -/
def yaglomKernel (d : ℕ) (t ω : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) -
    ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)

theorem yaglomKernel_def (d : ℕ) (t ω : ℝ) :
    yaglomKernel d t ω =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) -
        ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ) := by rfl

@[grind =] theorem yaglomKernel_apply (d : ℕ) (t ω : ℝ) :
    yaglomKernel d t ω =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) -
        ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ) := by rfl

@[simp] theorem yaglomKernel_zero (t ω : ℝ) :
    yaglomKernel 0 t ω = Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) := by
  simp [yaglomKernel_apply]

@[simp] theorem yaglomKernel_zero_left (d : ℕ) (ω : ℝ) :
    yaglomKernel d 0 ω = if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp [yaglomKernel_apply]
  | succ d => rw [yaglomKernel_apply, Finset.sum_range_succ']; simp

@[simp] theorem yaglomKernel_zero_right (d : ℕ) (t : ℝ) :
    yaglomKernel d t 0 = if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp [yaglomKernel_apply]
  | succ d => rw [yaglomKernel_apply, Finset.sum_range_succ']; simp

/-- One-step recurrence for the order-`d` Yaglom truncated-exponential kernel. -/
theorem yaglomKernel_succ (d : ℕ) (t ω : ℝ) :
    yaglomKernel (d + 1) t ω =
      yaglomKernel d t ω - (Complex.I * (t : ℂ) * (ω : ℂ)) ^ d / (d.factorial : ℂ) := by
  rw [yaglomKernel_apply, yaglomKernel_apply, Finset.sum_range_succ]; ring

/-- Joint continuity of `yaglomKernel d` on `ℝ × ℝ`. -/
theorem continuous_yaglomKernel (d : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ yaglomKernel d p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ yaglomKernel d p.1 p.2) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) -
        ∑ m ∈ Finset.range d, (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) ^ m / (m.factorial : ℂ) := by
    ext p; exact yaglomKernel_apply d p.1 p.2
  rw [heq]
  exact (by fun_prop : Continuous _).sub (continuous_finsetSum _ fun m _ ↦ by fun_prop)

/-- Continuity of `t ↦ yaglomKernel d t ω` for fixed frequency `ω : ℝ`. -/
theorem continuous_yaglomKernel_left (d : ℕ) (ω : ℝ) :
    Continuous (fun t : ℝ ↦ yaglomKernel d t ω) :=
  (continuous_yaglomKernel d).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `ω ↦ yaglomKernel d t ω` for fixed time `t : ℝ`. -/
theorem continuous_yaglomKernel_right (d : ℕ) (t : ℝ) :
    Continuous (fun ω : ℝ ↦ yaglomKernel d t ω) :=
  (continuous_yaglomKernel d).comp (continuous_const.prodMk continuous_id)

/-- Backward finite difference of `t ↦ exp(i t ω)`. -/
theorem backDiff_exp (d : ℕ) (ι ω t : ℝ) :
    backDiff d ι (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))) t =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d := by
  induction d generalizing t with
  | zero => simp [backDiff_zero]
  | succ d ih =>
    rw [backDiff_succ, ih t, ih (t - ι)]
    have hsplit :
        Complex.exp (Complex.I * ((t - ι : ℝ) : ℂ) * (ω : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
            Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit]; ring

/-- Allowable signed measures of order `d` annihilate the Taylor-polynomial truncation in
`yaglomKernel d · ω`. -/
theorem signedIntegral_yaglomKernel_eq_exp {d : ℕ} {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) (ω : ℝ) :
    signedIntegral μ (fun t : ℝ ↦ yaglomKernel d t ω) =
      signedIntegral μ (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) := by
  have hpoly_cont : Continuous (fun t : ℝ ↦
      ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)) :=
    continuous_finsetSum _ fun m _ ↦ by fun_prop
  have hpoly_zero :
      signedIntegral μ (fun t : ℝ ↦
        ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)) = 0 := by
    rw [signedIntegral_finsetSum μ (Finset.range d)
      (fun m _ ↦ hμ.1.integrable_of_continuous (by fun_prop))]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    let c_m : ℂ := (Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)
    have hfn : (fun t : ℝ ↦ (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)) =
        fun t : ℝ ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight c_m) (t ^ m) := by
      ext t; simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Complex.real_smul, c_m]; push_cast; ring
    rw [hfn, ← clm_apply_signedIntegral ((ContinuousLinearMap.id ℝ ℝ).smulRight c_m)
      (hμ.1.integrable_of_continuous (continuous_pow m)),
      ((isAllowableMeasure_iff_monomial d μ).mp hμ).2 m (Finset.mem_range.mp hm), map_zero]
  have hfn : (fun t : ℝ ↦ yaglomKernel d t ω) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) -
        ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ) := by
    ext t; exact yaglomKernel_apply d t ω
  rw [hfn, signedIntegral_sub (hμ.1.integrable_of_continuous (by fun_prop))
    (hμ.1.integrable_of_continuous hpoly_cont), hpoly_zero, sub_zero]

/-- Backward finite difference of `yaglomKernel d · ω`. -/
theorem backDiff_yaglomKernel (d : ℕ) (ι ω t : ℝ) :
    backDiff d ι (fun s : ℝ ↦ yaglomKernel d s ω) t =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d := by
  rw [← signedIntegral_diffAllowableMeasure,
    signedIntegral_yaglomKernel_eq_exp (isAllowableMeasure_diffAllowableMeasure d ι t) ω,
    signedIntegral_diffAllowableMeasure, backDiff_exp]

private lemma yaglomKernel_succ_eq_integral (d : ℕ) (t ω : ℝ) :
    yaglomKernel (d + 1) t ω =
      (Complex.I * (ω : ℂ)) * ∫ u in (0 : ℝ)..t, yaglomKernel d u ω := by
  have hderiv (u : ℝ) :
      HasDerivAt (fun s : ℝ ↦ yaglomKernel (d + 1) s ω)
        ((Complex.I * (ω : ℂ)) * yaglomKernel d u ω) u := by
    have hfun : (fun s : ℝ ↦ yaglomKernel (d + 1) s ω) =
        fun s : ℝ ↦ Complex.exp ((Complex.I * (ω : ℂ)) * (s : ℂ)) -
          ∑ m ∈ Finset.range (d + 1),
            ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) * ((s : ℂ) ^ m) := by
      ext s; rw [yaglomKernel_apply]
      congr 1
      · congr 1; ring
      · refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hfun]
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I * (ω : ℂ)) * (s : ℂ)))
        ((Complex.I * (ω : ℂ)) * Complex.exp ((Complex.I * (ω : ℂ)) * (u : ℂ))) u := by
      simpa [mul_comm, mul_one] using (hofReal.const_mul (Complex.I * (ω : ℂ))).cexp
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ m ∈ Finset.range (d + 1),
          ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) * ((s : ℂ) ^ m))
        (∑ m ∈ Finset.range (d + 1),
          ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)) *
            ((m : ℂ) * ((u : ℂ) ^ (m - 1)))) u := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hp : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ m) ((m : ℂ) * ((u : ℂ) ^ (m - 1))) u := by
        simpa [mul_one] using hofReal.fun_pow m
      exact hp.const_mul _
    convert hexp.sub hsum using 1
    rw [yaglomKernel_apply, mul_sub, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    congr 1
    · congr 2; ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hm1]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hderiv u)
    ((continuous_const.mul (continuous_yaglomKernel_left d ω)).intervalIntegrable 0 t)
  rw [yaglomKernel_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero d)),
    sub_zero, intervalIntegral.integral_const_mul] at hint
  exact hint.symm

/-- Taylor remainder norm bound: `‖yaglomKernel d t ω‖ ≤ (|t| * |ω|) ^ d / d!`. -/
theorem norm_yaglomKernel_le (d : ℕ) (t ω : ℝ) :
    ‖yaglomKernel d t ω‖ ≤ (|t| * |ω|) ^ d / (d.factorial : ℝ) := by
  induction d generalizing t with
  | zero => rw [yaglomKernel_zero, norm_cexp_I_mul_real]; simp
  | succ d ih =>
    rw [yaglomKernel_succ_eq_integral, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hstep (s : ℝ) :
        ‖∫ u in (0 : ℝ)..s, yaglomKernel d u ω‖ ≤
          (|s| ^ (d + 1) * |ω| ^ d) / ((d + 1).factorial : ℝ) := by
      have hcont_bd : Continuous (fun u : ℝ ↦ (|u| * |ω|) ^ d / (d.factorial : ℝ)) := by fun_prop
      by_cases hs : 0 ≤ s
      · have hint_bound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs
          (Filter.Eventually.of_forall fun u _ ↦ ih u) (hcont_bd.intervalIntegrable 0 s)
        have hpos_int :
            (∫ u in (0 : ℝ)..s, (|u| * |ω|) ^ d / (d.factorial : ℝ)) =
              (s ^ (d + 1) * |ω| ^ d) / ((d + 1).factorial : ℝ) := by
          have hcongr :
              (∫ u in (0 : ℝ)..s, (|u| * |ω|) ^ d / (d.factorial : ℝ)) =
                ∫ u in (0 : ℝ)..s, u ^ d * (|ω| ^ d / (d.factorial : ℝ)) :=
            intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hs] at hu; rw [abs_of_nonneg hu.1, mul_pow, mul_div_assoc]
          rw [hcongr, intervalIntegral.integral_mul_const, integral_pow,
            zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          field_simp
        rw [abs_of_nonneg hs]; exact hint_bound.trans_eq hpos_int
      · push Not at hs
        rw [intervalIntegral.integral_symm, norm_neg]
        have hint_bound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.le
          (Filter.Eventually.of_forall fun u _ ↦ ih u) (hcont_bd.intervalIntegrable s 0)
        have hneg_int :
            (∫ u in s..(0 : ℝ), (|u| * |ω|) ^ d / (d.factorial : ℝ)) =
              ((-s) ^ (d + 1) * |ω| ^ d) / ((d + 1).factorial : ℝ) := by
          have hcongr :
              (∫ u in s..(0 : ℝ), (|u| * |ω|) ^ d / (d.factorial : ℝ)) =
                ∫ u in s..(0 : ℝ), ((-u) ^ d) * (|ω| ^ d / (d.factorial : ℝ)) :=
            intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hs.le] at hu; rw [abs_of_nonpos hu.2, mul_pow, mul_div_assoc]
          rw [hcongr, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ u ^ d), neg_zero, integral_pow,
            zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          field_simp
        rw [abs_of_neg hs]; exact hint_bound.trans_eq hneg_int
    calc
      |ω| * ‖∫ u in (0 : ℝ)..t, yaglomKernel d u ω‖
        ≤ |ω| * ((|t| ^ (d + 1) * |ω| ^ d) / ((d + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hstep t) (abs_nonneg ω)
      _ = (|t| * |ω|) ^ (d + 1) / ((d + 1).factorial : ℝ) := by rw [mul_pow, pow_succ]; ring

/-- High-frequency polynomial bound on `yaglomKernel d t ω` for `1 ≤ |ω|`. -/
theorem norm_yaglomKernel_le_of_one_le (d : ℕ) (t : ℝ) {ω : ℝ} (hω : 1 ≤ |ω|) :
    ‖yaglomKernel d t ω‖ ≤
      (1 + ∑ m ∈ Finset.range d, |t| ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) := by
  have hone : (1 : ℝ) ≤ |ω| ^ (d - 1) := one_le_pow₀ hω
  rw [yaglomKernel_apply]
  calc
    ‖Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) -
        ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)‖
      ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ +
          ‖∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)‖ :=
            norm_sub_le _ _
    _ ≤ 1 + ∑ m ∈ Finset.range d,
          ‖(Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ)‖ := by
            rw [norm_cexp_I_mul_real]; exact add_le_add_right (norm_sum_le _ _) 1
    _ ≤ 1 * |ω| ^ (d - 1) +
          ∑ m ∈ Finset.range d, (|t| ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) := by
            refine add_le_add (by linarith) (Finset.sum_le_sum fun m hm ↦ ?_)
            have hm_le : m ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hm)
            rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              Complex.norm_natCast, mul_pow, mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hω hm_le) (by positivity)
    _ = (1 + ∑ m ∈ Finset.range d, |t| ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) := by
            rw [← Finset.sum_mul, add_mul]

/-- The order-`d` Yaglom spectral-measure weight controlling `‖yaglomKernel d t ω‖ ^ 2` across both
`|ω| ≤ 1` (`ω ^ (2 * d)`) and `1 < |ω|` (`ω ^ (2 * (d - 1))`). -/
def yaglomWeight (d : ℕ) (ω : ℝ) : ℝ :=
  if |ω| ≤ 1 then ω ^ (2 * d) else ω ^ (2 * (d - 1))

theorem yaglomWeight_def (d : ℕ) (ω : ℝ) :
    yaglomWeight d ω = if |ω| ≤ 1 then ω ^ (2 * d) else ω ^ (2 * (d - 1)) := by rfl

@[simp, grind =] theorem yaglomWeight_apply (d : ℕ) (ω : ℝ) :
    yaglomWeight d ω = if |ω| ≤ 1 then ω ^ (2 * d) else ω ^ (2 * (d - 1)) := by rfl

/-- Nonnegativity of `yaglomWeight d ω` for all `ω : ℝ`. -/
theorem yaglomWeight_nonneg (d : ℕ) (ω : ℝ) : 0 ≤ yaglomWeight d ω := by
  rw [yaglomWeight_apply]; split_ifs <;> exact even_pow_nonneg ω _

/-- Borel measurability of `yaglomWeight d` on `ℝ`. -/
theorem measurable_yaglomWeight (d : ℕ) : Measurable (yaglomWeight d) := by
  have hfn : yaglomWeight d = fun ω ↦ if |ω| ≤ 1 then ω ^ (2 * d) else ω ^ (2 * (d - 1)) :=
    funext (yaglomWeight_apply d)
  rw [hfn]
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_id.pow_const _) (measurable_id.pow_const _)

/-- Admissible order-`d` Yaglom spectral measure on `ℝ`: no atom at `0`, integrable low-frequency
weight `min 1 (ω ^ (2 * d))`, and integrable `yaglomWeight d`. -/
structure IsYaglomSpectralMeasure (d : ℕ) (F : Measure ℝ) : Prop where
  /-- Absence of a spectral atom at `0`. -/
  atom_zero : F {0} = 0
  /-- Integrability of `min 1 (ω ^ (2 * d))` against `F`. -/
  integrable_min_pow : Integrable (fun ω : ℝ ↦ min 1 (ω ^ (2 * d))) F
  /-- Integrability of `yaglomWeight d` against `F`, ensuring `yaglomKernel d t ∈ L²(F)`. -/
  integrable_yaglomWeight : Integrable (yaglomWeight d) F

@[grind =] theorem isYaglomSpectralMeasure_iff {d : ℕ} {F : Measure ℝ} :
    IsYaglomSpectralMeasure d F ↔
      F {0} = 0 ∧
        Integrable (fun ω : ℝ ↦ min 1 (ω ^ (2 * d))) F ∧
          Integrable (yaglomWeight d) F :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- For any order `d`, every finite measure `F` with `F {0} = 0` and finite `(2 * (d - 1))`-th
moment is an admissible Yaglom spectral measure. -/
theorem isYaglomSpectralMeasure_of_isFiniteMeasure {d : ℕ} {F : Measure ℝ} [IsFiniteMeasure F]
    (h0 : F {0} = 0) (hmom : Integrable (fun ω : ℝ ↦ ω ^ (2 * (d - 1))) F) :
    IsYaglomSpectralMeasure d F := by
  have hmin : Integrable (fun ω : ℝ ↦ min 1 (ω ^ (2 * d))) F :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (even_pow_nonneg ω d))]
        exact min_le_left _ _)
  have hw : Integrable (yaglomWeight d) F := by
    refine ((integrable_const (1 : ℝ)).add hmom).mono'
      (measurable_yaglomWeight d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (yaglomWeight_nonneg d ω), yaglomWeight_apply, Pi.add_apply]
    split_ifs with hω
    · have habs : |ω| ^ (2 * d) ≤ 1 := pow_le_one₀ (abs_nonneg ω) hω
      have hle1 : ω ^ (2 * d) ≤ 1 := by simpa [pow_mul, sq_abs] using habs
      linarith [even_pow_nonneg ω (d - 1)]
    · linarith
  exact ⟨h0, hmin, hw⟩

/-- For `d ≤ 1`, every finite measure `F` with `F {0} = 0` is an admissible Yaglom spectral
measure. -/
theorem isYaglomSpectralMeasure_of_isFiniteMeasure_le_one {d : ℕ} (hd : d ≤ 1)
    {F : Measure ℝ} [IsFiniteMeasure F] (h0 : F {0} = 0) :
    IsYaglomSpectralMeasure d F := by
  refine isYaglomSpectralMeasure_of_isFiniteMeasure h0 ?_
  have hsub : d - 1 = 0 := by omega
  simp [hsub]

/-- Canonical Yaglom spectral measure `dF(ω) = ω ^ (-2 * d) dF_Y(ω)` derived from any finite
spectral measure `F_Y` with `F_Y {0} = 0`, for every `d : ℕ`. -/
theorem isYaglomSpectralMeasure_withDensity_inv_pow (d : ℕ) {F_Y : Measure ℝ}
    [IsFiniteMeasure F_Y] (h0 : F_Y {0} = 0) :
    IsYaglomSpectralMeasure d (F_Y.withDensity (fun ω : ℝ ↦ ENNReal.ofReal ((ω ^ (2 * d))⁻¹))) := by
  let dens : ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((ω ^ (2 * d))⁻¹)
  have hdens_meas : Measurable dens :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _).inv
  have hne0 : ∀ᵐ ω ∂F_Y, ω ≠ 0 := by
    rwa [ae_iff, show {ω : ℝ | ¬ω ≠ 0} = {0} by ext ω; simp]
  have hF0 : F_Y.withDensity dens {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0), setLIntegral_measure_zero _ _ h0]
  have hmin : Integrable (fun ω : ℝ ↦ min 1 (ω ^ (2 * d))) (F_Y.withDensity dens) := by
    rw [integrable_withDensity_iff hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).mono'
      (((by fun_prop : Continuous fun ω : ℝ ↦ min 1 (ω ^ (2 * d))).measurable).mul
        (ENNReal.measurable_toReal.comp hdens_meas)).aestronglyMeasurable ?_
    filter_upwards [hne0] with ω hω
    have hpow_pos : 0 < ω ^ (2 * d) := by
      simpa [pow_mul] using pow_pos (sq_pos_of_ne_zero hω) d
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpow_pos.le),
      Real.norm_of_nonneg (mul_nonneg (le_min zero_le_one hpow_pos.le)
        (inv_nonneg.mpr hpow_pos.le))]
    calc
      min 1 (ω ^ (2 * d)) * (ω ^ (2 * d))⁻¹
        ≤ ω ^ (2 * d) * (ω ^ (2 * d))⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hpow_pos.le)
      _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
  have hw : Integrable (yaglomWeight d) (F_Y.withDensity dens) := by
    rw [integrable_withDensity_iff hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_yaglomWeight d).mul
        (ENNReal.measurable_toReal.comp hdens_meas)).aestronglyMeasurable ?_
    filter_upwards [hne0] with ω hω
    have hpow_pos : 0 < ω ^ (2 * d) := by
      simpa [pow_mul] using pow_pos (sq_pos_of_ne_zero hω) d
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpow_pos.le),
      Real.norm_of_nonneg (mul_nonneg (yaglomWeight_nonneg d ω) (inv_nonneg.mpr hpow_pos.le)),
      yaglomWeight_apply]
    split_ifs with hle
    · rw [mul_inv_cancel₀ hpow_pos.ne']
    · push Not at hle
      have hle_pow : ω ^ (2 * (d - 1)) ≤ ω ^ (2 * d) := by
        simpa [pow_mul, sq_abs] using pow_le_pow_right₀ hle.le (show 2 * (d - 1) ≤ 2 * d by omega)
      calc
        ω ^ (2 * (d - 1)) * (ω ^ (2 * d))⁻¹
          ≤ ω ^ (2 * d) * (ω ^ (2 * d))⁻¹ :=
              mul_le_mul_of_nonneg_right hle_pow (inv_nonneg.mpr hpow_pos.le)
        _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
  exact ⟨hF0, hmin, hw⟩

private lemma norm_sq_yaglomKernel_le (d : ℕ) {R t : ℝ} (hR : |t| ≤ R) (ω : ℝ) :
    ‖yaglomKernel d t ω‖ ^ 2 ≤
      max ((R ^ d / (d.factorial : ℝ)) ^ 2)
        ((1 + ∑ m ∈ Finset.range d, R ^ m / (m.factorial : ℝ)) ^ 2) * yaglomWeight d ω := by
  rw [yaglomWeight_apply]
  split_ifs with hω
  · have h1 : ‖yaglomKernel d t ω‖ ≤ (R ^ d / (d.factorial : ℝ)) * |ω| ^ d := by
      calc
        ‖yaglomKernel d t ω‖ ≤ (|t| * |ω|) ^ d / (d.factorial : ℝ) := norm_yaglomKernel_le d t ω
        _ = (|t| ^ d / (d.factorial : ℝ)) * |ω| ^ d := by rw [mul_pow, mul_div_right_comm]
        _ ≤ (R ^ d / (d.factorial : ℝ)) * |ω| ^ d :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) hR d) (by positivity))
              (by positivity)
    have hsq : ‖yaglomKernel d t ω‖ ^ 2 ≤ (R ^ d / (d.factorial : ℝ)) ^ 2 * ω ^ (2 * d) := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, sq_abs, ← pow_mul] at hpow; exact hpow
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (even_pow_nonneg ω d))
  · push Not at hω
    have h1 : ‖yaglomKernel d t ω‖ ≤
        (1 + ∑ m ∈ Finset.range d, R ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) := by
      calc
        ‖yaglomKernel d t ω‖
          ≤ (1 + ∑ m ∈ Finset.range d, |t| ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) :=
              norm_yaglomKernel_le_of_one_le d t hω.le
        _ ≤ (1 + ∑ m ∈ Finset.range d, R ^ m / (m.factorial : ℝ)) * |ω| ^ (d - 1) :=
              mul_le_mul_of_nonneg_right
                (add_le_add_right (Finset.sum_le_sum fun m _ ↦
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) hR m) (by positivity))
                  1)
                (by positivity)
    have hsq : ‖yaglomKernel d t ω‖ ^ 2 ≤
        (1 + ∑ m ∈ Finset.range d, R ^ m / (m.factorial : ℝ)) ^ 2 * ω ^ (2 * (d - 1)) := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, sq_abs, ← pow_mul] at hpow; exact hpow
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (even_pow_nonneg ω (d - 1)))

/-- Under `IsYaglomSpectralMeasure d F`, `yaglomKernel d t ∈ L²(F)` for every `t : ℝ`. -/
theorem IsYaglomSpectralMeasure.memLp_yaglomKernel {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (t : ℝ) :
    MemLp (yaglomKernel d t) 2 F := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_yaglomKernel_right d t).aestronglyMeasurable]
  let C : ℝ := max ((|t| ^ d / (d.factorial : ℝ)) ^ 2)
    ((1 + ∑ m ∈ Finset.range d, |t| ^ m / (m.factorial : ℝ)) ^ 2)
  refine (hF.integrable_yaglomWeight.const_mul C).mono'
    ((continuous_yaglomKernel_right d t).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_yaglomKernel_le d (le_refl |t|) ω)

/-- Under `IsYaglomSpectralMeasure d F`, `t ↦ toLp (yaglomKernel d t)` is continuous in `Lp ℂ 2 F`.
-/
theorem IsYaglomSpectralMeasure.continuous_toLp_yaglomKernel {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) :
    Continuous (fun t : ℝ ↦ (hF.memLp_yaglomKernel t).toLp (yaglomKernel d t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  let C : ℝ := max ((R ^ d / (d.factorial : ℝ)) ^ 2)
    ((1 + ∑ m ∈ Finset.range d, R ^ m / (m.factorial : ℝ)) ^ 2)
  have hC_nn : 0 ≤ C := le_trans (sq_nonneg _) (le_max_left _ _)
  let bound : ℝ → ℝ := fun ω ↦ Real.sqrt (C * yaglomWeight d ω)
  have hbound_meas : AEStronglyMeasurable bound F :=
    (measurable_const.mul (measurable_yaglomWeight d)).sqrt.aestronglyMeasurable
  have hbound_L2 : MemLp bound 2 F := by
    rw [memLp_two_iff_integrable_sq hbound_meas]
    exact (hF.integrable_yaglomWeight.const_mul C).congr (Filter.Eventually.of_forall fun ω ↦
      (Real.sq_sqrt (mul_nonneg hC_nn (yaglomWeight_nonneg d ω))).symm)
  have hball : ∀ᶠ t in 𝓝 t₀, |t| ≤ R := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have heLp :
      Tendsto (fun t ↦ eLpNorm (yaglomKernel d t - yaglomKernel d t₀) 2 F) (𝓝 t₀) (𝓝 0) := by
    refine _root_.TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Filter.Eventually.of_forall fun t ↦ (continuous_yaglomKernel_right d t).aestronglyMeasurable)
      hbound_L2 (C := 2) ?_ (Filter.Eventually.of_forall fun ω ↦
        (continuous_yaglomKernel_left d ω).continuousAt.tendsto)
    filter_upwards [hball] with t ht
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    change ‖yaglomKernel d t ω - yaglomKernel d t₀ ω‖ ≤ 2 * ‖bound ω‖
    have ht_le : ‖yaglomKernel d t ω‖ ≤ bound ω :=
      (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC_nn (yaglomWeight_nonneg d ω))).mpr
        (norm_sq_yaglomKernel_le d ht ω)
    have ht₀_le : ‖yaglomKernel d t₀ ω‖ ≤ bound ω :=
      (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC_nn (yaglomWeight_nonneg d ω))).mpr
        (norm_sq_yaglomKernel_le d (by linarith : |t₀| ≤ R) ω)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith [norm_sub_le (yaglomKernel d t ω) (yaglomKernel d t₀ ω)]
  exact tendsto_toLp_of_tendsto_eLpNorm hF.memLp_yaglomKernel (hF.memLp_yaglomKernel t₀) heLp

/-- Under `IsYaglomSpectralMeasure d F`, `ω ↦ exp(i t ω) * (1 - exp(-i ι ω)) ^ d` lies in
`L²(F)`. -/
theorem IsYaglomSpectralMeasure.memLp_diffFactor {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (t ι : ℝ) :
    MemLp (fun ω : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d) 2 F := by
  have heq :
      (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d) =
        ∑ k ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • yaglomKernel d (t - (k : ℝ) * ι) := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact (backDiff_yaglomKernel d ι ω t).symm
  rw [heq]
  exact memLp_finsetSum' (Finset.range (d + 1)) fun k _ ↦
    (hF.memLp_yaglomKernel (t - (k : ℝ) * ι)).const_smul _

end YaglomKernel

end Papers.arxiv_2501_15680

end
