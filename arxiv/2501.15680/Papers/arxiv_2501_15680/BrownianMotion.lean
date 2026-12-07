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

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
public import Papers.arxiv_2501_15680.Equivalence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Two-Sided Brownian Motion as an `I(1)` and `IRF(1)` Process on `ℝ`

This module formalizes the Brownian motion application on the real line for Jongwook Kim,
*Random Processes with Stationary Increments and Intrinsic Random Functions on the Real Line*
(`arXiv:2501.15680v2`, `arXiv:2501.15680`), under standard Lean axioms:

1. **Scaled two-sided Brownian motion and unconditional existence**: the predicate
   `IsScaledTwoSidedBrownian P C X` scaling a canonical two-sided Brownian motion
   `ProbabilityTheory.IsTwoSidedBrownian P B` by `√C` (`C > 0`), unit-scale equivalence with
   `ProbabilityTheory.IsTwoSidedBrownian`, automatic probability-measure structure, and
   unconditional existence (`exists_isScaledTwoSidedBrownian`).
2. **Piecewise covariance, mean-square increments, and quadratic-mean continuity**: the piecewise
   two-sided Brownian covariance kernel `brownianCov C t s`, its exact absolute-value linear
   combination `brownianCov C t s = (C / 2) * (|t| + |s| - |t - s|)` across all sign combinations,
   square-integrability, a.e. vanishing at `0`, zero expectation, variance `C * |t|`, covariance
   `cov[X t, X s; P] = brownianCov C t s`, mean-square increment `C * |t - s|`, and continuity in
   quadratic mean (`ContinuousInQM P X`).
3. **Stationary-increment `I(1)` and intrinsic-random-function `IRF(1)` structure**: order-`1`
   stationary increments (`IsRPSI P X 1`), equivalence-derived `IsIRF P X 1` via
   `isIRF_iff_isRPSI_of_one_le`, strict order-`1` non-stationarity (`¬IsWeaklyStationary P X` and
   `¬IsIRF P X 0`), order-`1` intrinsic covariance function `h ↦ -(C / 2) * |h|`, and closed-form
   Bartlett tent increment autocovariance / structure function `C * max 0 (|ι| - |h|)`.
4. **White-noise Fourier spectral representations**: the continuous Brownian spectral kernel
   `brownianSpectralKernel t ω = (e^{itω} - 1) / (iω)` (`t` at `ω = 0`), its `L²(ℝ)` norm-square
   identity via `Real.euclideanFejerKernel`, polarized two-time spectral covariance integral,
   allowable-measure constant annihilation and `L²(ℝ)` Fubini spectral covariance representation on
   `Λ₁`, finite-difference spectral transfer function, and exact Fourier structure-function integral
   evaluated via `Real.integral_euclideanFejerKernel_mul_cexp_pos` and
   `Real.euclideanBartlettWeight`.

## Main declarations

* `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian`: two-sided Brownian motion on `ℝ` with
  diffusivity scale `C > 0`.
* `Papers.arxiv_2501_15680.exists_isScaledTwoSidedBrownian`: unconditional probability-space
  witness for `IsScaledTwoSidedBrownian` at every `C > 0`.
* `Papers.arxiv_2501_15680.brownianCov`,
  `Papers.arxiv_2501_15680.brownianCov_eq_abs_combo`: piecewise Brownian covariance kernel and
  its global absolute-value representation.
* `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.cov_eq`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.continuousInQM`: covariance evaluation and
  quadratic-mean continuity of scaled two-sided Brownian motion.
* `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.isRPSI_one`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.isIRF_one`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.not_isWeaklyStationary`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.not_isIRF_zero`: strict `I(1)` / `IRF(1)`
  classification of Brownian motion on `ℝ`.
* `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.isIntrinsicCovarianceFn_one`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.cov_backDiff_one`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.structureFn_one`: order-`1` intrinsic
  covariance function `-(C / 2) * |h|` and Bartlett tent structure function `C * max 0 (|ι| - |h|)`.
* `Papers.arxiv_2501_15680.brownianSpectralKernel`,
  `Papers.arxiv_2501_15680.brownianCov_eq_spectral_integral`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.cov_processIntegral_eq_spectral_integral`,
  `Papers.arxiv_2501_15680.IsScaledTwoSidedBrownian.cov_backDiff_one_eq_spectral_integral`:
  exact `L²(ℝ)` Fourier / spectral representations of Brownian covariance, allowable-measure
  pairings, and first-difference structure functions.

## Source correspondence

* Section 4.1, two-sided Brownian motion with `X(0) = 0` and positive diffusivity `C > 0`
  (lines 495–506): `IsScaledTwoSidedBrownian`, `isScaledTwoSidedBrownian_one_iff`,
  `exists_isScaledTwoSidedBrownian`, `brownianCov`, `brownianCov_eq_abs_combo`,
  `IsScaledTwoSidedBrownian.eval_zero_ae`, `IsScaledTwoSidedBrownian.cov_eq`,
  `IsScaledTwoSidedBrownian.continuousInQM`.
* Section 4.1, `I(1)` and `IRF(1)` equivalence, allowable-measure stationarity, and intrinsic
  covariance / structure function (lines 508–520): `IsScaledTwoSidedBrownian.isRPSI_one`,
  `IsScaledTwoSidedBrownian.isIRF_one`, `IsScaledTwoSidedBrownian.not_isWeaklyStationary`,
  `IsScaledTwoSidedBrownian.not_isIRF_zero`,
  `IsScaledTwoSidedBrownian.isIntrinsicCovarianceFn_one`,
  `IsScaledTwoSidedBrownian.cov_backDiff_one`, `IsScaledTwoSidedBrownian.structureFn_one`,
  `IsScaledTwoSidedBrownian.structureFn_one_eq_bartlett`.
* Section 4.1, spectral representation, allowable-measure Fubini / constant annihilation, and
  stationary first-difference spectral structure function (lines 498, 509–531):
  `brownianSpectralKernel`, `memLp_brownianSpectralKernel`,
  `integrable_norm_sq_brownianSpectralKernel`, `integral_norm_sq_brownianSpectralKernel`,
  `brownianCov_eq_spectral_integral`, `IsScaledTwoSidedBrownian.cov_eq_spectral_integral`,
  `signedIntegral_brownianSpectralKernel_of_allowable_one`,
  `memLp_signedIntegral_brownianSpectralKernel`,
  `IsScaledTwoSidedBrownian.cov_processIntegral_eq_spectral_integral`,
  `IsScaledTwoSidedBrownian.cov_processIntegral_allowable_one_eq_fourier`,
  `signedIntegral_diffAllowableMeasure_brownianSpectralKernel`,
  `IsScaledTwoSidedBrownian.cov_backDiff_one_eq_spectral_integral`,
  `IsScaledTwoSidedBrownian.structureFn_one_eq_spectral_integral`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15680

open MeasureTheory PaperLib ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

/-! ### 1. Scaled two-sided Brownian motion on `ℝ` and unconditional existence -/

section ScaledTwoSidedBrownian

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is a scaled two-sided Brownian motion on `ℝ`
with diffusivity constant `C` under `P` if `0 < C` and `X t ω = √C * B t ω` for a canonical
two-sided standard Brownian motion `B` (`ProbabilityTheory.IsTwoSidedBrownian P B`). -/
def IsScaledTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : ℝ)
    (X : ℝ → Ω → ℝ) : Prop :=
  0 < C ∧ ∃ B : ℝ → Ω → ℝ, ProbabilityTheory.IsTwoSidedBrownian P B ∧
    ∀ (t : ℝ) (ω : Ω), X t ω = Real.sqrt C * B t ω

theorem isScaledTwoSidedBrownian_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : ℝ)
    (X : ℝ → Ω → ℝ) :
    IsScaledTwoSidedBrownian P C X =
      (0 < C ∧ ∃ B : ℝ → Ω → ℝ, ProbabilityTheory.IsTwoSidedBrownian P B ∧
        ∀ (t : ℝ) (ω : Ω), X t ω = Real.sqrt C * B t ω) := by
  rfl

@[simp, grind =] theorem isScaledTwoSidedBrownian_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ} :
    IsScaledTwoSidedBrownian P C X ↔
      0 < C ∧ ∃ B : ℝ → Ω → ℝ, ProbabilityTheory.IsTwoSidedBrownian P B ∧
        ∀ (t : ℝ) (ω : Ω), X t ω = Real.sqrt C * B t ω := by
  rfl

/-- Positivity of the diffusivity scale `C` for `IsScaledTwoSidedBrownian P C X`. -/
theorem IsScaledTwoSidedBrownian.pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ}
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedBrownian P C X) : 0 < C :=
  (isScaledTwoSidedBrownian_iff.mp hX).1

/-- At unit diffusivity `C = 1`, `IsScaledTwoSidedBrownian` coincides with
`ProbabilityTheory.IsTwoSidedBrownian`. -/
theorem isScaledTwoSidedBrownian_one_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} :
    IsScaledTwoSidedBrownian P 1 X ↔ ProbabilityTheory.IsTwoSidedBrownian P X := by
  rw [isScaledTwoSidedBrownian_iff]
  refine ⟨fun ⟨_, B, hB, hXB⟩ ↦ ?_, fun hX ↦ ⟨zero_lt_one, X, hX, fun t ω ↦ by simp⟩⟩
  have heq : X = B := funext fun t ↦ funext fun ω ↦ by simpa using hXB t ω
  rwa [heq]

private lemma isProbabilityMeasure_of_isTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ → Ω → ℝ} (hB : ProbabilityTheory.IsTwoSidedBrownian P B) :
    IsProbabilityMeasure P := by
  rcases (ProbabilityTheory.isTwoSidedBrownian_iff P B).mp hB with ⟨Bpos, _, hpos, _, _, _⟩
  exact ⟨by simpa [Set.preimage] using (hpos.hasLaw_eval 0).measure_eq MeasurableSet.univ⟩

/-- Every measure supporting a scaled two-sided Brownian motion is a probability measure. -/
theorem IsScaledTwoSidedBrownian.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedBrownian P C X) :
    IsProbabilityMeasure P := by
  rcases isScaledTwoSidedBrownian_iff.mp hX with ⟨_, B, hB, _⟩
  exact isProbabilityMeasure_of_isTwoSidedBrownian hB

/-- Unconditional existence of a probability space and a scaled two-sided Brownian motion on `ℝ`
for every positive scale `C > 0`. -/
theorem exists_isScaledTwoSidedBrownian {C : ℝ} (hC : 0 < C) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (X : ℝ → Ω → ℝ), @IsScaledTwoSidedBrownian Ω mΩ P C X := by
  obtain ⟨Ω, mΩ, P, B, hB⟩ := ProbabilityTheory.exists_isTwoSidedBrownian
  let _ : MeasurableSpace Ω := mΩ
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_of_isTwoSidedBrownian hB
  exact ⟨Ω, mΩ, P, hprob, fun t ω ↦ Real.sqrt C * B t ω,
    isScaledTwoSidedBrownian_iff.mpr ⟨hC, B, hB, fun _ _ ↦ rfl⟩⟩

end ScaledTwoSidedBrownian

/-! ### 2. Piecewise covariance formula, `L²` moments, and continuity in quadratic mean -/

section CovarianceAndRegularity

/-- Piecewise covariance kernel of scaled two-sided Brownian motion on `ℝ`:
`C * min |t| |s|` when `0 ≤ t * s` (same half-line) and `0` when `t * s < 0` (opposite signs). -/
def brownianCov (C t s : ℝ) : ℝ :=
  if 0 ≤ t * s then C * min |t| |s| else 0

theorem brownianCov_def :
    brownianCov = fun C t s ↦ if 0 ≤ t * s then C * min |t| |s| else 0 := by
  rfl

@[simp, grind =] theorem brownianCov_apply (C t s : ℝ) :
    brownianCov C t s = if 0 ≤ t * s then C * min |t| |s| else 0 := by
  rfl

/-- Same-sign evaluation of `brownianCov`. -/
theorem brownianCov_of_mul_nonneg {C t s : ℝ} (h : 0 ≤ t * s) :
    brownianCov C t s = C * min |t| |s| := by
  rw [brownianCov_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Opposite-sign evaluation of `brownianCov`. -/
theorem brownianCov_of_mul_neg {C t s : ℝ} (h : t * s < 0) :
    brownianCov C t s = 0 := by
  rw [brownianCov_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

/-- Symmetry `brownianCov C t s = brownianCov C s t`. -/
theorem brownianCov_comm (C t s : ℝ) : brownianCov C t s = brownianCov C s t := by
  rw [brownianCov_apply, brownianCov_apply, mul_comm t s, min_comm |t| |s|]

/-- Diagonal evaluation `brownianCov C t t = C * |t|`. -/
theorem brownianCov_self (C t : ℝ) : brownianCov C t t = C * |t| := by
  rw [brownianCov_of_mul_nonneg (mul_self_nonneg t), min_self]

/-- Scalar homogeneity `C * brownianCov 1 t s = brownianCov C t s`. -/
theorem brownianCov_mul_one (C t s : ℝ) : C * brownianCov 1 t s = brownianCov C t s := by
  rw [brownianCov_apply, brownianCov_apply]
  split_ifs <;> ring

/-- Global algebraic identity `brownianCov C t s = (C / 2) * (|t| + |s| - |t - s|)` across all
sign combinations of `t, s : ℝ`. -/
theorem brownianCov_eq_abs_combo (C t s : ℝ) :
    brownianCov C t s = (C / 2) * (|t| + |s| - |t - s|) := by
  rw [brownianCov_apply]
  rcases le_or_gt 0 t with ht | ht <;> rcases le_or_gt 0 s with hs | hs
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (mul_nonneg ht hs) hnot,
      abs_of_nonneg ht, abs_of_nonneg hs]
    rcases le_or_gt t s with hts | hts
    · rw [min_eq_left hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
    · rw [min_eq_right hts.le, abs_of_pos (sub_pos.mpr hts)]; ring
  · rw [abs_of_nonneg ht, abs_of_neg hs, abs_of_pos (sub_pos.mpr (hs.trans_le ht))]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [min_eq_left (neg_nonneg.mpr hs.le)]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (mul_neg_of_pos_of_neg ht_pos hs))]
      ring
  · rw [abs_of_neg ht, abs_of_nonneg hs, abs_of_neg (sub_neg.mpr (ht.trans_le hs))]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [min_eq_right (neg_nonneg.mpr ht.le)]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (mul_neg_of_neg_of_pos ht hs_pos))]
      ring
  · have hmul : 0 ≤ t * s := (mul_pos_of_neg_of_neg ht hs).le
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmul hnot, abs_of_neg ht, abs_of_neg hs]
    rcases le_or_gt t s with hts | hts
    · rw [min_eq_right (neg_le_neg hts), abs_of_nonpos (sub_nonpos.mpr hts)]; ring
    · rw [min_eq_left (neg_le_neg hts.le), abs_of_pos (sub_pos.mpr hts)]; ring

private lemma memLp_preBrownianReal_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : ProbabilityTheory.IsPreBrownianReal W P) (u : ℝ≥0) :
    MemLp (W u) 2 P := by
  have hlaw := hW.hasLaw_eval u
  have hm : MemLp (id : ℝ → ℝ) 2 (Measure.map (W u) P) := by
    rw [hlaw.map_eq]; exact memLp_id_gaussianReal 2
  exact hm.comp_of_map hlaw.aemeasurable

private lemma memLp_isTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : ProbabilityTheory.IsTwoSidedBrownian P B) (t : ℝ) :
    MemLp (B t) 2 P := by
  rcases (ProbabilityTheory.isTwoSidedBrownian_iff P B).mp hB with
    ⟨Bpos, Bneg, hpos, hneg, _, heq⟩
  rcases le_or_gt 0 t with ht | ht
  · have hBt : B t = Bpos t.toNNReal :=
      funext fun ω ↦ by rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]
    rw [hBt]
    exact memLp_preBrownianReal_eval hpos.toIsPreBrownianReal t.toNNReal
  · have hBt : B t = Bneg (-t).toNNReal :=
      funext fun ω ↦ by rw [heq, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)]
    rw [hBt]
    exact memLp_preBrownianReal_eval hneg.toIsPreBrownianReal (-t).toNNReal

private lemma cov_isTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : ProbabilityTheory.IsTwoSidedBrownian P B) (t s : ℝ) :
    cov[B t, B s; P] = brownianCov 1 t s := by
  rcases (ProbabilityTheory.isTwoSidedBrownian_iff P B).mp hB with
    ⟨Bpos, Bneg, hpos, hneg, hind, heq⟩
  have hBt_pos {u : ℝ} (hu : 0 ≤ u) : B u = Bpos u.toNNReal :=
    funext fun ω ↦ by rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot]
  have hBt_neg {u : ℝ} (hu : u < 0) : B u = Bneg (-u).toNNReal :=
    funext fun ω ↦ by rw [heq, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hu)]
  have hind_eval (u v : ℝ≥0) : IndepFun (Bpos u) (Bneg v) P :=
    hind.comp (measurable_pi_apply u) (measurable_pi_apply v)
  rcases le_or_gt 0 t with ht | ht <;> rcases le_or_gt 0 s with hs | hs
  · rw [hBt_pos ht, hBt_pos hs, hpos.covariance_eval,
      brownianCov_of_mul_nonneg (mul_nonneg ht hs), one_mul, NNReal.coe_min,
      Real.coe_toNNReal t ht, Real.coe_toNNReal s hs, abs_of_nonneg ht, abs_of_nonneg hs]
  · rw [hBt_pos ht, hBt_neg hs,
      (hind_eval t.toNNReal (-s).toNNReal).covariance_eq_zero
        (memLp_preBrownianReal_eval hpos.toIsPreBrownianReal _)
        (memLp_preBrownianReal_eval hneg.toIsPreBrownianReal _)]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [brownianCov_of_mul_nonneg (by simp), one_mul, abs_zero,
        min_eq_left (abs_nonneg s)]
    · rw [brownianCov_of_mul_neg (mul_neg_of_pos_of_neg ht_pos hs)]
  · rw [hBt_neg ht, hBt_pos hs, covariance_comm,
      (hind_eval s.toNNReal (-t).toNNReal).covariance_eq_zero
        (memLp_preBrownianReal_eval hpos.toIsPreBrownianReal _)
        (memLp_preBrownianReal_eval hneg.toIsPreBrownianReal _)]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [brownianCov_of_mul_nonneg (by simp), one_mul, abs_zero,
        min_eq_right (abs_nonneg t)]
    · rw [brownianCov_of_mul_neg (mul_neg_of_neg_of_pos ht hs_pos)]
  · have hmul : 0 ≤ t * s := (mul_pos_of_neg_of_neg ht hs).le
    rw [hBt_neg ht, hBt_neg hs, hneg.covariance_eval, brownianCov_of_mul_nonneg hmul, one_mul,
      NNReal.coe_min, Real.coe_toNNReal (-t) (neg_nonneg.mpr ht.le),
      Real.coe_toNNReal (-s) (neg_nonneg.mpr hs.le), abs_of_neg ht, abs_of_neg hs]

section ScaledProcessAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}

/-- Every marginal `X t` of a scaled two-sided Brownian motion belongs to `L²(P)`. -/
theorem IsScaledTwoSidedBrownian.memLp (hX : IsScaledTwoSidedBrownian P C X) (t : ℝ) :
    MemLp (X t) 2 P := by
  rcases isScaledTwoSidedBrownian_iff.mp hX with ⟨_, B, hB, hXB⟩
  have hfn : X t = fun ω ↦ Real.sqrt C * B t ω := funext (hXB t)
  rw [hfn]
  exact (memLp_isTwoSidedBrownian hB t).const_mul (Real.sqrt C)

/-- A scaled two-sided Brownian motion vanishes `P`-almost everywhere at `t = 0`. -/
theorem IsScaledTwoSidedBrownian.eval_zero_ae (hX : IsScaledTwoSidedBrownian P C X) :
    X 0 =ᵐ[P] 0 := by
  rcases isScaledTwoSidedBrownian_iff.mp hX with ⟨_, B, hB, hXB⟩
  rcases (ProbabilityTheory.isTwoSidedBrownian_iff P B).mp hB with
    ⟨Bpos, _, hpos, _, _, heq⟩
  filter_upwards [hpos.eval_zero_ae_eq_zero] with ω hω
  rw [Pi.zero_apply, hXB 0 ω, heq 0 ω, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot,
    Real.toNNReal_zero, hω, mul_zero]

/-- A scaled two-sided Brownian motion has zero expectation at every time `t : ℝ`. -/
theorem IsScaledTwoSidedBrownian.mean_eq_zero (hX : IsScaledTwoSidedBrownian P C X) (t : ℝ) :
    P[X t] = 0 := by
  rcases isScaledTwoSidedBrownian_iff.mp hX with ⟨_, B, hB, hXB⟩
  rcases (ProbabilityTheory.isTwoSidedBrownian_iff P B).mp hB with
    ⟨Bpos, Bneg, hpos, hneg, _, heq⟩
  have hfn : X t = fun ω ↦ Real.sqrt C * B t ω := funext (hXB t)
  rw [hfn, integral_const_mul]
  have hBmean : P[B t] = 0 := by
    rcases le_or_gt 0 t with ht | ht
    · have hBt : B t = Bpos t.toNNReal :=
        funext fun ω ↦ by rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]
      rw [hBt, hpos.integral_eval]
    · have hBt : B t = Bneg (-t).toNNReal :=
        funext fun ω ↦ by rw [heq, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)]
      rw [hBt, hneg.integral_eval]
  rw [hBmean, mul_zero]

/-- Exact covariance formula `cov[X t, X s; P] = brownianCov C t s` for scaled two-sided Brownian
motion on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.cov_eq (hX : IsScaledTwoSidedBrownian P C X) (t s : ℝ) :
    cov[X t, X s; P] = brownianCov C t s := by
  rcases isScaledTwoSidedBrownian_iff.mp hX with ⟨hC, B, hB, hXB⟩
  have hft : X t = Real.sqrt C • B t := funext (hXB t)
  have hfs : X s = Real.sqrt C • B s := funext (hXB s)
  rw [hft, hfs, covariance_smul_left, covariance_smul_right, cov_isTwoSidedBrownian hB,
    ← mul_assoc, Real.mul_self_sqrt hC.le, brownianCov_mul_one]

/-- Exact variance formula `Var[X t; P] = C * |t|` for scaled two-sided Brownian motion on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.variance_eq (hX : IsScaledTwoSidedBrownian P C X) (t : ℝ) :
    Var[X t; P] = C * |t| := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [← covariance_self (hX.memLp t).aemeasurable, hX.cov_eq, brownianCov_self]

/-- Exact mean-square increment formula `∫ ω, (X t ω - X s ω) ^ 2 ∂P = C * |t - s|`. -/
theorem IsScaledTwoSidedBrownian.norm_sub_sq (hX : IsScaledTwoSidedBrownian P C X) (t s : ℝ) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P = C * |t - s| := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hdiff_lp : MemLp (X t - X s) 2 P := (hX.memLp t).sub (hX.memLp s)
  have hdiff_mean : P[X t - X s] = 0 := by
    simp_rw [Pi.sub_apply]
    rw [integral_sub ((hX.memLp t).integrable one_le_two) ((hX.memLp s).integrable one_le_two),
      hX.mean_eq_zero t, hX.mean_eq_zero s, sub_zero]
  have hcov_self : cov[X t - X s, X t - X s; P] = ∫ ω, (X t ω - X s ω) ^ 2 ∂P := by
    rw [covariance_eq_sub hdiff_lp hdiff_lp, hdiff_mean, mul_zero, sub_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [sq])
  rw [← hcov_self, covariance_sub_sub (hX.memLp t) (hX.memLp s) (hX.memLp t) (hX.memLp s),
    hX.cov_eq t t, hX.cov_eq t s, hX.cov_eq s t, hX.cov_eq s s,
    brownianCov_self, brownianCov_self, brownianCov_comm C s t, brownianCov_eq_abs_combo]
  ring

/-- Every scaled two-sided Brownian motion on `ℝ` is continuous in quadratic mean. -/
theorem IsScaledTwoSidedBrownian.continuousInQM (hX : IsScaledTwoSidedBrownian P C X) :
    ContinuousInQM P X := by
  rw [continuousInQM_iff]
  refine ⟨hX.memLp, continuous_iff_continuousAt.mpr fun t₀ ↦ ?_⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun t : ℝ ↦ C * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    have h0 : C * |t₀ - t₀| = 0 := by simp
    exact h0 ▸ (by fun_prop : Continuous fun t : ℝ ↦ C * |t - t₀|).continuousAt
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← hX.norm_sub_sq t t₀, ← norm_processToL2_sub_sq (hX.memLp t) (hX.memLp t₀),
    Real.sqrt_sq (norm_nonneg _)]

end ScaledProcessAPI

end CovarianceAndRegularity

/-! ### 3. `I(1)` / `IRF(1)` equivalence, non-stationarity, order-`1` ICF, and structure function -/

section IRFAndStructureFunction

private lemma abs_sub_add_abs_add_sub_two_abs (h ι : ℝ) :
    |h - ι| + |h + ι| - 2 * |h| = 2 * max 0 (|ι| - |h|) := by
  have hmax : |h - ι| + |h + ι| = 2 * max |h| |ι| := by
    rcases le_or_gt 0 h with hh | hh <;> rcases le_or_gt 0 ι with hι | hι
    · rw [abs_of_nonneg hh, abs_of_nonneg hι, abs_of_nonneg (add_nonneg hh hι)]
      rcases le_or_gt h ι with hle | hgt
      · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)]; ring
    · rw [abs_of_nonneg hh, abs_of_neg hι, abs_of_pos (sub_pos.mpr (hι.trans_le hh))]
      rcases le_or_gt h (-ι) with hle | hgt
      · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hgt.le, abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg hh, abs_of_nonneg hι, abs_of_neg (sub_neg.mpr (hh.trans_le hι))]
      rcases le_or_gt (-h) ι with hle | hgt
      · rw [max_eq_right hle, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left hgt.le, abs_of_neg (by linarith)]; ring
    · rw [abs_of_neg hh, abs_of_neg hι, abs_of_neg (add_neg hh hι)]
      rcases le_or_gt (-h) (-ι) with hle | hgt
      · rw [max_eq_right hle, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left hgt.le, abs_of_neg (by linarith)]; ring
  rw [hmax]
  rcases le_or_gt |h| |ι| with hle | hgt
  · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
  · rw [max_eq_left hgt.le, max_eq_left (sub_nonpos.mpr hgt.le)]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}

/-- Every scaled two-sided Brownian motion on `ℝ` has zero-mean first backward differences
`P[backDiff 1 ι X t] = 0`. -/
theorem IsScaledTwoSidedBrownian.mean_backDiff_one (hX : IsScaledTwoSidedBrownian P C X)
    (ι t : ℝ) : P[backDiff 1 ι X t] = 0 := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [backDiff_one]
  simp_rw [Pi.sub_apply]
  rw [integral_sub ((hX.memLp t).integrable one_le_two)
      ((hX.memLp (t - ι)).integrable one_le_two),
    hX.mean_eq_zero t, hX.mean_eq_zero (t - ι), sub_zero]

/-- Cross-step covariance of first-order backward differences of scaled two-sided Brownian
motion. -/
theorem IsScaledTwoSidedBrownian.cov_backDiff_one_pair (hX : IsScaledTwoSidedBrownian P C X)
    (ι₁ ι₂ t s : ℝ) :
    cov[backDiff 1 ι₁ X t, backDiff 1 ι₂ X s; P] =
      (C / 2) * (|t - (s - ι₂)| + |(t - ι₁) - s| - |t - s| - |(t - ι₁) - (s - ι₂)|) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [backDiff_one, backDiff_one,
    covariance_sub_sub (hX.memLp t) (hX.memLp (t - ι₁)) (hX.memLp s) (hX.memLp (s - ι₂)),
    hX.cov_eq t s, hX.cov_eq t (s - ι₂), hX.cov_eq (t - ι₁) s, hX.cov_eq (t - ι₁) (s - ι₂),
    brownianCov_eq_abs_combo, brownianCov_eq_abs_combo,
    brownianCov_eq_abs_combo, brownianCov_eq_abs_combo]
  ring

/-- Every scaled two-sided Brownian motion on `ℝ` is a random process with stationary increments of
order `1` (`I(1)`). -/
theorem IsScaledTwoSidedBrownian.isRPSI_one (hX : IsScaledTwoSidedBrownian P C X) :
    IsRPSI P X 1 := by
  rw [isRPSI_iff]
  refine ⟨hX.memLp, fun ι ↦ isWeaklyStationary_iff.mpr ⟨memLp_backDiff hX.memLp 1 ι,
    fun t h ↦ ?_, fun t s h ↦ ?_⟩⟩
  · rw [hX.mean_backDiff_one, hX.mean_backDiff_one]
  · rw [hX.cov_backDiff_one_pair, hX.cov_backDiff_one_pair]
    have h1 : t + h - (s + h - ι) = t - (s - ι) := by ring
    have h2 : t + h - ι - (s + h) = t - ι - s := by ring
    have h3 : t + h - (s + h) = t - s := by ring
    have h4 : t + h - ι - (s + h - ι) = t - ι - (s - ι) := by ring
    rw [h1, h2, h3, h4]

/-- By the `IRF(d) ↔ I(d)` equivalence (`isIRF_iff_isRPSI_of_one_le`), every scaled two-sided
Brownian motion on `ℝ` is an intrinsic random function of order `1` (`IRF(1)`). -/
theorem IsScaledTwoSidedBrownian.isIRF_one (hX : IsScaledTwoSidedBrownian P C X) :
    IsIRF P X 1 := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (isIRF_iff_isRPSI_of_one_le le_rfl hX.continuousInQM).mpr hX.isRPSI_one

/-- Scaled two-sided Brownian motion on `ℝ` is not weakly stationary (`¬I(0)`). -/
theorem IsScaledTwoSidedBrownian.not_isWeaklyStationary (hX : IsScaledTwoSidedBrownian P C X) :
    ¬IsWeaklyStationary P X := by
  intro hstat
  have hshift := hstat.cov_shift 0 0 1
  rw [zero_add, hX.cov_eq 0 0, hX.cov_eq 1 1, brownianCov_self, brownianCov_self,
    abs_zero, mul_zero, abs_one, mul_one] at hshift
  linarith [hX.pos]

/-- Scaled two-sided Brownian motion on `ℝ` is not an intrinsic random function of order `0`
(`¬IRF(0)`), confirming strict order `1`. -/
theorem IsScaledTwoSidedBrownian.not_isIRF_zero (hX : IsScaledTwoSidedBrownian P C X) :
    ¬IsIRF P X 0 :=
  fun hirf ↦ hX.not_isWeaklyStationary hirf.isWeaklyStationary_of_zero

/-- The negative scaled absolute-value kernel `h ↦ -(C / 2) * |h|` is an intrinsic covariance
function of order `1` for scaled two-sided Brownian motion on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.isIntrinsicCovarianceFn_one
    (hX : IsScaledTwoSidedBrownian P C X) :
    IsIntrinsicCovarianceFn P X 1 (fun h ↦ -(C / 2) * |h|) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine IsIntrinsicCovarianceFn.of_continuous (by fun_prop) fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
  have hμ₁c := (isAllowableMeasure_def 1 μ₁).mp hμ₁ |>.1
  have hμ₂c := (isAllowableMeasure_def 1 μ₂).mp hμ₂ |>.1
  have hint₁ := hX.continuousInQM.integrable_of_isAllowableMeasure hμ₁
  have hint₂ := hX.continuousInQM.integrable_of_isAllowableMeasure hμ₂
  rw [covariance_processIntegral hX.memLp hint₁ hint₂]
  let c₀ : ℝ := signedIntegral μ₁ (fun t ↦ (C / 2) * |t|)
  have hinner (s : ℝ) :
      signedIntegral μ₁ (fun t ↦ cov[X t, X s; P]) =
        c₀ + signedIntegral μ₁ (fun t ↦ -(C / 2) * |t - s|) := by
    have hfn : (fun t ↦ cov[X t, X s; P]) =
        fun t ↦ ((C / 2) * |t| + (C / 2) * |s|) + (-(C / 2) * |t - s|) := by
      ext t
      rw [hX.cov_eq, brownianCov_eq_abs_combo]
      ring
    have hi_t : μ₁.Integrable (fun t : ℝ ↦ (C / 2) * |t|) :=
      hμ₁c.integrable_of_continuous (by fun_prop)
    have hi_s : μ₁.Integrable (fun _ : ℝ ↦ (C / 2) * |s|) :=
      hμ₁c.integrable_of_continuous continuous_const
    have hi_ts : μ₁.Integrable (fun t : ℝ ↦ -(C / 2) * |t - s|) :=
      hμ₁c.integrable_of_continuous (by fun_prop)
    rw [hfn, signedIntegral_add (f := fun t ↦ (C / 2) * |t| + (C / 2) * |s|)
        (g := fun t ↦ -(C / 2) * |t - s|) (hi_t.add hi_s) hi_ts,
      signedIntegral_add (f := fun t ↦ (C / 2) * |t|) (g := fun _ ↦ (C / 2) * |s|) hi_t hi_s,
      signedIntegral_const, hμ₁.apply_univ_eq_zero le_rfl, zero_smul, add_zero]
  have hcov_zero_mean :
      μ₂.Integrable (fun s ↦ signedIntegral μ₁ (fun t ↦ cov[X t, X s; P])) := by
    refine (integrable_signedIntegral_second_moment hX.memLp hint₁ hint₂).congr
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    congr 1; ext t
    rw [covariance_eq_sub (hX.memLp t) (hX.memLp s), hX.mean_eq_zero t, zero_mul, sub_zero]
    rfl
  have hi_c₀ : μ₂.Integrable (fun _ : ℝ ↦ c₀) :=
    hμ₂c.integrable_of_continuous continuous_const
  have hi_rem : μ₂.Integrable (fun s ↦ signedIntegral μ₁ (fun t ↦ -(C / 2) * |t - s|)) := by
    refine (hcov_zero_mean.sub hi_c₀).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [hinner s]
  have houter_fn : (fun s ↦ signedIntegral μ₁ (fun t ↦ cov[X t, X s; P])) =
      fun s ↦ c₀ + signedIntegral μ₁ (fun t ↦ -(C / 2) * |t - s|) :=
    funext hinner
  rw [houter_fn, signedIntegral_add (f := fun _ ↦ c₀) hi_c₀ hi_rem, signedIntegral_const,
    hμ₂.apply_univ_eq_zero le_rfl, zero_smul, zero_add]

/-- Closed-form Bartlett tent autocovariance `C * max 0 (|ι| - |h|)` of first-order Brownian
increments `backDiff 1 ι X`. -/
theorem IsScaledTwoSidedBrownian.cov_backDiff_one (hX : IsScaledTwoSidedBrownian P C X)
    (ι t h : ℝ) :
    cov[backDiff 1 ι X t, backDiff 1 ι X (t + h); P] = C * max 0 (|ι| - |h|) := by
  rw [hX.isIntrinsicCovarianceFn_one.cov_backDiff_eq hX.memLp t (t + h) ι ι, icfBackDiffSum_def]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have a00 : (t - (0 : ℕ) * ι) - (t + h - (0 : ℕ) * ι) = -h := by push_cast; ring
  have a01 : (t - (0 : ℕ) * ι) - (t + h - (1 : ℕ) * ι) = -(h - ι) := by push_cast; ring
  have a10 : (t - (1 : ℕ) * ι) - (t + h - (0 : ℕ) * ι) = -(h + ι) := by push_cast; ring
  have a11 : (t - (1 : ℕ) * ι) - (t + h - (1 : ℕ) * ι) = -h := by push_cast; ring
  rw [a00, a01, a10, a11, abs_neg, abs_neg, abs_neg]
  norm_num
  linear_combination (C / 2) * abs_sub_add_abs_add_sub_two_abs h ι

/-- Closed-form order-`1` structure function `structureFn P X 1 h ι ι = C * max 0 (|ι| - |h|)`
for scaled two-sided Brownian motion on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.structureFn_one (hX : IsScaledTwoSidedBrownian P C X)
    (h ι : ℝ) :
    structureFn P X 1 h ι ι = C * max 0 (|ι| - |h|) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [structureFn_def, structureFnAt_def]
  have hcov := covariance_eq_sub (memLp_backDiff hX.memLp 1 ι (0 + h))
    (memLp_backDiff hX.memLp 1 ι 0)
  change cov[backDiff 1 ι X (0 + h), backDiff 1 ι X 0; P] =
    (∫ ω, backDiff 1 ι X (0 + h) ω * backDiff 1 ι X 0 ω ∂P) -
      P[backDiff 1 ι X (0 + h)] * P[backDiff 1 ι X 0] at hcov
  rw [hX.mean_backDiff_one ι (0 + h), zero_mul, sub_zero, covariance_comm] at hcov
  rw [← hcov, hX.cov_backDiff_one ι 0 h]

/-- Expression of the order-`1` Brownian structure function via `Real.euclideanBartlettWeight`:
`structureFn P X 1 h ι ι = C * |ι| * Real.euclideanBartlettWeight |ι| h`. -/
theorem IsScaledTwoSidedBrownian.structureFn_one_eq_bartlett
    (hX : IsScaledTwoSidedBrownian P C X) (h ι : ℝ) :
    structureFn P X 1 h ι ι = C * |ι| * Real.euclideanBartlettWeight |ι| h := by
  rw [hX.structureFn_one, Real.euclideanBartlettWeight_def]
  rcases eq_or_ne ι 0 with rfl | hι
  · simp
  · have hpos : 0 < |ι| := abs_pos.mpr hι
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hpos hnot, mul_assoc C |ι|,
      mul_max_of_nonneg 0 (1 - |h| / |ι|) hpos.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ |h| hpos.ne']

/-- Expression of the first-order Brownian increment autocovariance via
`Real.euclideanBartlettWeight`. -/
theorem IsScaledTwoSidedBrownian.cov_backDiff_one_eq_bartlett
    (hX : IsScaledTwoSidedBrownian P C X) (ι t h : ℝ) :
    cov[backDiff 1 ι X t, backDiff 1 ι X (t + h); P] =
      C * |ι| * Real.euclideanBartlettWeight |ι| h := by
  rw [hX.cov_backDiff_one, ← hX.structureFn_one h ι, hX.structureFn_one_eq_bartlett]

end IRFAndStructureFunction

/-! ### 4. White-noise Fourier spectral representations via Fejér and Bartlett kernels -/

section SpectralRepresentation

/-- Continuous Brownian spectral kernel `(e^{itω} - 1) / (iω)` on `ℝ`, extended by continuity to
`(t : ℂ)` at `ω = 0`. -/
def brownianSpectralKernel (t ω : ℝ) : ℂ :=
  if ω = 0 then (t : ℂ) else (Complex.exp (Complex.I * t * ω) - 1) / (Complex.I * ω)

theorem brownianSpectralKernel_def :
    brownianSpectralKernel = fun (t ω : ℝ) ↦
      if ω = 0 then (t : ℂ) else (Complex.exp (Complex.I * t * ω) - 1) / (Complex.I * ω) := by
  rfl

@[simp, grind =] theorem brownianSpectralKernel_apply (t ω : ℝ) :
    brownianSpectralKernel t ω =
      if ω = 0 then (t : ℂ) else (Complex.exp (Complex.I * t * ω) - 1) / (Complex.I * ω) := by
  rfl

/-- At `t = 0`, `brownianSpectralKernel 0` vanishes identically. -/
theorem brownianSpectralKernel_zero_left (ω : ℝ) : brownianSpectralKernel 0 ω = 0 := by
  rw [brownianSpectralKernel_apply]
  split_ifs <;> simp

/-- At `ω = 0`, `brownianSpectralKernel t 0 = t`. -/
theorem brownianSpectralKernel_zero_right (t : ℝ) : brownianSpectralKernel t 0 = (t : ℂ) := by
  simp [brownianSpectralKernel_apply]

/-- Away from `ω = 0`, `brownianSpectralKernel t ω = (e^{itω} - 1) / (iω)`. -/
theorem brownianSpectralKernel_of_ne_zero (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    brownianSpectralKernel t ω = (Complex.exp (Complex.I * t * ω) - 1) / (Complex.I * ω) := by
  rw [brownianSpectralKernel_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hω]

private lemma norm_cexp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    nth_rw 1 [h2]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  calc
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 1 - 2 * Real.cos θ := by ring
    _ = 2 - 2 * Real.cos θ := by rw [Real.cos_sq_add_sin_sq]; ring
    _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring

/-- Exact pointwise identity relating `‖brownianSpectralKernel t ω‖ ^ 2` to `Real.sinc`:
`‖brownianSpectralKernel t ω‖ ^ 2 = t ^ 2 * Real.sinc (t * ω / 2) ^ 2` for all `t, ω : ℝ`. -/
theorem norm_sq_brownianSpectralKernel_eq_sinc (t ω : ℝ) :
    ‖brownianSpectralKernel t ω‖ ^ 2 = t ^ 2 * Real.sinc (t * ω / 2) ^ 2 := by
  rw [brownianSpectralKernel_apply]
  split_ifs with hω
  · subst hω
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [norm_div, div_pow]
    have hnum : ‖Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) - 1‖ ^ 2 =
        4 * Real.sin (t * ω / 2) ^ 2 := by
      have hcast : Complex.I * (t : ℂ) * (ω : ℂ) = Complex.I * ((t * ω : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, norm_cexp_mul_I_sub_one_sq]
    have hden : ‖Complex.I * (ω : ℂ)‖ ^ 2 = ω ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnum, hden]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have harg : t * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero ht hω) two_ne_zero
      rw [Real.sinc_of_ne_zero harg]
      field_simp [hω]
      ring

/-- Unconditional pointwise identity relating `‖brownianSpectralKernel t ω‖ ^ 2` to
`Real.euclideanFejerKernel`:
`‖brownianSpectralKernel t ω‖ ^ 2 = |t| * Real.euclideanFejerKernel |t| (ω / (2 * Real.pi))`. -/
theorem norm_sq_brownianSpectralKernel_eq_fejer (t ω : ℝ) :
    ‖brownianSpectralKernel t ω‖ ^ 2 =
      |t| * Real.euclideanFejerKernel |t| (ω / (2 * Real.pi)) := by
  rw [norm_sq_brownianSpectralKernel_eq_sinc]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.euclideanFejerKernel_of_pos (abs_pos.mpr ht), ← mul_assoc, ← sq, sq_abs]
    congr 1
    have hpi : Real.pi * |t| * (ω / (2 * Real.pi)) = |t| * ω / 2 := by
      field_simp [Real.pi_ne_zero]
    rw [hpi]
    rcases le_or_gt 0 t with htle | htlt
    · rw [abs_of_nonneg htle]
    · rw [abs_of_neg htlt, show -t * ω / 2 = -(t * ω / 2) by ring, Real.sinc_neg]

/-- Global bound `‖brownianSpectralKernel t ω‖ ≤ |t|` across all frequencies `ω : ℝ`. -/
theorem norm_brownianSpectralKernel_le (t ω : ℝ) : ‖brownianSpectralKernel t ω‖ ≤ |t| := by
  have hsq : ‖brownianSpectralKernel t ω‖ ^ 2 ≤ |t| ^ 2 := by
    rw [norm_sq_brownianSpectralKernel_eq_sinc, sq_abs]
    have hsinc : Real.sinc (t * ω / 2) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _)
    nlinarith [sq_nonneg t]
  exact nonneg_le_nonneg_of_sq_le_sq (abs_nonneg t) (by simpa [sq] using hsq)

private lemma measurable_brownianSpectralKernel_uncurry :
    Measurable (Function.uncurry brownianSpectralKernel) := by
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_eq_fun measurable_snd measurable_const
  · exact Complex.continuous_ofReal.measurable.comp measurable_fst
  · have h1 : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) - 1 := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ ↦ Complex.I * (p.2 : ℂ) := by fun_prop
    exact h1.div h2

private lemma measurable_brownianSpectralKernel (t : ℝ) :
    Measurable (brownianSpectralKernel t) :=
  measurable_brownianSpectralKernel_uncurry.comp (measurable_prodMk_left (x := t))

/-- For every `t : ℝ`, `ω ↦ ‖brownianSpectralKernel t ω‖ ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_sq_brownianSpectralKernel (t : ℝ) :
    Integrable (fun ω : ℝ ↦ ‖brownianSpectralKernel t ω‖ ^ 2) volume := by
  simp_rw [norm_sq_brownianSpectralKernel_eq_fejer]
  exact ((Real.integrable_euclideanFejerKernel |t|).comp_div Real.two_pi_pos.ne').const_mul |t|

/-- For every `t : ℝ`, `brownianSpectralKernel t` belongs to `L²(ℝ)` (`MemLp · 2 volume`). -/
theorem memLp_brownianSpectralKernel (t : ℝ) :
    MemLp (brownianSpectralKernel t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_brownianSpectralKernel t).aestronglyMeasurable).mpr
    (integrable_norm_sq_brownianSpectralKernel t)

/-- Exact `L²(ℝ)` Plancherel norm-square identity for the Brownian spectral kernel:
`(1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖brownianSpectralKernel t ω‖ ^ 2 = |t|`. -/
theorem integral_norm_sq_brownianSpectralKernel (t : ℝ) :
    (1 / (2 * Real.pi)) * (∫ ω : ℝ, ‖brownianSpectralKernel t ω‖ ^ 2) = |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp_rw [norm_sq_brownianSpectralKernel_eq_fejer]
    rw [integral_const_mul, Measure.integral_comp_div,
      Real.integral_euclideanFejerKernel (abs_pos.mpr ht), smul_eq_mul, mul_one,
      abs_of_pos Real.two_pi_pos]
    field_simp [Real.pi_ne_zero]

/-- Increment factorization of `brownianSpectralKernel` for all `t, s, ω : ℝ`:
`brownianSpectralKernel t ω - brownianSpectralKernel s ω` equals
`e^{isω} * brownianSpectralKernel (t - s) ω`. -/
theorem brownianSpectralKernel_sub_eq (t s ω : ℝ) :
    brownianSpectralKernel t ω - brownianSpectralKernel s ω =
      Complex.exp (Complex.I * s * ω) * brownianSpectralKernel (t - s) ω := by
  rw [brownianSpectralKernel_apply, brownianSpectralKernel_apply, brownianSpectralKernel_apply]
  split_ifs with hω
  · subst hω; simp
  · rw [← sub_div, ← mul_div_assoc]
    congr 1
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have hexp : Complex.I * (s : ℂ) * (ω : ℂ) + Complex.I * ((t - s : ℝ) : ℂ) * (ω : ℂ) =
        Complex.I * (t : ℂ) * (ω : ℂ) := by push_cast; ring
    rw [hexp]; ring

/-- Shift-isometric norm identity for `brownianSpectralKernel`:
`‖brownianSpectralKernel t ω - brownianSpectralKernel s ω‖ = ‖brownianSpectralKernel (t - s) ω‖`. -/
theorem norm_brownianSpectralKernel_sub (t s ω : ℝ) :
    ‖brownianSpectralKernel t ω - brownianSpectralKernel s ω‖ =
      ‖brownianSpectralKernel (t - s) ω‖ := by
  rw [brownianSpectralKernel_sub_eq, norm_mul]
  have hnorm : ‖Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))‖ = 1 := by
    have hcast : Complex.I * (s : ℂ) * (ω : ℂ) = ((s * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

/-- Exact two-time Fourier covariance representation of `brownianCov` via polarization:
`brownianCov C t s` equals `(C / (2 * π))` times the real part of the `L²(ℝ)` inner product of
`brownianSpectralKernel t` and `brownianSpectralKernel s`. -/
theorem brownianCov_eq_spectral_integral {C : ℝ} (t s : ℝ) :
    brownianCov C t s =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ, brownianSpectralKernel t ω *
          starRingEnd ℂ (brownianSpectralKernel s ω)).re := by
  have hint_prod : Integrable
      (fun ω : ℝ ↦ brownianSpectralKernel t ω *
        starRingEnd ℂ (brownianSpectralKernel s ω)) volume := by
    have hconj : MemLp (fun ω : ℝ ↦ starRingEnd ℂ (brownianSpectralKernel s ω)) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
      · exact (Complex.conjCLE.continuous.measurable.comp
          (measurable_brownianSpectralKernel s)).aestronglyMeasurable
      · simpa [RCLike.norm_conj] using integrable_norm_sq_brownianSpectralKernel s
    exact (memLp_brownianSpectralKernel t).integrable_mul hconj
  have hre_int :
      (∫ ω : ℝ, brownianSpectralKernel t ω *
        starRingEnd ℂ (brownianSpectralKernel s ω)).re =
      ∫ ω : ℝ, (brownianSpectralKernel t ω *
        starRingEnd ℂ (brownianSpectralKernel s ω)).re :=
    (Complex.reCLM.integral_comp_comm hint_prod).symm
  have hpol (ω : ℝ) :
      (brownianSpectralKernel t ω * starRingEnd ℂ (brownianSpectralKernel s ω)).re =
        (1 / 2 : ℝ) * (‖brownianSpectralKernel t ω‖ ^ 2 + ‖brownianSpectralKernel s ω‖ ^ 2 -
          ‖brownianSpectralKernel (t - s) ω‖ ^ 2) := by
    have hns := Complex.normSq_sub (brownianSpectralKernel t ω) (brownianSpectralKernel s ω)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_brownianSpectralKernel_sub] at hns
    linarith
  have hi_t := integrable_norm_sq_brownianSpectralKernel t
  have hi_s := integrable_norm_sq_brownianSpectralKernel s
  have hi_ts := integrable_norm_sq_brownianSpectralKernel (t - s)
  rw [hre_int, show (fun ω : ℝ ↦ (brownianSpectralKernel t ω *
        starRingEnd ℂ (brownianSpectralKernel s ω)).re) = _ from funext hpol,
    integral_const_mul,
    integral_sub (f := fun ω ↦ ‖brownianSpectralKernel t ω‖ ^ 2 +
      ‖brownianSpectralKernel s ω‖ ^ 2) (hi_t.add hi_s) hi_ts,
    integral_add hi_t hi_s]
  have ht_val : (∫ ω : ℝ, ‖brownianSpectralKernel t ω‖ ^ 2) = 2 * Real.pi * |t| := by
    have h := integral_norm_sq_brownianSpectralKernel t
    field_simp [Real.pi_ne_zero] at h; linarith
  have hs_val : (∫ ω : ℝ, ‖brownianSpectralKernel s ω‖ ^ 2) = 2 * Real.pi * |s| := by
    have h := integral_norm_sq_brownianSpectralKernel s
    field_simp [Real.pi_ne_zero] at h; linarith
  have hts_val : (∫ ω : ℝ, ‖brownianSpectralKernel (t - s) ω‖ ^ 2) = 2 * Real.pi * |t - s| := by
    have h := integral_norm_sq_brownianSpectralKernel (t - s)
    field_simp [Real.pi_ne_zero] at h; linarith
  rw [ht_val, hs_val, hts_val, brownianCov_eq_abs_combo]
  field_simp [Real.pi_ne_zero]

/-- Spectral covariance integral of scaled two-sided Brownian motion at any two times `t, s : ℝ`. -/
theorem IsScaledTwoSidedBrownian.cov_eq_spectral_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedBrownian P C X) (t s : ℝ) :
    cov[X t, X s; P] =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ, brownianSpectralKernel t ω *
          starRingEnd ℂ (brownianSpectralKernel s ω)).re := by
  rw [hX.cov_eq, brownianCov_eq_spectral_integral]

private def spectralKernelToL2 (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_brownianSpectralKernel t).toLp (brownianSpectralKernel t)

private lemma norm_spectralKernelToL2_sub_sq (t s : ℝ) :
    ‖spectralKernelToL2 t - spectralKernelToL2 s‖ ^ 2 = 2 * Real.pi * |t - s| := by
  let diffLp : Lp ℂ 2 (volume : Measure ℝ) := spectralKernelToL2 t - spectralKernelToL2 s
  have hinner : ‖diffLp‖ ^ 2 = ∫ ω : ℝ, ‖brownianSpectralKernel t ω -
      brownianSpectralKernel s ω‖ ^ 2 := by
    have hiself : (inner ℂ diffLp diffLp).re = ‖diffLp‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hiself, L2.inner_def, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner diffLp diffLp)).symm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (spectralKernelToL2 t) (spectralKernelToL2 s),
      (memLp_brownianSpectralKernel t).coeFn_toLp,
      (memLp_brownianSpectralKernel s).coeFn_toLp] with ω hsub ht hs
    dsimp only [Function.comp_apply, diffLp]
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hsub, Pi.sub_apply]
    dsimp only [spectralKernelToL2]
    rw [ht, hs]
    norm_cast
  have hts : (∫ ω : ℝ, ‖brownianSpectralKernel (t - s) ω‖ ^ 2) = 2 * Real.pi * |t - s| := by
    have h := integral_norm_sq_brownianSpectralKernel (t - s)
    field_simp [Real.pi_ne_zero] at h; linarith
  rw [show ‖spectralKernelToL2 t - spectralKernelToL2 s‖ ^ 2 = ‖diffLp‖ ^ 2 from rfl, hinner]
  simpa only [norm_brownianSpectralKernel_sub] using hts

private lemma continuous_spectralKernelToL2 : Continuous spectralKernelToL2 := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun t : ℝ ↦ 2 * Real.pi * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    have h0 : 2 * Real.pi * |t₀ - t₀| = 0 := by simp
    exact h0 ▸ (by fun_prop : Continuous fun t : ℝ ↦ 2 * Real.pi * |t - t₀|).continuousAt
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← norm_spectralKernelToL2_sub_sq t t₀, Real.sqrt_sq (norm_nonneg _)]

private lemma continuous_brownianSpectralKernel_left (ω : ℝ) :
    Continuous (fun t : ℝ ↦ brownianSpectralKernel t ω) := by
  by_cases hω : ω = 0
  · subst hω; simp_rw [brownianSpectralKernel_zero_right]; exact Complex.continuous_ofReal
  · simp_rw [brownianSpectralKernel_of_ne_zero _ hω]; fun_prop

/-- Allowable-measure constant-annihilation identity on `Λ₁`: for every `μ` with
`IsAllowableMeasure 1 μ` and every nonzero frequency `ω ≠ 0`, integrating
`t ↦ brownianSpectralKernel t ω` against `μ` drops the constant `1` and equals
`(signedIntegral μ (fun t ↦ e^{itω})) / (iω)`. -/
theorem signedIntegral_brownianSpectralKernel_of_allowable_one {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure 1 μ) {ω : ℝ} (hω : ω ≠ 0) :
    signedIntegral μ (fun t ↦ brownianSpectralKernel t ω) =
      (signedIntegral μ (fun t ↦ Complex.exp (Complex.I * t * ω))) / (Complex.I * ω) := by
  have hμc := (isAllowableMeasure_def 1 μ).mp hμ |>.1
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ 1 (Complex.I * (ω : ℂ))⁻¹
  have hL (z : ℂ) : L z = z / (Complex.I * (ω : ℂ)) := by
    change 1 * z * (Complex.I * (ω : ℂ))⁻¹ = z / (Complex.I * (ω : ℂ))
    rw [one_mul, div_eq_mul_inv]
  have hexp_int : μ.Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * t * ω)) :=
    hμc.integrable_of_continuous (by fun_prop)
  have hone_int : μ.Integrable (fun _ : ℝ ↦ (1 : ℂ)) :=
    hμc.integrable_of_continuous continuous_const
  simp_rw [brownianSpectralKernel_of_ne_zero _ hω, ← hL]
  rw [← clm_apply_signedIntegral L (f := fun t ↦ Complex.exp (Complex.I * t * ω) - 1)
      (hexp_int.sub hone_int),
    signedIntegral_sub (f := fun t ↦ Complex.exp (Complex.I * t * ω)) (g := fun _ ↦ (1 : ℂ))
      hexp_int hone_int,
    signedIntegral_const, hμ.apply_univ_eq_zero le_rfl, zero_smul, sub_zero]

private lemma signedIntegral_eq_posPart_sub_negPart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : SignedMeasure ℝ} {f : ℝ → E} (hf : μ.Integrable f) :
    signedIntegral μ f =
      (∫ t, f t ∂μ.toJordanDecomposition.posPart) -
        (∫ t, f t ∂μ.toJordanDecomposition.negPart) := by
  have htv : μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart = μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ
  have hle_pos : μ.toJordanDecomposition.posPart ≤ μ.variation :=
    htv ▸ Measure.le_add_right le_rfl
  have hle_neg : μ.toJordanDecomposition.negPart ≤ μ.variation :=
    htv ▸ Measure.le_add_left le_rfl
  have hipos : (μ.toJordanDecomposition.posPart.toSignedMeasure).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.mono_measure hle_pos
  have hineg : (μ.toJordanDecomposition.negPart.toSignedMeasure).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf.mono_measure hle_neg
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition μ]
  change signedIntegral
    (μ.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toJordanDecomposition.negPart.toSignedMeasure) f = _
  rw [signedIntegral_sub_measure hipos hineg, signedIntegral_toSignedMeasure,
    signedIntegral_toSignedMeasure]

private lemma integrable_brownianSpectralKernel_prod_finiteMeasure (ν : Measure ℝ)
    [IsFiniteMeasure ν] {K : Set ℝ} (hK : IsCompact K) (hv : ν Kᶜ = 0)
    {s : Set ℝ} (hsvol : volume s < ⊤) :
    Integrable (fun p : ℝ × ℝ ↦ brownianSpectralKernel p.2 p.1)
      ((volume.restrict s).prod ν) := by
  have _ : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hsvol⟩
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_abs.continuousOn
  have haeK : ∀ᵐ t ∂ν, t ∈ K := mem_ae_iff.mpr hv
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict s).prod ν, p.2 ∈ K :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd haeK
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ brownianSpectralKernel p.2 p.1) :=
    measurable_brownianSpectralKernel_uncurry.comp measurable_swap
  refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max R 0) ?_⟩
  filter_upwards [hae_prod] with p hp
  have hp_bound : |p.2| ≤ R := by simpa using hR p.2 hp
  exact (norm_brownianSpectralKernel_le p.2 p.1).trans (hp_bound.trans (le_max_left R 0))

private lemma coeFn_signedIntegral_spectralKernelToL2 {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) :
    ⇑(signedIntegral μ spectralKernelToL2) =ᵐ[volume]
      fun ω : ℝ ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω) := by
  rcases (hasCompactSupportSignedMeasure_def μ).mp hμ with ⟨K, hK, hv⟩
  have htv : μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart = μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ
  have hv_pos : μ.toJordanDecomposition.posPart Kᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((htv ▸ Measure.le_add_right le_rfl) Kᶜ |>.trans hv.le)
  have hv_neg : μ.toJordanDecomposition.negPart Kᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((htv ▸ Measure.le_add_left le_rfl) Kᶜ |>.trans hv.le)
  let Φ : ℝ → ℂ := fun ω ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω)
  have hΦ_eq (ω : ℝ) :
      Φ ω = (∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.posPart) -
        (∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.negPart) :=
    signedIntegral_eq_posPart_sub_negPart
      (hμ.integrable_of_continuous (continuous_brownianSpectralKernel_left ω))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hsvol ↦ ?_) (fun s _ hsvol ↦ ?_) (fun s hs hsvol ↦ ?_)
  · have _ : IsFiniteMeasure (volume.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hsvol⟩
    exact ((Lp.memLp (signedIntegral μ spectralKernelToL2)).restrict s).integrable one_le_two
  · change IntegrableOn Φ s volume
    rw [show Φ = _ from funext hΦ_eq]
    exact (integrable_brownianSpectralKernel_prod_finiteMeasure _ hK hv_pos
      hsvol).integral_prod_left.sub
      (integrable_brownianSpectralKernel_prod_finiteMeasure _ hK hv_neg hsvol).integral_prod_left
  · have hs_ne : volume s ≠ ⊤ := hsvol.ne
    let ind : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs hs_ne (1 : ℂ)
    let Ls : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℂ := (innerSL ℂ ind).restrictScalars ℝ
    have hLs_apply (g : Lp ℂ 2 (volume : Measure ℝ)) : Ls g = ∫ ω in s, g ω := by
      change inner ℂ ind g = ∫ ω in s, g ω
      exact L2.inner_indicatorConstLp_one hs hs_ne g
    have hlhs :
        (∫ ω in s, (signedIntegral μ spectralKernelToL2) ω) =
          signedIntegral μ (fun t ↦ ∫ ω in s, brownianSpectralKernel t ω) := by
      rw [← hLs_apply, clm_apply_signedIntegral Ls
        (hμ.integrable_of_continuous continuous_spectralKernelToL2)]
      congr 1; ext t
      rw [hLs_apply]
      exact setIntegral_congr_ae hs ((memLp_brownianSpectralKernel t).coeFn_toLp.mono
        fun _ h _ ↦ h)
    have hrhs :
        (∫ ω in s, Φ ω) =
          signedIntegral μ (fun t ↦ ∫ ω in s, brownianSpectralKernel t ω) := by
      have hpos_prod := integrable_brownianSpectralKernel_prod_finiteMeasure
        μ.toJordanDecomposition.posPart hK hv_pos hsvol
      have hneg_prod := integrable_brownianSpectralKernel_prod_finiteMeasure
        μ.toJordanDecomposition.negPart hK hv_neg hsvol
      have hswap_pos :
          (∫ ω in s, ∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.posPart) =
            ∫ t, (∫ ω in s, brownianSpectralKernel t ω) ∂μ.toJordanDecomposition.posPart :=
        integral_integral_swap hpos_prod
      have hswap_neg :
          (∫ ω in s, ∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.negPart) =
            ∫ t, (∫ ω in s, brownianSpectralKernel t ω) ∂μ.toJordanDecomposition.negPart :=
        integral_integral_swap hneg_prod
      have hcont_set : Continuous (fun t : ℝ ↦ ∫ ω in s, brownianSpectralKernel t ω) := by
        have heq_fn : (fun t : ℝ ↦ ∫ ω in s, brownianSpectralKernel t ω) =
            fun t : ℝ ↦ Ls (spectralKernelToL2 t) := by
          ext t
          rw [hLs_apply]
          exact setIntegral_congr_ae hs ((memLp_brownianSpectralKernel t).coeFn_toLp.symm.mono
            fun _ h _ ↦ h)
        rw [heq_fn]
        exact Ls.continuous.comp continuous_spectralKernelToL2
      change (∫ ω in s, Φ ω) = _
      rw [show Φ = _ from funext hΦ_eq,
        integral_sub (f := fun ω ↦ ∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.posPart)
          (g := fun ω ↦ ∫ t, brownianSpectralKernel t ω ∂μ.toJordanDecomposition.negPart)
          hpos_prod.integral_prod_left hneg_prod.integral_prod_left,
        hswap_pos, hswap_neg,
        ← signedIntegral_eq_posPart_sub_negPart (hμ.integrable_of_continuous hcont_set)]
    rw [hlhs, hrhs]

/-- For every compactly supported real signed measure `μ` (in particular every allowable signed
measure `μ ∈ Λ_d`), the frequency profile
`ω ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω)` belongs to `L²(ℝ)`. -/
theorem memLp_signedIntegral_brownianSpectralKernel {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) :
    MemLp (fun ω : ℝ ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω)) 2 volume :=
  (Lp.memLp (signedIntegral μ spectralKernelToL2)).ae_eq
    (coeFn_signedIntegral_spectralKernelToL2 hμ)

/-- For every allowable signed measure `μ ∈ Λ_d`, the frequency profile
`ω ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω)` belongs to `L²(ℝ)`. -/
theorem IsAllowableMeasure.memLp_signedIntegral_brownianSpectralKernel {d : ℕ}
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    MemLp (fun ω : ℝ ↦ signedIntegral μ (fun t ↦ brownianSpectralKernel t ω)) 2 volume :=
  Papers.arxiv_2501_15680.memLp_signedIntegral_brownianSpectralKernel
    ((isAllowableMeasure_def d μ).mp hμ).1

/-- Spectral Fubini covariance representation for compactly supported / allowable signed measures:
for any `hX : IsScaledTwoSidedBrownian P C X` and any `μ₁, μ₂ ∈ Λ₁`,
`cov[X(μ₁), X(μ₂); P]` equals `(C / (2 * π))` times the real part of the `L²(ℝ)` inner product of
their Brownian spectral transforms. -/
theorem IsScaledTwoSidedBrownian.cov_processIntegral_eq_spectral_integral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsScaledTwoSidedBrownian P C X) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : IsAllowableMeasure 1 μ₁) (hμ₂ : IsAllowableMeasure 1 μ₂) :
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ, signedIntegral μ₁ (fun t ↦ brownianSpectralKernel t ω) *
          starRingEnd ℂ (signedIntegral μ₂ (fun s ↦ brownianSpectralKernel s ω))).re := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hμ₁c := (isAllowableMeasure_def 1 μ₁).mp hμ₁ |>.1
  have hμ₂c := (isAllowableMeasure_def 1 μ₂).mp hμ₂ |>.1
  have hψ₁ : μ₁.Integrable spectralKernelToL2 :=
    hμ₁c.integrable_of_continuous continuous_spectralKernelToL2
  have hψ₂ : μ₂.Integrable spectralKernelToL2 :=
    hμ₂c.integrable_of_continuous continuous_spectralKernelToL2
  let Z₁ : Lp ℂ 2 (volume : Measure ℝ) := signedIntegral μ₁ spectralKernelToL2
  let Z₂ : Lp ℂ 2 (volume : Measure ℝ) := signedIntegral μ₂ spectralKernelToL2
  let reInnerRight (g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ)
  have hre_symm (f g : Lp ℂ 2 (volume : Measure ℝ)) :
      (inner ℂ g f).re = (inner ℂ f g).re := by
    rw [← inner_conj_symm f g, Complex.conj_re]
  have hL₁ := clm_apply_signedIntegral (reInnerRight Z₂) hψ₁
  change (inner ℂ Z₂ Z₁).re = signedIntegral μ₁ (fun t ↦ (inner ℂ Z₂ (spectralKernelToL2 t)).re)
    at hL₁
  have hL₂ (t : ℝ) :
      (inner ℂ Z₂ (spectralKernelToL2 t)).re =
        signedIntegral μ₂ (fun s ↦ (inner ℂ (spectralKernelToL2 s) (spectralKernelToL2 t)).re) := by
    rw [hre_symm]
    have h := clm_apply_signedIntegral (reInnerRight (spectralKernelToL2 t)) hψ₂
    change (inner ℂ (spectralKernelToL2 t) Z₂).re =
      signedIntegral μ₂ (fun s ↦ (inner ℂ (spectralKernelToL2 t) (spectralKernelToL2 s)).re) at h
    rw [h]
    congr 1; ext s
    exact hre_symm _ _
  have hpair_re (f g : Lp ℂ 2 (volume : Measure ℝ)) :
      (inner ℂ g f).re = (∫ ω : ℝ, f ω * starRingEnd ℂ (g ω)).re := by
    rw [L2.inner_def]
    exact congrArg Complex.re (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp [RCLike.inner_apply]))
  have hpoint (t s : ℝ) :
      (C / (2 * Real.pi)) * (inner ℂ (spectralKernelToL2 s) (spectralKernelToL2 t)).re =
        cov[X t, X s; P] := by
    rw [hpair_re, hX.cov_eq_spectral_integral t s]
    refine congrArg ((C / (2 * Real.pi)) * ·) (congrArg Complex.re (integral_congr_ae ?_))
    filter_upwards [(memLp_brownianSpectralKernel t).coeFn_toLp,
      (memLp_brownianSpectralKernel s).coeFn_toLp] with ω ht hs
    dsimp only [spectralKernelToL2]
    rw [ht, hs]
  rw [covariance_processIntegral_symmOrder hX.memLp
    (hX.continuousInQM.integrable_of_isAllowableMeasure hμ₁)
    (hX.continuousInQM.integrable_of_isAllowableMeasure hμ₂)]
  have houter :
      signedIntegral μ₁ (fun t ↦ signedIntegral μ₂ (fun s ↦ cov[X t, X s; P])) =
        (C / (2 * Real.pi)) * (inner ℂ Z₂ Z₁).re := by
    have hstep1 :
        (fun t ↦ signedIntegral μ₂ (fun s ↦ cov[X t, X s; P])) =
          fun t ↦ (C / (2 * Real.pi)) • (inner ℂ Z₂ (spectralKernelToL2 t)).re := by
      ext t
      simp_rw [← hpoint t]
      rw [hL₂ t, ← signedIntegral_smul]
      rfl
    rw [hstep1, signedIntegral_smul, ← hL₁, smul_eq_mul]
  rw [houter, hpair_re]
  refine congrArg ((C / (2 * Real.pi)) * ·) (congrArg Complex.re (integral_congr_ae ?_))
  filter_upwards [coeFn_signedIntegral_spectralKernelToL2 hμ₁c,
    coeFn_signedIntegral_spectralKernelToL2 hμ₂c] with ω h₁ h₂
  dsimp only [Z₁, Z₂] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Reduced allowable-measure Fourier covariance representation on `Λ₁` after constant
annihilation (`∫ 1 dμ = 0`), replacing `(e^{itω} - 1) / (iω)` by `e^{itω} / (iω)` almost
everywhere on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.cov_processIntegral_allowable_one_eq_fourier {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsScaledTwoSidedBrownian P C X) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : IsAllowableMeasure 1 μ₁) (hμ₂ : IsAllowableMeasure 1 μ₂) :
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ,
          ((signedIntegral μ₁ (fun t ↦ Complex.exp (Complex.I * t * ω))) / (Complex.I * ω)) *
            starRingEnd ℂ
              ((signedIntegral μ₂ (fun s ↦ Complex.exp (Complex.I * s * ω))) /
                (Complex.I * ω))).re := by
  rw [hX.cov_processIntegral_eq_spectral_integral hμ₁ hμ₂]
  refine congrArg ((C / (2 * Real.pi)) * ·) (congrArg Complex.re ?_)
  have hae_ne : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0 := by rw [ae_iff]; simp
  refine integral_congr_ae (hae_ne.mono fun ω hω ↦ ?_)
  dsimp only
  rw [signedIntegral_brownianSpectralKernel_of_allowable_one hμ₁ hω,
    signedIntegral_brownianSpectralKernel_of_allowable_one hμ₂ hω]

/-- Finite-difference spectral transfer identity: away from `ω = 0`, integrating
`u ↦ brownianSpectralKernel u ω` against `diffAllowableMeasure 1 ι t` yields
`e^{itω} * (1 - e^{-iιω}) / (iω)`. -/
theorem signedIntegral_diffAllowableMeasure_brownianSpectralKernel (ι t : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) :
    signedIntegral (diffAllowableMeasure 1 ι t) (fun u ↦ brownianSpectralKernel u ω) =
      Complex.exp (Complex.I * t * ω) * (1 - Complex.exp (-Complex.I * ι * ω)) /
        (Complex.I * ω) := by
  rw [signedIntegral_diffAllowableMeasure, backDiff_one,
    brownianSpectralKernel_of_ne_zero _ hω, brownianSpectralKernel_of_ne_zero _ hω, ← sub_div]
  congr 1
  rw [mul_sub, mul_one, ← Complex.exp_add]
  have hexp : Complex.I * (t : ℂ) * (ω : ℂ) + -Complex.I * (ι : ℂ) * (ω : ℂ) =
      Complex.I * ((t - ι : ℝ) : ℂ) * (ω : ℂ) := by push_cast; ring
  rw [hexp]; ring

/-- Exact complex Fourier evaluation of the Brownian first-difference spectral density via
`Real.euclideanFejerKernel` and `Real.euclideanBartlettWeight`. -/
theorem integral_brownianDiffSpectralDensity (ι h : ℝ) :
    ∫ ω : ℝ, Complex.exp (Complex.I * h * ω) *
        ((1 - Complex.exp (-Complex.I * ι * ω)) *
          (1 - Complex.exp (Complex.I * ι * ω)) / (ω : ℂ) ^ 2) =
      ((2 * Real.pi * max 0 (|ι| - |h|) : ℝ) : ℂ) := by
  rcases eq_or_ne ι 0 with rfl | hι
  · have hmax : max 0 (|(0 : ℝ)| - |h|) = 0 := by simp
    rw [hmax]
    simp
  · have hι_pos : 0 < |ι| := abs_pos.mpr hι
    have hae_ne : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0 := by rw [ae_iff]; simp
    have hcongr :
        (∫ ω : ℝ, Complex.exp (Complex.I * h * ω) *
            ((1 - Complex.exp (-Complex.I * ι * ω)) *
              (1 - Complex.exp (Complex.I * ι * ω)) / (ω : ℂ) ^ 2)) =
          ∫ ω : ℝ, ((|ι| : ℝ) : ℂ) *
            ((Real.euclideanFejerKernel |ι| (ω / (2 * Real.pi)) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * h * ((ω / (2 * Real.pi) : ℝ) : ℂ))) := by
      refine integral_congr_ae (hae_ne.mono fun ω hω ↦ ?_)
      dsimp only
      have hprod :
          (1 - Complex.exp (-Complex.I * ι * ω)) * (1 - Complex.exp (Complex.I * ι * ω)) /
              (ω : ℂ) ^ 2 =
            ((‖brownianSpectralKernel ι ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [brownianSpectralKernel_of_ne_zero ι hω, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_div, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
        have hconj_num :
            starRingEnd ℂ (Complex.exp (Complex.I * (ι : ℂ) * (ω : ℂ)) - 1) =
              Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ)) - 1 := by
          rw [map_sub, map_one, ← Complex.exp_conj]
          congr 1; simp
        have hconj_den :
            Complex.normSq (Complex.I * (ω : ℂ)) = ω ^ 2 := by
          rw [map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, sq]
        rw [hconj_num, hconj_den, Complex.ofReal_pow]
        ring
      have hexp_eq :
          Complex.I * (h : ℂ) * (ω : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * ((ω / (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [hprod, norm_sq_brownianSpectralKernel_eq_fejer, Complex.ofReal_mul, hexp_eq]
      ring
    rw [hcongr, integral_const_mul,
      Measure.integral_comp_div
        (fun x : ℝ ↦ (Real.euclideanFejerKernel |ι| x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * h * x))
        (2 * Real.pi),
      Real.integral_euclideanFejerKernel_mul_cexp_pos hι_pos h,
      abs_of_pos Real.two_pi_pos, Complex.real_smul,
      Real.euclideanBartlettWeight_of_pos hι_pos h]
    have hb : |ι| * max 0 (1 - |h| / |ι|) = max 0 (|ι| - |h|) := by
      rw [mul_max_of_nonneg 0 (1 - |h| / |ι|) hι_pos.le, mul_zero, mul_sub, mul_one,
        mul_div_cancel₀ |h| hι_pos.ne']
    rw [← hb]
    set m : ℝ := max 0 (1 - |h| / |ι|)
    push_cast
    ring

/-- Exact Fourier representation of the first-order increment autocovariance of scaled two-sided
Brownian motion on `ℝ`: `cov[Δ_ι X(t), Δ_ι X(t + h); P]` equals `(C / (2 * π))` times the real
part of `∫ e^{ihω} (1 - e^{-iιω})(1 - e^{iιω}) / ω² dω`. -/
theorem IsScaledTwoSidedBrownian.cov_backDiff_one_eq_spectral_integral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsScaledTwoSidedBrownian P C X) (ι t h : ℝ) :
    cov[backDiff 1 ι X t, backDiff 1 ι X (t + h); P] =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ, Complex.exp (Complex.I * h * ω) *
          ((1 - Complex.exp (-Complex.I * ι * ω)) *
            (1 - Complex.exp (Complex.I * ι * ω)) / (ω : ℂ) ^ 2)).re := by
  rw [hX.cov_backDiff_one, integral_brownianDiffSpectralDensity, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero]

/-- Exact Fourier representation of the order-`1` structure function `structureFn P X 1 h ι ι` of
scaled two-sided Brownian motion on `ℝ`. -/
theorem IsScaledTwoSidedBrownian.structureFn_one_eq_spectral_integral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : ℝ} {X : ℝ → Ω → ℝ}
    (hX : IsScaledTwoSidedBrownian P C X) (h ι : ℝ) :
    structureFn P X 1 h ι ι =
      (C / (2 * Real.pi)) *
        (∫ ω : ℝ, Complex.exp (Complex.I * h * ω) *
          ((1 - Complex.exp (-Complex.I * ι * ω)) *
            (1 - Complex.exp (Complex.I * ι * ω)) / (ω : ℂ) ^ 2)).re := by
  rw [hX.structureFn_one, ← hX.cov_backDiff_one ι 0 h, hX.cov_backDiff_one_eq_spectral_integral]

end SpectralRepresentation

end Papers.arxiv_2501_15680
