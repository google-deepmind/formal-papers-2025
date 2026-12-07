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

public import Papers.arxiv_2501_15680.IntrinsicRandomFunctions

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Equivalence of Stationary-Increment Processes and Intrinsic Random Functions on `ℝ`

This module completes the main equivalence theory, polynomial drift structure, and strict
higher-order non-vacuity witnesses on `ℝ` for Jongwook Kim, *Random Processes with Stationary
Increments and Intrinsic Random Functions on the Real Line* (`arXiv:2501.15680v2`,
`arXiv:2501.15680`):

1. **Banach and Hilbert iterated Steklov regularization**: elementary `intervalIntegral` smoothing
   `steklovIter d ε`, exact `d`-fold integrated Taylor remainder identity without smoothness
   hypotheses on the input curve, uniform convergence on compact intervals as `ε → 0⁺`, convergence
   under pairing with compactly supported signed measures, vector-valued polynomial annihilation by
   allowable signed measures, and isometric invariance of Hilbert inner products under iterated
   primitives and signed-measure integration.
2. **Main equivalence theorem (`IRF(d) ↔ I(d)`)**: every quadratic-mean continuous process with
   stationary increments of order `d` (`IsRPSI P X d`) on a probability space is an intrinsic random
   function of order `d` (`IsIRF P X d`), yielding `IsIRF P X d ↔ IsRPSI P X d` at all orders
   `d : ℕ` (and in particular for `1 ≤ d`, matching `\label{thm:irf_rpsi}` without requiring
   spectral-decay or zero-initial-value assumptions).
3. **Cross-step structure function and polynomial mean theorems**: base-time invariance
   `structureFnAt P X d t h ι₁ ι₂ = structureFn P X d h ι₁ ι₂` across arbitrary distinct steps
   `ι₁, ι₂` and joint positive semi-definiteness for quadratic-mean continuous `I(d)` processes,
   existence and uniqueness of a polynomial `p : ℝ[X]` of degree at most `d` representing
   `t ↦ P[X t]`, and sharp degree bound `p.degree < d` under zero-mean allowable pairings.
4. **Intended-domain strict second-order non-vacuity witness (`d = 2`)**: an explicit quadratic-mean
   continuous Gaussian process on `(ℝ × ℝ) × ℝ` combining a stationary harmonic component, a random
   linear drift, and a deterministic quadratic trend satisfying `IsRPSI P X 2` and `IsIRF P X 2`
   with `0 < Var[backDiff 2 1 X 0; P]` while refuting `IsRPSI P X 1` and `IsIRF P X 1`.

## Main declarations

* `Papers.arxiv_2501_15680.IsRPSI.isIRF`: every quadratic-mean continuous `I(d)` process
  on a probability space is `IRF(d)`.
* `Papers.arxiv_2501_15680.isIRF_iff_isRPSI`: equivalence `IsIRF P X d ↔ IsRPSI P X d`
  for quadratic-mean continuous processes on a probability space at any order `d : ℕ`.
* `Papers.arxiv_2501_15680.isIRF_iff_isRPSI_of_one_le`: positive-order specialization
  `1 ≤ d → ContinuousInQM P X → (IsIRF P X d ↔ IsRPSI P X d)`.
* `Papers.arxiv_2501_15680.IsRPSI.structureFnAt_eq_structureFn`: cross-step shift
  invariance of `structureFnAt` for quadratic-mean continuous `I(d)` processes.
* `Papers.arxiv_2501_15680.IsRPSI.posSemidef_structureFn`: joint positive
  semi-definiteness of `structureFn` across arbitrary nodes and steps for quadratic-mean continuous
  `I(d)` processes.
* `Papers.arxiv_2501_15680.IsRPSI.existsUnique_polynomial_mean`: unique polynomial mean
  of degree at most `d` for quadratic-mean continuous `I(d)` processes.
* `Papers.arxiv_2501_15680.IsIRF.existsUnique_polynomial_mean_degree_lt_of_mean_zero_allowable`:
  under `1 ≤ d` and zero-mean allowable pairings, the unique mean polynomial has degree strictly
  less than `d`.
* `Papers.arxiv_2501_15680.exists_continuousInQM_isIRF_two_not_one`: non-degenerate
  Gaussian witness of strict order `d = 2`.

## Source correspondence

* `\label{thm:irf_rpsi}` (Section 3, lines 407–455): `IsRPSI.isIRF`, `isIRF_iff_isRPSI`,
  `isIRF_iff_isRPSI_of_one_le`.
* `\label{def:random_process_stationary_increment}` and cross-step structure-function consequences
  (Section 2.1, lines 110–117; Section 3, lines 477–482):
  `IsRPSI.structureFnAt_eq_structureFn`, `IsRPSI.posSemidef_structureFn`.
* Polynomial trend characterization of `I(d)` and `IRF(d)` processes (Section 1, line 96;
  Section 2.1, lines 147–154; Section 2.2, lines 217–223):
  `IsRPSI.existsUnique_polynomial_mean`,
  `IsIRF.existsUnique_polynomial_mean_degree_lt_of_mean_zero_allowable`.
* Strict second-order non-vacuity witness (`d = 2`):
  `exists_continuousInQM_isIRF_two_not_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15680

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

/-! ### 1. Banach and Hilbert iterated Steklov regularization -/

section SteklovBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def steklovAvg (ε : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ε⁻¹ • ∫ u in (t - ε)..t, f u

private def steklovIter (d : ℕ) (ε : ℝ) (f : ℝ → E) : ℝ → E :=
  (steklovAvg ε)^[d] f

private def primFromZero (f : ℝ → E) (x : ℝ) : E :=
  ∫ u in (0 : ℝ)..x, f u

private def iterPrimFromZero (d : ℕ) (f : ℝ → E) : ℝ → E :=
  primFromZero^[d] f

private lemma steklovIter_zero (ε : ℝ) (f : ℝ → E) : steklovIter 0 ε f = f := rfl

private lemma steklovIter_succ (d : ℕ) (ε : ℝ) (f : ℝ → E) :
    steklovIter (d + 1) ε f = steklovIter d ε (steklovAvg ε f) :=
  Function.iterate_succ_apply _ _ _

private lemma steklovIter_succ' (d : ℕ) (ε : ℝ) (f : ℝ → E) :
    steklovIter (d + 1) ε f = steklovAvg ε (steklovIter d ε f) :=
  Function.iterate_succ_apply' _ _ _

private lemma iterPrimFromZero_zero (f : ℝ → E) : iterPrimFromZero 0 f = f := rfl

private lemma iterPrimFromZero_succ (d : ℕ) (f : ℝ → E) :
    iterPrimFromZero (d + 1) f = iterPrimFromZero d (primFromZero f) :=
  Function.iterate_succ_apply _ _ _

private lemma iterPrimFromZero_succ' (d : ℕ) (f : ℝ → E) :
    iterPrimFromZero (d + 1) f = primFromZero (iterPrimFromZero d f) :=
  Function.iterate_succ_apply' _ _ _

private lemma continuous_primFromZero {f : ℝ → E} (hf : Continuous f) :
    Continuous (primFromZero f) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0

private lemma continuous_iterPrimFromZero (d : ℕ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (iterPrimFromZero d f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih => rw [iterPrimFromZero_succ]; exact ih (continuous_primFromZero hf)

private lemma continuous_steklovAvg (ε : ℝ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (steklovAvg ε f) := by
  have heq : steklovAvg ε f = fun t ↦ ε⁻¹ • (primFromZero f t - primFromZero f (t - ε)) := by
    ext t
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (t - ε))
      (hf.intervalIntegrable (μ := volume) (t - ε) t)
    have hsub : (∫ u in (t - ε)..t, f u) = primFromZero f t - primFromZero f (t - ε) := by
      rw [primFromZero, primFromZero, ← hadj]; abel
    rw [steklovAvg, hsub]
  rw [heq]
  have hp := continuous_primFromZero hf
  fun_prop

private lemma continuous_steklovIter (d : ℕ) (ε : ℝ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (steklovIter d ε f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih => rw [steklovIter_succ]; exact ih (continuous_steklovAvg ε hf)

private lemma steklovAvg_comp_add_right (ε : ℝ) (f : ℝ → E) (h t : ℝ) :
    steklovAvg ε (fun s ↦ f (s + h)) t = steklovAvg ε f (t + h) := by
  rw [steklovAvg, steklovAvg, intervalIntegral.integral_comp_add_right]
  have hsub : t - ε + h = t + h - ε := by ring
  rw [hsub]

private lemma steklovAvg_smul (ε c : ℝ) (f : ℝ → E) (t : ℝ) :
    steklovAvg ε (fun s ↦ c • f s) t = c • steklovAvg ε f t := by
  rw [steklovAvg, steklovAvg, intervalIntegral.integral_smul, smul_comm]

private lemma steklovIter_smul (d : ℕ) (ε c : ℝ) (f : ℝ → E) (t : ℝ) :
    steklovIter d ε (fun s ↦ c • f s) t = c • steklovIter d ε f t := by
  induction d generalizing f t with
  | zero => rfl
  | succ d ih =>
    rw [steklovIter_succ', steklovIter_succ']
    have hfn : steklovIter d ε (fun s ↦ c • f s) = fun s ↦ c • steklovIter d ε f s :=
      funext (ih f)
    rw [hfn, steklovAvg_smul]

private lemma backDiff_steklovAvg (d : ℕ) (ι ε : ℝ) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    backDiff d ι (steklovAvg ε f) t = steklovAvg ε (backDiff d ι f) t := by
  rw [backDiff_apply, steklovAvg]
  simp_rw [backDiff_apply]
  rw [intervalIntegral.integral_finsetSum
      (f := fun k u ↦ ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • f (u - (k : ℝ) * ι))
      (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_smul, smul_comm, intervalIntegral.integral_comp_sub_right,
    steklovAvg]
  have hsub : t - ε - (k : ℝ) * ι = t - (k : ℝ) * ι - ε := by ring
  rw [hsub]

private lemma backDiff_steklovIter (m d : ℕ) (ι ε : ℝ) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    backDiff d ι (steklovIter m ε f) t = steklovIter m ε (backDiff d ι f) t := by
  induction m generalizing f t with
  | zero => rfl
  | succ m ih =>
    rw [steklovIter_succ', steklovIter_succ',
      backDiff_steklovAvg d ι ε (continuous_steklovIter m ε hf)]
    have hfn : backDiff d ι (steklovIter m ε f) = steklovIter m ε (backDiff d ι f) :=
      funext (ih hf)
    rw [hfn]

private lemma continuous_backDiff (d : ℕ) (ι : ℝ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (backDiff d ι f) := by
  rw [backDiff_def]
  fun_prop

private lemma steklovAvg_add_eq_add_primFromZero (ε : ℝ) {f : ℝ → E} (hf : Continuous f)
    (x h : ℝ) :
    steklovAvg ε f (x + h) =
      steklovAvg ε f h + primFromZero (fun u ↦ ε⁻¹ • backDiff 1 ε f (u + h)) x := by
  have hint1 : IntervalIntegrable (fun u ↦ f (u + h)) volume 0 x :=
    (hf.comp (continuous_add_const h)).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun u ↦ f (u + h - ε)) volume 0 x :=
    (hf.comp ((continuous_add_const h).sub continuous_const)).intervalIntegrable 0 x
  have hp :
      primFromZero (fun u ↦ ε⁻¹ • backDiff 1 ε f (u + h)) x =
        ε⁻¹ • ((∫ u in h..(x + h), f u) - ∫ u in (h - ε)..(x + h - ε), f u) := by
    simp_rw [primFromZero, backDiff_one]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_comp_add_right]
    have hfn : (fun u ↦ f (u + h - ε)) = fun u ↦ f (u + (h - ε)) :=
      funext fun u ↦ congrArg f (by ring)
    rw [hfn, intervalIntegral.integral_comp_add_right, zero_add, zero_add]
    have hx2 : x + (h - ε) = x + h - ε := by ring
    rw [hx2]
  rw [hp, steklovAvg, steklovAvg, ← smul_add]
  congr 1
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (h - ε) h)
    (hf.intervalIntegrable (μ := volume) h (x + h))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (h - ε) (x + h - ε))
    (hf.intervalIntegrable (μ := volume) (x + h - ε) (x + h))
  calc
    (∫ u in (x + h - ε)..(x + h), f u)
      = ((∫ u in (h - ε)..(x + h - ε), f u) + ∫ u in (x + h - ε)..(x + h), f u) -
          ∫ u in (h - ε)..(x + h - ε), f u := by abel
    _ = ((∫ u in (h - ε)..h, f u) + ∫ u in h..(x + h), f u) -
          ∫ u in (h - ε)..(x + h - ε), f u := by rw [ha2, ha1]
    _ = (∫ u in (h - ε)..h, f u) +
          ((∫ u in h..(x + h), f u) - ∫ u in (h - ε)..(x + h - ε), f u) := by abel

private lemma primFromZero_add {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    primFromZero (fun u ↦ f u + g u) x = primFromZero f x + primFromZero g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x)

private lemma primFromZero_finsetSum {α : Type*} (s : Finset α) {f : α → ℝ → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (x : ℝ) :
    primFromZero (fun u ↦ ∑ i ∈ s, f i u) x = ∑ i ∈ s, primFromZero (f i) x :=
  intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).intervalIntegrable 0 x

private lemma iterPrimFromZero_zero_fun (d : ℕ) (x : ℝ) :
    iterPrimFromZero d (fun _ : ℝ ↦ (0 : E)) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [iterPrimFromZero_succ']
    have hfn : iterPrimFromZero d (fun _ : ℝ ↦ (0 : E)) = fun _ ↦ 0 := funext ih
    rw [hfn, primFromZero, intervalIntegral.integral_zero]

private lemma norm_steklovAvg_sub_steklovAvg_le {ε a b C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {g f : ℝ → E} (hg : Continuous g) (hf : Continuous f)
    (hbound : ∀ u ∈ Set.Icc (a - 1) b, ‖g u - f u‖ ≤ C) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖steklovAvg ε g t - steklovAvg ε f t‖ ≤ C := by
  have hsub :
      steklovAvg ε g t - steklovAvg ε f t = ε⁻¹ • ∫ u in (t - ε)..t, (g u - f u) := by
    rw [steklovAvg, steklovAvg, ← smul_sub,
      ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hu_mem : ∀ u ∈ Set.uIoc (t - ε) t, ‖g u - f u‖ ≤ C := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : t - ε ≤ t)] at hu
    exact hbound u ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hu_mem
  rw [sub_sub_cancel, abs_of_pos hε0] at hint
  calc
    ε⁻¹ * ‖∫ u in (t - ε)..t, (g u - f u)‖ ≤ ε⁻¹ * (C * ε) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hε0.le)
    _ = C := by field_simp [hε0.ne']

private def steklovTaylorCoeff (d k : ℕ) (ε : ℝ) (f : ℝ → E) (h : ℝ) : E :=
  steklovIter (d - k) ε (fun s ↦ (ε⁻¹) ^ k • backDiff k ε f s) h

end SteklovBasic

section SteklovComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma tendstoUniformlyOn_steklovAvg {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    TendstoUniformlyOn (fun ε t ↦ steklovAvg ε f t) f (𝓝[>] 0) (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.continuousOn (s := Set.Icc (a - 1) b))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨r, hr, hdist⟩ := hunif (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr zero_lt_one)] with ε hε t ht
  have hε0 : 0 < ε := hε.1
  have hεr : ε < r := hε.2.trans_le (min_le_left r 1)
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_right r 1)
  have hdiff : steklovAvg ε f t - f t = ε⁻¹ • ∫ u in (t - ε)..t, (f u - f t) := by
    have hconst : f t = ε⁻¹ • ∫ _ in (t - ε)..t, f t := by
      rw [intervalIntegral.integral_const, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hε0.ne',
        one_smul]
    calc
      steklovAvg ε f t - f t
        = ε⁻¹ • (∫ u in (t - ε)..t, f u) - ε⁻¹ • (∫ _ in (t - ε)..t, f t) := by
            rw [steklovAvg, ← hconst]
      _ = ε⁻¹ • ∫ u in (t - ε)..t, (f u - f t) := by
            rw [← smul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _)]
  have hu_bound : ∀ u ∈ Set.uIoc (t - ε) t, ‖f u - f t‖ ≤ δ / 2 := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : t - ε ≤ t)] at hu
    have hdu : dist u t < r := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
    rw [← dist_eq_norm]
    exact (hdist u ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
      t ⟨by linarith [ht.1], ht.2⟩ hdu).le
  rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hu_bound
  rw [sub_sub_cancel, abs_of_pos hε0] at hint
  have hle : ε⁻¹ * ‖∫ u in (t - ε)..t, (f u - f t)‖ ≤ δ / 2 := calc
    ε⁻¹ * ‖∫ u in (t - ε)..t, (f u - f t)‖ ≤ ε⁻¹ * ((δ / 2) * ε) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hε0.le)
    _ = δ / 2 := by field_simp [hε0.ne']
  linarith

private lemma tendstoUniformlyOn_steklovIter (d : ℕ) {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    TendstoUniformlyOn (fun ε t ↦ steklovIter d ε f t) f (𝓝[>] 0) (Set.Icc a b) := by
  induction d generalizing a b with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    exact Filter.Eventually.of_forall fun _ _ _ ↦ by simpa [steklovIter_zero] using hδ
  | succ d ih =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 := (Metric.tendstoUniformlyOn_iff.mp (ih (a - 1) b)) (δ / 2) (half_pos hδ)
    have h2 := (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_steklovAvg hf a b))
      (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε1 hε2 hε01 t ht
    have hstep : ‖steklovAvg ε (steklovIter d ε f) t - steklovAvg ε f t‖ ≤ δ / 2 :=
      norm_steklovAvg_sub_steklovAvg_le hε01.1 hε01.2.le (continuous_steklovIter d ε hf) hf
        (fun u hu ↦ by rw [← dist_eq_norm, dist_comm]; exact (hε1 u hu).le) ht
    have havg : ‖steklovAvg ε f t - f t‖ < δ / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hε2 t ht
    rw [steklovIter_succ', dist_comm, dist_eq_norm]
    calc
      ‖steklovAvg ε (steklovIter d ε f) t - f t‖
        = ‖(steklovAvg ε (steklovIter d ε f) t - steklovAvg ε f t) +
            (steklovAvg ε f t - f t)‖ := by congr 1; abel
      _ ≤ ‖steklovAvg ε (steklovIter d ε f) t - steklovAvg ε f t‖ +
            ‖steklovAvg ε f t - f t‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hstep havg
      _ = δ := add_halves δ

private lemma tendsto_steklovIter_at (d : ℕ) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    Filter.Tendsto (fun ε ↦ steklovIter d ε f t) (𝓝[>] 0) (𝓝 (f t)) :=
  (tendstoUniformlyOn_steklovIter d hf t t).tendsto_at ⟨le_refl t, le_refl t⟩

private lemma tendsto_signedIntegral_steklovIter (d : ℕ) {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) {f : ℝ → E} (hf : Continuous f) (h : ℝ) :
    Filter.Tendsto (fun ε ↦ signedIntegral μ (fun x ↦ steklovIter d ε f (x + h)))
      (𝓝[>] 0) (𝓝 (signedIntegral μ (fun x ↦ f (x + h)))) := by
  rcases (hasCompactSupportSignedMeasure_def μ).mp hμ with ⟨K, hK, hv⟩
  have hfin : IsFiniteMeasure μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  have haeK : ∀ᵐ x ∂μ.variation, x ∈ K := mem_ae_iff.mpr hv
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  have hK_Icc : ∀ x ∈ K, x + h ∈ Set.Icc (-R + h) (R + h) := by
    intro x hx
    have hx' : x ∈ Set.Icc (-R) R := by simpa [Real.closedBall_eq_Icc] using hKR hx
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (-R + h) (R + h)))
  have hunif := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_steklovIter d hf (-R + h) (R + h))) 1 zero_lt_one
  simp_rw [signedIntegral_def]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun ε ↦
      ((continuous_steklovIter d ε hf).comp (continuous_add_const h)).aestronglyMeasurable)
    ⟨M + 1, ?_⟩
    (Filter.Eventually.of_forall fun x ↦ tendsto_steklovIter_at d hf (x + h))
  filter_upwards [hunif] with ε hε
  refine haeK.mono fun x hx ↦ ?_
  have hy := hK_Icc x hx
  have hd : ‖steklovIter d ε f (x + h) - f (x + h)‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]; exact (hε (x + h) hy).le
  calc
    ‖steklovIter d ε f (x + h)‖
      = ‖(steklovIter d ε f (x + h) - f (x + h)) + f (x + h)‖ := by congr 1; abel
    _ ≤ ‖steklovIter d ε f (x + h) - f (x + h)‖ + ‖f (x + h)‖ := norm_add_le _ _
    _ ≤ 1 + M := add_le_add hd (hM (x + h) hy)
    _ = M + 1 := add_comm 1 M

private lemma primFromZero_pow_div_factorial_smul (k : ℕ) (v : E) (x : ℝ) :
    primFromZero (fun u ↦ (u ^ k / (k.factorial : ℝ)) • v) x =
      (x ^ (k + 1) / ((k + 1).factorial : ℝ)) • v := by
  let Lv : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hcomp :
      primFromZero (fun u ↦ (u ^ k / (k.factorial : ℝ)) • v) x =
        Lv (∫ u in (0 : ℝ)..x, u ^ k / (k.factorial : ℝ)) := by
    have hc := Lv.intervalIntegral_comp_comm
      (((continuous_pow k).div_const (k.factorial : ℝ)).intervalIntegrable (μ := volume) 0 x)
    simpa only [primFromZero, Lv, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using hc
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ))
        (u ^ k / (k.factorial : ℝ)) u := fun u _ ↦ by
    refine ((hasDerivAt_pow (k + 1) u).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    have hkf : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hkf]
  have hint :
      (∫ u in (0 : ℝ)..x, u ^ k / (k.factorial : ℝ)) =
        x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_pow k).div_const _).intervalIntegrable 0 x)]
    simp
  rw [hcomp, hint]
  simp [Lv]

private lemma steklovIter_add_eq_taylor_sum (d : ℕ) (ε : ℝ) {f : ℝ → E} (hf : Continuous f)
    (x h : ℝ) :
    steklovIter d ε f (x + h) =
      (∑ k ∈ Finset.range d, (x ^ k / (k.factorial : ℝ)) • steklovTaylorCoeff d k ε f h) +
        iterPrimFromZero d (fun u ↦ (ε⁻¹) ^ d • backDiff d ε f (u + h)) x := by
  induction d generalizing f x with
  | zero => simp [steklovIter_zero, iterPrimFromZero_zero]
  | succ d ih =>
    have hstep :
        steklovIter (d + 1) ε f (x + h) =
          steklovIter (d + 1) ε f h +
            primFromZero (fun u ↦ ε⁻¹ • backDiff 1 ε (steklovIter d ε f) (u + h)) x := by
      rw [steklovIter_succ']
      exact steklovAvg_add_eq_add_primFromZero ε (continuous_steklovIter d ε hf) x h
    let g : ℝ → E := fun s ↦ ε⁻¹ • backDiff 1 ε f s
    have hg : Continuous g := by have := continuous_backDiff 1 ε hf; fun_prop
    have hcomm :
        (fun u ↦ ε⁻¹ • backDiff 1 ε (steklovIter d ε f) (u + h)) =
          fun u ↦ steklovIter d ε g (u + h) := by
      ext u; rw [backDiff_steklovIter d 1 ε ε hf, ← steklovIter_smul]
    have hg_diff (k : ℕ) :
        (fun s ↦ (ε⁻¹) ^ k • backDiff k ε g s) =
          fun s ↦ (ε⁻¹) ^ (k + 1) • backDiff (k + 1) ε f s := by
      ext s
      rw [backDiff_smul, smul_smul, ← pow_succ, ← backDiff_succ_eq_comp_backDiff_one]
    have hcoeff (k : ℕ) :
        steklovTaylorCoeff d k ε g h = steklovTaylorCoeff (d + 1) (k + 1) ε f h := by
      simp only [steklovTaylorCoeff, Nat.succ_sub_succ_eq_sub, hg_diff]
    let term : ℕ → ℝ → E := fun k u ↦
      (u ^ k / (k.factorial : ℝ)) • steklovTaylorCoeff (d + 1) (k + 1) ε f h
    have hexpand :
        (fun u ↦ steklovIter d ε g (u + h)) =
          fun u ↦ (∑ k ∈ Finset.range d, term k u) +
            iterPrimFromZero d (fun w ↦ (ε⁻¹) ^ (d + 1) • backDiff (d + 1) ε f (w + h)) u := by
      ext u
      rw [ih hg u]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by dsimp [term]; rw [hcoeff]
      · congr 1; ext w; simpa using congrFun (hg_diff d) (w + h)
    have hcont_term : ∀ k ∈ Finset.range d, Continuous (term k) := fun k _ ↦ by
      dsimp [term]; fun_prop
    have hcont_sum : Continuous (fun u ↦ ∑ k ∈ Finset.range d, term k u) :=
      continuous_finsetSum (Finset.range d) hcont_term
    have hcont_rem :
        Continuous (iterPrimFromZero d
          (fun w ↦ (ε⁻¹) ^ (d + 1) • backDiff (d + 1) ε f (w + h))) := by
      refine continuous_iterPrimFromZero d ?_
      have := continuous_backDiff (d + 1) ε hf
      fun_prop
    rw [hstep, hcomm, hexpand, primFromZero_add hcont_sum hcont_rem,
      primFromZero_finsetSum (Finset.range d) hcont_term, ← iterPrimFromZero_succ']
    have hsum_eval :
        (∑ k ∈ Finset.range d, primFromZero (term k) x) =
          ∑ k ∈ Finset.range d,
            (x ^ (k + 1) / ((k + 1).factorial : ℝ)) •
              steklovTaylorCoeff (d + 1) (k + 1) ε f h :=
      Finset.sum_congr rfl fun k _ ↦ primFromZero_pow_div_factorial_smul k _ x
    have hzero :
        steklovIter (d + 1) ε f h =
          (x ^ 0 / (Nat.factorial 0 : ℝ)) • steklovTaylorCoeff (d + 1) 0 ε f h := by
      simp [steklovTaylorCoeff]
    rw [hsum_eval, hzero, Finset.sum_range_succ']
    abel

private lemma signedIntegral_pow_div_factorial_smul_eq_zero {d k : ℕ} (hk : k < d)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) (v : E) :
    signedIntegral μ (fun x ↦ (x ^ k / (k.factorial : ℝ)) • v) = 0 := by
  let Lv : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hint : μ.Integrable (fun x : ℝ ↦ ((k.factorial : ℝ)⁻¹) • x ^ k) :=
    ((isAllowableMeasure_def d μ).mp hμ).1.integrable_of_continuous (by fun_prop)
  have hfn :
      (fun x ↦ (x ^ k / (k.factorial : ℝ)) • v) =
        fun x : ℝ ↦ Lv (((k.factorial : ℝ)⁻¹) • x ^ k) := by
    ext x; simp [Lv, div_eq_inv_mul, smul_eq_mul]
  rw [hfn, ← clm_apply_signedIntegral Lv hint, signedIntegral_smul,
    ((isAllowableMeasure_iff_monomial d μ).mp hμ).2 k hk, smul_zero, map_zero]

private lemma signedIntegral_sum_pow_div_factorial_smul_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) (c : ℕ → E) :
    signedIntegral μ (fun x ↦ ∑ k ∈ Finset.range d, (x ^ k / (k.factorial : ℝ)) • c k) = 0 := by
  have hμc : HasCompactSupportSignedMeasure μ := ((isAllowableMeasure_def d μ).mp hμ).1
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hfn :
      (fun x : ℝ ↦ ∑ k ∈ Finset.range d, (x ^ k / (k.factorial : ℝ)) • c k) =
        fun x : ℝ ↦ c 0 + ∑ k ∈ Finset.Ico 1 d, (x ^ k / (k.factorial : ℝ)) • c k := by
    ext x
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [Nat.factorial_zero]
  rw [hfn,
    signedIntegral_add (hμc.integrable_of_continuous continuous_const)
      (hμc.integrable_of_continuous (by fun_prop)),
    signedIntegral_const, hμ.apply_univ_eq_zero hd, zero_smul, zero_add,
    signedIntegral_finsetSum μ (Finset.Ico 1 d)
      (fun k _ ↦ hμc.integrable_of_continuous (by fun_prop))]
  exact Finset.sum_eq_zero fun k hk ↦
    signedIntegral_pow_div_factorial_smul_eq_zero (Finset.mem_Ico.mp hk).2 hμ (c k)

end SteklovComplete

section HilbertSteklovInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inner_primFromZero_congr {A B : ℝ → H} (hA : Continuous A) (hB : Continuous B)
    (hinner : ∀ u v : ℝ, ⟪A u, A v⟫_ℝ = ⟪B u, B v⟫_ℝ) (x y : ℝ) :
    ⟪primFromZero A x, primFromZero A y⟫_ℝ = ⟪primFromZero B x, primFromZero B y⟫_ℝ := by
  have hexpand (F : ℝ → H) (hF : Continuous F) :
      ⟪primFromZero F x, primFromZero F y⟫_ℝ =
        ∫ v in (0 : ℝ)..y, ∫ u in (0 : ℝ)..x, ⟪F u, F v⟫_ℝ := by
    have h1 := ((innerSL ℝ (primFromZero F x)).intervalIntegral_comp_comm
      (hF.intervalIntegrable (μ := volume) 0 y)).symm
    change ⟪primFromZero F x, primFromZero F y⟫_ℝ =
      ∫ v in (0 : ℝ)..y, ⟪primFromZero F x, F v⟫_ℝ at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [real_inner_comm]
    have h2 := ((innerSL ℝ (F v)).intervalIntegral_comp_comm
      (hF.intervalIntegrable (μ := volume) 0 x)).symm
    change ⟪F v, primFromZero F x⟫_ℝ = ∫ u in (0 : ℝ)..x, ⟪F v, F u⟫_ℝ at h2
    rw [h2]
    exact intervalIntegral.integral_congr fun u _ ↦ real_inner_comm (F u) (F v)
  rw [hexpand A hA, hexpand B hB]
  simp_rw [hinner]

private lemma inner_iterPrimFromZero_congr (d : ℕ) {A B : ℝ → H} (hA : Continuous A)
    (hB : Continuous B) (hinner : ∀ u v : ℝ, ⟪A u, A v⟫_ℝ = ⟪B u, B v⟫_ℝ) (x y : ℝ) :
    ⟪iterPrimFromZero d A x, iterPrimFromZero d A y⟫_ℝ =
      ⟪iterPrimFromZero d B x, iterPrimFromZero d B y⟫_ℝ := by
  induction d generalizing A B x y with
  | zero => exact hinner x y
  | succ d ih =>
    rw [iterPrimFromZero_succ, iterPrimFromZero_succ]
    exact ih (continuous_primFromZero hA) (continuous_primFromZero hB)
      (inner_primFromZero_congr hA hB hinner) x y

private lemma inner_signedIntegral_congr {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : HasCompactSupportSignedMeasure μ₁) (hμ₂ : HasCompactSupportSignedMeasure μ₂)
    {F G : ℝ → H} (hF : Continuous F) (hG : Continuous G)
    (hinner : ∀ x y : ℝ, ⟪F x, F y⟫_ℝ = ⟪G x, G y⟫_ℝ) :
    ⟪signedIntegral μ₁ F, signedIntegral μ₂ F⟫_ℝ =
      ⟪signedIntegral μ₁ G, signedIntegral μ₂ G⟫_ℝ := by
  have hexpand (U : ℝ → H) (hU : Continuous U) :
      ⟪signedIntegral μ₁ U, signedIntegral μ₂ U⟫_ℝ =
        signedIntegral μ₂ (fun y ↦ signedIntegral μ₁ (fun x ↦ ⟪U x, U y⟫_ℝ)) := by
    have h1 := clm_apply_signedIntegral (innerSL ℝ (signedIntegral μ₁ U))
      (hμ₂.integrable_of_continuous hU)
    change ⟪signedIntegral μ₁ U, signedIntegral μ₂ U⟫_ℝ =
      signedIntegral μ₂ (fun y ↦ ⟪signedIntegral μ₁ U, U y⟫_ℝ) at h1
    rw [h1]
    congr 1; ext y
    rw [real_inner_comm]
    have h2 := clm_apply_signedIntegral (innerSL ℝ (U y)) (hμ₁.integrable_of_continuous hU)
    change ⟪U y, signedIntegral μ₁ U⟫_ℝ = signedIntegral μ₁ (fun x ↦ ⟪U y, U x⟫_ℝ) at h2
    rw [h2]
    congr 1; ext x
    exact real_inner_comm (U x) (U y)
  rw [hexpand F hF, hexpand G hG]
  simp_rw [hinner]

end HilbertSteklovInvariance

/-! ### 2. Main equivalence theorem (`IRF(d) ↔ I(d)`) -/

section MainEquivalence

variable {Ω : Type*} [MeasurableSpace Ω]

private def unitConstL2 (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ 2 P :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)

private def centeredProcessToL2 (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → ℝ) :
    ℝ → Lp ℝ 2 P :=
  fun t ↦ processToL2 P X t - P[X t] • unitConstL2 P

private lemma inner_unitConstL2_right {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Lp ℝ 2 P) : ⟪unitConstL2 P, Z⟫_ℝ = P[Z] := by
  rw [unitConstL2, L2.inner_indicatorConstLp_one, Measure.restrict_univ]

private lemma inner_unitConstL2_self {P : Measure Ω} [IsProbabilityMeasure P] :
    ⟪unitConstL2 P, unitConstL2 P⟫_ℝ = 1 := by
  rw [inner_unitConstL2_right, unitConstL2, integral_indicatorConstLp MeasurableSet.univ,
    probReal_univ, one_smul]

private lemma continuous_mean_of_continuousInQM {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) :
    Continuous (fun t : ℝ ↦ P[X t]) := by
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (unitConstL2 P)
  have heq : (fun t : ℝ ↦ P[X t]) = fun t ↦ L (processToL2 P X t) := by
    ext t
    change P[X t] = ⟪unitConstL2 P, processToL2 P X t⟫_ℝ
    rw [inner_unitConstL2_right, integral_processToL2 (hcont.memLp t)]
  rw [heq]
  exact L.continuous.comp hcont.continuous_processToL2

private lemma continuous_centeredProcessToL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) :
    Continuous (centeredProcessToL2 P X) :=
  hcont.continuous_processToL2.sub ((continuous_mean_of_continuousInQM hcont).smul continuous_const)

private lemma signedIntegral_centeredProcessToL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) :
    signedIntegral μ (centeredProcessToL2 P X) =
      processIntegral P X μ - P[processIntegral P X μ] • unitConstL2 P := by
  have hintX : μ.Integrable (processToL2 P X) := hcont.integrable_of_hasCompactSupport hμ
  have hintC : μ.Integrable (fun t ↦ P[X t] • unitConstL2 P) :=
    hμ.integrable_of_continuous
      ((continuous_mean_of_continuousInQM hcont).smul continuous_const)
  let Lc : ℝ →L[ℝ] Lp ℝ 2 P := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitConstL2 P)
  have hsmul :
      signedIntegral μ (fun t ↦ P[X t] • unitConstL2 P) =
        (signedIntegral μ (fun t ↦ P[X t])) • unitConstL2 P := by
    have hc := (clm_apply_signedIntegral Lc (integrable_mean_of_processToL2 hcont.memLp hintX)).symm
    simpa only [Lc, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using hc
  change signedIntegral μ (fun t ↦ processToL2 P X t - P[X t] • unitConstL2 P) = _
  rw [signedIntegral_sub hintX hintC, hsmul,
    ← integral_processIntegral hcont.memLp hintX, processIntegral_def]

private lemma cov_processIntegral_eq_inner_centered {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : HasCompactSupportSignedMeasure μ₁) (hμ₂ : HasCompactSupportSignedMeasure μ₂) :
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      ⟪signedIntegral μ₁ (centeredProcessToL2 P X),
        signedIntegral μ₂ (centeredProcessToL2 P X)⟫_ℝ := by
  rw [signedIntegral_centeredProcessToL2 hcont hμ₁,
    signedIntegral_centeredProcessToL2 hcont hμ₂]
  set A := processIntegral P X μ₁
  set B := processIntegral P X μ₂
  have hP1 : P[unitConstL2 P] = 1 := by
    rw [← inner_unitConstL2_right, inner_unitConstL2_self]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_unitConstL2_right]
  rw [real_inner_comm (unitConstL2 P) A, inner_unitConstL2_right, hP1,
    covariance_eq_sub (Lp.memLp A) (Lp.memLp B), L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, Pi.mul_apply]
  have hmul : (∫ ω, A ω * B ω ∂P) = ∫ ω, B ω * A ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hmul]
  ring

private lemma inner_backDiff_centeredProcessToL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) (d : ℕ) (ι u v : ℝ) :
    ⟪backDiff d ι (centeredProcessToL2 P X) u,
      backDiff d ι (centeredProcessToL2 P X) v⟫_ℝ =
      cov[backDiff d ι X u, backDiff d ι X v; P] := by
  rw [← signedIntegral_diffAllowableMeasure d ι u (centeredProcessToL2 P X),
    ← signedIntegral_diffAllowableMeasure d ι v (centeredProcessToL2 P X),
    ← cov_processIntegral_eq_inner_centered hcont
      (hasCompactSupportSignedMeasure_diffAllowableMeasure d ι u)
      (hasCompactSupportSignedMeasure_diffAllowableMeasure d ι v),
    covariance_processIntegral_diffAllowableMeasure hcont.memLp]

private lemma backDiff_mean_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (d : ℕ) (ι t : ℝ) :
    backDiff d ι (fun s ↦ P[X s]) t = P[backDiff d ι X t] := by
  have h1 := integral_processIntegral hX
    (integrable_diffAllowableMeasure d ι t (processToL2 P X))
  rw [integral_processIntegral_diffAllowableMeasure hX,
    signedIntegral_diffAllowableMeasure] at h1
  exact h1.symm

private lemma backDiff_succ_mean_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hX : IsRPSI P X d) (ι t : ℝ) :
    backDiff (d + 1) ι (fun s ↦ P[X s]) t = 0 := by
  rw [backDiff_succ, backDiff_mean_eq hX.memLp, backDiff_mean_eq hX.memLp,
    (hX.stationary_backDiff ι).mean_eq_zero_at t,
    (hX.stationary_backDiff ι).mean_eq_zero_at (t - ι), sub_self]

private lemma steklovIter_succ_mean_eq_taylor_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hcont : ContinuousInQM P X) (hX : IsRPSI P X d)
    (ε x h : ℝ) :
    steklovIter (d + 1) ε (fun s ↦ P[X s]) (x + h) =
      ∑ k ∈ Finset.range (d + 1),
        (x ^ k / (k.factorial : ℝ)) •
          steklovTaylorCoeff (d + 1) k ε (fun s ↦ P[X s]) h := by
  rw [steklovIter_add_eq_taylor_sum (d + 1) ε (continuous_mean_of_continuousInQM hcont) x h]
  have hzero :
      (fun u ↦ (ε⁻¹) ^ (d + 1) • backDiff (d + 1) ε (fun s ↦ P[X s]) (u + h)) =
        fun _ : ℝ ↦ (0 : ℝ) := by
    ext u; rw [backDiff_succ_mean_eq_zero hX, smul_zero]
  rw [hzero, iterPrimFromZero_zero_fun, add_zero]

private lemma isIRF_of_isRPSI_of_one_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hd : 1 ≤ d) (hcont : ContinuousInQM P X) (hX : IsRPSI P X d) :
    IsIRF P X d where
  memLp := hX.memLp
  integrable _ hμ := hcont.integrable_of_isAllowableMeasure hμ
  mean_shift μ hμ h := by
    let m : ℝ → ℝ := fun s ↦ P[X s]
    have hm : Continuous m := continuous_mean_of_continuousInQM hcont
    have hμc : HasCompactSupportSignedMeasure μ := ((isAllowableMeasure_def d μ).mp hμ).1
    rw [integral_processIntegral hX.memLp (hcont.integrable_of_isAllowableMeasure hμ),
      integral_processIntegral hX.memLp (hcont.integrable_of_isAllowableMeasure (hμ.shift h)),
      signedIntegral_shiftSignedMeasure]
    have h_eq (ε : ℝ) :
        signedIntegral μ (fun x ↦ steklovIter (d + 1) ε m x) =
          signedIntegral μ (fun x ↦ steklovIter (d + 1) ε m (x + h)) := by
      symm
      have hc0 := continuous_steklovIter (d + 1) ε hm
      rw [← sub_eq_zero,
        ← signedIntegral_sub
          (hμc.integrable_of_continuous (by fun_prop))
          (hμc.integrable_of_continuous hc0)]
      have htop_eq :
          steklovTaylorCoeff (d + 1) d ε m h = steklovTaylorCoeff (d + 1) d ε m 0 := by
        simp only [steklovTaylorCoeff, Nat.add_sub_self_left, steklovIter, Function.iterate_one]
        have hconst :
            (fun s ↦ (ε⁻¹) ^ d • backDiff d ε m s) =
              fun _ ↦ (ε⁻¹) ^ d • P[backDiff d ε X 0] := by
          ext s
          change (ε⁻¹) ^ d • backDiff d ε (fun s ↦ P[X s]) s = _
          rw [backDiff_mean_eq hX.memLp, (hX.stationary_backDiff ε).mean_eq_zero_at s]
        rw [hconst]
        simpa only [zero_add] using
          (steklovAvg_comp_add_right ε (fun _ : ℝ ↦ (ε⁻¹) ^ d • P[backDiff d ε X 0]) h 0).symm
      have hdiff_fn :
          (fun x ↦ steklovIter (d + 1) ε m (x + h) - steklovIter (d + 1) ε m x) =
            fun x ↦ ∑ k ∈ Finset.range d,
              (x ^ k / (k.factorial : ℝ)) •
                (steklovTaylorCoeff (d + 1) k ε m h - steklovTaylorCoeff (d + 1) k ε m 0) := by
        ext x
        have hx0 := steklovIter_succ_mean_eq_taylor_sum hcont hX ε x 0
        have hxh := steklovIter_succ_mean_eq_taylor_sum hcont hX ε x h
        rw [add_zero] at hx0
        change steklovIter (d + 1) ε m x = _ at hx0
        change steklovIter (d + 1) ε m (x + h) = _ at hxh
        rw [hxh, hx0, Finset.sum_range_succ, Finset.sum_range_succ, htop_eq,
          add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [hdiff_fn]
      exact signedIntegral_sum_pow_div_factorial_smul_eq_zero hd hμ _
    have hlim0 := tendsto_signedIntegral_steklovIter (d + 1) hμc hm 0
    simp only [add_zero] at hlim0
    exact tendsto_nhds_unique hlim0
      ((tendsto_signedIntegral_steklovIter (d + 1) hμc hm h).congr fun ε ↦ (h_eq ε).symm)
  cov_shift μ₁ μ₂ hμ₁ hμ₂ h := by
    let Z₀ := centeredProcessToL2 P X
    have hZ₀ : Continuous Z₀ := continuous_centeredProcessToL2 hcont
    have hμ₁c : HasCompactSupportSignedMeasure μ₁ := ((isAllowableMeasure_def d μ₁).mp hμ₁).1
    have hμ₂c : HasCompactSupportSignedMeasure μ₂ := ((isAllowableMeasure_def d μ₂).mp hμ₂).1
    rw [cov_processIntegral_eq_inner_centered hcont hμ₁c hμ₂c,
      cov_processIntegral_eq_inner_centered hcont (hμ₁c.shift h) (hμ₂c.shift h),
      signedIntegral_shiftSignedMeasure, signedIntegral_shiftSignedMeasure]
    have hrem_eq {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) (ε h' : ℝ) :
        signedIntegral μ (fun x ↦ steklovIter d ε Z₀ (x + h')) =
          signedIntegral μ
            (iterPrimFromZero d (fun u ↦ (ε⁻¹) ^ d • backDiff d ε Z₀ (u + h'))) := by
      have hμc : HasCompactSupportSignedMeasure μ := ((isAllowableMeasure_def d μ).mp hμ).1
      have hexp :
          (fun x ↦ steklovIter d ε Z₀ (x + h')) =
            fun x ↦
              (∑ k ∈ Finset.range d,
                (x ^ k / (k.factorial : ℝ)) • steklovTaylorCoeff d k ε Z₀ h') +
                iterPrimFromZero d (fun u ↦ (ε⁻¹) ^ d • backDiff d ε Z₀ (u + h')) x :=
        funext fun x ↦ steklovIter_add_eq_taylor_sum d ε hZ₀ x h'
      have hc_rem :
          Continuous (iterPrimFromZero d (fun u ↦ (ε⁻¹) ^ d • backDiff d ε Z₀ (u + h'))) := by
        refine continuous_iterPrimFromZero d ?_
        have := continuous_backDiff d ε hZ₀
        fun_prop
      rw [hexp,
        signedIntegral_add (hμc.integrable_of_continuous (by fun_prop))
          (hμc.integrable_of_continuous hc_rem),
        signedIntegral_sum_pow_div_factorial_smul_eq_zero hd hμ _, zero_add]
    have h_inner_eq (ε : ℝ) :
        ⟪signedIntegral μ₁ (fun x ↦ steklovIter d ε Z₀ x),
          signedIntegral μ₂ (fun x ↦ steklovIter d ε Z₀ x)⟫_ℝ =
          ⟪signedIntegral μ₁ (fun x ↦ steklovIter d ε Z₀ (x + h)),
            signedIntegral μ₂ (fun x ↦ steklovIter d ε Z₀ (x + h))⟫_ℝ := by
      let W : ℝ → Lp ℝ 2 P := fun u ↦ (ε⁻¹) ^ d • backDiff d ε Z₀ u
      have hW : Continuous W := by have := continuous_backDiff d ε hZ₀; fun_prop
      have hWh : Continuous (fun u ↦ W (u + h)) := hW.comp (continuous_add_const h)
      have hW_inner : ∀ u v : ℝ, ⟪W u, W v⟫_ℝ = ⟪W (u + h), W (v + h)⟫_ℝ := by
        intro u v
        simp only [W, Z₀, real_inner_smul_left, real_inner_smul_right,
          inner_backDiff_centeredProcessToL2 hcont]
        rw [(hX.stationary_backDiff ε).cov_shift u v h]
      have h10 := hrem_eq hμ₁ ε 0
      have h20 := hrem_eq hμ₂ ε 0
      simp only [add_zero] at h10 h20
      rw [h10, h20, hrem_eq hμ₁ ε h, hrem_eq hμ₂ ε h]
      exact inner_signedIntegral_congr hμ₁c hμ₂c
        (continuous_iterPrimFromZero d hW) (continuous_iterPrimFromZero d hWh)
        (inner_iterPrimFromZero_congr d hW hWh hW_inner)
    have hlim0 :
        Filter.Tendsto
          (fun ε ↦ ⟪signedIntegral μ₁ (fun x ↦ steklovIter d ε Z₀ x),
            signedIntegral μ₂ (fun x ↦ steklovIter d ε Z₀ x)⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪signedIntegral μ₁ Z₀, signedIntegral μ₂ Z₀⟫_ℝ) := by
      have ht₁ := tendsto_signedIntegral_steklovIter d hμ₁c hZ₀ 0
      have ht₂ := tendsto_signedIntegral_steklovIter d hμ₂c hZ₀ 0
      simp only [add_zero] at ht₁ ht₂
      exact ht₁.inner ht₂
    have hlimh :
        Filter.Tendsto
          (fun ε ↦ ⟪signedIntegral μ₁ (fun x ↦ steklovIter d ε Z₀ (x + h)),
            signedIntegral μ₂ (fun x ↦ steklovIter d ε Z₀ (x + h))⟫_ℝ)
          (𝓝[>] 0)
          (𝓝 ⟪signedIntegral μ₁ (fun x ↦ Z₀ (x + h)),
            signedIntegral μ₂ (fun x ↦ Z₀ (x + h))⟫_ℝ) :=
      (tendsto_signedIntegral_steklovIter d hμ₁c hZ₀ h).inner
        (tendsto_signedIntegral_steklovIter d hμ₂c hZ₀ h)
    dsimp only [Z₀] at hlim0 hlimh h_inner_eq
    exact tendsto_nhds_unique hlim0 (hlimh.congr fun ε ↦ (h_inner_eq ε).symm)

/-- On a probability space, for `1 ≤ d`, a quadratic-mean continuous stochastic process is an
intrinsic random function of order `d` (`IRF(d)`) if and only if it is a random process with
stationary increments of order `d` (`I(d)`). -/
theorem isIRF_iff_isRPSI_of_one_le {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    {d : ℕ} (hd : 1 ≤ d) (hcont : ContinuousInQM P X) :
    IsIRF P X d ↔ IsRPSI P X d :=
  ⟨IsIRF.isRPSI, isIRF_of_isRPSI_of_one_le hd hcont⟩

/-- Every quadratic-mean continuous random process with stationary increments of order `d` (`I(d)`)
on a probability space is an intrinsic random function of order `d` (`IRF(d)`). -/
theorem IsRPSI.isIRF {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ}
    (hcont : ContinuousInQM P X) (hX : IsRPSI P X d) :
    IsIRF P X d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact (isRPSI_zero_iff.mp hX).isIRF hcont 0
  · exact isIRF_of_isRPSI_of_one_le (Nat.one_le_iff_ne_zero.mpr hd0) hcont hX

/-- Full equivalence of intrinsic random functions `IRF(d)` and stationary-increment processes
`I(d)` on `ℝ`: on a probability space, for every order `d : ℕ`, a quadratic-mean continuous process
satisfies `IsIRF P X d` if and only if it satisfies `IsRPSI P X d`. -/
theorem isIRF_iff_isRPSI {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ}
    (hcont : ContinuousInQM P X) :
    IsIRF P X d ↔ IsRPSI P X d :=
  ⟨IsIRF.isRPSI, IsRPSI.isIRF hcont⟩

end MainEquivalence

/-! ### 3. Cross-step structure-function corollaries and polynomial mean structure -/

section CorollariesAndPolynomialMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any quadratic-mean continuous `I(d)` process on a probability space, the cross-step
structure function `structureFnAt P X d t h ι₁ ι₂` is independent of the base time `t` across all
step sizes `ι₁, ι₂ : ℝ`. -/
theorem IsRPSI.structureFnAt_eq_structureFn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hcont : ContinuousInQM P X) (hX : IsRPSI P X d)
    (t h ι₁ ι₂ : ℝ) :
    structureFnAt P X d t h ι₁ ι₂ = structureFn P X d h ι₁ ι₂ :=
  (hX.isIRF hcont).structureFnAt_eq_structureFn t h ι₁ ι₂

/-- Joint positive semi-definiteness of the stationary cross-step structure function
`structureFn P X d (u i - u j) (ι i) (ι j)` across arbitrary time nodes `u : I → ℝ` and step sizes
`ι : I → ℝ` for any quadratic-mean continuous `I(d)` process on a probability space. -/
theorem IsRPSI.posSemidef_structureFn {I : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hcont : ContinuousInQM P X) (hX : IsRPSI P X d)
    (u ι : I → ℝ) :
    (Matrix.of fun i j : I ↦ structureFn P X d (u i - u j) (ι i) (ι j)).PosSemidef :=
  (hX.isIRF hcont).posSemidef_structureFn u ι

/-- Every quadratic-mean continuous `I(d)` process on a probability space has a unique real
polynomial `p : ℝ[X]` of degree at most `d` representing its expectation `P[X t] = p.eval t` at all
times `t : ℝ`. -/
theorem IsRPSI.existsUnique_polynomial_mean {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hcont : ContinuousInQM P X) (hX : IsRPSI P X d) :
    ∃! p : ℝ[X], p.degree ≤ (d : WithBot ℕ) ∧ ∀ t : ℝ, P[X t] = p.eval t := by
  let m : ℝ → ℝ := fun t ↦ P[X t]
  have hm : Continuous m := continuous_mean_of_continuousInQM hcont
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := Nat.cast
  have hvs : Set.InjOn v s := Nat.cast_injective.injOn
  have hcard : (s.card : WithBot ℕ) = ((d + 1 : ℕ) : WithBot ℕ) := by simp [s]
  let p : ℝ[X] := Lagrange.interpolate s v (fun i ↦ m (v i))
  have hp_deg_lt : p.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt (fun i ↦ m (v i)) hvs
    rwa [hcard] at hlt
  have hp_deg_le : p.degree ≤ (d : WithBot ℕ) := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · rw [hp0]; simp
    · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg_lt ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp_deg_lt))
  have hp_eval : ∀ t : ℝ, m t = p.eval t := by
    intro t
    have hpoly_ε (ε : ℝ) :
        steklovIter (d + 1) ε m t =
          (Lagrange.interpolate s v (fun i ↦ steklovIter (d + 1) ε m (v i))).eval t := by
      let q : ℝ[X] :=
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (steklovTaylorCoeff (d + 1) k ε m 0 / (k.factorial : ℝ)) *
            Polynomial.X ^ k
      have hq_eval (x : ℝ) : steklovIter (d + 1) ε m x = q.eval x := by
        have hx := steklovIter_succ_mean_eq_taylor_sum hcont hX ε x 0
        rw [add_zero] at hx
        change steklovIter (d + 1) ε m x =
          ∑ k ∈ Finset.range (d + 1),
            (x ^ k / (k.factorial : ℝ)) • steklovTaylorCoeff (d + 1) k ε m 0 at hx
        rw [hx, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          smul_eq_mul]
        ring
      have hq_deg : q.degree < (s.card : WithBot ℕ) := by
        have hle : q.degree ≤ (d : WithBot ℕ) :=
          (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
            (Polynomial.degree_C_mul_X_pow_le k _).trans
              (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        rw [hcard]
        exact hle.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
      have hq_interp :
          q = Lagrange.interpolate s v (fun i ↦ steklovIter (d + 1) ε m (v i)) :=
        Lagrange.eq_interpolate_of_eval_eq _ hvs hq_deg fun i _ ↦ (hq_eval (v i)).symm
      rw [hq_eval t, hq_interp]
    have hlim_lhs := tendsto_steklovIter_at (d + 1) hm t
    have hlim_rhs :
        Filter.Tendsto
          (fun ε ↦ (Lagrange.interpolate s v (fun i ↦ steklovIter (d + 1) ε m (v i))).eval t)
          (𝓝[>] 0) (𝓝 (p.eval t)) := by
      have hexp (r : ℕ → ℝ) :
          (Lagrange.interpolate s v r).eval t =
            ∑ i ∈ s, r i * (Lagrange.basis s v i).eval t := by
        simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      dsimp only [p]
      simp_rw [hexp]
      exact tendsto_finsetSum s fun i _ ↦
        (tendsto_steklovIter_at (d + 1) hm (v i)).mul_const _
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun ε ↦ (hpoly_ε ε).symm)
  refine ⟨p, ⟨hp_deg_le, hp_eval⟩, fun q ⟨hq_le, hq_eval⟩ ↦ ?_⟩
  have hq_lt : q.degree < (s.card : WithBot ℕ) := by
    rw [hcard]
    exact hq_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  exact Lagrange.eq_interpolate_of_eval_eq _ hvs hq_lt fun i _ ↦ (hq_eval (v i)).symm

/-- For `1 ≤ d`, if an `IRF(d)` process is continuous in quadratic mean on a probability space and
every allowable pairing `processIntegral P X μ` (`μ ∈ Λ_d`) has expectation zero, then there exists
a unique polynomial `p : ℝ[X]` of degree strictly less than `d` representing `P[X t] = p.eval t` for
all `t : ℝ`. -/
theorem IsIRF.existsUnique_polynomial_mean_degree_lt_of_mean_zero_allowable {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hcont : ContinuousInQM P X) (hX : IsIRF P X d)
    (hmean : ∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ → P[processIntegral P X μ] = 0) :
    ∃! p : ℝ[X], p.degree < (d : WithBot ℕ) ∧ ∀ t : ℝ, P[X t] = p.eval t := by
  obtain ⟨p, ⟨hp_le, hp_eval⟩, hp_uniq⟩ := hX.isRPSI.existsUnique_polynomial_mean hcont
  let r : ℝ[X] := p - Polynomial.C (p.coeff d) * Polynomial.X ^ d
  have hr_lt : r.degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_le_iff_coeff_zero r ((d - 1 : ℕ) : WithBot ℕ)).mpr (fun m hm ↦ ?_)
      |>.trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt hd zero_lt_one))
    have hdm : d ≤ m := by
      have hm' : d - 1 < m := WithBot.coe_lt_coe.mp hm
      omega
    rcases eq_or_lt_of_le hdm with rfl | hgt
    · simp [r]
    · have hpm : p.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hp_le.trans_lt (WithBot.coe_lt_coe.mpr hgt))
      simp [r, hpm, hgt.ne']
  have hcoeff_d : p.coeff d = 0 := by
    have h0 := hmean (isAllowableMeasure_diffAllowableMeasure d 1 0)
    rw [integral_processIntegral_diffAllowableMeasure hX.memLp,
      ← backDiff_mean_eq hX.memLp, (funext hp_eval : (fun s : ℝ ↦ P[X s]) = p.eval)] at h0
    have hp_decomp : p.eval = fun s : ℝ ↦ p.coeff d • s ^ d + r.eval s := by
      ext s; simp [r, smul_eq_mul]
    rw [hp_decomp, backDiff_add, backDiff_smul, backDiff_pow_self, one_pow, mul_one,
      backDiff_poly_eq_zero_of_degree_lt hr_lt, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hp_eq_r : p = r := by simp [r, hcoeff_d]
  have hp_lt : p.degree < (d : WithBot ℕ) := hp_eq_r ▸ hr_lt
  exact ⟨p, ⟨hp_lt, hp_eval⟩, fun q ⟨hq_lt, hq_eval⟩ ↦ hp_uniq q ⟨hq_lt.le, hq_eval⟩⟩

end CorollariesAndPolynomialMean

/-! ### 4. Intended-domain strict second-order Gaussian witness (`d = 2`) -/

section StrictSecondOrderWitness

private def stdGaussianTriple : Measure ((ℝ × ℝ) × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure stdGaussianTriple := by
  unfold stdGaussianTriple; infer_instance

private def harmonicBaseTriple (t : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.cos t * ω.1.1 + Real.sin t * ω.1.2

private def secondOrderGaussianWitness (t : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  harmonicBaseTriple t ω + t * ω.2 + t ^ 2

private lemma map_fst_stdGaussianTriple :
    stdGaussianTriple.map Prod.fst = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  unfold stdGaussianTriple; exact Measure.fst_prod

private lemma gaussian_proj_moments {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Measurable φ)
    (hmap : stdGaussianTriple.map φ = gaussianReal 0 1) :
    (∫ ω, φ ω ∂stdGaussianTriple) = 0 ∧ cov[φ, φ; stdGaussianTriple] = 1 := by
  constructor
  · have hint : (∫ ω, φ ω ∂stdGaussianTriple) = ∫ x, x ∂stdGaussianTriple.map φ :=
      (integral_map hφ.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hint, hmap, integral_id_gaussianReal]
  · have hcov : cov[id, id; stdGaussianTriple.map φ] = cov[φ, φ; stdGaussianTriple] :=
      covariance_map measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
        hφ.aemeasurable
    rw [← hcov, hmap, covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
    norm_num

private lemma moments_coord1_triple :
    (∫ ω, ω.1.1 ∂stdGaussianTriple) = 0 ∧
      cov[fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1, fun ω ↦ ω.1.1; stdGaussianTriple] = 1 := by
  refine gaussian_proj_moments (measurable_fst.comp measurable_fst) ?_
  change stdGaussianTriple.map (Prod.fst ∘ Prod.fst) = gaussianReal 0 1
  rw [← Measure.map_map measurable_fst measurable_fst, map_fst_stdGaussianTriple]
  exact Measure.fst_prod

private lemma moments_coord2_triple :
    (∫ ω, ω.1.2 ∂stdGaussianTriple) = 0 ∧
      cov[fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2, fun ω ↦ ω.1.2; stdGaussianTriple] = 1 := by
  refine gaussian_proj_moments (measurable_snd.comp measurable_fst) ?_
  change stdGaussianTriple.map (Prod.snd ∘ Prod.fst) = gaussianReal 0 1
  rw [← Measure.map_map measurable_snd measurable_fst, map_fst_stdGaussianTriple]
  exact Measure.snd_prod

private lemma integral_coord3_triple : (∫ ω, ω.2 ∂stdGaussianTriple) = 0 :=
  (gaussian_proj_moments measurable_snd (by unfold stdGaussianTriple; exact Measure.snd_prod)).1

private lemma cov_coord1_coord2_triple :
    cov[fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1, fun ω ↦ ω.1.2; stdGaussianTriple] = 0 := by
  have hcov : cov[Prod.fst, Prod.snd; stdGaussianTriple.map Prod.fst] =
      cov[fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1, fun ω ↦ ω.1.2; stdGaussianTriple] :=
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      measurable_fst.aemeasurable
  rw [← hcov, map_fst_stdGaussianTriple]
  exact covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)

private lemma memLp_coord1_triple : MemLp (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) 2 stdGaussianTriple :=
  ((memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)).comp_fst (gaussianReal 0 1)

private lemma memLp_coord2_triple : MemLp (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) 2 stdGaussianTriple :=
  ((memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)).comp_fst (gaussianReal 0 1)

private lemma memLp_coord3_triple : MemLp (fun ω : (ℝ × ℝ) × ℝ ↦ ω.2) 2 stdGaussianTriple :=
  (memLp_id_gaussianReal 2).comp_snd ((gaussianReal 0 1).prod (gaussianReal 0 1))

private lemma memLp_harmonicBaseTriple (t : ℝ) :
    MemLp (harmonicBaseTriple t) 2 stdGaussianTriple :=
  (memLp_coord1_triple.const_mul (Real.cos t)).add (memLp_coord2_triple.const_mul (Real.sin t))

private lemma memLp_secondOrderGaussianWitness (t : ℝ) :
    MemLp (secondOrderGaussianWitness t) 2 stdGaussianTriple :=
  ((memLp_harmonicBaseTriple t).add (memLp_coord3_triple.const_mul t)).add (memLp_const (t ^ 2))

private lemma continuousInQM_harmonicBaseTriple :
    ContinuousInQM stdGaussianTriple harmonicBaseTriple := by
  refine ⟨memLp_harmonicBaseTriple, ?_⟩
  let e₁ : Lp ℝ 2 stdGaussianTriple := memLp_coord1_triple.toLp (fun ω ↦ ω.1.1)
  let e₂ : Lp ℝ 2 stdGaussianTriple := memLp_coord2_triple.toLp (fun ω ↦ ω.1.2)
  have heq : processToL2 stdGaussianTriple harmonicBaseTriple =
      fun t : ℝ ↦ Real.cos t • e₁ + Real.sin t • e₂ := by
    ext1 t; rw [Lp.ext_iff]
    filter_upwards [coeFn_processToL2 (memLp_harmonicBaseTriple t),
      Lp.coeFn_add (Real.cos t • e₁) (Real.sin t • e₂),
      Lp.coeFn_smul (Real.cos t) e₁, Lp.coeFn_smul (Real.sin t) e₂,
      memLp_coord1_triple.coeFn_toLp, memLp_coord2_triple.coeFn_toLp]
      with ω hY ha hs1 hs2 hf1 hf2
    rw [hY, ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hf1, hf2]; rfl
  rw [heq]; fun_prop

private lemma continuousInQM_secondOrderGaussianWitness :
    ContinuousInQM stdGaussianTriple secondOrderGaussianWitness := by
  refine ⟨memLp_secondOrderGaussianWitness, ?_⟩
  let e₃ : Lp ℝ 2 stdGaussianTriple := memLp_coord3_triple.toLp (fun ω ↦ ω.2)
  let c₁ : Lp ℝ 2 stdGaussianTriple := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have heq : processToL2 stdGaussianTriple secondOrderGaussianWitness =
      fun t : ℝ ↦
        processToL2 stdGaussianTriple harmonicBaseTriple t + t • e₃ + (t ^ 2) • c₁ := by
    ext1 t; rw [Lp.ext_iff]
    filter_upwards [coeFn_processToL2 (memLp_secondOrderGaussianWitness t),
      Lp.coeFn_add (processToL2 stdGaussianTriple harmonicBaseTriple t + t • e₃) ((t ^ 2) • c₁),
      Lp.coeFn_add (processToL2 stdGaussianTriple harmonicBaseTriple t) (t • e₃),
      coeFn_processToL2 (memLp_harmonicBaseTriple t),
      Lp.coeFn_smul t e₃, Lp.coeFn_smul (t ^ 2) c₁,
      memLp_coord3_triple.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp]
      with ω hX ha2 ha1 hY hs3 hsc hf3 hfc
    rw [hX, ha2, Pi.add_apply, ha1, Pi.add_apply, hY, hs3, hsc,
      Pi.smul_apply, Pi.smul_apply, hf3, hfc]
    simp [secondOrderGaussianWitness]
  rw [heq]
  have := continuousInQM_harmonicBaseTriple.2
  fun_prop

private lemma integral_harmonicBaseTriple (t : ℝ) :
    stdGaussianTriple[harmonicBaseTriple t] = 0 := by
  unfold harmonicBaseTriple
  rw [integral_add
      ((memLp_coord1_triple.const_mul (Real.cos t)).integrable one_le_two)
      ((memLp_coord2_triple.const_mul (Real.sin t)).integrable one_le_two),
    integral_const_mul, integral_const_mul, moments_coord1_triple.1, moments_coord2_triple.1]
  ring

private lemma cov_harmonicBaseTriple (t s : ℝ) :
    cov[harmonicBaseTriple t, harmonicBaseTriple s; stdGaussianTriple] = Real.cos (t - s) := by
  have hf₁ := memLp_coord1_triple
  have hf₂ := memLp_coord2_triple
  change cov[(Real.cos t • fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) +
      (Real.sin t • fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2),
    (Real.cos s • fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) +
      (Real.sin s • fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2); stdGaussianTriple] = Real.cos (t - s)
  rw [covariance_add_left (hf₁.const_smul _) (hf₂.const_smul _)
      ((hf₁.const_smul _).add (hf₂.const_smul _)),
    covariance_add_right (hf₁.const_smul _) (hf₁.const_smul _) (hf₂.const_smul _),
    covariance_add_right (hf₂.const_smul _) (hf₁.const_smul _) (hf₂.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right,
    moments_coord1_triple.2, moments_coord2_triple.2, cov_coord1_coord2_triple]
  rw [covariance_comm (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) (fun ω ↦ ω.1.1),
    cov_coord1_coord2_triple, Real.cos_sub]
  ring

private lemma isWeaklyStationary_harmonicBaseTriple :
    IsWeaklyStationary stdGaussianTriple harmonicBaseTriple where
  memLp := memLp_harmonicBaseTriple
  mean_shift t h := by simp [integral_harmonicBaseTriple]
  cov_shift t s h := by simp only [cov_harmonicBaseTriple]; congr 1; ring

private lemma backDiff_two_secondOrderGaussianWitness (ι t : ℝ) :
    backDiff 2 ι secondOrderGaussianWitness t =
      fun ω ↦ backDiff 2 ι harmonicBaseTriple t ω + 2 * ι ^ 2 := by
  ext ω
  rw [backDiff_pi_apply, backDiff_pi_apply]
  have hfn :
      (fun s : ℝ ↦ secondOrderGaussianWitness s ω) =
        fun s : ℝ ↦ (harmonicBaseTriple s ω + ω.2 • s ^ 1) + s ^ 2 := by
    ext s; simp [secondOrderGaussianWitness, smul_eq_mul, mul_comm]
  rw [hfn, backDiff_add, backDiff_add, backDiff_smul,
    backDiff_pow_eq_zero_of_lt (by norm_num : 1 < 2), smul_zero, add_zero, backDiff_pow_self]
  norm_num

private lemma isRPSI_two_secondOrderGaussianWitness :
    IsRPSI stdGaussianTriple secondOrderGaussianWitness 2 where
  memLp := memLp_secondOrderGaussianWitness
  stationary_backDiff ι := by
    have hstatY :=
      ((isRPSI_zero_iff.mpr isWeaklyStationary_harmonicBaseTriple).succ.succ).stationary_backDiff ι
    refine ⟨memLp_backDiff memLp_secondOrderGaussianWitness 2 ι, fun t h ↦ ?_, fun t s h ↦ ?_⟩
    · rw [backDiff_two_secondOrderGaussianWitness, backDiff_two_secondOrderGaussianWitness,
        integral_add ((hstatY.memLp t).integrable one_le_two) (integrable_const _),
        integral_add ((hstatY.memLp (t + h)).integrable one_le_two) (integrable_const _),
        hstatY.mean_shift t h]
    · rw [backDiff_two_secondOrderGaussianWitness, backDiff_two_secondOrderGaussianWitness,
        backDiff_two_secondOrderGaussianWitness, backDiff_two_secondOrderGaussianWitness,
        covariance_add_const_left ((hstatY.memLp t).integrable one_le_two),
        covariance_add_const_right ((hstatY.memLp s).integrable one_le_two),
        covariance_add_const_left ((hstatY.memLp (t + h)).integrable one_le_two),
        covariance_add_const_right ((hstatY.memLp (s + h)).integrable one_le_two),
        hstatY.cov_shift t s h]

private lemma integral_secondOrderGaussianWitness (t : ℝ) :
    stdGaussianTriple[secondOrderGaussianWitness t] = t ^ 2 := by
  have hi12 : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ harmonicBaseTriple t ω + t * ω.2)
      stdGaussianTriple :=
    ((memLp_harmonicBaseTriple t).integrable one_le_two).add
      ((memLp_coord3_triple.const_mul t).integrable one_le_two)
  change (∫ ω, (harmonicBaseTriple t ω + t * ω.2) + t ^ 2 ∂stdGaussianTriple) = t ^ 2
  rw [integral_add hi12 (integrable_const (t ^ 2)),
    integral_add ((memLp_harmonicBaseTriple t).integrable one_le_two)
      ((memLp_coord3_triple.const_mul t).integrable one_le_two),
    integral_harmonicBaseTriple, integral_const_mul, integral_coord3_triple,
    integral_const, probReal_univ, one_smul]
  ring

private lemma not_isRPSI_one_secondOrderGaussianWitness :
    ¬IsRPSI stdGaussianTriple secondOrderGaussianWitness 1 := by
  intro h1
  have hshift := (h1.stationary_backDiff 1).mean_shift 0 1
  have hmean (u : ℝ) :
      stdGaussianTriple[backDiff 1 1 secondOrderGaussianWitness u] = u ^ 2 - (u - 1) ^ 2 := by
    rw [backDiff_one]
    simp_rw [Pi.sub_apply]
    rw [integral_sub ((memLp_secondOrderGaussianWitness u).integrable one_le_two)
        ((memLp_secondOrderGaussianWitness (u - 1)).integrable one_le_two),
      integral_secondOrderGaussianWitness, integral_secondOrderGaussianWitness]
  rw [zero_add, hmean 0, hmean 1] at hshift
  norm_num at hshift

private lemma pos_var_backDiff_two_secondOrderGaussianWitness :
    0 < Var[backDiff 2 1 secondOrderGaussianWitness 0; stdGaussianTriple] := by
  have hmY := memLp_backDiff memLp_harmonicBaseTriple 2 1 0
  rw [backDiff_two_secondOrderGaussianWitness,
    variance_add_const hmY.aestronglyMeasurable, ← covariance_self hmY.aemeasurable]
  have hicf : IsIntrinsicCovarianceFn stdGaussianTriple harmonicBaseTriple 2 Real.cos := by
    refine IsIntrinsicCovarianceFn.of_continuous Real.continuous_cos fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
    rw [covariance_processIntegral memLp_harmonicBaseTriple
      (continuousInQM_harmonicBaseTriple.integrable_of_isAllowableMeasure hμ₁)
      (continuousInQM_harmonicBaseTriple.integrable_of_isAllowableMeasure hμ₂)]
    simp_rw [cov_harmonicBaseTriple]
  rw [hicf.cov_backDiff_eq memLp_harmonicBaseTriple, icfBackDiffSum_def]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num
  have hc2 : Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by simpa using Real.cos_two_mul 1
  have hcos_ne : Real.cos 1 ≠ 1 := by
    rw [ne_eq, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi])]
    exact one_ne_zero
  have hsq : 0 < (1 - Real.cos 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne.symm)
  have hid : 6 - 8 * Real.cos 1 + 2 * Real.cos 2 = 4 * (1 - Real.cos 1) ^ 2 := by
    rw [hc2]; ring
  linarith

/-- Intended-domain joint non-vacuity witness at strict order `d = 2`: there exists a probability
space `(Ω, P)` and a quadratic-mean continuous Gaussian process `X : ℝ → Ω → ℝ` (combining a
stationary harmonic component, a random linear drift, and a deterministic quadratic drift) that
simultaneously satisfies `IsRPSI P X 2` and `IsIRF P X 2`, fails both `IsRPSI P X 1` and
`IsIRF P X 1`, and has strictly positive second-increment variance
`0 < Var[backDiff 2 1 X 0; P]`. -/
theorem exists_continuousInQM_isIRF_two_not_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ),
      ContinuousInQM P X ∧
      IsRPSI P X 2 ∧
      IsIRF P X 2 ∧
      ¬IsRPSI P X 1 ∧
      ¬IsIRF P X 1 ∧
      0 < Var[backDiff 2 1 X 0; P] :=
  ⟨(ℝ × ℝ) × ℝ, inferInstance, stdGaussianTriple, inferInstance,
    secondOrderGaussianWitness,
    continuousInQM_secondOrderGaussianWitness,
    isRPSI_two_secondOrderGaussianWitness,
    isRPSI_two_secondOrderGaussianWitness.isIRF continuousInQM_secondOrderGaussianWitness,
    not_isRPSI_one_secondOrderGaussianWitness,
    fun hirf1 ↦ not_isRPSI_one_secondOrderGaussianWitness hirf1.isRPSI,
    pos_var_backDiff_two_secondOrderGaussianWitness⟩

end StrictSecondOrderWitness

end Papers.arxiv_2501_15680

end
