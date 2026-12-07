module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2502_04208.StudentTTestMLR
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Azuma

/-!
# Counterexample to Sub-Gaussian Extension: Rademacher Failure of the Sequential `t`-Test

This module formalizes Section 5 ("No Free For All") of Grünwald and Koolen (`arXiv:2502.04208v2`)
under standard Lean axioms:

1. **Rademacher i.i.d. process and conditional sub-Gaussianity**: `rademacherSeqMeasure` on
   `ℕ → ℝ`, coordinate projections `rademacherCoord`, zero mean,
   `HasSubgaussianMGF (rademacherCoord i) 1`, and `HasCondSubgaussianMGF` with respect to
   `prefixFiltration`.
2. **Spherical likelihood ratio `tTestLikRatio` and noncentral-`t` density-ratio bridge**:
   `scaleInvPsi` and `tTestLikRatio`, proving
   `noncentralTPsi (m : ℝ) (scaleInvTStat m u) = scaleInvPsi (m + 1) u` and density-ratio
   equivalence `tTestLikRatio (m + 1) δ u =`
   `noncentralTPDFReal m (√(m + 1) * δ) (scaleInvTStat m u) /`
   `noncentralTPDFReal m 0 (scaleInvTStat m u)` off the constant diagonal (`sampleSumSqDev u > 0`),
   plus continuity to the `t → ±∞` limits at `u = ±1`.
3. **Exact Rademacher moments of the sample average**: `rademacherMean`, proving `E[ψ_n] = 0`,
   `E[ψ_n ^ 2] = 1 / n`, `E[ψ_n ^ 3] = 0`, and `E[ψ_n ^ 4] = (3n - 2) / n ^ 3`.
4. **Fourth-order Taylor asymptotic and strict e-variable failure**: for every `n ≥ 2`,
   `δ ↦ E[M_n^δ] - (1 + ((n - 1) / 6) * δ ^ 4)` is `O(δ ^ 6)` as `δ → 0`, yielding `δ₀ > 0`
   such that `1 < E[M_n^δ]` for all `δ ∈ (0, δ₀)`, hence `M_n^δ` is neither an e-variable, an
   e-process, nor a test supermartingale under i.i.d. Rademacher observations.

## Main declarations

* `Papers.«arxiv-2502.04208».rademacherSeqMeasure`, `Papers.«arxiv-2502.04208».rademacherCoord`,
  `Papers.«arxiv-2502.04208».hasSubgaussianMGF_rademacherCoord`,
  `Papers.«arxiv-2502.04208».hasCondSubgaussianMGF_rademacherCoord`.
* `Papers.«arxiv-2502.04208».scaleInvPsi`, `Papers.«arxiv-2502.04208».tTestLikRatio`,
  `Papers.«arxiv-2502.04208».noncentralTPsi_scaleInvTStat_eq_scaleInvPsi`,
  `Papers.«arxiv-2502.04208».tTestLikRatio_eq_noncentralTPDFReal_div`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPDFReal_div_atTop_eq_tTestLikRatio`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPDFReal_div_atBot_eq_tTestLikRatio`.
* `Papers.«arxiv-2502.04208».rademacherMean`, `Papers.«arxiv-2502.04208».integral_rademacherMean`,
  `Papers.«arxiv-2502.04208».integral_rademacherMean_sq`,
  `Papers.«arxiv-2502.04208».integral_rademacherMean_pow_three`,
  `Papers.«arxiv-2502.04208».integral_rademacherMean_pow_four`.
* `Papers.«arxiv-2502.04208».integral_tTestLikRatio_rademacher_sub_taylor_isBigO`,
  `Papers.«arxiv-2502.04208».exists_pos_lt_integral_tTestLikRatio_rademacher`,
  `Papers.«arxiv-2502.04208».not_isEVariable_tTestLikRatio_rademacher`,
  `Papers.«arxiv-2502.04208».not_isEProcess_tTestLikRatioProcess_rademacher`,
  `Papers.«arxiv-2502.04208».not_isTestSupermartingale_tTestLikRatioProcess_rademacher`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Section 5):
* Rademacher i.i.d. zero-mean conditional sub-Gaussian model: `rademacherSeqMeasure`,
  `hasSubgaussianMGF_rademacherCoord`, `hasCondSubgaussianMGF_rademacherCoord`.
* Likelihood ratio `M_n^δ`: `scaleInvPsi`, `tTestLikRatio`,
  `noncentralTPsi_scaleInvTStat_eq_scaleInvPsi`, `tTestLikRatio_eq_noncentralTPDFReal_div`,
  `tTestLikRatioProcess`.
* Expansion `E[M_n^δ] = 1 + ((n - 1) / 6) δ ^ 4 + O(δ ^ 6)` and failure:
  `integral_tTestLikRatio_rademacher_sub_taylor_isBigO`,
  `exists_pos_lt_integral_tTestLikRatio_rademacher`, `not_isEVariable_tTestLikRatio_rademacher`,
  `not_isEProcess_tTestLikRatioProcess_rademacher`,
  `not_isTestSupermartingale_tTestLikRatioProcess_rademacher`.

## Formalization notes

In Section 5 of `arXiv:2502.04208v2`, the `t`-test likelihood ratio `M_n^δ` from Equation
(`\label{eq:t-test}`), `f_{T(n-1, √n δ)}(t_n(U^n)) / f_{T(n-1, 0)}(t_n(U^n))`, is evaluated under
discrete i.i.d. Rademacher `±1` data `Y_i`. On the constant event `Y_0 = ... = Y_{n-1}` (either
all `+1` or all `-1`, probability `2 ^ (1 - n) > 0`), the sample standard deviation denominator
vanishes and `t_n(U^n)` hits `±∞`. Consequently, the well-defined ratio `M_n^δ` across all `±1`
outcomes is the continuous spherical/Bhowmik–King radial-moment ratio `tTestLikRatio`, agreeing
with `noncentralTPDFReal / noncentralTPDFReal` off the constant diagonal (`sampleSumSqDev u > 0`)
and with `lim_{t → ±∞}` on `u = ±1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Asymptotics ENNReal NNReal BigOperators MeasureTheory Nat ProbabilityTheory Topology

namespace Papers.arxiv_2502_04208

/-! ### Section 5.1: Rademacher I.I.D. Process and Conditional Sub-Gaussianity -/

section RademacherProcess

/-- Infinite product law of i.i.d. Rademacher (`±1`) random variables on `ℕ → ℝ`. -/
def rademacherSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure

/-- Definitional unfolding of `rademacherSeqMeasure`. -/
theorem rademacherSeqMeasure_def :
    rademacherSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure := by rfl

instance instIsProbabilityMeasureRademacherSeqMeasure :
    IsProbabilityMeasure rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]; infer_instance

/-- Coordinate projection `Y_i(ω) = ω i` on `ℕ → ℝ`. -/
def rademacherCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Unapplied definitional equality for `rademacherCoord`. -/
theorem rademacherCoord_def (i : ℕ) : rademacherCoord i = fun ω : ℕ → ℝ ↦ ω i := by rfl

/-- Pointwise evaluation of `rademacherCoord`. -/
@[simp, grind =]
theorem rademacherCoord_apply (i : ℕ) (ω : ℕ → ℝ) : rademacherCoord i ω = ω i := by rfl

/-- Measurability of `rademacherCoord i`. -/
@[fun_prop]
theorem measurable_rademacherCoord (i : ℕ) : Measurable (rademacherCoord i) := by
  rw [rademacherCoord_def]; exact measurable_pi_apply i

/-- Mutual independence of `rademacherCoord` under `rademacherSeqMeasure`. -/
theorem iIndepFun_rademacherCoord : iIndepFun rademacherCoord rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure)

/-- Each coordinate `rademacherCoord i` has law `rademacherMeasure` under `rademacherSeqMeasure`. -/
theorem hasLaw_rademacherCoord (i : ℕ) :
    HasLaw (rademacherCoord i) rademacherMeasure rademacherSeqMeasure := by
  refine HasLaw.mk (measurable_rademacherCoord i).aemeasurable ?_
  rw [rademacherSeqMeasure_def, rademacherCoord_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) i

/-- Almost surely under `rademacherSeqMeasure`, `rademacherCoord i ω ∈ {-1, 1}`. -/
theorem ae_eq_one_or_neg_one_rademacherCoord (i : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, rademacherCoord i ω = 1 ∨ rademacherCoord i ω = -1 :=
  ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hasLaw_rademacherCoord i).map_eq

/-- Almost surely under `rademacherSeqMeasure`, `|rademacherCoord i ω| = 1`. -/
theorem ae_abs_rademacherCoord_eq_one (i : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, |rademacherCoord i ω| = 1 := by
  filter_upwards [ae_eq_one_or_neg_one_rademacherCoord i] with ω hω
  simp only [rademacherCoord_apply] at hω ⊢
  rcases hω with h | h <;> simp [h]

/-- Almost surely under `rademacherSeqMeasure`, `rademacherCoord i ω ^ 2 = 1`. -/
theorem ae_sq_rademacherCoord_eq_one (i : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, rademacherCoord i ω ^ 2 = 1 := by
  filter_upwards [ae_eq_one_or_neg_one_rademacherCoord i] with ω hω
  simp only [rademacherCoord_apply] at hω ⊢
  rcases hω with h | h <;> simp [h]

/-- Almost surely under `rademacherSeqMeasure`, `rademacherCoord i ω ∈ [-1, 1]`. -/
theorem ae_mem_Icc_rademacherCoord (i : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, rademacherCoord i ω ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_eq_one_or_neg_one_rademacherCoord i] with ω hω
  simp only [rademacherCoord_apply] at hω ⊢
  rcases hω with h | h <;> simp [h]

/-- Almost surely under `rademacherSeqMeasure`, `scaleInvariantObs ω i = rademacherCoord i ω`. -/
theorem ae_scaleInvariantObs_eq_rademacherCoord (i : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, scaleInvariantObs ω i = rademacherCoord i ω := by
  filter_upwards [ae_abs_rademacherCoord_eq_one 0] with ω h0
  simp only [rademacherCoord_apply] at h0 ⊢
  rw [scaleInvariantObs_apply, h0, div_one]

/-- Almost surely under `rademacherSeqMeasure`, all coordinates `i < n` lie in `{-1, 1}`. -/
theorem ae_forall_fin_rademacherCoord (n : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure,
      ∀ i : Fin n, rademacherCoord i.val ω = 1 ∨ rademacherCoord i.val ω = -1 := by
  simpa using (ae_all_iff).2 fun i : Fin n ↦ ae_eq_one_or_neg_one_rademacherCoord i.val

/-- Each Rademacher coordinate has mean zero under `rademacherSeqMeasure`. -/
theorem integral_rademacherCoord (i : ℕ) :
    ∫ ω, rademacherCoord i ω ∂rademacherSeqMeasure = 0 := by
  rw [(hasLaw_rademacherCoord i).integral_eq]; exact integral_id_rademacherMeasure

/-- Natural-power moments of each Rademacher coordinate under `rademacherSeqMeasure`. -/
theorem integral_pow_rademacherCoord (i k : ℕ) :
    ∫ ω, rademacherCoord i ω ^ k ∂rademacherSeqMeasure = if Even k then 1 else 0 := by
  have heq : (fun ω ↦ rademacherCoord i ω ^ k) = (fun x : ℝ ↦ x ^ k) ∘ rademacherCoord i := rfl
  rw [heq, (hasLaw_rademacherCoord i).integral_comp (by fun_prop)]
  exact integral_pow_rademacherMeasure k

/-- Sign-flip symmetry: `rademacherSeqMeasure` is invariant under coordinatewise negation. -/
theorem rademacherSeqMeasure_map_neg :
    rademacherSeqMeasure.map (fun (ω : ℕ → ℝ) i ↦ -ω i) = rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]
  have hpi := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ rademacherMeasure)
    (f := fun (_ : ℕ) (x : ℝ) ↦ -x) (fun _ ↦ measurable_neg)
  simpa only [rademacherMeasure_map_neg] using hpi

/-- Each Rademacher coordinate is `1`-sub-Gaussian unconditionally under `rademacherSeqMeasure`. -/
theorem hasSubgaussianMGF_rademacherCoord (i : ℕ) :
    HasSubgaussianMGF (rademacherCoord i) 1 rademacherSeqMeasure := by
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_rademacherCoord i).aemeasurable (ae_mem_Icc_rademacherCoord i)
    (integral_rademacherCoord i)
  have hc : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.coe_injective; norm_num
  rwa [hc] at hsub

/-- Conditional mean zero of `rademacherCoord j` given `prefixFiltration ... i` for `i ≤ j`. -/
theorem condExp_rademacherCoord_prefixFiltration_ae_eq_zero {i j : ℕ} (hij : i ≤ j) :
    rademacherSeqMeasure[rademacherCoord j |
      prefixFiltration rademacherCoord measurable_rademacherCoord i] =ᵐ[
        rademacherSeqMeasure] 0 := by
  let ℱ := prefixFiltration rademacherCoord measurable_rademacherCoord
  have hdisj : Disjoint ({j} : Set ℕ) (Iio i) := Set.disjoint_singleton_left.2 (not_lt.2 hij)
  have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint
    iIndepFun_rademacherCoord measurable_rademacherCoord hdisj
  have hm₁ : MeasurableSpace.comap (rademacherCoord j) inferInstance ≤
      TauCeti.Probability.blockSigma rademacherCoord ({j} : Set ℕ) :=
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := rademacherCoord) (S := {j}) (i := j) (Set.mem_singleton j)).comap_le
  have hm₂ : ℱ i ≤ TauCeti.Probability.blockSigma rademacherCoord (Iio i) := by
    dsimp only [ℱ]; rw [prefixFiltration_apply]
    exact (@Measurable.of_eval (ℕ → ℝ) (Fin i) (fun _ ↦ ℝ)
      (TauCeti.Probability.blockSigma rademacherCoord (Iio i)) _
      (prefixObs rademacherCoord i) fun k ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := rademacherCoord) (S := Iio i) (i := k.val) k.isLt).comap_le
  have hind := indep_of_indep_of_le hind_block hm₁ hm₂
  have hce := condExp_indep_eq (measurable_rademacherCoord j).comap_le (ℱ.le i)
    (Measurable.of_comap_le le_rfl).stronglyMeasurable hind
  exact hce.trans (Eventually.of_forall fun _ ↦ integral_rademacherCoord j)

/-- `rademacherCoord j` is conditionally `1`-sub-Gaussian given `prefixFiltration ... i`
(`i ≤ j`). -/
theorem hasCondSubgaussianMGF_rademacherCoord_of_le {i j : ℕ} (hij : i ≤ j) :
    HasCondSubgaussianMGF (prefixFiltration rademacherCoord measurable_rademacherCoord i)
      ((prefixFiltration rademacherCoord measurable_rademacherCoord).le i)
      (rademacherCoord j) 1 rademacherSeqMeasure := by
  have hsub := TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
    ((prefixFiltration rademacherCoord measurable_rademacherCoord).le i)
    (measurable_rademacherCoord j) (ae_mem_Icc_rademacherCoord j)
    (condExp_rademacherCoord_prefixFiltration_ae_eq_zero hij)
  have hc : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.coe_injective; norm_num
  rwa [hc] at hsub

/-- `rademacherCoord i` is conditionally `1`-sub-Gaussian wrt its strict past
`prefixFiltration rademacherCoord measurable_rademacherCoord i`. -/
theorem hasCondSubgaussianMGF_rademacherCoord (i : ℕ) :
    HasCondSubgaussianMGF (prefixFiltration rademacherCoord measurable_rademacherCoord i)
      ((prefixFiltration rademacherCoord measurable_rademacherCoord).le i)
      (rademacherCoord i) 1 rademacherSeqMeasure :=
  hasCondSubgaussianMGF_rademacherCoord_of_le le_rfl

end RademacherProcess

/-! ### Section 5.2: Spherical Angle, `t`-Statistic Bridge, and Continuous Likelihood Ratio -/

section SphericalLikelihoodRatio

/-- Normalized sum-of-squares angle `ψ_n(u) = (∑ i, u i) / √(n * ∑ i, u i ^ 2)`. -/
def scaleInvPsi (n : ℕ) (u : Fin n → ℝ) : ℝ :=
  (∑ i, u i) / √((n : ℝ) * ∑ i, u i ^ 2)

/-- Unapplied definitional equality for `scaleInvPsi`. -/
theorem scaleInvPsi_def (n : ℕ) :
    scaleInvPsi n = fun u : Fin n → ℝ ↦ (∑ i, u i) / √((n : ℝ) * ∑ i, u i ^ 2) := by rfl

/-- Pointwise evaluation of `scaleInvPsi`. -/
@[simp, grind =]
theorem scaleInvPsi_apply (n : ℕ) (u : Fin n → ℝ) :
    scaleInvPsi n u = (∑ i, u i) / √((n : ℝ) * ∑ i, u i ^ 2) := by rfl

/-- Measurability of `scaleInvPsi n`. -/
@[fun_prop]
theorem measurable_scaleInvPsi (n : ℕ) : Measurable (scaleInvPsi n) := by
  rw [scaleInvPsi_def]; fun_prop

/-- Cauchy–Schwarz bound: `|scaleInvPsi n u| ≤ 1` for all `n : ℕ` and `u : Fin n → ℝ`. -/
theorem abs_scaleInvPsi_le_one (n : ℕ) (u : Fin n → ℝ) : |scaleInvPsi n u| ≤ 1 := by
  rw [scaleInvPsi_apply, abs_div]
  rcases le_or_gt ((n : ℝ) * ∑ i, u i ^ 2) 0 with h0 | hpos
  · have hnn : 0 ≤ (n : ℝ) * ∑ i, u i ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp [le_antisymm h0 hnn]
  · have hsqrt : 0 < √((n : ℝ) * ∑ i, u i ^ 2) := Real.sqrt_pos.2 hpos
    rw [abs_of_pos hsqrt, div_le_one hsqrt, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := u))

/-- Negating the input vector negates `scaleInvPsi`. -/
theorem scaleInvPsi_neg (n : ℕ) (u : Fin n → ℝ) :
    scaleInvPsi n (fun i ↦ -u i) = -scaleInvPsi n u := by
  simp [scaleInvPsi_apply, Finset.sum_neg_distrib, neg_div]

/-- Positive scale invariance of `scaleInvPsi`. -/
theorem scaleInvPsi_const_mul (n : ℕ) {c : ℝ} (hc : 0 < c) (u : Fin n → ℝ) :
    scaleInvPsi n (fun i ↦ c * u i) = scaleInvPsi n u := by
  simp only [scaleInvPsi_apply, mul_pow, ← Finset.mul_sum]
  rw [show (n : ℝ) * (c ^ 2 * ∑ i, u i ^ 2) = c ^ 2 * ((n : ℝ) * ∑ i, u i ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- On any positive constant vector, `scaleInvPsi n` equals `1`. -/
theorem scaleInvPsi_const_pos {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    scaleInvPsi n (fun _ : Fin n ↦ c) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [scaleInvPsi_apply, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul,
    show (n : ℝ) * ((n : ℝ) * c ^ 2) = ((n : ℝ) * c) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hn_pos hc).le, div_self (mul_pos hn_pos hc).ne']

/-- On any negative constant vector, `scaleInvPsi n` equals `-1`. -/
theorem scaleInvPsi_const_neg {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c < 0) :
    scaleInvPsi n (fun _ : Fin n ↦ c) = -1 := by
  rw [show (fun _ : Fin n ↦ c) = fun _ ↦ -(-c) from by ext; ring,
    scaleInvPsi_neg n (fun _ ↦ -c), scaleInvPsi_const_pos hn (neg_pos.2 hc)]

/-- For any `±1` vector `u : Fin n → ℝ` (`0 < n`), `scaleInvPsi n u = (1 / n) * ∑ i, u i`. -/
theorem scaleInvPsi_rademacher {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ}
    (hu : ∀ i, u i = 1 ∨ u i = -1) :
    scaleInvPsi n u = (1 / (n : ℝ)) * ∑ i, u i := by
  have hsq : ∑ i : Fin n, u i ^ 2 = (n : ℝ) := by
    calc ∑ i : Fin n, u i ^ 2 = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by rcases hu i with h | h <;> simp [h]
      _ = (n : ℝ) := by simp
  rw [scaleInvPsi_apply, hsq, ← sq, Real.sqrt_sq (Nat.cast_pos.2 hn).le, div_eq_inv_mul, one_div]

/-- **Angle bridge identity**: for `1 ≤ m` (sample size `m + 1 ≥ 2`) and `sampleSumSqDev u > 0`,
`noncentralTPsi (m : ℝ) (scaleInvTStat m u) = scaleInvPsi (m + 1) u`. -/
theorem noncentralTPsi_scaleInvTStat_eq_scaleInvPsi {m : ℕ} (hm : 1 ≤ m)
    {u : Fin (m + 1) → ℝ} (hSS : 0 < sampleSumSqDev u) :
    noncentralTPsi (m : ℝ) (scaleInvTStat m u) = scaleInvPsi (m + 1) u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hS2_eq : ∑ i, u i ^ 2 = sampleSumSqDev u + (1 / ((m : ℝ) + 1)) * (∑ i, u i) ^ 2 := by
    linarith [sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev m u]
  have hS2_pos : 0 < ∑ i, u i ^ 2 := by rw [hS2_eq]; positivity
  have hden_pos : 0 < (1 / (m : ℝ)) * sampleSumSqDev u := by positivity
  have ht_sq : scaleInvTStat m u ^ 2 =
      ((1 / ((m : ℝ) + 1)) * (∑ i, u i) ^ 2) / ((1 / (m : ℝ)) * sampleSumSqDev u) := by
    rw [scaleInvTStat_apply, sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev, div_pow, mul_pow,
      one_div_pow, Real.sq_sqrt hm1_pos.le, Real.sq_sqrt hden_pos.le]
  have hm_add_t2 : (m : ℝ) + scaleInvTStat m u ^ 2 =
      ((m : ℝ) * ∑ i, u i ^ 2) / sampleSumSqDev u := by
    rw [ht_sq, hS2_eq]; field_simp [hm_pos.ne', hm1_pos.ne', hSS.ne']
  have hsqrt_prod :
      √((1 / (m : ℝ)) * sampleSumSqDev u) * √(((m : ℝ) * ∑ i, u i ^ 2) / sampleSumSqDev u) =
        √(∑ i, u i ^ 2) := by
    rw [← Real.sqrt_mul hden_pos.le]; congr 1; field_simp [hm_pos.ne', hSS.ne']
  rw [noncentralTPsi_def, hm_add_t2, scaleInvTStat_apply,
    sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev, div_div, hsqrt_prod, scaleInvPsi_apply,
    Nat.cast_add, Nat.cast_one, Real.sqrt_mul hm1_pos.le, one_div_mul_eq_div, div_div,
    mul_comm (√((m : ℝ) + 1))]

/-- Continuous spherical/radial-moment likelihood ratio `M_n^δ(u)` for the scale-invariant
one-sided `t`-test against `δ₀ = 0`:
`M_n^δ(u) = exp(-n δ ^ 2 / 2) * M_{n-1}(√n δ ψ_n(u)) / M_{n-1}(0)`. -/
def tTestLikRatio (n : ℕ) (δ : ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * δ ^ 2 / 2) *
    (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ * scaleInvPsi n u) /
      noncentralTRadialMoment ((n : ℝ) - 1) 0)

/-- Unapplied definitional equality for `tTestLikRatio n δ`. -/
theorem tTestLikRatio_def (n : ℕ) (δ : ℝ) :
    tTestLikRatio n δ = fun u : Fin n → ℝ ↦
      Real.exp (-(n : ℝ) * δ ^ 2 / 2) *
        (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ * scaleInvPsi n u) /
          noncentralTRadialMoment ((n : ℝ) - 1) 0) := by rfl

/-- Pointwise evaluation of `tTestLikRatio`. -/
@[simp, grind =]
theorem tTestLikRatio_apply (n : ℕ) (δ : ℝ) (u : Fin n → ℝ) :
    tTestLikRatio n δ u =
      Real.exp (-(n : ℝ) * δ ^ 2 / 2) *
        (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ * scaleInvPsi n u) /
          noncentralTRadialMoment ((n : ℝ) - 1) 0) := by rfl

/-- Measurability of `tTestLikRatio n δ` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_tTestLikRatio (n : ℕ) (δ : ℝ) : Measurable (tTestLikRatio n δ) := by
  rw [tTestLikRatio_def]; fun_prop

/-- Nonnegativity of `tTestLikRatio`. -/
theorem tTestLikRatio_nonneg (n : ℕ) (δ : ℝ) (u : Fin n → ℝ) : 0 ≤ tTestLikRatio n δ u := by
  rw [tTestLikRatio_apply]
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (noncentralTRadialMoment_nonneg _ _) (noncentralTRadialMoment_nonneg _ _))

/-- Strict positivity of `tTestLikRatio n δ u` for `1 ≤ n`. -/
theorem tTestLikRatio_pos {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) (u : Fin n → ℝ) :
    0 < tTestLikRatio n δ u := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [tTestLikRatio_apply]
  exact mul_pos (Real.exp_pos _)
    (div_pos (noncentralTRadialMoment_pos hν _) (noncentralTRadialMoment_pos hν 0))

/-- At `δ = 0`, `tTestLikRatio n 0 u = 1` for `n ≥ 1`. -/
theorem tTestLikRatio_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) : tTestLikRatio n 0 u = 1 := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [tTestLikRatio_apply]; simp [(noncentralTRadialMoment_pos hν 0).ne']

/-- Positive scale invariance of `tTestLikRatio`. -/
theorem tTestLikRatio_const_mul (n : ℕ) (δ : ℝ) {c : ℝ} (hc : 0 < c) (u : Fin n → ℝ) :
    tTestLikRatio n δ (fun i ↦ c * u i) = tTestLikRatio n δ u := by
  rw [tTestLikRatio_apply, tTestLikRatio_apply, scaleInvPsi_const_mul n hc u]

private lemma noncentralTRadialMoment_le_of_le (ν : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    noncentralTRadialMoment ν θ₁ ≤ noncentralTRadialMoment ν θ₂ := by
  rcases le_or_gt ν (-1) with hν | hν
  · simp [noncentralTRadialMoment_of_le_neg_one hν]
  · refine setIntegral_mono_on (integrableOn_noncentralTRadialMoment_integrand hν θ₁)
      (integrableOn_noncentralTRadialMoment_integrand hν θ₂) measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
      (Real.rpow_nonneg hr.le ν)

/-- Global upper bound on `tTestLikRatio n δ u` independent of `u`. -/
theorem tTestLikRatio_le_bound (n : ℕ) (δ : ℝ) (u : Fin n → ℝ) :
    tTestLikRatio n δ u ≤
      Real.exp (-(n : ℝ) * δ ^ 2 / 2) *
        (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * |δ|) /
          noncentralTRadialMoment ((n : ℝ) - 1) 0) := by
  rw [tTestLikRatio_apply]
  refine mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (noncentralTRadialMoment_le_of_le _ ?_)
      (noncentralTRadialMoment_nonneg _ _))
    (Real.exp_pos _).le
  calc Real.sqrt (n : ℝ) * δ * scaleInvPsi n u
      ≤ |Real.sqrt (n : ℝ) * δ * scaleInvPsi n u| := le_abs_self _
    _ = Real.sqrt (n : ℝ) * |δ| * |scaleInvPsi n u| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt (n : ℝ) * |δ| * 1 :=
        mul_le_mul_of_nonneg_left (abs_scaleInvPsi_le_one n u) (by positivity)
    _ = Real.sqrt (n : ℝ) * |δ| := mul_one _

/-- For every `n` and `δ`, `ω ↦ tTestLikRatio n δ (fun i ↦ scaleInvariantObs ω i.val)` is
integrable under `rademacherSeqMeasure`. -/
theorem integrable_tTestLikRatio_rademacher (n : ℕ) (δ : ℝ) :
    Integrable (fun ω ↦ tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val))
      rademacherSeqMeasure := by
  let C : ℝ := Real.exp (-(n : ℝ) * δ ^ 2 / 2) *
    (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * |δ|) /
      noncentralTRadialMoment ((n : ℝ) - 1) 0)
  have hm : Measurable fun ω : ℕ → ℝ ↦
      tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val) :=
    (measurable_tTestLikRatio n δ).comp
      (Measurable.of_eval fun i ↦ measurable_scaleInvariantObs_coord i.val)
  refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (tTestLikRatio_nonneg n δ _)]
  exact tTestLikRatio_le_bound n δ _

/-- **Off-diagonal density-ratio equivalence**: for `1 ≤ m` (sample size `m + 1 ≥ 2`) and
`sampleSumSqDev u > 0`, `tTestLikRatio (m + 1) δ u` equals
`noncentralTPDFReal m (√(m + 1) * δ) (scaleInvTStat m u) /
noncentralTPDFReal m 0 (scaleInvTStat m u)`. -/
theorem tTestLikRatio_eq_noncentralTPDFReal_div {m : ℕ} (hm : 1 ≤ m) (δ : ℝ)
    {u : Fin (m + 1) → ℝ} (hSS : 0 < sampleSumSqDev u) :
    tTestLikRatio (m + 1) δ u =
      noncentralTPDFReal (m : ℝ) (Real.sqrt (m + 1 : ℝ) * δ) (scaleInvTStat m u) /
        noncentralTPDFReal (m : ℝ) 0 (scaleInvTStat m u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [noncentralTPDFReal_div_eq_radialMoment hm_pos, tTestLikRatio_apply,
    noncentralTPsi_scaleInvTStat_eq_scaleInvPsi hm hSS]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hlam : -((Real.sqrt (m + 1 : ℝ) * δ) ^ 2 - 0 ^ 2) / 2 = -((m + 1 : ℕ) : ℝ) * δ ^ 2 / 2 := by
    rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_pow, Real.sq_sqrt hm1_pos.le]; push_cast; ring
  rw [hcast, hlam, zero_mul, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl]

/-- Specialization of `tTestLikRatio_eq_noncentralTPDFReal_div` using `studentTPDFReal`. -/
theorem tTestLikRatio_eq_noncentralTPDFReal_div_studentTPDFReal {m : ℕ} (hm : 1 ≤ m) (δ : ℝ)
    {u : Fin (m + 1) → ℝ} (hSS : 0 < sampleSumSqDev u) :
    tTestLikRatio (m + 1) δ u =
      noncentralTPDFReal (m : ℝ) (Real.sqrt (m + 1 : ℝ) * δ) (scaleInvTStat m u) /
        studentTPDFReal (m : ℝ) (scaleInvTStat m u) := by
  rw [tTestLikRatio_eq_noncentralTPDFReal_div hm δ hSS,
    noncentralTPDFReal_zero_noncentrality (Nat.cast_pos.2 hm)]

/-- Equivalence with the Neyman–Fisher joint likelihood ratio `jointLR fCondScaleInv 0 δ (k + 2)`
from `StudentTTestMLR` on the joint support `suppJoint suppStepScaleInv (k + 2)`. -/
theorem tTestLikRatio_eq_jointLR_scaleInv (δ : ℝ) {k : ℕ}
    {u : ∀ i : Fin (k + 2), EScaleInv i.val} (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    tTestLikRatio (k + 2) δ u = jointLR fCondScaleInv 0 δ (k + 2) u := by
  have hSS := sampleSumSqDev_pos_of_mem_suppJoint_scaleInv hu
  have hdiv := tTestLikRatio_eq_noncentralTPDFReal_div (m := k + 1) (by omega) δ hSS
  have hj := jointLR_scaleInv_eq_noncentralTPDFReal_div (δ₀ := 0) (δPlus := δ) hu
  push_cast at hdiv
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hdiv
  rw [mul_zero] at hj
  exact hdiv.trans hj.symm

/-- **Diagonal `+1` continuity**: `tTestLikRatio n δ (fun _ ↦ 1)` is the `t → +∞` limit of the
noncentral-`t` density ratio. -/
theorem tendsto_noncentralTPDFReal_div_atTop_eq_tTestLikRatio {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    Tendsto
      (fun t ↦ noncentralTPDFReal ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ) t /
        noncentralTPDFReal ((n : ℝ) - 1) 0 t)
      atTop (𝓝 (tTestLikRatio n δ fun _ : Fin n ↦ 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hν_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlim := tendsto_noncentralTPDFReal_div_atTop hν_pos 0 (Real.sqrt (n : ℝ) * δ)
  have hval :
      Real.exp (-((Real.sqrt (n : ℝ) * δ) ^ 2 - 0 ^ 2) / 2) *
          (noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ) /
            noncentralTRadialMoment ((n : ℝ) - 1) 0) =
        tTestLikRatio n δ (fun _ : Fin n ↦ 1) := by
    rw [tTestLikRatio_apply, scaleInvPsi_const_pos (by omega) zero_lt_one, mul_one]
    congr 2; rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  rwa [hval] at hlim

/-- **Diagonal `-1` continuity**: `tTestLikRatio n δ (fun _ ↦ -1)` is the `t → -∞` limit of the
noncentral-`t` density ratio. -/
theorem tendsto_noncentralTPDFReal_div_atBot_eq_tTestLikRatio {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    Tendsto
      (fun t ↦ noncentralTPDFReal ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * δ) t /
        noncentralTPDFReal ((n : ℝ) - 1) 0 t)
      atBot (𝓝 (tTestLikRatio n δ fun _ : Fin n ↦ -1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hν_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlim := tendsto_noncentralTPDFReal_div_atBot hν_pos 0 (Real.sqrt (n : ℝ) * δ)
  have hval :
      Real.exp (-((Real.sqrt (n : ℝ) * δ) ^ 2 - 0 ^ 2) / 2) *
          (noncentralTRadialMoment ((n : ℝ) - 1) (-(Real.sqrt (n : ℝ) * δ)) /
            noncentralTRadialMoment ((n : ℝ) - 1) (-0)) =
        tTestLikRatio n δ (fun _ : Fin n ↦ -1) := by
    rw [tTestLikRatio_apply, scaleInvPsi_const_neg (by omega) (by norm_num), neg_zero, mul_neg_one]
    congr 2; rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  rwa [hval] at hlim

end SphericalLikelihoodRatio

/-! ### Section 5.3: Exact Rademacher Moments of `ψ_n = (1 / n) * ∑ i < n, Y_i` -/

section RademacherMoments

/-- Empirical sample mean `ψ_n(ω) = (1 / n) * ∑ i : Fin n, ω i.val` on `ℕ → ℝ`. -/
def rademacherMean (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ω i.val

/-- Unapplied definitional equality for `rademacherMean n`. -/
theorem rademacherMean_def (n : ℕ) :
    rademacherMean n = fun ω : ℕ → ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ω i.val := by rfl

/-- Pointwise evaluation of `rademacherMean`. -/
@[simp, grind =]
theorem rademacherMean_apply (n : ℕ) (ω : ℕ → ℝ) :
    rademacherMean n ω = (1 / (n : ℝ)) * ∑ i : Fin n, ω i.val := by rfl

/-- Measurability of `rademacherMean n`. -/
@[fun_prop]
theorem measurable_rademacherMean (n : ℕ) : Measurable (rademacherMean n) := by
  rw [rademacherMean_def]; fun_prop

/-- Equality between `rademacherMean n ω` and `ProbabilityTheory.sampleMean`. -/
theorem rademacherMean_eq_sampleMean (n : ℕ) (ω : ℕ → ℝ) :
    rademacherMean n ω = sampleMean (fun i : Fin n ↦ ω i.val) := by
  rw [rademacherMean_apply, sampleMean_apply, Fintype.card_fin, one_div, inv_mul_eq_div]

/-- Oddness of `rademacherMean n` under coordinatewise negation. -/
theorem rademacherMean_neg (n : ℕ) (ω : ℕ → ℝ) :
    rademacherMean n (fun i ↦ -ω i) = -rademacherMean n ω := by
  simp [rademacherMean_apply, Finset.sum_neg_distrib]

/-- Almost surely under `rademacherSeqMeasure`, `|rademacherMean n ω| ≤ 1`. -/
theorem ae_abs_rademacherMean_le_one (n : ℕ) :
    ∀ᵐ ω ∂rademacherSeqMeasure, |rademacherMean n ω| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun ω ↦ by simp [rademacherMean_apply]
  · filter_upwards [ae_forall_fin_rademacherCoord n] with ω hω
    have hsum : |∑ i : Fin n, ω i.val| ≤ (n : ℝ) := by
      calc |∑ i : Fin n, ω i.val| ≤ ∑ i : Fin n, |ω i.val| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rcases hω i with h | h <;> simp only [rademacherCoord_apply] at h <;> simp [h]
        _ = (n : ℝ) := by simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [rademacherMean_apply, abs_mul, abs_of_pos (one_div_pos.2 hn_pos)]
    calc (1 / (n : ℝ)) * |∑ i : Fin n, ω i.val| ≤ (1 / (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (one_div_pos.2 hn_pos).le
      _ = 1 := one_div_mul_cancel hn_pos.ne'

/-- Almost surely under `rademacherSeqMeasure`, `scaleInvPsi n (scaleInvariantObs ω)` equals
`rademacherMean n ω`. -/
theorem ae_scaleInvPsi_scaleInvariantObs_eq_rademacherMean {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂rademacherSeqMeasure,
      scaleInvPsi n (fun i : Fin n ↦ scaleInvariantObs ω i.val) = rademacherMean n ω := by
  filter_upwards [ae_abs_rademacherCoord_eq_one 0, ae_forall_fin_rademacherCoord n] with ω h0 hω
  simp only [rademacherCoord_apply] at h0 hω
  have heq : (fun i : Fin n ↦ scaleInvariantObs ω i.val) = fun i : Fin n ↦ ω i.val := by
    ext i; rw [scaleInvariantObs_apply, h0, div_one]
  rw [heq, scaleInvPsi_rademacher hn hω, rademacherMean_apply]

private lemma integrable_prod_two_rademacherCoord (i j : ℕ) :
    Integrable (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω) rademacherSeqMeasure := by
  refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_rademacherCoord_eq_one i, ae_abs_rademacherCoord_eq_one j]
    with ω hi hj
  rw [Real.norm_eq_abs, abs_mul, hi, hj, mul_one]

private lemma integrable_prod_three_rademacherCoord (i j k : ℕ) :
    Integrable (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω)
      rademacherSeqMeasure := by
  refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_rademacherCoord_eq_one i, ae_abs_rademacherCoord_eq_one j,
    ae_abs_rademacherCoord_eq_one k] with ω hi hj hk
  rw [Real.norm_eq_abs, abs_mul, abs_mul, hi, hj, hk, mul_one, mul_one]

private lemma integrable_prod_four_rademacherCoord (i j k l : ℕ) :
    Integrable (fun ω ↦
        rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω * rademacherCoord l ω)
      rademacherSeqMeasure := by
  refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_rademacherCoord_eq_one i, ae_abs_rademacherCoord_eq_one j,
    ae_abs_rademacherCoord_eq_one k, ae_abs_rademacherCoord_eq_one l] with ω hi hj hk hl
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hi, hj, hk, hl]; norm_num

/-- Pairwise second moment of Rademacher coordinates: `E[Y_i Y_j] = δ_{ij}`. -/
theorem integral_pair_rademacherCoord (i j : ℕ) :
    ∫ ω, rademacherCoord i ω * rademacherCoord j ω ∂rademacherSeqMeasure =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsq : (fun ω ↦ rademacherCoord i ω * rademacherCoord i ω) =
        fun ω ↦ rademacherCoord i ω ^ 2 := by ext ω; ring
    rw [hsq, integral_pow_rademacherCoord]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    have hind := iIndepFun_rademacherCoord.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_rademacherCoord i).aestronglyMeasurable
      (measurable_rademacherCoord j).aestronglyMeasurable, integral_rademacherCoord, zero_mul]

/-- Triple coordinate moment of Rademacher variables vanishes: `E[Y_i Y_j Y_k] = 0`. -/
theorem integral_triple_rademacherCoord (i j k : ℕ) :
    ∫ ω, rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω ∂rademacherSeqMeasure =
      0 := by
  by_cases hij : i = j
  · subst hij
    have hae : (fun ω ↦ rademacherCoord i ω * rademacherCoord i ω * rademacherCoord k ω) =ᵐ[
        rademacherSeqMeasure] rademacherCoord k := by
      filter_upwards [ae_sq_rademacherCoord_eq_one i] with ω hsq
      rw [← sq (rademacherCoord i ω), hsq, one_mul]
    rw [integral_congr_ae hae, integral_rademacherCoord]
  · by_cases hik : i = k
    · subst hik
      have hae : (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord i ω) =ᵐ[
          rademacherSeqMeasure] rademacherCoord j := by
        filter_upwards [ae_sq_rademacherCoord_eq_one i] with ω hsq
        rw [show rademacherCoord i ω * rademacherCoord j ω * rademacherCoord i ω =
            rademacherCoord i ω ^ 2 * rademacherCoord j ω by ring, hsq, one_mul]
      rw [integral_congr_ae hae, integral_rademacherCoord]
    · have hmV : Measurable[TauCeti.Probability.blockSigma rademacherCoord ({j, k} : Set ℕ)]
          (fun ω ↦ rademacherCoord j ω * rademacherCoord k ω) :=
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := rademacherCoord) (S := {j, k}) (i := j) (by simp)).mul
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := rademacherCoord) (S := {j, k}) (i := k) (by simp))
      have hind := TauCeti.Probability.indepFun_of_measurable_blockSigma
        (Z := rademacherCoord) (S := ({i} : Set ℕ)) (T := ({j, k} : Set ℕ))
        (iIndepFun_rademacherCoord.precomp Subtype.val_injective)
        (fun m _ ↦ measurable_rademacherCoord m) (by simp [hij, hik])
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := rademacherCoord) (S := {i}) (i := i) (by simp)) hmV
      rw [show (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω) =
            fun ω ↦ rademacherCoord i ω * (rademacherCoord j ω * rademacherCoord k ω) by
          ext ω; ring,
        hind.integral_fun_mul_eq_mul_integral
          (measurable_rademacherCoord i).aestronglyMeasurable
          ((measurable_rademacherCoord j).mul (measurable_rademacherCoord k)).aestronglyMeasurable,
        integral_rademacherCoord, zero_mul]

/-- Quadruple coordinate moment of Rademacher variables: `E[Y_i Y_j Y_k Y_l] = 1` iff indices
pair up. -/
theorem integral_quad_rademacherCoord (i j k l : ℕ) :
    ∫ ω, rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω * rademacherCoord l ω
        ∂rademacherSeqMeasure =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hae : (fun ω ↦ rademacherCoord i ω * rademacherCoord i ω * rademacherCoord k ω *
        rademacherCoord l ω) =ᵐ[rademacherSeqMeasure]
        fun ω ↦ rademacherCoord k ω * rademacherCoord l ω := by
      filter_upwards [ae_sq_rademacherCoord_eq_one i] with ω hsq
      rw [show rademacherCoord i ω * rademacherCoord i ω * rademacherCoord k ω *
          rademacherCoord l ω = rademacherCoord i ω ^ 2 *
          (rademacherCoord k ω * rademacherCoord l ω) by ring, hsq, one_mul]
    rw [integral_congr_ae hae, integral_pair_rademacherCoord k l]
    by_cases hkl : k = l
    · simp [hkl]
    · have hf : ¬((i = i ∧ k = l) ∨ (i = k ∧ i = l) ∨ (i = l ∧ i = k)) := by
        rintro (⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hkl h
        · exact hkl (h1.symm.trans h2)
        · exact hkl (h2.symm.trans h1)
      rw [ite_eq_right_iff.mpr fun h ↦ (hkl h).elim, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
  · by_cases hik : i = k
    · subst hik
      have hae : (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord i ω *
          rademacherCoord l ω) =ᵐ[rademacherSeqMeasure]
          fun ω ↦ rademacherCoord j ω * rademacherCoord l ω := by
        filter_upwards [ae_sq_rademacherCoord_eq_one i] with ω hsq
        rw [show rademacherCoord i ω * rademacherCoord j ω * rademacherCoord i ω *
            rademacherCoord l ω = rademacherCoord i ω ^ 2 *
            (rademacherCoord j ω * rademacherCoord l ω) by ring, hsq, one_mul]
      rw [integral_congr_ae hae, integral_pair_rademacherCoord j l]
      by_cases hjl : j = l
      · simp [hjl]
      · have hf : ¬((i = j ∧ i = l) ∨ (i = i ∧ j = l) ∨ (i = l ∧ j = i)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hij h1
          · exact hjl h2
          · exact hij h2.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hjl h).elim, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
    · by_cases hil : i = l
      · subst hil
        have hae : (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω *
            rademacherCoord i ω) =ᵐ[rademacherSeqMeasure]
            fun ω ↦ rademacherCoord j ω * rademacherCoord k ω := by
          filter_upwards [ae_sq_rademacherCoord_eq_one i] with ω hsq
          rw [show rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω *
              rademacherCoord i ω = rademacherCoord i ω ^ 2 *
              (rademacherCoord j ω * rademacherCoord k ω) by ring, hsq, one_mul]
        rw [integral_congr_ae hae, integral_pair_rademacherCoord j k]
        by_cases hjk : j = k
        · simp [hjk]
        · have hf : ¬((i = j ∧ k = i) ∨ (i = k ∧ j = i) ∨ (i = i ∧ j = k)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hij h1
            · exact hik h1
            · exact hjk h2
          rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
      · have hfalse : ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
        rw [ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim]
        have hmV : Measurable[TauCeti.Probability.blockSigma rademacherCoord ({j, k, l} : Set ℕ)]
            (fun ω ↦ rademacherCoord j ω * rademacherCoord k ω * rademacherCoord l ω) :=
          ((TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := rademacherCoord) (S := {j, k, l}) (i := j) (by simp)).mul
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := rademacherCoord) (S := {j, k, l}) (i := k) (by simp))).mul
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := rademacherCoord) (S := {j, k, l}) (i := l) (by simp))
        have hind := TauCeti.Probability.indepFun_of_measurable_blockSigma
          (Z := rademacherCoord) (S := ({i} : Set ℕ)) (T := ({j, k, l} : Set ℕ))
          (iIndepFun_rademacherCoord.precomp Subtype.val_injective)
          (fun m _ ↦ measurable_rademacherCoord m) (by simp [hij, hik, hil])
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := rademacherCoord) (S := {i}) (i := i) (by simp)) hmV
        have hm2 : Measurable fun ω ↦
            rademacherCoord j ω * rademacherCoord k ω * rademacherCoord l ω :=
          ((measurable_rademacherCoord j).mul (measurable_rademacherCoord k)).mul
            (measurable_rademacherCoord l)
        rw [show (fun ω ↦ rademacherCoord i ω * rademacherCoord j ω * rademacherCoord k ω *
              rademacherCoord l ω) = fun ω ↦ rademacherCoord i ω *
              (rademacherCoord j ω * rademacherCoord k ω * rademacherCoord l ω) by ext ω; ring,
          hind.integral_fun_mul_eq_mul_integral
            (measurable_rademacherCoord i).aestronglyMeasurable
            hm2.aestronglyMeasurable, integral_rademacherCoord, zero_mul]

/-- First Rademacher moment: `E[ψ_n] = 0`. -/
theorem integral_rademacherMean (n : ℕ) :
    ∫ ω, rademacherMean n ω ∂rademacherSeqMeasure = 0 := by
  have hexp : (fun ω ↦ rademacherMean n ω) =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, rademacherCoord i.val ω := rfl
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ
      fun i _ ↦ (hasSubgaussianMGF_rademacherCoord i.val).integrable]
  simp only [integral_rademacherCoord, Finset.sum_const_zero, mul_zero]

/-- Second Rademacher moment: `E[ψ_n ^ 2] = 1 / n` for `0 < n`. -/
theorem integral_rademacherMean_sq {n : ℕ} (hn : 0 < n) :
    ∫ ω, rademacherMean n ω ^ 2 ∂rademacherSeqMeasure = 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hexp : (fun ω ↦ rademacherMean n ω ^ 2) = fun ω ↦ (1 / (n : ℝ)) ^ 2 *
      ∑ i : Fin n, ∑ j : Fin n, rademacherCoord i.val ω * rademacherCoord j.val ω := by
    ext ω; rw [rademacherMean_apply, mul_pow, sq (∑ i : Fin n, ω i.val), Finset.sum_mul_sum]; rfl
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ
        fun j _ ↦ integrable_prod_two_rademacherCoord i.val j.val]
  have hsum :
      (∑ i : Fin n, ∫ ω, ∑ j : Fin n, rademacherCoord i.val ω * rademacherCoord j.val ω
          ∂rademacherSeqMeasure) = (n : ℝ) := by
    calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, rademacherCoord i.val ω * rademacherCoord j.val ω
            ∂rademacherSeqMeasure =
          ∑ i : Fin n, ∑ j : Fin n,
            ∫ ω, rademacherCoord i.val ω * rademacherCoord j.val ω ∂rademacherSeqMeasure :=
          Finset.sum_congr rfl fun i _ ↦
            MeasureTheory.integral_finsetSum Finset.univ
              fun j _ ↦ integrable_prod_two_rademacherCoord i.val j.val
      _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [integral_pair_rademacherCoord, Fin.val_inj]
      _ = (n : ℝ) := by simp
  rw [hsum]; field_simp [hn_ne]

/-- Third Rademacher moment: `E[ψ_n ^ 3] = 0`. -/
theorem integral_rademacherMean_pow_three (n : ℕ) :
    ∫ ω, rademacherMean n ω ^ 3 ∂rademacherSeqMeasure = 0 := by
  have hexp : (fun ω ↦ rademacherMean n ω ^ 3) = fun ω ↦
      (1 / (n : ℝ)) ^ 3 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω := by
    ext ω
    rw [rademacherMean_apply, mul_pow]; congr 1
    rw [pow_three, ← mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [rademacherCoord_apply]
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ
          fun k _ ↦ integrable_prod_three_rademacherCoord i.val j.val k.val]
  have hzero :
      (∑ i : Fin n, ∫ ω, ∑ j : Fin n, ∑ k : Fin n,
          rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω
          ∂rademacherSeqMeasure) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ
        fun k _ ↦ integrable_prod_three_rademacherCoord i.val j.val k.val]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
      integrable_prod_three_rademacherCoord i.val j.val k.val]
    exact Finset.sum_eq_zero fun k _ ↦ integral_triple_rademacherCoord i.val j.val k.val
  rw [hzero, mul_zero]

/-- Fourth Rademacher moment: `E[ψ_n ^ 4] = (3 * n - 2) / n ^ 3` for `0 < n`. -/
theorem integral_rademacherMean_pow_four {n : ℕ} (hn : 0 < n) :
    ∫ ω, rademacherMean n ω ^ 4 ∂rademacherSeqMeasure = (3 * (n : ℝ) - 2) / (n : ℝ) ^ 3 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hexp : (fun ω ↦ rademacherMean n ω ^ 4) = fun ω ↦
      (1 / (n : ℝ)) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω *
          rademacherCoord l.val ω := by
    ext ω
    rw [rademacherMean_apply, mul_pow]; congr 1
    have h2 : (∑ i : Fin n, ω i.val) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ω i.val * ω j.val := by
      rw [sq, Finset.sum_mul_sum]
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [rademacherCoord_apply]; ring
  have hint3 (i j k : Fin n) : Integrable (fun ω ↦ ∑ l : Fin n, rademacherCoord i.val ω *
      rademacherCoord j.val ω * rademacherCoord k.val ω * rademacherCoord l.val ω)
      rademacherSeqMeasure :=
    MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
      integrable_prod_four_rademacherCoord i.val j.val k.val l.val
  have hint2 (i j : Fin n) : Integrable (fun ω ↦ ∑ k : Fin n, ∑ l : Fin n,
      rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω *
        rademacherCoord l.val ω) rademacherSeqMeasure :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hint3 i j k
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j]
  have hsplit (a b c d : ℕ) :
      (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) =
        (if a = b then (if c = d then (1 : ℝ) else 0) else 0) +
          (if a = c then (if b = d then (1 : ℝ) else 0) else 0) +
          (if a = d then (if b = c then (1 : ℝ) else 0) else 0) -
          2 * (if a = b then (if b = c then (if c = d then (1 : ℝ) else 0) else 0) else 0) := by
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd
        by_cases hac : a = c
        · subst hac; simp; norm_num
        · simp [hac]
      · by_cases hac : a = c
        · subst hac; simp [hcd]
        · by_cases had : a = d
          · subst had; simp [hcd, Ne.symm hcd]
          · simp [hcd, hac, had]
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd; simp [hab, Ne.symm hab]
        · simp [hab, hbd, ite_and]
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc; simp [hab]
          · simp [hab, hac, hbc]
        · simp [hab, hac, had]
  have ht1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = j then (if k = l then (1 : ℝ) else 0) else 0)) = (n : ℝ) ^ 2 := by
    simp [sq]
  have ht2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = k then (if j = l then (1 : ℝ) else 0) else 0)) = (n : ℝ) ^ 2 := by
    simp [sq]
  have ht3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = l then (if j = k then (1 : ℝ) else 0) else 0)) = (n : ℝ) ^ 2 := by
    simp [sq]
  have ht4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = j then (if j = k then (if k = l then (1 : ℝ) else 0) else 0) else 0)) =
      (n : ℝ) := by
    simp
  have hsum :
      (∑ i : Fin n, ∫ ω, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω *
            rademacherCoord l.val ω ∂rademacherSeqMeasure) =
        3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
    calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω *
              rademacherCoord l.val ω ∂rademacherSeqMeasure
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ∫ ω, rademacherCoord i.val ω * rademacherCoord j.val ω * rademacherCoord k.val ω *
              rademacherCoord l.val ω ∂rademacherSeqMeasure := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint2 i j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint3 i j k]
          exact Finset.sum_congr rfl fun k _ ↦
            MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦
              integrable_prod_four_rademacherCoord i.val j.val k.val l.val
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((if i = j then (if k = l then (1 : ℝ) else 0) else 0) +
              (if i = k then (if j = l then (1 : ℝ) else 0) else 0) +
              (if i = l then (if j = k then (1 : ℝ) else 0) else 0) -
              2 * (if i = j then (if j = k then
                (if k = l then (1 : ℝ) else 0) else 0) else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_quad_rademacherCoord, hsplit i.val j.val k.val l.val]
          simp only [Fin.val_inj]
      _ = 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ht1, ht2, ht3, ht4]
          ring
  rw [hsum]; field_simp [hn_ne]

end RademacherMoments

/-! ### Section 5.4: Fourth-Order Taylor Asymptotic and Strict E-Variable Failure -/

section TaylorAndFailure

private lemma contDiff_noncentralTRadialMoment_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) :
    ∀ k : ℕ, ContDiff ℝ k (noncentralTRadialMoment ν)
  | 0 => contDiff_zero.2 (continuous_noncentralTRadialMoment ν)
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hasDerivAt_noncentralTRadialMoment_of_gt_neg_one hν θ).differentiableAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (noncentralTRadialMoment ν) = noncentralTRadialMoment (ν + 1) from
      funext fun θ ↦ (hasDerivAt_noncentralTRadialMoment_of_gt_neg_one hν θ).deriv]
    exact contDiff_noncentralTRadialMoment_of_gt_neg_one (by linarith) k

private lemma iteratedDeriv_noncentralTRadialMoment_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) :
    ∀ (k : ℕ) (θ : ℝ), iteratedDeriv k (noncentralTRadialMoment ν) θ =
      noncentralTRadialMoment (ν + k) θ
  | 0, θ => by simp
  | k + 1, θ => by
    rw [iteratedDeriv_succ', show deriv (noncentralTRadialMoment ν) =
        noncentralTRadialMoment (ν + 1) from
      funext fun x ↦ (hasDerivAt_noncentralTRadialMoment_of_gt_neg_one hν x).deriv,
      iteratedDeriv_noncentralTRadialMoment_of_gt_neg_one (by linarith) k θ]
    congr 1; push_cast; ring

private lemma noncentralTRadialMoment_add_two_zero {ν : ℝ} (hν : -1 < ν) :
    noncentralTRadialMoment (ν + 2) 0 = (ν + 1) * noncentralTRadialMoment ν 0 := by
  linarith [noncentralTRadialMoment_recurrence_of_gt_neg_one hν 0]

private lemma noncentralTRadialMoment_add_four_zero {ν : ℝ} (hν : -1 < ν) :
    noncentralTRadialMoment (ν + 4) 0 = (ν + 3) * (ν + 1) * noncentralTRadialMoment ν 0 := by
  have h1 := noncentralTRadialMoment_add_two_zero hν
  have h2 := noncentralTRadialMoment_add_two_zero (by linarith : -1 < ν + 2)
  rw [show ν + 2 + 2 = ν + 4 by ring] at h2; rw [h2, h1]; ring

private def expFactor (n : ℕ) (δ : ℝ) : ℝ := Real.exp (-(n : ℝ) / 2 * δ ^ 2)

private lemma contDiff_expFactor (n m : ℕ) : ContDiff ℝ m (expFactor n) := by
  unfold expFactor; fun_prop

private lemma iteratedDeriv_zero_eq_zero_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    {k : ℕ} (hk : Odd k) : iteratedDeriv k f 0 = 0 := by
  have hfn : (fun x ↦ f (-x)) = f := funext hf
  have hneg := iteratedDeriv_comp_neg k f 0
  rw [hfn, neg_zero, smul_eq_mul, hk.neg_one_pow] at hneg
  linarith

private lemma iteratedDeriv_expFactor_even_zero (n : ℕ) :
    iteratedDeriv 0 (expFactor n) 0 = 1 ∧ iteratedDeriv 1 (expFactor n) 0 = 0 ∧
      iteratedDeriv 2 (expFactor n) 0 = -(n : ℝ) ∧ iteratedDeriv 3 (expFactor n) 0 = 0 ∧
      iteratedDeriv 4 (expFactor n) 0 = 3 * (n : ℝ) ^ 2 := by
  have heven : ∀ x : ℝ, expFactor n (-x) = expFactor n x := fun x ↦ by simp [expFactor]
  have hd1 : ∀ δ : ℝ, HasDerivAt (expFactor n) (-(n : ℝ) * δ * expFactor n δ) δ := fun δ ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(n : ℝ) / 2 * x ^ 2) (-(n : ℝ) * δ) δ := by
      convert ((hasDerivAt_pow 2 δ).const_mul (-(n : ℝ) / 2)) using 1; ring
    exact (hpoly.exp).congr_deriv (by dsimp only [expFactor]; ring_nf)
  have hd1_eq : deriv (expFactor n) = fun δ ↦ -(n : ℝ) * δ * expFactor n δ :=
    funext fun δ ↦ (hd1 δ).deriv
  have hd2 : ∀ δ : ℝ, HasDerivAt (fun x : ℝ ↦ -(n : ℝ) * x * expFactor n x)
      ((-(n : ℝ) + (n : ℝ) ^ 2 * δ ^ 2) * expFactor n δ) δ := fun δ ↦
    (((hasDerivAt_id δ).const_mul (-(n : ℝ))).fun_mul (hd1 δ)).congr_deriv
      (by simp only [id_eq]; ring)
  have hd2_eq : deriv (deriv (expFactor n)) =
      fun δ ↦ (-(n : ℝ) + (n : ℝ) ^ 2 * δ ^ 2) * expFactor n δ := by
    rw [hd1_eq]; exact funext fun δ ↦ (hd2 δ).deriv
  have hd3_eq : deriv (deriv (deriv (expFactor n))) =
      fun δ ↦ (3 * (n : ℝ) ^ 2 * δ - (n : ℝ) ^ 3 * δ ^ 3) * expFactor n δ := by
    rw [hd2_eq]
    refine funext fun δ ↦ (((hasDerivAt_pow 2 δ).const_mul ((n : ℝ) ^ 2)).const_add
      (-(n : ℝ)) |>.fun_mul (hd1 δ)).congr_deriv (by ring) |>.deriv
  have hd4 : HasDerivAt (fun x : ℝ ↦ (3 * (n : ℝ) ^ 2 * x - (n : ℝ) ^ 3 * x ^ 3) * expFactor n x)
      (3 * (n : ℝ) ^ 2) 0 := by
    have hp : HasDerivAt (fun x : ℝ ↦ 3 * (n : ℝ) ^ 2 * x - (n : ℝ) ^ 3 * x ^ 3)
        (3 * (n : ℝ) ^ 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (3 * (n : ℝ) ^ 2)).fun_sub
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul ((n : ℝ) ^ 3)))
    have hexp0 : expFactor n 0 = 1 := by simp [expFactor]
    simpa [hexp0] using hp.fun_mul (hd1 0)
  refine ⟨by simp [expFactor], iteratedDeriv_zero_eq_zero_of_even heven (by decide), ?_,
    iteratedDeriv_zero_eq_zero_of_even heven (by decide), ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_eq]; simp [expFactor]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3_eq]
    exact hd4.deriv

private def likKernel (n : ℕ) (ψ δ : ℝ) : ℝ :=
  (noncentralTRadialMoment ((n : ℝ) - 1) 0)⁻¹ *
    (expFactor n δ * noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * δ))

private def evenLikKernel (n : ℕ) (ψ δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (likKernel n ψ δ + likKernel n ψ (-δ))

private lemma likKernel_eq_tTestLikRatio (n : ℕ) (u : Fin n → ℝ) (δ : ℝ) :
    likKernel n (scaleInvPsi n u) δ = tTestLikRatio n δ u := by
  rw [likKernel, expFactor, tTestLikRatio_apply]; ring_nf

private lemma likKernel_neg_psi (n : ℕ) (ψ δ : ℝ) :
    likKernel n (-ψ) δ = likKernel n ψ (-δ) := by
  simp only [likKernel, expFactor]; ring_nf

private lemma contDiff_likKernel {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ) (m : ℕ) :
    ContDiff ℝ m (likKernel n ψ) := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact contDiff_const.mul ((contDiff_expFactor n m).mul
    ((contDiff_noncentralTRadialMoment_of_gt_neg_one hν m).comp (contDiff_const.mul contDiff_id)))

private lemma contDiff_evenLikKernel {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ) (m : ℕ) :
    ContDiff ℝ m (evenLikKernel n ψ) :=
  contDiff_const.mul ((contDiff_likKernel hn ψ m).add
    ((contDiff_likKernel hn ψ m).comp contDiff_neg))

private lemma iteratedDeriv_radial_scaled {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ) (k : ℕ) (δ : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦
        noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * x)) δ =
      (Real.sqrt (n : ℝ) * ψ) ^ k *
        noncentralTRadialMoment ((n : ℝ) - 1 + k) (Real.sqrt (n : ℝ) * ψ * δ) := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcomp := congrFun (iteratedDeriv_comp_const_mul
    (contDiff_noncentralTRadialMoment_of_gt_neg_one hν k) (Real.sqrt (n : ℝ) * ψ)) δ
  rw [hcomp, iteratedDeriv_noncentralTRadialMoment_of_gt_neg_one hν k]

private lemma iteratedDeriv_likKernel_even_zero {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ) :
    iteratedDeriv 0 (likKernel n ψ) 0 = 1 ∧
      iteratedDeriv 2 (likKernel n ψ) 0 = ((n : ℝ) ^ 2 * ψ ^ 2 - (n : ℝ)) ∧
      iteratedDeriv 4 (likKernel n ψ) 0 =
        (n : ℝ) ^ 3 * ((n : ℝ) + 2) * ψ ^ 4 - 6 * (n : ℝ) ^ 3 * ψ ^ 2 + 3 * (n : ℝ) ^ 2 := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM0_ne : noncentralTRadialMoment ((n : ℝ) - 1) 0 ≠ 0 :=
    (noncentralTRadialMoment_pos hν 0).ne'
  have hM2 : noncentralTRadialMoment ((n : ℝ) - 1 + 2) 0 =
      (n : ℝ) * noncentralTRadialMoment ((n : ℝ) - 1) 0 := by
    simpa only [sub_add_cancel] using noncentralTRadialMoment_add_two_zero hν
  have hM4 : noncentralTRadialMoment ((n : ℝ) - 1 + 4) 0 =
      ((n : ℝ) + 2) * (n : ℝ) * noncentralTRadialMoment ((n : ℝ) - 1) 0 := by
    simpa [show ((n : ℝ) - 1 + 3) = (n : ℝ) + 2 by ring,
      show ((n : ℝ) - 1 + 1) = (n : ℝ) by ring] using noncentralTRadialMoment_add_four_zero hν
  rcases iteratedDeriv_expFactor_even_zero n with ⟨he0, he1, he2, he3, he4⟩
  have hmul : ∀ k : ℕ, iteratedDeriv k (likKernel n ψ) 0 =
      (noncentralTRadialMoment ((n : ℝ) - 1) 0)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i (expFactor n) 0 *
          iteratedDeriv (k - i)
            (fun x : ℝ ↦ noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * x)) 0 :=
    fun k ↦ by
      have hcd : ContDiffAt ℝ k (fun x : ℝ ↦
          noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * x)) 0 :=
        ((contDiff_noncentralTRadialMoment_of_gt_neg_one hν k).comp
          (contDiff_const.mul contDiff_id)).contDiffAt
      rw [show likKernel n ψ = fun x ↦ (noncentralTRadialMoment ((n : ℝ) - 1) 0)⁻¹ *
          ((expFactor n * fun y ↦
            noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * y)) x) from rfl,
        iteratedDeriv_const_mul_field,
        iteratedDeriv_mul ((contDiff_expFactor n k).contDiffAt) hcd]
  refine ⟨by simp [likKernel, expFactor, inv_mul_cancel₀ hM0_ne], ?_, ?_⟩
  · rw [hmul 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, he0, he1, he2, iteratedDeriv_radial_scaled hn ψ, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, Nat.cast_zero, add_zero, mul_zero, zero_mul, hM2]
    rw [show (Real.sqrt (n : ℝ) * ψ) ^ 2 = (n : ℝ) * ψ ^ 2 by rw [mul_pow, Real.sq_sqrt hn_nn]]
    field_simp [hM0_ne]; ring
  · rw [hmul 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.reduceSub, Nat.cast_zero, add_zero, mul_zero, zero_mul,
      iteratedDeriv_radial_scaled hn ψ, he0, he1, he2, he3, he4]
    norm_num [Nat.choose]
    rw [hM4, hM2, show (Real.sqrt (n : ℝ) * ψ) ^ 4 = (n : ℝ) ^ 2 * ψ ^ 4 by
        rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn_nn],
      show (Real.sqrt (n : ℝ) * ψ) ^ 2 = (n : ℝ) * ψ ^ 2 by rw [mul_pow, Real.sq_sqrt hn_nn]]
    field_simp [hM0_ne]; ring

private lemma iteratedDeriv_evenLikKernel {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ) (k : ℕ) (δ : ℝ) :
    iteratedDeriv k (evenLikKernel n ψ) δ =
      (1 / 2 : ℝ) *
        (iteratedDeriv k (likKernel n ψ) δ + (-1) ^ k * iteratedDeriv k (likKernel n ψ) (-δ)) := by
  have hf : ContDiffAt ℝ k (likKernel n ψ) δ := (contDiff_likKernel hn ψ k).contDiffAt
  have hg : ContDiffAt ℝ k (fun x ↦ likKernel n ψ (-x)) δ :=
    ((contDiff_likKernel hn ψ k).comp contDiff_neg).contDiffAt
  have hsum : evenLikKernel n ψ =
      (1 / 2 : ℝ) • (fun x ↦ likKernel n ψ x + likKernel n ψ (-x)) := rfl
  rw [hsum, iteratedDeriv_const_smul_field, smul_eq_mul, iteratedDeriv_fun_add hf hg,
    iteratedDeriv_comp_neg k (likKernel n ψ) δ, smul_eq_mul]

private lemma taylorWithinEval_evenLikKernel_five {n : ℕ} (hn : 1 ≤ n) (ψ δ : ℝ) :
    taylorWithinEval (evenLikKernel n ψ) 5 univ 0 δ =
      1 + ((n : ℝ) ^ 2 * ψ ^ 2 - (n : ℝ)) / 2 * δ ^ 2 +
        ((n : ℝ) ^ 3 * ((n : ℝ) + 2) * ψ ^ 4 - 6 * (n : ℝ) ^ 3 * ψ ^ 2 +
          3 * (n : ℝ) ^ 2) / 24 * δ ^ 4 := by
  have hodd {k : ℕ} (hk : Odd k) : iteratedDeriv k (evenLikKernel n ψ) 0 = 0 := by
    rw [iteratedDeriv_evenLikKernel hn ψ k 0, neg_zero, hk.neg_one_pow]; ring
  have heven_eq {k : ℕ} (hk : Even k) :
      iteratedDeriv k (evenLikKernel n ψ) 0 = iteratedDeriv k (likKernel n ψ) 0 := by
    rw [iteratedDeriv_evenLikKernel hn ψ k 0, neg_zero, hk.neg_one_pow]; ring
  rcases iteratedDeriv_likKernel_even_zero hn ψ with ⟨hl0, hl2, hl4⟩
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hodd (by decide : Odd 1), hodd (by decide : Odd 3), hodd (by decide : Odd 5),
    heven_eq (by decide : Even 0), heven_eq (by decide : Even 2), heven_eq (by decide : Even 4),
    hl0, hl2, hl4]
  norm_num [Nat.factorial]; ring

private lemma exists_bound_sixth_deriv_evenLikKernel {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ Icc (-1 : ℝ) 1, ∀ δ ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv 6 (evenLikKernel n ψ) δ| ≤ C := by
  have hν : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hM0_pos : 0 < noncentralTRadialMoment ((n : ℝ) - 1) 0 := noncentralTRadialMoment_pos hν 0
  have hexp_bdd : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ δ ∈ Icc (-1 : ℝ) 1, |iteratedDeriv j (expFactor n) δ| ≤ B := fun j ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_expFactor n j).continuous_iteratedDeriv' j).abs.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun δ hδ ↦ ?_⟩
    simpa only [Real.norm_eq_abs, abs_abs] using (hB δ hδ).trans (le_max_left _ _)
  choose B hB_nn hB using hexp_bdd
  let C : ℝ := (noncentralTRadialMoment ((n : ℝ) - 1) 0)⁻¹ *
    ∑ j ∈ Finset.range 7, ((6 : ℕ).choose j : ℝ) * B j *
      ((Real.sqrt (n : ℝ)) ^ (6 - j) *
        noncentralTRadialMoment ((n : ℝ) - 1 + ((6 - j : ℕ) : ℝ)) (Real.sqrt (n : ℝ)))
  have hC_nn : 0 ≤ C :=
    mul_nonneg (inv_nonneg.2 hM0_pos.le) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
        (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (noncentralTRadialMoment_nonneg _ _)))
  refine ⟨C, hC_nn, fun ψ hψ δ hδ ↦ ?_⟩
  have hlik : ∀ d ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 6 (likKernel n ψ) d| ≤ C := fun d hd ↦ by
    have hM_cd : ContDiffAt ℝ 6
        (fun x : ℝ ↦ noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * x)) d :=
      ((contDiff_noncentralTRadialMoment_of_gt_neg_one hν 6).comp
        (contDiff_const.mul contDiff_id)).contDiffAt
    rw [show likKernel n ψ = fun x ↦ (noncentralTRadialMoment ((n : ℝ) - 1) 0)⁻¹ *
        ((expFactor n * fun y ↦
          noncentralTRadialMoment ((n : ℝ) - 1) (Real.sqrt (n : ℝ) * ψ * y)) x) from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_mul ((contDiff_expFactor n 6).contDiffAt) hM_cd,
      abs_mul, abs_of_pos (inv_pos.2 hM0_pos)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.2 hM0_pos.le)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), iteratedDeriv_radial_scaled hn ψ,
      abs_mul, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (noncentralTRadialMoment_nonneg _ _)]
    have hψ1 : |ψ| ≤ 1 := abs_le.2 hψ
    have hθ_le : Real.sqrt (n : ℝ) * ψ * d ≤ Real.sqrt (n : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (n : ℝ) * |ψ| * |d| ≤ Real.sqrt (n : ℝ) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hψ1 (Real.sqrt_nonneg _)) (abs_le.2 hd)
              (abs_nonneg d) (mul_nonneg (Real.sqrt_nonneg _) zero_le_one)
        _ = Real.sqrt (n : ℝ) := by ring
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hB j d hd) (Nat.cast_nonneg _)) ?_
      (mul_nonneg (by positivity) (noncentralTRadialMoment_nonneg _ _))
      (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hψ1 (Real.sqrt_nonneg _)) _)
      (noncentralTRadialMoment_le_of_le _ hθ_le) (noncentralTRadialMoment_nonneg _ _)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  have hneg_mem : -δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  rw [iteratedDeriv_evenLikKernel hn ψ 6 δ, show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |iteratedDeriv 6 (likKernel n ψ) δ + iteratedDeriv 6 (likKernel n ψ) (-δ)|
      ≤ (1 / 2 : ℝ) *
          (|iteratedDeriv 6 (likKernel n ψ) δ| + |iteratedDeriv 6 (likKernel n ψ) (-δ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (C + C) := by linarith [hlik δ hδ, hlik (-δ) hneg_mem]
    _ = C := by ring

/-- **Exact fourth-order Taylor asymptotic for `E_{Rad}[M_n^δ]` (Section 5, "No Free For All")**:
for every `n ≥ 2`, `δ ↦ E_{Y ~ Rad^∞}[tTestLikRatio n δ (U^n)] - (1 + ((n - 1) / 6) * δ ^ 4)`
is `O(δ ^ 6)` as `δ → 0`. -/
theorem integral_tTestLikRatio_rademacher_sub_taylor_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun δ : ℝ ↦
        (∫ ω, tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val)
            ∂rademacherSeqMeasure) -
          (1 + (((n : ℝ) - 1) / 6) * δ ^ 4)) =O[𝓝 0]
      (fun δ : ℝ ↦ δ ^ 6) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨C, _, hC⟩ := exists_bound_sixth_deriv_evenLikKernel hn1
  have hpoint : ∀ ψ ∈ Icc (-1 : ℝ) 1, ∀ δ ∈ Icc (-1 : ℝ) 1,
      |evenLikKernel n ψ δ - taylorWithinEval (evenLikKernel n ψ) 5 univ 0 δ| ≤
        (C / 720) * δ ^ 6 := fun ψ hψ δ hδ ↦ by
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := evenLikKernel n ψ) (n := 5) (M := C)
      (x₀ := 0) (x := δ) (fun _ _ ↦ (contDiff_evenLikKernel hn1 ψ 6).contDiffAt)
      (fun t ht ↦ hC ψ hψ t ((uIoo_subset_uIcc_self.trans
        (uIcc_subset_Icc (by norm_num) hδ)) ht))
    have h720 : ((5 + 1)! : ℝ) = 720 := by norm_num [Nat.factorial]
    have hsq : |δ| ^ 6 = δ ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [show (5 + 1 : ℕ) = 6 from rfl, sub_zero, h720, hsq] at hrem
    linarith [hrem]
  have hint_lik (d : ℝ) :
      Integrable (fun ω ↦ likKernel n (rademacherMean n ω) d) rademacherSeqMeasure := by
    refine (integrable_tTestLikRatio_rademacher n d).congr ?_
    filter_upwards [ae_scaleInvPsi_scaleInvariantObs_eq_rademacherMean hn0] with ω hω
    rw [← likKernel_eq_tTestLikRatio n _ d, hω]
  have hint_even (d : ℝ) :
      Integrable (fun ω ↦ evenLikKernel n (rademacherMean n ω) d) rademacherSeqMeasure :=
    ((hint_lik d).add (hint_lik (-d))).const_mul (1 / 2)
  have heven_int (d : ℝ) :
      (∫ ω, tTestLikRatio n d (fun i : Fin n ↦ scaleInvariantObs ω i.val)
          ∂rademacherSeqMeasure) =
        ∫ ω, evenLikKernel n (rademacherMean n ω) d ∂rademacherSeqMeasure := by
    have h1 : (∫ ω, tTestLikRatio n d (fun i : Fin n ↦ scaleInvariantObs ω i.val)
          ∂rademacherSeqMeasure) =
        ∫ ω, likKernel n (rademacherMean n ω) d ∂rademacherSeqMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_scaleInvPsi_scaleInvariantObs_eq_rademacherMean hn0] with ω hω
      rw [← likKernel_eq_tTestLikRatio n _ d, hω]
    have h2 : (∫ ω, likKernel n (rademacherMean n ω) (-d) ∂rademacherSeqMeasure) =
        ∫ ω, likKernel n (rademacherMean n ω) d ∂rademacherSeqMeasure := by
      have hmeas : Measurable (fun (ω : ℕ → ℝ) i ↦ -ω i) :=
        Measurable.of_eval fun i ↦ measurable_neg.comp (measurable_pi_apply i)
      have hcomp : (fun ω : ℕ → ℝ ↦ likKernel n (rademacherMean n ω) (-d)) =
          fun ω ↦ (fun ω' ↦ likKernel n (rademacherMean n ω') d) (fun i ↦ -ω i) := by
        ext ω; simp [likKernel_neg_psi]
      have hae_neg : AEStronglyMeasurable (fun ω' ↦ likKernel n (rademacherMean n ω') d)
          (rademacherSeqMeasure.map (fun (ω : ℕ → ℝ) i ↦ -ω i)) := by
        rw [rademacherSeqMeasure_map_neg]; exact (hint_lik d).aestronglyMeasurable
      have hmap_eq : (∫ ω, (fun ω' ↦ likKernel n (rademacherMean n ω') d) (fun i ↦ -ω i)
          ∂rademacherSeqMeasure) =
          ∫ ω', likKernel n (rademacherMean n ω') d
            ∂(rademacherSeqMeasure.map (fun (ω : ℕ → ℝ) i ↦ -ω i)) :=
        (integral_map hmeas.aemeasurable hae_neg).symm
      rw [hcomp, hmap_eq, rademacherSeqMeasure_map_neg]
    rw [h1]
    simp_rw [evenLikKernel, integral_const_mul, integral_add (hint_lik d) (hint_lik (-d)), h2]
    ring
  have htaylor_int (d : ℝ) :
      Integrable (fun ω ↦ taylorWithinEval (evenLikKernel n (rademacherMean n ω)) 5 univ 0 d)
        rademacherSeqMeasure ∧
      (∫ ω, taylorWithinEval (evenLikKernel n (rademacherMean n ω)) 5 univ 0 d
          ∂rademacherSeqMeasure) = 1 + (((n : ℝ) - 1) / 6) * d ^ 4 := by
    have hpoly (ω : ℕ → ℝ) := taylorWithinEval_evenLikKernel_five hn1 (rademacherMean n ω) d
    have hint_p (k : ℕ) :
        Integrable (fun ω ↦ rademacherMean n ω ^ k) rademacherSeqMeasure := by
      refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
      filter_upwards [ae_abs_rademacherMean_le_one n] with ω hω
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hω
    have ht2a : Integrable (fun ω ↦ (n : ℝ) ^ 2 * rademacherMean n ω ^ 2 - (n : ℝ))
        rademacherSeqMeasure :=
      ((hint_p 2).const_mul ((n : ℝ) ^ 2)).sub (integrable_const (n : ℝ))
    have ht2 : Integrable (fun ω ↦ ((n : ℝ) ^ 2 * rademacherMean n ω ^ 2 - (n : ℝ)) / 2 * d ^ 2)
        rademacherSeqMeasure := (ht2a.div_const 2).mul_const (d ^ 2)
    have ht4a : Integrable (fun ω ↦ (n : ℝ) ^ 3 * ((n : ℝ) + 2) * rademacherMean n ω ^ 4 -
        6 * (n : ℝ) ^ 3 * rademacherMean n ω ^ 2) rademacherSeqMeasure :=
      ((hint_p 4).const_mul ((n : ℝ) ^ 3 * ((n : ℝ) + 2))).sub
        ((hint_p 2).const_mul (6 * (n : ℝ) ^ 3))
    have ht4b : Integrable (fun ω ↦ (n : ℝ) ^ 3 * ((n : ℝ) + 2) * rademacherMean n ω ^ 4 -
        6 * (n : ℝ) ^ 3 * rademacherMean n ω ^ 2 + 3 * (n : ℝ) ^ 2) rademacherSeqMeasure :=
      ht4a.add (integrable_const (3 * (n : ℝ) ^ 2))
    have ht4 : Integrable (fun ω ↦
        ((n : ℝ) ^ 3 * ((n : ℝ) + 2) * rademacherMean n ω ^ 4 -
          6 * (n : ℝ) ^ 3 * rademacherMean n ω ^ 2 + 3 * (n : ℝ) ^ 2) / 24 * d ^ 4)
        rademacherSeqMeasure := (ht4b.div_const 24).mul_const (d ^ 4)
    have h12 : Integrable (fun ω ↦ 1 + ((n : ℝ) ^ 2 * rademacherMean n ω ^ 2 - (n : ℝ)) / 2 * d ^ 2)
        rademacherSeqMeasure := (integrable_const (1 : ℝ)).add ht2
    refine ⟨by simp_rw [hpoly]; exact h12.add ht4, ?_⟩
    simp_rw [hpoly]
    rw [integral_add h12 ht4, integral_add (integrable_const (1 : ℝ)) ht2,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_mul_const, integral_mul_const, integral_div, integral_div,
      integral_sub ((hint_p 2).const_mul ((n : ℝ) ^ 2)) (integrable_const (n : ℝ)),
      integral_add ht4a (integrable_const (3 * (n : ℝ) ^ 2)),
      integral_sub ((hint_p 4).const_mul ((n : ℝ) ^ 3 * ((n : ℝ) + 2)))
        ((hint_p 2).const_mul (6 * (n : ℝ) ^ 3)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_rademacherMean_sq hn0, integral_rademacherMean_pow_four hn0]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn0).ne'
    field_simp [hn_ne]; ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / 720, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with δ hδ
  rw [heven_int δ, ← (htaylor_int δ).2, ← integral_sub (hint_even δ) (htaylor_int δ).1,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hle_ae : ∀ᵐ ω ∂rademacherSeqMeasure,
      |evenLikKernel n (rademacherMean n ω) δ -
          taylorWithinEval (evenLikKernel n (rademacherMean n ω)) 5 univ 0 δ| ≤
        (C / 720) * δ ^ 6 := by
    filter_upwards [ae_abs_rademacherMean_le_one n] with ω hω
    exact hpoint _ (abs_le.1 hω) δ hδ
  have hbound :
      |∫ ω, evenLikKernel n (rademacherMean n ω) δ -
          taylorWithinEval (evenLikKernel n (rademacherMean n ω)) 5 univ 0 δ
            ∂rademacherSeqMeasure| ≤
        (C / 720) * δ ^ 6 := by
    have hb := (abs_integral_le_integral_abs).trans
      (integral_mono_ae ((hint_even δ).sub (htaylor_int δ).1).abs (integrable_const _) hle_ae)
    simpa [integral_const, probReal_univ] using hb
  have hpow6 : |δ ^ 6| = δ ^ 6 := by
    rw [abs_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
  rwa [hpow6]

/-- **Strict excess over `1` under i.i.d. Rademacher data**: for every `n ≥ 2`, there exists
`δ₀ > 0` such that `1 < E_{Rad}[M_n^δ]` for all `δ ∈ (0, δ₀)`. -/
theorem exists_pos_lt_integral_tTestLikRatio_rademacher {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        1 < ∫ ω, tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val)
          ∂rademacherSeqMeasure := by
  obtain ⟨C, hC⟩ :=
    (Asymptotics.isBigO_iff).1 (integral_tTestLikRatio_rademacher_sub_taylor_isBigO hn)
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨r, hr_pos, hr⟩
  let c : ℝ := ((n : ℝ) - 1) / 6
  have hc_pos : 0 < c := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [c]; linarith
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ₀ : ℝ := min r (Real.sqrt (c / (2 * M)))
  refine ⟨δ₀, lt_min hr_pos (Real.sqrt_pos.2 (by positivity)), fun δ hδ ↦ ?_⟩
  have hbd := hr (show dist δ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2.trans_le (min_le_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbd
  have hδ_sq_lt : δ ^ 2 < c / (2 * M) := by
    calc δ ^ 2 < (Real.sqrt (c / (2 * M))) ^ 2 :=
          sq_lt_sq' (by linarith [hδ.1, Real.sqrt_nonneg (c / (2 * M))])
            (hδ.2.trans_le (min_le_right _ _))
      _ = c / (2 * M) := Real.sq_sqrt (by positivity)
  have hCM : C * δ ^ 2 < c / 2 := by
    calc C * δ ^ 2 ≤ M * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)
      _ < M * (c / (2 * M)) := mul_lt_mul_of_pos_left hδ_sq_lt hM_pos
      _ = c / 2 := by field_simp [hM_pos.ne']
  have hrem_lt : C * |δ ^ 6| < c * δ ^ 4 := by
    rw [abs_of_pos (pow_pos hδ.1 6), show δ ^ 6 = δ ^ 2 * δ ^ 4 by ring, ← mul_assoc]
    calc C * δ ^ 2 * δ ^ 4 < (c / 2) * δ ^ 4 := mul_lt_mul_of_pos_right hCM (pow_pos hδ.1 4)
      _ < c * δ ^ 4 := by linarith [mul_pos hc_pos (pow_pos hδ.1 4)]
  dsimp only [c] at hrem_lt
  linarith [(abs_le.1 hbd).1]

/-- **Fixed-sample failure to be an e-variable**: for every `n ≥ 2`, there exists `δ₀ > 0` such
that for all `δ ∈ (0, δ₀)`, `ω ↦ tTestLikRatio n δ (scaleInvariantObs ω)` is NOT an e-variable
under `rademacherSeqMeasure`. -/
theorem not_isEVariable_tTestLikRatio_rademacher {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        ¬ IsEVariable
            (fun ω ↦ tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val))
            rademacherSeqMeasure := by
  obtain ⟨δ₀, hδ₀, hlt⟩ := exists_pos_lt_integral_tTestLikRatio_rademacher hn
  exact ⟨δ₀, hδ₀, fun δ hδ hev ↦ not_lt_of_ge hev.integral_le_one (hlt δ hδ)⟩

/-- Sequential process version of the scale-invariant `t`-test likelihood ratio `M_n^δ` (`1` for
`n < 2` and `tTestLikRatio n δ (U^n)` for `n ≥ 2`). -/
def tTestLikRatioProcess (δ : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if n < 2 then 1 else tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val)

/-- Unapplied definitional equality for `tTestLikRatioProcess`. -/
theorem tTestLikRatioProcess_def (δ : ℝ) (n : ℕ) :
    tTestLikRatioProcess δ n = fun ω : ℕ → ℝ ↦
      if n < 2 then 1 else tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val) := by
  rfl

/-- Evaluation of `tTestLikRatioProcess` for `n ≥ 2`. -/
@[simp]
theorem tTestLikRatioProcess_of_two_le (δ : ℝ) {n : ℕ} (hn : 2 ≤ n) (ω : ℕ → ℝ) :
    tTestLikRatioProcess δ n ω =
      tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val) := by
  rw [tTestLikRatioProcess_def]; dsimp only; simp [not_lt.2 hn]

/-- **Failure to be an e-process**: for every `n ≥ 2`, there exists `δ₀ > 0` such that for all
`δ ∈ (0, δ₀)`, `tTestLikRatioProcess δ` is NOT an e-process under `rademacherSeqMeasure` in
either `prefixFiltration` of `scaleInvariantObs` or `prefixFiltration rademacherCoord`. -/
theorem not_isEProcess_tTestLikRatioProcess_rademacher {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        ¬ IsEProcess (tTestLikRatioProcess δ)
            (prefixFiltration (fun i Y ↦ scaleInvariantObs Y i) measurable_scaleInvariantObs_coord)
            rademacherSeqMeasure ∧
          ¬ IsEProcess (tTestLikRatioProcess δ)
            (prefixFiltration rademacherCoord measurable_rademacherCoord)
            rademacherSeqMeasure := by
  obtain ⟨δ₀, hδ₀, hnot⟩ := not_isEVariable_tTestLikRatio_rademacher hn
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨fun hep ↦ ?_, fun hep ↦ ?_⟩⟩
  · have hev := hep.isEVariable_apply n
    rw [show tTestLikRatioProcess δ n =
        fun ω ↦ tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val) from
      funext (tTestLikRatioProcess_of_two_le δ hn)] at hev
    exact hnot δ hδ hev
  · have hev := hep.isEVariable_apply n
    rw [show tTestLikRatioProcess δ n =
        fun ω ↦ tTestLikRatio n δ (fun i : Fin n ↦ scaleInvariantObs ω i.val) from
      funext (tTestLikRatioProcess_of_two_le δ hn)] at hev
    exact hnot δ hδ hev

/-- **Failure to be a test supermartingale**: for every `n ≥ 2`, there exists `δ₀ > 0` such that
for all `δ ∈ (0, δ₀)`, `tTestLikRatioProcess δ` is NOT a test supermartingale under
`rademacherSeqMeasure` in either filtration. -/
theorem not_isTestSupermartingale_tTestLikRatioProcess_rademacher {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        ¬ IsTestSupermartingale (tTestLikRatioProcess δ)
            (prefixFiltration (fun i Y ↦ scaleInvariantObs Y i) measurable_scaleInvariantObs_coord)
            rademacherSeqMeasure ∧
          ¬ IsTestSupermartingale (tTestLikRatioProcess δ)
            (prefixFiltration rademacherCoord measurable_rademacherCoord)
            rademacherSeqMeasure := by
  obtain ⟨δ₀, hδ₀, hnot⟩ := not_isEProcess_tTestLikRatioProcess_rademacher hn
  exact ⟨δ₀, hδ₀, fun δ hδ ↦
    ⟨fun hsm ↦ (hnot δ hδ).1 hsm.isEProcess, fun hsm ↦ (hnot δ hδ).2 hsm.isEProcess⟩⟩

end TaylorAndFailure

end Papers.arxiv_2502_04208

end
