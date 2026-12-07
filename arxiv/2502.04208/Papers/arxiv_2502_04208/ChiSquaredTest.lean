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

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Papers.arxiv_2502_04208.MLRFixedSample
public import Papers.arxiv_2502_04208.MainTheorem
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Translation-Invariant $\chi^2$-Test for Normal Variance with Nuisance Mean

This module formalizes Appendix B.1 ("Variance of interest, translation nuisance ($\chi^2$-test)",
`\label{eq:chi-test}`) of Grünwald and Koolen (`arXiv:2502.04208v2`) under standard Lean axioms:

1. **Translation-invariant coarsening and empirical variance `Q_n`**: `diffObs`, `diffObsProcess`,
   and `chiSqStat`, proving translation invariance (`diffObs_add_const`), equivalence with
   `ProbabilityTheory.sampleSumSqDev` (`chiSqStat_eq_sampleSumSqDev`,
   `chiSqStat_diffObs_eq_sampleSumSqDev`), nonnegativity (`chiSqStat_nonneg`), and the central
   `χ²_n` distribution of `Q_n / σ^2` under i.i.d. `N(μ, σ^2)` data
   (`hasLaw_chiSqStat_div_sq_of_iIndepFun`).
2. **Scaled `χ²` densities, exact likelihood ratio, and MLR properties**: `scaledChiSqPDFReal`
   and `negScaledChiSqPDFReal`, proving `\label{eq:chi-test}`
   (`scaledChiSqPDFReal_sq_div_scaledChiSqPDFReal_sq`), the forward MLR property on `s ∈ (0, ∞)`
   (`hasMLRProperty_scaledChiSqPDFReal`), and the reversed-parameter MLR property under
   `θ = -s ∈ (-∞, 0)` and `-Q_n` (`hasMLRProperty_negScaledChiSqPDFReal`).
3. **Neyman–Fisher sufficiency and both one-sided test supermartingale theorems**: verification of
   `HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, and `HasCoordinateDensityLaw` for
   `U_i = Y_i - Y_0` (`hasElementaryCondDensities_chiSqCondDensity`,
   `hasNeymanFisherSufficiency_chiSqCondDensity`, `hasCoordinateDensityLaw_diffObsProcess`),
   yielding test supermartingales on `(σ(U^m))` both when `0 < σ₀ ≤ σPlus` under `0 < σ ≤ σ₀`
   (`isTestSupermartingale_chiSqTest_of_le`) and when `0 < σPlus < σ₀` under `σ₀ ≤ σ`
   (`isTestSupermartingale_chiSqTest_of_ge`).

## Main declarations

- `Papers.arxiv_2502_04208.diffObs`, `Papers.arxiv_2502_04208.diffObsProcess`,
  `Papers.arxiv_2502_04208.diffObs_add_const`, `Papers.arxiv_2502_04208.chiSqStat`,
  `Papers.arxiv_2502_04208.chiSqStat_eq_sampleSumSqDev`,
  `Papers.arxiv_2502_04208.chiSqStat_diffObs_eq_sampleSumSqDev`,
  `Papers.arxiv_2502_04208.hasLaw_chiSqStat_div_sq_of_iIndepFun`.
- `Papers.arxiv_2502_04208.scaledChiSqPDFReal`,
  `Papers.arxiv_2502_04208.scaledChiSqPDFReal_div_scaledChiSqPDFReal`,
  `Papers.arxiv_2502_04208.scaledChiSqPDFReal_sq_div_scaledChiSqPDFReal_sq`,
  `Papers.arxiv_2502_04208.hasMLRProperty_scaledChiSqPDFReal`,
  `Papers.arxiv_2502_04208.negScaledChiSqPDFReal`,
  `Papers.arxiv_2502_04208.hasMLRProperty_negScaledChiSqPDFReal`.
- `Papers.arxiv_2502_04208.chiSqStepMeasure`, `Papers.arxiv_2502_04208.chiSqStepSupp`,
  `Papers.arxiv_2502_04208.chiSqNuisanceFactor`, `Papers.arxiv_2502_04208.chiSqJointDensity`,
  `Papers.arxiv_2502_04208.chiSqCondDensity`,
  `Papers.arxiv_2502_04208.jointLR_chiSqCondDensity_eq_chiTest`,
  `Papers.arxiv_2502_04208.hasElementaryCondDensities_chiSqCondDensity`,
  `Papers.arxiv_2502_04208.hasNeymanFisherSufficiency_chiSqCondDensity`,
  `Papers.arxiv_2502_04208.hasCoordinateDensityLaw_diffObsProcess`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_chiSqTest_of_le`,
  `Papers.arxiv_2502_04208.isTestMartingale_chiSqTest_at_null`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_chiSqTest_of_ge`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Appendix B.1):

- Coarsening `U_i = Y_i - Y_1` and statistic `Q_n = ∑_{i=1}^n U_i^2 - (1/n)(∑_{i=1}^n U_i)^2`:
  `diffObs`, `diffObs_add_const`, `chiSqStat`, `chiSqStat_diffObs_eq_sampleSumSqDev`,
  `hasLaw_chiSqStat_div_sq_of_iIndepFun`.
- Eq. (10) (`\label{eq:chi-test}`) likelihood ratio and scaled `χ²` density ratio:
  `scaledChiSqPDFReal`, `scaledChiSqPDFReal_sq_div_scaledChiSqPDFReal_sq`,
  `hasMLRProperty_scaledChiSqPDFReal`, `jointLR_chiSqCondDensity_eq_chiTest`.
- Sufficiency factorization and both one-sided supermartingale conclusions:
  `hasNeymanFisherSufficiency_chiSqCondDensity`, `isTestSupermartingale_chiSqTest_of_le`,
  `hasMLRProperty_negScaledChiSqPDFReal`, `isTestSupermartingale_chiSqTest_of_ge`.
-/

public section

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

/-! ### Translation-Invariant Coarsening and Empirical Variance `Q_n` -/

section CoarseningAndStatistic

/-- Translation-invariant difference coarsening `(diffObs Y) i = Y i - Y 0` (0-indexed version of
`U_i = Y_i - Y_1`). -/
@[expose] def diffObs (Y : ℕ → ℝ) (i : ℕ) : ℝ := Y i - Y 0

lemma diffObs_def (Y : ℕ → ℝ) (i : ℕ) : diffObs Y i = Y i - Y 0 := rfl
@[simp, grind =] lemma diffObs_apply (Y : ℕ → ℝ) (i : ℕ) : diffObs Y i = Y i - Y 0 := rfl
@[grind =] lemma diffObs_zero (Y : ℕ → ℝ) : diffObs Y 0 = 0 := sub_self (Y 0)

/-- Adding a constant shift `c` to every observation leaves `diffObs` invariant. -/
@[simp] theorem diffObs_add_const (Y : ℕ → ℝ) (c : ℝ) : diffObs (fun i ↦ Y i + c) = diffObs Y := by
  funext i; simp [diffObs]

lemma diffObs_add_const_apply (Y : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    diffObs (fun j ↦ Y j + c) i = diffObs Y i := by simp [diffObs]

/-- Stochastic-process lift of `diffObs`: `diffObsProcess Y i ω = Y i ω - Y 0 ω`. -/
@[expose] def diffObsProcess {Ω : Type*} (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  diffObs (fun k ↦ Y k ω) i

lemma diffObsProcess_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    diffObsProcess Y i ω = Y i ω - Y 0 ω := rfl

@[simp, grind =] lemma diffObsProcess_apply {Ω : Type*} (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    diffObsProcess Y i ω = Y i ω - Y 0 ω := rfl

@[grind =] lemma diffObsProcess_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω) :
    diffObsProcess Y 0 ω = 0 := sub_self (Y 0 ω)

lemma measurable_diffObsProcess {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (i : ℕ) : Measurable (diffObsProcess Y i) := (hY i).sub (hY 0)

/-- Unnormalized empirical variance `Q_m(u) = ∑ i, u i ^ 2 - (1 / (n + 1)) * (∑ i, u i) ^ 2`
for sample size `m = n + 1`. -/
@[expose] def chiSqStat (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2

lemma chiSqStat_def (n : ℕ) (u : Fin (n + 1) → ℝ) :
    chiSqStat n u = ∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2 := rfl

@[simp, grind =] lemma chiSqStat_apply (n : ℕ) (u : Fin (n + 1) → ℝ) :
    chiSqStat n u = ∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2 := rfl

@[fun_prop] lemma measurable_chiSqStat (n : ℕ) : Measurable (chiSqStat n) := by
  change Measurable fun u : Fin (n + 1) → ℝ ↦ ∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2
  fun_prop

/-- `chiSqStat n u` equals the residual sum of squared deviations
`ProbabilityTheory.sampleSumSqDev u` on `Fin (n + 1) → ℝ`. -/
theorem chiSqStat_eq_sampleSumSqDev (n : ℕ) (u : Fin (n + 1) → ℝ) :
    chiSqStat n u = ProbabilityTheory.sampleSumSqDev u := by
  rw [chiSqStat_apply, ProbabilityTheory.sum_sq_eq_sumSqDev_add_mul_sampleMean_sq u,
    ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]; ring

/-- Evaluating `chiSqStat n` on the difference-coarsened prefix equals
`ProbabilityTheory.sampleSumSqDev` on the raw sample prefix. -/
theorem chiSqStat_diffObs_eq_sampleSumSqDev (n : ℕ) (Y : ℕ → ℝ) :
    chiSqStat n (fun i : Fin (n + 1) ↦ diffObs Y i.val) =
      ProbabilityTheory.sampleSumSqDev (fun i : Fin (n + 1) ↦ Y i.val) := by
  rw [chiSqStat_eq_sampleSumSqDev,
    show (fun i : Fin (n + 1) ↦ diffObs Y i.val) = fun i : Fin (n + 1) ↦ Y i.val + (-Y 0) by
      ext i; simp [diffObs, sub_eq_add_neg],
    ProbabilityTheory.sampleSumSqDev_add_const]

lemma chiSqStat_nonneg (n : ℕ) (u : Fin (n + 1) → ℝ) : 0 ≤ chiSqStat n u := by
  rw [chiSqStat_eq_sampleSumSqDev]; exact ProbabilityTheory.sampleSumSqDev_nonneg u

theorem chiSqStat_add_const (n : ℕ) (u : Fin (n + 1) → ℝ) (c : ℝ) :
    chiSqStat n (fun i ↦ u i + c) = chiSqStat n u := by
  rw [chiSqStat_eq_sampleSumSqDev, chiSqStat_eq_sampleSumSqDev,
    ProbabilityTheory.sampleSumSqDev_add_const]

theorem chiSqStat_const_mul (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) :
    chiSqStat n (fun i ↦ c * u i) = c ^ 2 * chiSqStat n u := by
  rw [chiSqStat_eq_sampleSumSqDev, chiSqStat_eq_sampleSumSqDev,
    ProbabilityTheory.sampleSumSqDev_const_mul]

theorem chiSqStat_eq_zero_iff_eq (n : ℕ) (u : Fin (n + 1) → ℝ) :
    chiSqStat n u = 0 ↔ ∀ i j, u i = u j := by
  rw [chiSqStat_eq_sampleSumSqDev, ProbabilityTheory.sampleSumSqDev_eq_zero_iff_eq]

/-- **Distributional law of `Q_n / σ^2`**: for i.i.d. `Y_i ~ N(μ, σ^2)` (`σ > 0`) and sample size
`m = n + 1`, the standardized empirical variance `chiSqStat n (U_0, ..., U_n) / σ^2` has central
`χ²_n` law `chiSquaredMeasure (n : ℝ)`. -/
theorem hasLaw_chiSqStat_div_sq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (n : ℕ) :
    HasLaw (fun ω ↦ chiSqStat n (fun i : Fin (n + 1) ↦ diffObsProcess Y i.val ω) / σ ^ 2)
      (chiSquaredMeasure (n : ℝ)) P := by
  have hlaw := ProbabilityTheory.hasLaw_sampleSumSqDev_div_sq_of_iIndepFun
    (ι := Fin (n + 1)) hσ (hind.precomp Fin.val_injective) (fun i ↦ hY i.val)
  rw [show ((Fintype.card (Fin (n + 1)) : ℝ) - 1) = (n : ℝ) by simp] at hlaw
  refine hlaw.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; congr 1; exact chiSqStat_diffObs_eq_sampleSumSqDev n (fun k ↦ Y k ω)

end CoarseningAndStatistic

/-! ### Scaled `χ²` Density, Exact Likelihood Ratio, and MLR Properties -/

section ScaledChiSquared

/-- Lebesgue density `f_{χ²(ν, s)}(q) = (1 / s) * f_{χ²_ν}(q / s)` on `(0, ∞)` (supported strictly
on `Ioi 0`) of a `χ²_ν` random variable scaled by `s > 0`. -/
@[expose] def scaledChiSqPDFReal (ν s q : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x ↦ (1 / s) * chiSquaredPDFReal ν (x / s)) q

lemma scaledChiSqPDFReal_def (ν s q : ℝ) :
    scaledChiSqPDFReal ν s q =
      (Ioi (0 : ℝ)).indicator (fun x ↦ (1 / s) * chiSquaredPDFReal ν (x / s)) q := rfl

@[simp, grind =] lemma scaledChiSqPDFReal_of_pos {ν s q : ℝ} (hq : 0 < q) :
    scaledChiSqPDFReal ν s q = (1 / s) * chiSquaredPDFReal ν (q / s) := Set.indicator_of_mem hq _

@[simp, grind =] lemma scaledChiSqPDFReal_of_nonpos {ν s q : ℝ} (hq : q ≤ 0) :
    scaledChiSqPDFReal ν s q = 0 := Set.indicator_of_notMem (not_lt.2 hq) _

@[fun_prop] lemma measurable_scaledChiSqPDFReal (ν s : ℝ) : Measurable (scaledChiSqPDFReal ν s) :=
  (((measurable_chiSquaredPDFReal ν).comp (measurable_id.div_const s)).const_mul
    (1 / s)).indicator measurableSet_Ioi

lemma scaledChiSqPDFReal_nonneg {ν s : ℝ} (hν : 0 ≤ ν) (hs : 0 < s) (q : ℝ) :
    0 ≤ scaledChiSqPDFReal ν s q := by
  by_cases hq : 0 < q
  · rw [scaledChiSqPDFReal_of_pos hq]
    exact mul_nonneg (by positivity) (chiSquaredPDFReal_nonneg hν _)
  · rw [scaledChiSqPDFReal_of_nonpos (not_lt.1 hq)]

lemma scaledChiSqPDFReal_of_pos_eq {ν s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    scaledChiSqPDFReal ν s q =
      (1 / s) * ((q / s) ^ (ν / 2 - 1) * Real.exp (-(q / s) / 2) /
        (2 ^ (ν / 2) * Real.Gamma (ν / 2))) := by
  rw [scaledChiSqPDFReal_of_pos hq, chiSquaredPDFReal_of_nonneg (div_nonneg hq.le hs.le)]

lemma scaledChiSqPDFReal_pos {ν s q : ℝ} (hν : 0 < ν) (hs : 0 < s) (hq : 0 < q) :
    0 < scaledChiSqPDFReal ν s q := by
  rw [scaledChiSqPDFReal_of_pos_eq hs hq]
  have hpow := Real.rpow_pos_of_pos (div_pos hq hs) (ν / 2 - 1)
  have hexp := Real.exp_pos (-(q / s) / 2)
  have htwo := Real.rpow_pos_of_pos zero_lt_two (ν / 2)
  have hgam := Real.Gamma_pos_of_pos (half_pos hν)
  positivity

/-- Scaling a `chiSquaredMeasure ν` (`ν > 0`) by `s > 0` yields the measure with Lebesgue density
`scaledChiSqPDFReal ν s`. -/
theorem map_const_mul_chiSquaredMeasure {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    (chiSquaredMeasure ν).map (fun x ↦ s * x) =
      volume.withDensity fun q ↦ ENNReal.ofReal (scaledChiSqPDFReal ν s q) := by
  rw [chiSquaredMeasure_eq_withDensity hν]
  have hsmul : ENNReal.ofReal s • Measure.map (s * ·) (volume : Measure ℝ) = volume := by
    simpa [abs_of_pos hs] using Real.smul_map_volume_mul_left hs.ne'
  have hs_ne : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hs_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  ext B hB
  rw [Measure.map_apply (measurable_const_mul s) hB,
    withDensity_apply _ ((measurable_const_mul s) hB), withDensity_apply _ hB]
  have h1 : ENNReal.ofReal s * ∫⁻ x in (s * ·) ⁻¹' B, chiSquaredPDF ν x ∂volume =
      ∫⁻ q in B, chiSquaredPDF ν (q / s) ∂volume := by
    rw [← lintegral_indicator ((measurable_const_mul s) hB), ← lintegral_indicator hB]
    have hind_eq : ∀ x : ℝ, ((s * ·) ⁻¹' B).indicator (chiSquaredPDF ν) x =
        B.indicator (fun q ↦ chiSquaredPDF ν (q / s)) (s * x) := fun x ↦ by
      by_cases hx : s * x ∈ B
      · rw [indicator_of_mem (show x ∈ (s * ·) ⁻¹' B from hx), indicator_of_mem hx,
          mul_div_cancel_left₀ x hs.ne']
      · rw [indicator_of_notMem (show x ∉ (s * ·) ⁻¹' B from hx), indicator_of_notMem hx]
    have hm_ind : Measurable (B.indicator fun q ↦ chiSquaredPDF ν (q / s)) :=
      ((measurable_chiSquaredPDF ν).comp (measurable_id.div_const s)).indicator hB
    rw [lintegral_congr hind_eq, ← lintegral_map hm_ind (measurable_const_mul s)]
    simpa only [lintegral_smul_measure, smul_eq_mul] using congrArg
      (fun μ : Measure ℝ ↦ ∫⁻ q, B.indicator (fun r ↦ chiSquaredPDF ν (r / s)) q ∂μ) hsmul
  have h2 : ∫⁻ x in (s * ·) ⁻¹' B, chiSquaredPDF ν x ∂volume =
      ∫⁻ q in B, (ENNReal.ofReal s)⁻¹ * chiSquaredPDF ν (q / s) ∂volume := by
    rw [lintegral_const_mul' (ENNReal.ofReal s)⁻¹ (fun q ↦ chiSquaredPDF ν (q / s))
      (ENNReal.inv_ne_top.2 hs_ne)]
    calc ∫⁻ x in (s * ·) ⁻¹' B, chiSquaredPDF ν x ∂volume
        = ((ENNReal.ofReal s)⁻¹ * ENNReal.ofReal s) *
            ∫⁻ x in (s * ·) ⁻¹' B, chiSquaredPDF ν x ∂volume := by
          rw [ENNReal.inv_mul_cancel hs_ne hs_top, one_mul]
      _ = (ENNReal.ofReal s)⁻¹ * ∫⁻ q in B, chiSquaredPDF ν (q / s) ∂volume := by
          rw [mul_assoc, h1]
  rw [h2]
  have hae_pos : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ 0 := by
    rw [ae_iff]; convert Real.volume_singleton (a := (0 : ℝ)) using 2; ext q; simp
  refine lintegral_congr_ae (ae_restrict_of_ae (hae_pos.mono fun q hq0 ↦ ?_))
  dsimp only
  by_cases hq : 0 < q
  · rw [scaledChiSqPDFReal_of_pos hq, chiSquaredPDF_eq_ofReal,
      ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hs]
  · have hq_neg : q < 0 := lt_of_le_of_ne (not_lt.1 hq) hq0
    rw [scaledChiSqPDFReal_of_nonpos hq_neg.le,
      chiSquaredPDF_of_neg (div_neg_of_neg_of_pos hq_neg hs), mul_zero, ENNReal.ofReal_zero]

lemma isProbabilityMeasure_withDensity_scaledChiSqPDFReal {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    IsProbabilityMeasure
      (volume.withDensity fun q ↦ ENNReal.ofReal (scaledChiSqPDFReal ν s q)) := by
  rw [← map_const_mul_chiSquaredMeasure hν hs]
  have : IsProbabilityMeasure (chiSquaredMeasure ν) := isProbabilityMeasure_chiSquaredMeasure hν.le
  exact ⟨by rw [Measure.map_apply (measurable_const_mul s) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Under i.i.d. `Y_i ~ N(μ, s)` (`s > 0`) and `1 ≤ n`, the unnormalized empirical variance
`chiSqStat n (U_0, ..., U_n)` has Lebesgue density `scaledChiSqPDFReal n s`. -/
theorem hasLaw_chiSqStat_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {μ s : ℝ} (hs : 0 < s) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨s, hs.le⟩) P) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ chiSqStat n (fun i : Fin (n + 1) ↦ diffObsProcess Y i.val ω))
      (volume.withDensity fun q ↦ ENNReal.ofReal (scaledChiSqPDFReal n s q)) P := by
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.2 hs
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hY' : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨√s ^ 2, sq_nonneg √s⟩) P := fun i ↦ by
    have hnn : (⟨√s ^ 2, sq_nonneg √s⟩ : ℝ≥0) = ⟨s, hs.le⟩ := NNReal.coe_injective hsq
    have hYi := hY i
    rwa [← hnn] at hYi
  have hdiv := hasLaw_chiSqStat_div_sq_of_iIndepFun hsqrt_pos hind hY' n
  rw [hsq] at hdiv
  have hmap : Measure.map (fun x ↦ s * x) (chiSquaredMeasure (n : ℝ)) =
      volume.withDensity fun q ↦ ENNReal.ofReal (scaledChiSqPDFReal n s q) :=
    map_const_mul_chiSquaredMeasure (by positivity : (0 : ℝ) < n) hs
  have hmul := (HasLaw.mk (measurable_const_mul s).aemeasurable hmap).fun_comp hdiv
  refine hmul.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  field_simp [hs.ne']

/-- **General scaled-`χ²` density ratio identity**: for `ν > 0`, `s₀ > 0`, `sPlus > 0`, and `q > 0`,
`scaledChiSqPDFReal ν sPlus q / scaledChiSqPDFReal ν s₀ q =
(s₀ / sPlus) ^ (ν / 2) * Real.exp ((1 / 2) * (1 / s₀ - 1 / sPlus) * q)`. -/
theorem scaledChiSqPDFReal_div_scaledChiSqPDFReal {ν s₀ sPlus q : ℝ}
    (hν : 0 < ν) (hs₀ : 0 < s₀) (hsPlus : 0 < sPlus) (hq : 0 < q) :
    scaledChiSqPDFReal ν sPlus q / scaledChiSqPDFReal ν s₀ q =
      (s₀ / sPlus) ^ (ν / 2) * Real.exp ((1 / 2) * (1 / s₀ - 1 / sPlus) * q) := by
  have hfac : ∀ s : ℝ, 0 < s →
      scaledChiSqPDFReal ν s q =
        (s ^ (-(ν / 2)) * q ^ (ν / 2 - 1) / (2 ^ (ν / 2) * Real.Gamma (ν / 2))) *
          Real.exp (-(q / s) / 2) := fun s hs ↦ by
    rw [scaledChiSqPDFReal_of_pos_eq hs hq, Real.div_rpow hq.le hs.le]
    have hpow : (1 / s) * (s ^ (ν / 2 - 1))⁻¹ = s ^ (-(ν / 2)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
      congr 1; ring
    calc (1 / s) * ((q ^ (ν / 2 - 1) / s ^ (ν / 2 - 1)) * Real.exp (-(q / s) / 2) /
            (2 ^ (ν / 2) * Real.Gamma (ν / 2)))
        = (((1 / s) * (s ^ (ν / 2 - 1))⁻¹) * q ^ (ν / 2 - 1) /
            (2 ^ (ν / 2) * Real.Gamma (ν / 2))) * Real.exp (-(q / s) / 2) := by ring
      _ = (s ^ (-(ν / 2)) * q ^ (ν / 2 - 1) / (2 ^ (ν / 2) * Real.Gamma (ν / 2))) *
            Real.exp (-(q / s) / 2) := by rw [hpow]
  rw [hfac sPlus hsPlus, hfac s₀ hs₀]
  have hq_ne : q ^ (ν / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have hden_ne : (2 : ℝ) ^ (ν / 2) * Real.Gamma (ν / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hsPlus_ne : sPlus ^ (-(ν / 2)) ≠ 0 := (Real.rpow_pos_of_pos hsPlus _).ne'
  have hs₀_ne : s₀ ^ (-(ν / 2)) ≠ 0 := (Real.rpow_pos_of_pos hs₀ _).ne'
  have hscale : sPlus ^ (-(ν / 2)) / s₀ ^ (-(ν / 2)) = (s₀ / sPlus) ^ (ν / 2) := by
    rw [Real.rpow_neg hsPlus.le, Real.rpow_neg hs₀.le, inv_div_inv,
      Real.div_rpow hs₀.le hsPlus.le]
  have hexp : Real.exp (-(q / sPlus) / 2) / Real.exp (-(q / s₀) / 2) =
      Real.exp ((1 / 2) * (1 / s₀ - 1 / sPlus) * q) := by
    rw [← Real.exp_sub]; congr 1; ring
  calc ((sPlus ^ (-(ν / 2)) * q ^ (ν / 2 - 1) / (2 ^ (ν / 2) * Real.Gamma (ν / 2))) *
          Real.exp (-(q / sPlus) / 2)) /
        ((s₀ ^ (-(ν / 2)) * q ^ (ν / 2 - 1) / (2 ^ (ν / 2) * Real.Gamma (ν / 2))) *
          Real.exp (-(q / s₀) / 2))
      = (sPlus ^ (-(ν / 2)) / s₀ ^ (-(ν / 2))) *
          (Real.exp (-(q / sPlus) / 2) / Real.exp (-(q / s₀) / 2)) := by
        field_simp [hq_ne, hden_ne, hsPlus_ne, hs₀_ne]
    _ = (s₀ / sPlus) ^ (ν / 2) * Real.exp ((1 / 2) * (1 / s₀ - 1 / sPlus) * q) := by
        rw [hscale, hexp]

/-- **Exact `χ²`-test likelihood ratio formula (`\label{eq:chi-test}`)**: for `1 ≤ n`, `σ₀ > 0`,
`σPlus > 0`, and `q > 0`,
`scaledChiSqPDFReal n (σPlus ^ 2) q / scaledChiSqPDFReal n (σ₀ ^ 2) q =
(σ₀ / σPlus) ^ n * Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * q)`. -/
theorem scaledChiSqPDFReal_sq_div_scaledChiSqPDFReal_sq {n : ℕ} (hn : 1 ≤ n)
    {σ₀ σPlus q : ℝ} (hσ₀ : 0 < σ₀) (hσPlus : 0 < σPlus) (hq : 0 < q) :
    scaledChiSqPDFReal n (σPlus ^ 2) q / scaledChiSqPDFReal n (σ₀ ^ 2) q =
      (σ₀ / σPlus) ^ n * Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [scaledChiSqPDFReal_div_scaledChiSqPDFReal hn_pos
    (sq_pos_of_pos hσ₀) (sq_pos_of_pos hσPlus) hq]
  congr 1
  have hdiv : σ₀ ^ 2 / σPlus ^ 2 = (σ₀ / σPlus) ^ (2 : ℝ) := by rw [← div_pow, Real.rpow_two]
  rw [hdiv, ← Real.rpow_mul (div_nonneg hσ₀.le hσPlus.le), ← Real.rpow_natCast (σ₀ / σPlus) n]
  congr 1; ring

/-- **Forward MLR property of scaled `χ²` densities**: for every `1 ≤ n`, the scaled `χ²_n`
density family `s ↦ scaledChiSqPDFReal n s` on `Δ = Ioi 0` with support `S = Ioi 0` and
Lebesgue reference measure `volume` satisfies `HasMLRProperty`. -/
theorem hasMLRProperty_scaledChiSqPDFReal {n : ℕ} (hn : 1 ≤ n) :
    HasMLRProperty (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) volume (fun s q ↦ scaledChiSqPDFReal n s q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨measurableSet_Ioi, fun s _ ↦ measurable_scaledChiSqPDFReal n s,
    fun s hs q hq ↦ scaledChiSqPDFReal_pos hn_pos hs hq,
    fun _ _ q hq ↦ scaledChiSqPDFReal_of_nonpos (not_lt.1 hq),
    fun s hs ↦ isProbabilityMeasure_withDensity_scaledChiSqPDFReal hn_pos hs,
    fun s₀ hs₀ sPlus hsPlus hle q₁ hq₁ q₂ hq₂ hq₁₂ ↦ ?_⟩
  dsimp only
  rw [scaledChiSqPDFReal_div_scaledChiSqPDFReal hn_pos hs₀ hsPlus hq₁,
    scaledChiSqPDFReal_div_scaledChiSqPDFReal hn_pos hs₀ hsPlus hq₂]
  have hslope : 0 ≤ (1 / 2) * (1 / s₀ - 1 / sPlus) := by
    have hinv := one_div_le_one_div_of_le hs₀ hle; linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hq₁₂ hslope))
    (Real.rpow_nonneg (div_nonneg hs₀.le hsPlus.le) _)

/-- When `0 < sPlus ≤ s₀`, the density ratio `q ↦ scaledChiSqPDFReal n sPlus q /
scaledChiSqPDFReal n s₀ q` is antitone on `Ioi 0`. -/
theorem antitoneOn_scaledChiSqPDFReal_div_of_le {n : ℕ} (hn : 1 ≤ n) {s₀ sPlus : ℝ}
    (hs₀ : 0 < s₀) (hsPlus : 0 < sPlus) (hle : sPlus ≤ s₀) :
    AntitoneOn (fun q ↦ scaledChiSqPDFReal n sPlus q / scaledChiSqPDFReal n s₀ q)
      (Ioi (0 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  dsimp only
  rw [scaledChiSqPDFReal_div_scaledChiSqPDFReal hn_pos hs₀ hsPlus hq₁,
    scaledChiSqPDFReal_div_scaledChiSqPDFReal hn_pos hs₀ hsPlus hq₂]
  have hslope : (1 / 2) * (1 / s₀ - 1 / sPlus) ≤ 0 := by
    have hinv := one_div_le_one_div_of_le hsPlus hle; linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hq₁₂ hslope))
    (Real.rpow_nonneg (div_nonneg hs₀.le hsPlus.le) _)

private lemma map_neg_withDensity_ofReal {f : ℝ → ℝ} (hf : Measurable f) :
    (volume.withDensity fun q ↦ ENNReal.ofReal (f q)).map (fun x : ℝ ↦ -x) =
      volume.withDensity fun t ↦ ENNReal.ofReal (f (-t)) := by
  ext B hB
  rw [Measure.map_apply measurable_neg hB, withDensity_apply _ (measurable_neg hB),
    withDensity_apply _ hB, ← lintegral_indicator (measurable_neg hB), ← lintegral_indicator hB]
  have hind_eq : ∀ x : ℝ, (Neg.neg ⁻¹' B).indicator (fun q ↦ ENNReal.ofReal (f q)) x =
      B.indicator (fun t ↦ ENNReal.ofReal (f (-t))) (-x) := fun x ↦ by
    by_cases hx : -x ∈ B
    · rw [indicator_of_mem (show x ∈ Neg.neg ⁻¹' B from hx), indicator_of_mem hx, neg_neg]
    · rw [indicator_of_notMem (show x ∉ Neg.neg ⁻¹' B from hx), indicator_of_notMem hx]
  rw [lintegral_congr hind_eq,
    ← lintegral_map (f := B.indicator fun t ↦ ENNReal.ofReal (f (-t)))
      ((hf.comp measurable_neg).ennreal_ofReal.indicator hB) measurable_neg,
    Measure.map_neg_eq_self]

/-- Reflected scaled-`χ²` density `negScaledChiSqPDFReal ν θ t = scaledChiSqPDFReal ν (-θ) (-t)`
for negative parameter `θ = -s < 0` and negated statistic `t = -q < 0`. -/
@[expose] def negScaledChiSqPDFReal (ν θ t : ℝ) : ℝ := scaledChiSqPDFReal ν (-θ) (-t)

lemma negScaledChiSqPDFReal_def (ν θ t : ℝ) :
    negScaledChiSqPDFReal ν θ t = scaledChiSqPDFReal ν (-θ) (-t) := rfl

@[simp, grind =] lemma negScaledChiSqPDFReal_apply (ν θ t : ℝ) :
    negScaledChiSqPDFReal ν θ t = scaledChiSqPDFReal ν (-θ) (-t) := rfl

/-- **Reversed-parameter MLR property under `θ = -s` and `t = -q`**: for every `1 ≤ n`, the
reflected scaled `χ²_n` density family `θ ↦ negScaledChiSqPDFReal n θ` on `Δ = Iio 0` with support
`S = Iio 0` and Lebesgue reference measure `volume` satisfies `HasMLRProperty`. -/
theorem hasMLRProperty_negScaledChiSqPDFReal {n : ℕ} (hn : 1 ≤ n) :
    HasMLRProperty (Iio (0 : ℝ)) (Iio (0 : ℝ)) volume (fun θ t ↦ negScaledChiSqPDFReal n θ t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨measurableSet_Iio,
    fun θ _ ↦ (measurable_scaledChiSqPDFReal n (-θ)).comp measurable_neg,
    fun θ hθ t ht ↦ scaledChiSqPDFReal_pos hn_pos (neg_pos.2 hθ) (neg_pos.2 ht),
    fun _ _ t ht ↦ scaledChiSqPDFReal_of_nonpos (neg_nonpos.2 (not_lt.1 ht)),
    fun θ hθ ↦ ?_,
    fun θ₀ hθ₀ θPlus hθPlus hle t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
  · dsimp only [negScaledChiSqPDFReal_apply]
    have hprob := isProbabilityMeasure_withDensity_scaledChiSqPDFReal hn_pos (neg_pos.2 hθ)
    exact ⟨by rw [← map_neg_withDensity_ofReal (measurable_scaledChiSqPDFReal n (-θ)),
      Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · dsimp only [negScaledChiSqPDFReal_apply]
    exact antitoneOn_scaledChiSqPDFReal_div_of_le hn (neg_pos.2 hθ₀) (neg_pos.2 hθPlus)
      (neg_le_neg hle) (neg_pos.2 ht₂) (neg_pos.2 ht₁) (neg_le_neg ht₁₂)

end ScaledChiSquared

/-! ### Neyman–Fisher Sufficiency Factorization for `U_i = Y_i - Y_0` -/

section SufficiencyFactorization

/-- Coordinate reference measure for the coarsened process `U_i = Y_i - Y_0`: `Measure.dirac 0`
at coordinate `0` (since `U_0 = 0`) and `volume` at every subsequent coordinate `i ≥ 1`. -/
@[expose] def chiSqStepMeasure : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | _ + 1 => volume

/-- One-step conditional support for `U_i = Y_i - Y_0`: `{0}` at step `0`, and
`{x | 0 < chiSqStat (k + 1) (Fin.snoc uPrev x)}` at step `k + 1`. -/
@[expose] def chiSqStepSupp : ∀ n, (Fin n → ℝ) → Set ℝ
  | 0, _ => {0}
  | k + 1, uPrev => {x : ℝ | 0 < chiSqStat (k + 1) (Fin.snoc uPrev x)}

/-- `s`-independent nuisance density factor `q_n(u)` in the Neyman–Fisher factorization of the
joint density of `(U_0, ..., U_n)` (`1` at `n = 0`, and
`(2^(n/2) * Gamma(n/2)) / ((2π)^(n/2) * √(n + 1)) * Q_n(u)^(1 - n/2)` for `n ≥ 1`). -/
@[expose] def chiSqNuisanceFactor : ∀ n, (Fin (n + 1) → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, u =>
    (2 ^ ((k + 1 : ℝ) / 2) * Real.Gamma ((k + 1 : ℝ) / 2)) /
        ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1)) *
      (chiSqStat (k + 1) u) ^ (1 - ((k + 1 : ℝ) / 2))

/-- Closed-form joint density of `(U_0, ..., U_n)` under variance parameter `s > 0` supported on
`suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (n + 1)`. -/
@[expose] def chiSqJointDensity (s : ℝ) : ∀ n, (Fin (n + 1) → ℝ) → ℝ
  | 0, u => ({u : Fin 1 → ℝ | u 0 = 0}).indicator (fun _ ↦ (1 : ℝ)) u
  | k + 1, u =>
    (suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)).indicator
      (fun v ↦ (s ^ (-(k + 1 : ℝ) / 2) /
          ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
        Real.exp (-chiSqStat (k + 1) v / (2 * s))) u

/-- Elementary one-step conditional density of `U_n` given `(U_0, ..., U_{n-1})` under variance
`s > 0`. -/
@[expose] def chiSqCondDensity (s : ℝ) : ∀ n, (Fin n → ℝ) → ℝ → ℝ
  | 0, _, uNext => ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) uNext
  | k + 1, uPrev, uNext =>
    (suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)).indicator
      (fun v ↦ chiSqJointDensity s (k + 1) v / chiSqJointDensity s k uPrev)
      (Fin.snoc uPrev uNext)

/-- Sequential sufficient statistic `T_n` (`0` at `n = 0`, `chiSqStat n u` for `n ≥ 1`). -/
@[expose] def chiSqSeqStat : ∀ n, (Fin (n + 1) → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, u => chiSqStat (k + 1) u

/-- Support of `chiSqSeqStat n` (`{0}` at `n = 0`, `Ioi 0` for `n ≥ 1`). -/
@[expose] def chiSqSeqSuppStat : ℕ → Set ℝ
  | 0 => {0}
  | _ + 1 => Ioi 0

/-- Reference measure for `chiSqSeqStat n` (`Measure.dirac 0` at `n = 0`, `volume` for `n ≥ 1`). -/
@[expose] def chiSqSeqStatMeasure : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | _ + 1 => volume

/-- Density of `chiSqSeqStat n` (`1_{{0}}` at `n = 0`, `scaledChiSqPDFReal n s` for `n ≥ 1`). -/
@[expose] def chiSqSeqStatDensity : ℕ → ℝ → ℝ → ℝ
  | 0, _ => ({0} : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  | k + 1, s => scaledChiSqPDFReal (k + 1 : ℕ) s

private lemma fin_init_cons {n : ℕ} (a : ℝ) (w : Fin (n + 1) → ℝ) :
    Fin.init (Fin.cons (α := fun _ ↦ ℝ) a w) = Fin.cons a (Fin.init w) := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => simp [Fin.init, Fin.castSucc_succ]

lemma mem_suppJoint_chiSqStepSupp_one_iff (u : Fin 1 → ℝ) :
    u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp 1 ↔ u 0 = 0 := by
  rw [mem_suppJoint_succ]; simp [chiSqStepSupp]

private lemma chiSqStat_cons_zero_pos {k : ℕ} {w : Fin (k + 1) → ℝ} (hw0 : w 0 ≠ 0) :
    0 < chiSqStat (k + 1) (Fin.cons (0 : ℝ) w) := by
  let u : Fin (k + 2) → ℝ := Fin.cons (0 : ℝ) w
  have hne : ¬ ∀ i j : Fin (k + 2), u i = u j := by
    intro hall; have h01 := hall 0 1; dsimp [u] at h01; exact hw0 h01.symm
  have hnz : chiSqStat (k + 1) u ≠ 0 := by rwa [ne_eq, chiSqStat_eq_zero_iff_eq]
  exact lt_of_le_of_ne (chiSqStat_nonneg (k + 1) u) hnz.symm

/-- Characterization of `Fin.cons 0 w ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)`:
it holds iff `w 0 ≠ 0`. -/
lemma mem_suppJoint_chiSqStepSupp_cons_iff :
    ∀ (k : ℕ) (w : Fin (k + 1) → ℝ),
      Fin.cons (0 : ℝ) w ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) ↔ w 0 ≠ 0
  | 0, w => by
    let u : Fin 2 → ℝ := Fin.cons (0 : ℝ) w
    change u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp 2 ↔ w 0 ≠ 0
    rw [mem_suppJoint_succ, mem_suppJoint_chiSqStepSupp_one_iff]
    change (0 : ℝ) = 0 ∧ 0 < chiSqStat 1 (Fin.snoc (Fin.init u) (u (Fin.last 1))) ↔ w 0 ≠ 0
    rw [Fin.snoc_init_self]
    refine ⟨fun h hw0 ↦ ?_, fun hw0 ↦ ⟨rfl, chiSqStat_cons_zero_pos hw0⟩⟩
    have hzero : chiSqStat 1 u = 0 :=
      (chiSqStat_eq_zero_iff_eq 1 u).2 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u, hw0]
    linarith [h.2]
  | k + 1, w => by
    let u : Fin (k + 3) → ℝ := Fin.cons (0 : ℝ) w
    change u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 3) ↔ w 0 ≠ 0
    rw [mem_suppJoint_succ]
    change Fin.init u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) ∧
      0 < chiSqStat (k + 2) (Fin.snoc (Fin.init u) (u (Fin.last (k + 2)))) ↔ w 0 ≠ 0
    rw [Fin.snoc_init_self, show Fin.init u = Fin.cons (0 : ℝ) (Fin.init w) from fin_init_cons 0 w,
      mem_suppJoint_chiSqStepSupp_cons_iff k (Fin.init w)]
    exact ⟨fun h ↦ h.1, fun hw0 ↦ ⟨hw0, chiSqStat_cons_zero_pos hw0⟩⟩

lemma suppJoint_chiSqStepSupp_init_of_succ {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (n + 1)) :
    Fin.init u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp n :=
  (mem_suppJoint_succ.1 hu).1

lemma chiSqStat_pos_of_mem_suppJoint {k : ℕ} {u : Fin (k + 2) → ℝ}
    (hu : u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)) :
    0 < chiSqStat (k + 1) u := by
  have hlast : 0 < chiSqStat (k + 1) (Fin.snoc (Fin.init u) (u (Fin.last (k + 1)))) :=
    (mem_suppJoint_succ.1 hu).2
  rwa [Fin.snoc_init_self] at hlast

lemma measurableSet_suppJoint_chiSqStepSupp :
    ∀ n, MeasurableSet (suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp n)
  | 0 => MeasurableSet.univ
  | 1 => by
    have heq : suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp 1 = {u : Fin 1 → ℝ | u 0 = 0} := by
      ext u; exact mem_suppJoint_chiSqStepSupp_one_iff u
    rw [heq]; exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0)
  | k + 2 => by
    have heq : suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) =
        {u : Fin (k + 2) → ℝ |
          Fin.init u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 1) ∧
            0 < chiSqStat (k + 1) u} := by
      ext u; rw [mem_suppJoint_succ]
      change Fin.init u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 1) ∧
        0 < chiSqStat (k + 1) (Fin.snoc (Fin.init u) (u (Fin.last (k + 1)))) ↔ _
      rw [Fin.snoc_init_self]; rfl
    rw [heq]
    have hinit_meas : Measurable (Fin.init : (Fin (k + 2) → ℝ) → Fin (k + 1) → ℝ) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
    exact ((measurableSet_suppJoint_chiSqStepSupp (k + 1)).preimage hinit_meas).inter
      (measurableSet_Ioi.preimage (measurable_chiSqStat (k + 1)))

lemma chiSqJointDensity_pos_of_mem {s : ℝ} (hs : 0 < s) :
    ∀ {n : ℕ} {u : Fin (n + 1) → ℝ},
      u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (n + 1) → 0 < chiSqJointDensity s n u
  | 0, u, hu => by rw [mem_suppJoint_chiSqStepSupp_one_iff] at hu; simp [chiSqJointDensity, hu]
  | k + 1, u, hu => by
    dsimp only [chiSqJointDensity]; rw [Set.indicator_of_mem hu]
    have hspow : 0 < s ^ (-(k + 1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
    have hpi : 0 < (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hsq : 0 < Real.sqrt ((k + 1 : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hexp : 0 < Real.exp (-chiSqStat (k + 1) u / (2 * s)) := Real.exp_pos _
    exact mul_pos (div_pos hspow (mul_pos hpi hsq)) hexp

lemma chiSqJointDensity_eq_zero_of_notMem (s : ℝ) :
    ∀ {n : ℕ} {u : Fin (n + 1) → ℝ},
      u ∉ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (n + 1) → chiSqJointDensity s n u = 0
  | 0, u, hu => by
    rw [mem_suppJoint_chiSqStepSupp_one_iff] at hu; simp [chiSqJointDensity, hu]
  | k + 1, u, hu => by dsimp only [chiSqJointDensity]; exact Set.indicator_of_notMem hu _

lemma chiSqJointDensity_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    0 ≤ chiSqJointDensity s n u := by
  by_cases hu : u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (n + 1)
  · exact (chiSqJointDensity_pos_of_mem hs hu).le
  · simp [chiSqJointDensity_eq_zero_of_notMem s hu]

lemma measurable_chiSqJointDensity (s : ℝ) :
    ∀ n, Measurable (chiSqJointDensity s n)
  | 0 =>
    measurable_const.indicator
      ((measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0))
  | k + 1 => by
    change Measurable ((suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)).indicator _)
    refine Measurable.indicator ?_ (measurableSet_suppJoint_chiSqStepSupp (k + 2))
    fun_prop

/-- Exact telescoping identity:
`fJoint (E := fun _ ↦ ℝ) chiSqCondDensity s (n + 1) u = chiSqJointDensity s n u`
for every `s > 0` and every `u : Fin (n + 1) → ℝ`. -/
theorem fJoint_chiSqCondDensity_succ {s : ℝ} (hs : 0 < s) :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ),
      fJoint (E := fun _ ↦ ℝ) chiSqCondDensity s (n + 1) u = chiSqJointDensity s n u
  | 0, u => by rw [fJoint_succ, fJoint_zero, one_mul]; rfl
  | k + 1, u => by
    rw [fJoint_succ, fJoint_chiSqCondDensity_succ hs k (Fin.init u)]
    dsimp only [chiSqCondDensity]
    rw [Fin.snoc_init_self]
    by_cases hu : u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)
    · rw [Set.indicator_of_mem hu, mul_div_cancel₀ _
        (chiSqJointDensity_pos_of_mem hs (suppJoint_chiSqStepSupp_init_of_succ hu)).ne']
    · rw [Set.indicator_of_notMem hu, mul_zero, chiSqJointDensity_eq_zero_of_notMem s hu]

/-- **Joint likelihood ratio on `(U_0, ..., U_n)` (`\label{eq:chi-test}`)**: for `n ≥ 1`, `σ₀ > 0`,
`σPlus > 0`, and `u ∈ suppJoint chiSqStepSupp (n + 1)`,
`jointLR chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2) (n + 1) u =
(σ₀ / σPlus) ^ n * Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * chiSqStat n u)`. -/
theorem jointLR_chiSqCondDensity_eq_chiTest {k : ℕ} {σ₀ σPlus : ℝ}
    (hσ₀ : 0 < σ₀) (hσPlus : 0 < σPlus) {u : Fin (k + 2) → ℝ}
    (hu : u ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)) :
    jointLR (E := fun _ ↦ ℝ) chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2) (k + 2) u =
      (σ₀ / σPlus) ^ (k + 1) *
        Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * chiSqStat (k + 1) u) := by
  rw [jointLR_def, fJoint_chiSqCondDensity_succ (sq_pos_of_pos hσPlus),
    fJoint_chiSqCondDensity_succ (sq_pos_of_pos hσ₀)]
  dsimp only [chiSqJointDensity]
  rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
  have hden_ne : (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.sqrt_pos.2 (by positivity)).ne'
  have hsPlus_ne : (σPlus ^ 2) ^ (-(k + 1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (sq_pos_of_pos hσPlus) _).ne'
  have hs₀_ne : (σ₀ ^ 2) ^ (-(k + 1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (sq_pos_of_pos hσ₀) _).ne'
  have hpow : (σPlus ^ 2) ^ (-(k + 1 : ℝ) / 2) / (σ₀ ^ 2) ^ (-(k + 1 : ℝ) / 2) =
      (σ₀ / σPlus) ^ (k + 1) := by
    have h1 : ∀ σ : ℝ, 0 < σ → (σ ^ 2) ^ (-(k + 1 : ℝ) / 2) = (σ ^ (k + 1))⁻¹ := fun σ hσ ↦ by
      rw [← Real.rpow_two σ, ← Real.rpow_mul hσ.le, ← Real.rpow_natCast σ (k + 1),
        ← Real.rpow_neg hσ.le]
      congr 1; push_cast; ring
    rw [h1 σPlus hσPlus, h1 σ₀ hσ₀, inv_div_inv, div_pow]
  have hexp : Real.exp (-chiSqStat (k + 1) u / (2 * σPlus ^ 2)) /
      Real.exp (-chiSqStat (k + 1) u / (2 * σ₀ ^ 2)) =
      Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * chiSqStat (k + 1) u) := by
    rw [← Real.exp_sub]; congr 1; ring
  calc (((σPlus ^ 2) ^ (-(k + 1 : ℝ) / 2) /
          ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
        Real.exp (-chiSqStat (k + 1) u / (2 * σPlus ^ 2))) /
      (((σ₀ ^ 2) ^ (-(k + 1 : ℝ) / 2) /
          ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
        Real.exp (-chiSqStat (k + 1) u / (2 * σ₀ ^ 2)))
      = ((σPlus ^ 2) ^ (-(k + 1 : ℝ) / 2) / (σ₀ ^ 2) ^ (-(k + 1 : ℝ) / 2)) *
          (Real.exp (-chiSqStat (k + 1) u / (2 * σPlus ^ 2)) /
            Real.exp (-chiSqStat (k + 1) u / (2 * σ₀ ^ 2))) := by
        field_simp [hden_ne, hsPlus_ne, hs₀_ne]
    _ = (σ₀ / σPlus) ^ (k + 1) *
          Real.exp ((1 / 2) * (1 / σ₀ ^ 2 - 1 / σPlus ^ 2) * chiSqStat (k + 1) u) := by
        rw [hpow, hexp]

/-- Elementary conditional-density regularity for `chiSqCondDensity` on `Δ = Ioi 0`. -/
theorem hasElementaryCondDensities_chiSqCondDensity :
    HasElementaryCondDensities (E := fun _ ↦ ℝ) (Ioi (0 : ℝ)) chiSqStepSupp chiSqCondDensity := by
  refine ⟨measurableSet_suppJoint_chiSqStepSupp, fun s _ n ↦ ?_, fun s hs n uPrev uNext ↦ ?_,
    fun s hs n uPrev huPrev uNext huNext ↦ ?_, fun s _ n uPrev _ uNext huNext ↦ ?_⟩
  · cases n with
    | zero =>
      exact measurable_const.indicator ((measurableSet_singleton (0 : ℝ)).preimage measurable_snd)
    | succ k =>
      have hsnoc : Measurable fun p : (Fin (k + 1) → ℝ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 := by
        refine Measurable.of_eval fun j ↦ ?_
        cases j using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact measurable_snd
        | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst
      exact (((measurable_chiSqJointDensity s (k + 1)).comp hsnoc).div
        ((measurable_chiSqJointDensity s k).comp measurable_fst)).indicator
        ((measurableSet_suppJoint_chiSqStepSupp (k + 2)).preimage hsnoc)
  · cases n with
    | zero => exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) uNext
    | succ k =>
      exact Set.indicator_nonneg (fun _ _ ↦
        div_nonneg (chiSqJointDensity_nonneg hs (k + 1) _) (chiSqJointDensity_nonneg hs k _)) _
  · cases n with
    | zero => rw [mem_singleton_iff.1 huNext]; simp [chiSqCondDensity]
    | succ k =>
      have hsnoc : Fin.snoc uPrev uNext ∈ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) :=
        snoc_mem_suppJoint.2 ⟨huPrev, huNext⟩
      dsimp only [chiSqCondDensity]
      rw [Set.indicator_of_mem hsnoc]
      exact div_pos (chiSqJointDensity_pos_of_mem hs hsnoc) (chiSqJointDensity_pos_of_mem hs huPrev)
  · cases n with
    | zero => dsimp only [chiSqCondDensity]; exact Set.indicator_of_notMem huNext _
    | succ k =>
      have hnot : Fin.snoc uPrev uNext ∉ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) :=
        fun h ↦ huNext (snoc_mem_suppJoint.1 h).2
      dsimp only [chiSqCondDensity]
      exact Set.indicator_of_notMem hnot _

/-- **Neyman–Fisher sufficiency factorization for the translation-invariant `χ²`-test**:
on `Δ = Ioi 0`, `chiSqSeqStat` is a sufficient MLR statistic with density `chiSqSeqStatDensity`
and nuisance factor `chiSqNuisanceFactor`. -/
theorem hasNeymanFisherSufficiency_chiSqCondDensity :
    HasNeymanFisherSufficiency (E := fun _ ↦ ℝ) (Ioi (0 : ℝ)) chiSqStepSupp chiSqCondDensity
      chiSqSeqStat chiSqSeqSuppStat chiSqSeqStatMeasure chiSqSeqStatDensity
      chiSqNuisanceFactor := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n u hu ↦ ?_, fun s hs n u hu ↦ ?_⟩
  · cases n with
    | zero => exact measurable_const
    | succ k => exact measurable_chiSqStat (k + 1)
  · cases n with
    | zero =>
      exact (hasMLRStatistic_const_zero (P := fun _ ↦ Measure.dirac 0)
        (fun _ _ ↦ inferInstance)).hasMLRProperty
    | succ k => exact hasMLRProperty_scaledChiSqPDFReal (Nat.succ_pos k)
  · cases n with
    | zero => simp [chiSqNuisanceFactor]
    | succ k =>
      dsimp only [chiSqNuisanceFactor]
      have hq_pos := chiSqStat_pos_of_mem_suppJoint hu
      have hnum : 0 < 2 ^ ((k + 1 : ℝ) / 2) * Real.Gamma ((k + 1 : ℝ) / 2) :=
        mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
          (Real.Gamma_pos_of_pos (half_pos (by positivity)))
      have hden : 0 < (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 (by positivity))
      have hrpow := Real.rpow_pos_of_pos hq_pos (1 - ((k + 1 : ℝ) / 2))
      positivity
  · cases n with
    | zero =>
      rw [fJoint_chiSqCondDensity_succ hs 0 u]
      rw [mem_suppJoint_chiSqStepSupp_one_iff] at hu
      simp [chiSqJointDensity, chiSqSeqStatDensity, chiSqSeqStat, chiSqNuisanceFactor, hu]
    | succ k =>
      rw [fJoint_chiSqCondDensity_succ hs (k + 1) u]
      have hq_pos := chiSqStat_pos_of_mem_suppJoint hu
      dsimp only [chiSqJointDensity, chiSqSeqStatDensity, chiSqSeqStat, chiSqNuisanceFactor]
      rw [Set.indicator_of_mem hu, scaledChiSqPDFReal_of_pos_eq hs hq_pos,
        Real.div_rpow hq_pos.le hs.le]
      have hgam_ne : (2 : ℝ) ^ ((k + 1 : ℝ) / 2) * Real.Gamma ((k + 1 : ℝ) / 2) ≠ 0 :=
        mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
          (Real.Gamma_pos_of_pos (half_pos (by positivity))).ne'
      have hs_pow : (1 / s) * (s ^ (((k + 1 : ℝ) / 2) - 1))⁻¹ = s ^ (-(k + 1 : ℝ) / 2) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
        congr 1; ring
      have hq_pow : (chiSqStat (k + 1) u) ^ (((k + 1 : ℝ) / 2) - 1) *
          (chiSqStat (k + 1) u) ^ (1 - ((k + 1 : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add hq_pos]
        have hexp0 : (((k + 1 : ℝ) / 2) - 1) + (1 - ((k + 1 : ℝ) / 2)) = 0 := by ring
        rw [hexp0, Real.rpow_zero]
      have hneg_eq : -chiSqStat (k + 1) u / (2 * s) = -(chiSqStat (k + 1) u / s) / 2 := by ring
      have hlhs_eq :
          (s ^ (-(k + 1 : ℝ) / 2) /
              ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
            Real.exp (-chiSqStat (k + 1) u / (2 * s)) =
          ((1 / s) * (s ^ (((k + 1 : ℝ) / 2) - 1))⁻¹ /
              ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
            Real.exp (-chiSqStat (k + 1) u / (2 * s)) *
            ((chiSqStat (k + 1) u) ^ (((k + 1 : ℝ) / 2) - 1) *
              (chiSqStat (k + 1) u) ^ (1 - ((k + 1 : ℝ) / 2))) := by
        rw [hs_pow, hq_pow, mul_one]
      rw [hlhs_eq, hneg_eq, Nat.cast_add_one k,
        div_eq_mul_inv (chiSqStat (k + 1) u ^ (((k + 1 : ℝ) / 2) - 1))]
      field_simp [hgam_ne]

/-- Negated conditional density for the reversed-parameterization `θ = -s ∈ Iio 0`. -/
@[expose] def negChiSqCondDensity (θ : ℝ) : ∀ n, (Fin n → ℝ) → ℝ → ℝ :=
  chiSqCondDensity (-θ)

/-- Negated sequential sufficient statistic (`0` at `n = 0`, `-chiSqStat n u` for `n ≥ 1`). -/
@[expose] def negChiSqSeqStat : ∀ n, (Fin (n + 1) → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, u => -chiSqStat (k + 1) u

/-- Support of `negChiSqSeqStat n` (`{0}` at `n = 0`, `Iio 0` for `n ≥ 1`). -/
@[expose] def negChiSqSeqSuppStat : ℕ → Set ℝ
  | 0 => {0}
  | _ + 1 => Iio 0

/-- Reflected statistic density (`1_{{0}}` at `n = 0`, `negScaledChiSqPDFReal n θ` for `n ≥ 1`). -/
@[expose] def negChiSqSeqStatDensity : ℕ → ℝ → ℝ → ℝ
  | 0, _ => ({0} : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  | k + 1, θ => negScaledChiSqPDFReal (k + 1 : ℕ) θ

theorem hasElementaryCondDensities_negChiSqCondDensity :
    HasElementaryCondDensities (E := fun _ ↦ ℝ) (Iio (0 : ℝ)) chiSqStepSupp
      negChiSqCondDensity := by
  have h := hasElementaryCondDensities_chiSqCondDensity
  refine ⟨h.1, fun θ hθ n ↦ h.2.1 (-θ) (neg_pos.2 hθ) n,
    fun θ hθ n uPrev uNext ↦ h.2.2.1 (-θ) (neg_pos.2 hθ) n uPrev uNext,
    fun θ hθ n uPrev huPrev uNext huNext ↦
      h.2.2.2.1 (-θ) (neg_pos.2 hθ) n uPrev huPrev uNext huNext,
    fun θ hθ n uPrev huPrev uNext huNext ↦
      h.2.2.2.2 (-θ) (neg_pos.2 hθ) n uPrev huPrev uNext huNext⟩

theorem hasNeymanFisherSufficiency_negChiSqCondDensity :
    HasNeymanFisherSufficiency (E := fun _ ↦ ℝ) (Iio (0 : ℝ)) chiSqStepSupp negChiSqCondDensity
      negChiSqSeqStat negChiSqSeqSuppStat chiSqSeqStatMeasure negChiSqSeqStatDensity
      chiSqNuisanceFactor := by
  have hNF := hasNeymanFisherSufficiency_chiSqCondDensity
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, hNF.2.2.1, fun θ hθ n u hu ↦ ?_⟩
  · cases n with
    | zero => exact measurable_const
    | succ k => exact (measurable_chiSqStat (k + 1)).neg
  · cases n with
    | zero =>
      exact (hasMLRStatistic_const_zero (P := fun _ ↦ Measure.dirac 0)
        (fun _ _ ↦ inferInstance)).hasMLRProperty
    | succ k => exact hasMLRProperty_negScaledChiSqPDFReal (Nat.succ_pos k)
  · have hfac := hNF.2.2.2 (-θ) (neg_pos.2 hθ) n u hu
    cases n with
    | zero => exact hfac
    | succ k =>
      dsimp only [negChiSqSeqStatDensity, negScaledChiSqPDFReal, negChiSqSeqStat]
      rw [neg_neg]; exact hfac

end SufficiencyFactorization

/-! ### Gaussian Coordinate Density Law and One-Sided Test Supermartingales -/

section CoordinateLawAndSupermartingales

private lemma isProbabilityMeasure_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : Measurable X) (h : HasLaw X (gaussianReal μ v) P) : IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (gaussianReal μ v) := instIsProbabilityMeasureGaussianReal μ v
  exact ⟨by rw [← preimage_univ, ← Measure.map_apply hX MeasurableSet.univ, h.map_eq, measure_univ]⟩

private lemma sigmaFinite_gaussianReal (μ : ℝ) (v : ℝ≥0) : SigmaFinite (gaussianReal μ v) := by
  have : IsProbabilityMeasure (gaussianReal μ v) := instIsProbabilityMeasureGaussianReal μ v
  infer_instance

private lemma piFinSuccAbove_zero_symm_eq_cons {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (a, w) =
      Fin.cons a w := by
  ext j
  cases j using Fin.cases with
  | zero => simp [MeasurableEquiv.piFinSuccAbove]
  | succ i => simp [MeasurableEquiv.piFinSuccAbove]

private lemma lintegral_prod_gaussianPDFReal_add {s : ℝ} (hs : 0 < s) (μ : ℝ)
    (k : ℕ) (w : Fin (k + 1) → ℝ) :
    ∫⁻ y₀ : ℝ,
        ENNReal.ofReal (gaussianPDFReal μ ⟨s, hs.le⟩ y₀) *
          ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ ⟨s, hs.le⟩ (w j + y₀)) =
      ENNReal.ofReal
        ((s ^ (-(k + 1 : ℝ) / 2) /
            ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
          Real.exp (-chiSqStat (k + 1) (Fin.cons (0 : ℝ) w) / (2 * s))) := by
  let u : Fin (k + 2) → ℝ := Fin.cons (0 : ℝ) w
  let v : ℝ≥0 := ⟨s, hs.le⟩
  let vm : ℝ≥0 := ⟨s / ((k + 2 : ℕ) : ℝ), by positivity⟩
  have hvm_ne : vm ≠ 0 := by
    intro h0
    have hcoe : (vm : ℝ) = 0 := congrArg NNReal.toReal h0
    have hpos : (0 : ℝ) < s / ((k + 2 : ℕ) : ℝ) := by positivity
    change s / ((k + 2 : ℕ) : ℝ) = 0 at hcoe; linarith
  let C : ℝ := (s ^ (-(k + 1 : ℝ) / 2) /
      ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
    Real.exp (-chiSqStat (k + 1) u / (2 * s))
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le _)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))) (Real.exp_nonneg _)
  have hpt : ∀ y₀ : ℝ,
      ENNReal.ofReal (gaussianPDFReal μ v y₀) *
          ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀)) =
        ENNReal.ofReal C * ENNReal.ofReal (gaussianPDFReal (μ - sampleMean u) vm y₀) := by
    intro y₀
    have hprod_fin :
        ENNReal.ofReal (gaussianPDFReal μ v y₀) *
            ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀)) =
          ∏ i : Fin (k + 2), ENNReal.ofReal (gaussianPDFReal μ v (u i + y₀)) := by
      rw [Fin.prod_univ_succ (n := k + 1)]; simp [u]
    rw [hprod_fin,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg μ v (u i + y₀)),
      ← ENNReal.ofReal_mul hC_nn]
    congr 1
    have hprod_real :
        (∏ i : Fin (k + 2), gaussianPDFReal μ v (u i + y₀)) =
          ((√(2 * Real.pi * s))⁻¹) ^ (k + 2) *
            Real.exp (-(∑ i : Fin (k + 2), (u i - (μ - y₀)) ^ 2) / (2 * s)) := by
      simp_rw [gaussianPDFReal_def]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      refine congrArg (fun x ↦ ((√(2 * Real.pi * s))⁻¹) ^ (k + 2) * Real.exp (x / (2 * s)))
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    rw [hprod_real, ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add u (μ - y₀),
      ← chiSqStat_eq_sampleSumSqDev (k + 1) u, Fintype.card_fin]
    have hexp_split :
        Real.exp (-(chiSqStat (k + 1) u + ((k + 2 : ℕ) : ℝ) * (sampleMean u - (μ - y₀)) ^ 2) /
            (2 * s)) =
          Real.exp (-chiSqStat (k + 1) u / (2 * s)) *
            Real.exp (-(y₀ - (μ - sampleMean u)) ^ 2 / (2 * (s / ((k + 2 : ℕ) : ℝ)))) := by
      rw [← Real.exp_add]; congr 1
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hs.ne', hk2]; ring
    rw [hexp_split]
    have hpref :
        ((√(2 * Real.pi * s))⁻¹) ^ (k + 2) =
          (s ^ (-(k + 1 : ℝ) / 2) /
              ((2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * Real.sqrt ((k + 1 : ℝ) + 1))) *
            (√(2 * Real.pi * (s / ((k + 2 : ℕ) : ℝ))))⁻¹ := by
      have h1 : (√(2 * Real.pi * s)) ^ (k + 2) =
          (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) * s ^ ((k + 1 : ℝ) / 2) *
            √(2 * Real.pi * (s / ((k + 2 : ℕ) : ℝ))) * √((k + 1 : ℝ) + 1) := by
        rw [pow_succ, Real.sqrt_mul (by positivity), mul_pow,
          show √(2 * Real.pi) ^ (k + 1) = (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring,
          show √s ^ (k + 1) = s ^ ((k + 1 : ℝ) / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
            congr 1; push_cast; ring,
          show √(2 * Real.pi) * √s =
              √(2 * Real.pi * (s / ((k + 2 : ℕ) : ℝ))) * √((k + 1 : ℝ) + 1) by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            congr 1
            have hk : ((k + 1 : ℝ) + 1) ≠ 0 := by positivity
            have hk2 : ((k + 2 : ℕ) : ℝ) = (k + 1 : ℝ) + 1 := by push_cast; ring
            rw [hk2]; field_simp [hk]]
        ring
      rw [inv_pow, h1, show -(k + 1 : ℝ) / 2 = -((k + 1 : ℝ) / 2) by ring, Real.rpow_neg hs.le]
      have hpi_ne : (2 * Real.pi) ^ ((k + 1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hs_ne : s ^ ((k + 1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hsqrt_ne : √(2 * Real.pi * (s / ((k + 2 : ℕ) : ℝ))) ≠ 0 :=
        (Real.sqrt_pos.2 (by positivity)).ne'
      have hsqrtk_ne : √((k + 1 : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp [hpi_ne, hs_ne, hsqrt_ne, hsqrtk_ne]
    rw [gaussianPDFReal_def]
    change ((√(2 * Real.pi * s))⁻¹) ^ (k + 2) *
          (Real.exp (-chiSqStat (k + 1) u / (2 * s)) *
            Real.exp (-(y₀ - (μ - sampleMean u)) ^ 2 / (2 * (s / ((k + 2 : ℕ) : ℝ))))) =
        C * ((√(2 * Real.pi * (s / ((k + 2 : ℕ) : ℝ))))⁻¹ *
          Real.exp (-(y₀ - (μ - sampleMean u)) ^ 2 / (2 * (s / ((k + 2 : ℕ) : ℝ)))))
    rw [hpref]; dsimp only [C]; ring
  rw [lintegral_congr hpt,
    lintegral_const_mul _ (measurable_gaussianPDFReal (μ - sampleMean u) vm).ennreal_ofReal,
    ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (μ - sampleMean u) hvm_ne, mul_one]

private lemma volume_pi_cons_notMem_suppJoint_eq_zero (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))
      {w : Fin (k + 1) → ℝ |
        Fin.cons (0 : ℝ) w ∉ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)} = 0 := by
  have heq : {w : Fin (k + 1) → ℝ |
      Fin.cons (0 : ℝ) w ∉ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2)} =
      {w : Fin (k + 1) → ℝ | w 0 = 0} := by
    ext w
    change Fin.cons (0 : ℝ) w ∉ suppJoint (E := fun _ ↦ ℝ) chiSqStepSupp (k + 2) ↔ w 0 = 0
    rw [mem_suppJoint_chiSqStepSupp_cons_iff, not_not]
  rw [heq]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) 0
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) ⁻¹'
      (({0} : Set ℝ) ×ˢ (univ : Set (Fin k → ℝ))) = {w : Fin (k + 1) → ℝ | w 0 = 0} := by
    ext w; simp [MeasurableEquiv.piFinSuccAbove]
  rw [← hpre, hmp.measure_preimage
      ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma map_diffTail_pi_gaussianReal {s : ℝ} (hs : 0 < s) (μ : ℝ) (k : ℕ) :
    ((gaussianReal μ ⟨s, hs.le⟩).prod
        (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ ⟨s, hs.le⟩)).map
        (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ fun j : Fin (k + 1) ↦ p.2 j - p.1) =
      (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)).withDensity
        fun w ↦ ENNReal.ofReal (chiSqJointDensity s (k + 1) (Fin.cons (0 : ℝ) w)) := by
  let v : ℝ≥0 := ⟨s, hs.le⟩
  have hv_ne : v ≠ 0 := by
    intro h0; have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0; change s = 0 at hcoe; linarith
  have : ∀ _ : Fin (k + 1), SigmaFinite (gaussianReal μ v) :=
    fun _ ↦ sigmaFinite_gaussianReal μ v
  let volPi : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ : Fin (k + 1) ↦ volume
  let diffTail : ℝ × (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun p j ↦ p.2 j - p.1
  have hdiff_meas : Measurable diffTail :=
    Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst
  ext B hB
  rw [Measure.map_apply hdiff_meas hB, Measure.prod_apply (hdiff_meas hB), withDensity_apply _ hB]
  have hinner_eq : ∀ y₀ : ℝ,
      (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ v) (Prod.mk y₀ ⁻¹' (diffTail ⁻¹' B)) =
        ∫⁻ w : Fin (k + 1) → ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
          ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀)) ∂volPi := by
    intro y₀
    have hshift :
        (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ v).map
          (fun (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) ↦ (fun r ↦ r - y₀) (x j)) =
          Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal (μ - y₀) v := by
      rw [Measure.pi_map_pi (f := fun _ r ↦ r - y₀)
        fun _ : Fin (k + 1) ↦ (measurable_id.sub_const y₀).aemeasurable]
      simp_rw [gaussianReal_map_sub_const]
    have hpre_eq : Prod.mk y₀ ⁻¹' (diffTail ⁻¹' B) =
        (fun x : Fin (k + 1) → ℝ ↦ fun j ↦ x j - y₀) ⁻¹' B := rfl
    rw [hpre_eq,
      ← Measure.map_apply (Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub_const y₀) hB,
      hshift]
    have h1 : gaussianReal (μ - y₀) v =
        volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal μ v (x + y₀)) := by
      rw [gaussianReal_of_var_ne_zero (μ - y₀) hv_ne]
      congr 1; funext x; rw [gaussianPDF_def, gaussianPDFReal_add]
    have hpi_dens : (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal (μ - y₀) v) =
        volPi.withDensity
          fun w ↦ ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀)) := by
      simp_rw [h1]
      exact TauCeti.pi_withDensity (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))
        (fun _ ↦
          ((measurable_gaussianPDFReal μ v).comp (measurable_id.add_const y₀)).ennreal_ofReal)
    rw [hpi_dens, withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ B <;> simp [hw]
  rw [lintegral_congr hinner_eq]
  have hmeas_prod : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
        ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (p.2 j + p.1)) := by
    refine ((measurable_const.indicator hB).comp measurable_snd).mul
      (Finset.measurable_prod _ fun j _ ↦ ?_)
    have hm : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) ↦ p.2 j + p.1 :=
      ((measurable_pi_apply j).comp measurable_snd).add measurable_fst
    exact ((measurable_gaussianPDFReal μ v).comp hm).ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero μ hv_ne]
  simp_rw [gaussianPDF_def]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDFReal μ v).ennreal_ofReal
      (Measurable.lintegral_prod_right' hmeas_prod)]
  have hpull :
      (∫⁻ y₀ : ℝ, ENNReal.ofReal (gaussianPDFReal μ v y₀) *
          ∫⁻ w : Fin (k + 1) → ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
            ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀)) ∂volPi) =
        ∫⁻ y₀ : ℝ, ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (gaussianPDFReal μ v y₀) *
          (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
            ∏ j : Fin (k + 1), ENNReal.ofReal (gaussianPDFReal μ v (w j + y₀))) ∂volPi :=
    lintegral_congr fun y₀ ↦
      (lintegral_const_mul' (ENNReal.ofReal (gaussianPDFReal μ v y₀)) _ ENNReal.ofReal_ne_top).symm
  simp only [Pi.mul_apply]
  rw [hpull, lintegral_lintegral_swap
      (((measurable_gaussianPDFReal μ v).ennreal_ofReal.comp measurable_fst).mul
        hmeas_prod).aemeasurable,
    ← lintegral_indicator hB]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.2 (volume_pi_cons_notMem_suppJoint_eq_zero k)] with w hw
  by_cases hwB : w ∈ B
  · rw [indicator_of_mem hwB, indicator_of_mem hwB]
    simp only [one_mul]
    rw [lintegral_prod_gaussianPDFReal_add hs μ k w]
    dsimp only [chiSqJointDensity]; rw [Set.indicator_of_mem hw]
  · simp [hwB]

private instance instSigmaFiniteChiSqStepMeasure (n : ℕ) : SigmaFinite (chiSqStepMeasure n) := by
  cases n with
  | zero => exact (inferInstance : SigmaFinite (Measure.dirac (0 : ℝ)))
  | succ _ => exact (inferInstance : SigmaFinite (volume : Measure ℝ))

private lemma isProbabilityMeasure_infinitePi_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (gaussianReal μ v) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal μ v
  infer_instance

private lemma iIndepFun_infinitePi_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    iIndepFun (fun i (y : ℕ → ℝ) ↦ y i) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (gaussianReal μ v) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal μ v
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma infinitePi_gaussianReal_eval (μ : ℝ) (v : ℝ≥0) (i : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v).map (fun y : ℕ → ℝ ↦ y i) =
      gaussianReal μ v := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (gaussianReal μ v) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal μ v
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal μ v) i

private lemma infinitePi_gaussianReal_proj (μ : ℝ) (v : ℝ≥0) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v).map
        (fun y : ℕ → ℝ ↦ fun i : Fin m ↦ y i.val) =
      Measure.pi fun _ : Fin m ↦ gaussianReal μ v := by
  have : ∀ _ : Fin m, SigmaFinite (gaussianReal μ v) := fun _ ↦ sigmaFinite_gaussianReal μ v
  exact (((iIndepFun_infinitePi_gaussianReal μ v).precomp Fin.val_injective).hasLaw_pi
    fun (i : Fin m) ↦
      ⟨(measurable_pi_apply i.val).aemeasurable,
        infinitePi_gaussianReal_eval μ v i.val⟩).map_eq

private def canonicalGaussianPi (μ s : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ ⟨max s 0, le_max_right s 0⟩

private lemma canonicalGaussianPi_eq {μ s : ℝ} (hs : 0 < s) :
    canonicalGaussianPi μ s = Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ ⟨s, hs.le⟩ := by
  have hmax : (⟨max s 0, le_max_right s 0⟩ : ℝ≥0) = ⟨s, hs.le⟩ :=
    NNReal.coe_injective (max_eq_left hs.le)
  dsimp only [canonicalGaussianPi]; simp_rw [hmax]

private lemma map_prefixObs_diffObs_infinitePi_gaussianReal {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    ∀ n : ℕ,
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ ⟨s, hs.le⟩).map
          (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) n) =
        (Measure.pi fun i : Fin n ↦ chiSqStepMeasure i.val).withDensity
          fun u ↦ ENNReal.ofReal (fJoint (E := fun _ ↦ ℝ) chiSqCondDensity s n u)
  | 0 => by
    let v : ℝ≥0 := ⟨s, hs.le⟩
    have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v) :=
      isProbabilityMeasure_infinitePi_gaussianReal μ v
    ext B _; rcases Set.eq_empty_or_nonempty B with rfl | ⟨u₀, hu₀⟩
    · simp
    · have hBu : B = univ := eq_univ_of_forall fun u ↦ Subsingleton.elim u₀ u ▸ hu₀
      rw [hBu, Measure.map_apply (measurable_prefixObs (E := fun _ ↦ ℝ)
          (measurable_diffObsProcess fun i ↦ measurable_pi_apply i) 0) MeasurableSet.univ,
        preimage_univ, measure_univ,
        show (univ : Set (Fin 0 → ℝ)) = Set.pi univ fun _ ↦ univ by ext u; simp,
        withDensity_apply _ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ)]
      simp [fJoint_zero]
  | 1 => by
    let v : ℝ≥0 := ⟨s, hs.le⟩
    have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ v) :=
      isProbabilityMeasure_infinitePi_gaussianReal μ v
    have hconst : prefixObs (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) 1 =
        fun _ : ℕ → ℝ ↦ (0 : Fin 1 → ℝ) := by
      ext y i; fin_cases i; rw [prefixObs_apply]; exact sub_self (y 0)
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    ext B hB; rw [withDensity_apply _ hB, ← lintegral_indicator hB]
    have hpi1 : Measure.dirac (0 : Fin 1 → ℝ) =
        Measure.pi fun i : Fin 1 ↦ chiSqStepMeasure i.val := by
      symm; refine Measure.pi_eq fun t ht ↦ ?_
      rw [Fin.prod_univ_one]
      change Measure.dirac (0 : Fin 1 → ℝ) (Set.univ.pi t) = Measure.dirac (0 : ℝ) (t 0)
      by_cases h0 : (0 : ℝ) ∈ t 0
      · rw [Measure.dirac_apply_of_mem fun i _ ↦ by fin_cases i; exact h0,
          Measure.dirac_apply_of_mem h0]
      · have h0' : (0 : Fin 1 → ℝ) ∉ Set.univ.pi t := fun hall ↦ h0 (hall 0 (mem_univ 0))
        rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht), indicator_of_notMem h0',
          Measure.dirac_apply' _ (ht 0), indicator_of_notMem h0]
    rw [← hpi1, lintegral_dirac]
    by_cases h0 : (0 : Fin 1 → ℝ) ∈ B
    · rw [indicator_of_mem h0, fJoint_chiSqCondDensity_succ hs 0, Measure.dirac_apply_of_mem h0]
      dsimp only [chiSqJointDensity]
      rw [Set.indicator_of_mem (rfl : (0 : Fin 1 → ℝ) 0 = 0), ENNReal.ofReal_one]
    · simp [h0]
  | k + 2 => by
    let v : ℝ≥0 := ⟨s, hs.le⟩
    let diffVec : (Fin (k + 2) → ℝ) → (Fin (k + 2) → ℝ) := fun x i ↦ x i - x 0
    have hdiffVec_meas : Measurable diffVec :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub (measurable_pi_apply 0)
    rw [show prefixObs (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) (k + 2) =
        diffVec ∘ (fun y : ℕ → ℝ ↦ fun i : Fin (k + 2) ↦ y i.val) from rfl,
      ← Measure.map_map hdiffVec_meas
        (Measurable.of_eval fun i : Fin (k + 2) ↦ measurable_pi_apply i.val),
      infinitePi_gaussianReal_proj μ v (k + 2)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
    have hmp_gauss := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 2) ↦ gaussianReal μ v) 0
    have hmp_step := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 2) ↦ chiSqStepMeasure i.val) 0
    let diffTail : ℝ × (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun p j ↦ p.2 j - p.1
    have hdiffTail_meas : Measurable diffTail :=
      Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst
    let liftTail : (Fin (k + 1) → ℝ) → (Fin (k + 2) → ℝ) := fun w ↦ Fin.cons (0 : ℝ) w
    have hliftTail_meas : Measurable liftTail := Measurable.of_eval fun j ↦ by
      cases j using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact measurable_pi_apply i
    have hfactor_map : diffVec ∘ e.symm = liftTail ∘ diffTail := by
      funext ⟨y₀, yTail⟩
      rw [Function.comp_apply, Function.comp_apply, piFinSuccAbove_zero_symm_eq_cons]
      ext j; cases j using Fin.cases <;>
        simp only [diffVec, liftTail, diffTail, Fin.cons_zero, Fin.cons_succ, sub_self]
    have hCond_meas := hasElementaryCondDensities_chiSqCondDensity.measurable_fJoint hs (k + 2)
    rw [← hmp_gauss.symm.map_eq, Measure.map_map hdiffVec_meas e.symm.measurable, hfactor_map,
      ← Measure.map_map hliftTail_meas hdiffTail_meas, map_diffTail_pi_gaussianReal hs μ k]
    ext B hB
    rw [Measure.map_apply hliftTail_meas hB, withDensity_apply _ (hliftTail_meas hB),
      withDensity_apply _ hB, ← lintegral_indicator (hliftTail_meas hB), ← lintegral_indicator hB]
    let g : (Fin (k + 2) → ℝ) → ℝ≥0∞ := B.indicator
      fun x ↦ ENNReal.ofReal (fJoint (E := fun _ ↦ ℝ) chiSqCondDensity s (k + 2) x)
    have hg_meas : Measurable g := hCond_meas.ennreal_ofReal.indicator hB
    rw [← hmp_step.symm.map_eq, lintegral_map hg_meas e.symm.measurable]
    change _ = ∫⁻ z, (g ∘ e.symm) z ∂((Measure.dirac (0 : ℝ)).prod
      (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)))
    rw [lintegral_prod _ (hg_meas.comp e.symm.measurable).aemeasurable, lintegral_dirac]
    refine lintegral_congr fun w ↦ ?_
    dsimp only [g, Function.comp_apply]; rw [piFinSuccAbove_zero_symm_eq_cons]
    by_cases hw : Fin.cons (0 : ℝ) w ∈ B
    · rw [indicator_of_mem (show w ∈ liftTail ⁻¹' B from hw), indicator_of_mem hw,
        fJoint_chiSqCondDensity_succ hs (k + 1)]
    · rw [indicator_of_notMem (show w ∉ liftTail ⁻¹' B from hw), indicator_of_notMem hw]

/-- **Coordinate density law for `diffObsProcess Y`**: whenever `P s` (`s > 0`) makes `Y` an
i.i.d. `N(μ, s)` sequence, `diffObsProcess Y` satisfies `HasCoordinateDensityLaw` with respect to
`chiSqStepMeasure`, `chiSqCondDensity`, `chiSqSeqStat`, `chiSqSeqStatMeasure`, and
`chiSqSeqStatDensity`. -/
theorem hasCoordinateDensityLaw_diffObsProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (μ : ℝ) (hP : ∀ s : ℝ, ∀ hs : 0 < s,
      iIndepFun Y (P s) ∧ ∀ i, HasLaw (Y i) (gaussianReal μ ⟨s, hs.le⟩) (P s)) :
    HasCoordinateDensityLaw (E := fun _ ↦ ℝ) P (Ioi (0 : ℝ)) (diffObsProcess Y) chiSqStepMeasure
      chiSqCondDensity chiSqSeqStat chiSqSeqStatMeasure chiSqSeqStatDensity := by
  refine ⟨measurable_diffObsProcess hY_meas,
    fun s hs ↦ isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) ((hP s hs).2 0),
    fun s hs n ↦ ?_, fun s hs n ↦ ?_⟩
  · have : IsProbabilityMeasure (P s) :=
      isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) ((hP s hs).2 0)
    have hlaw_Y : HasLaw (fun ω (i : ℕ) ↦ Y i ω)
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ ⟨s, hs.le⟩) (P s) :=
      (hP s hs).1.hasLaw_infinitePi (hP s hs).2 (Measurable.of_eval hY_meas).aemeasurable
    have hcomp : prefixObs (E := fun _ ↦ ℝ) (diffObsProcess Y) n =
        (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) n) ∘
          (fun ω i ↦ Y i ω) := rfl
    rw [hcomp, ← Measure.map_map
      (measurable_prefixObs (E := fun _ ↦ ℝ)
        (measurable_diffObsProcess fun i ↦ measurable_pi_apply i) n)
      (Measurable.of_eval hY_meas), hlaw_Y.map_eq,
      map_prefixObs_diffObs_infinitePi_gaussianReal hs μ n]
  · have : IsProbabilityMeasure (P s) :=
      isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) ((hP s hs).2 0)
    cases n with
    | zero =>
      have hconst : (fun ω ↦ chiSqSeqStat 0
          (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess Y) 1 ω)) = fun _ ↦ (0 : ℝ) := rfl
      rw [hconst, Measure.map_const, measure_univ, one_smul]
      ext B hB; dsimp only [chiSqSeqStatMeasure]
      rw [withDensity_apply _ hB, ← lintegral_indicator hB, lintegral_dirac]
      by_cases h0 : (0 : ℝ) ∈ B <;> simp [chiSqSeqStatDensity, h0]
    | succ k =>
      exact (hasLaw_chiSqStat_of_iIndepFun hs (hP s hs).1 (hP s hs).2 (Nat.succ_pos k)).map_eq

/-- Reversed-parameter coordinate density law under `θ = -s ∈ Iio 0` and `negChiSqSeqStat`. -/
theorem hasCoordinateDensityLaw_diffObsProcess_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (μ : ℝ) (hP : ∀ θ : ℝ, ∀ hθ : θ < 0,
      iIndepFun Y (P θ) ∧ ∀ i, HasLaw (Y i) (gaussianReal μ ⟨-θ, (neg_pos.2 hθ).le⟩) (P θ)) :
    HasCoordinateDensityLaw (E := fun _ ↦ ℝ) P (Iio (0 : ℝ)) (diffObsProcess Y) chiSqStepMeasure
      negChiSqCondDensity negChiSqSeqStat chiSqSeqStatMeasure negChiSqSeqStatDensity := by
  have hpos := hasCoordinateDensityLaw_diffObsProcess (P := fun s ↦ P (-s)) hY_meas μ
    (fun s hs ↦ by have h := hP (-s) (neg_lt_zero.2 hs); simpa only [neg_neg] using h)
  refine ⟨hpos.1, fun θ hθ ↦ by
      have h := hpos.2.1 (-θ) (neg_pos.2 hθ); dsimp only at h; rwa [neg_neg] at h,
    fun θ hθ n ↦ ?_, fun θ hθ n ↦ ?_⟩
  · have h := hpos.2.2.1 (-θ) (neg_pos.2 hθ) n; dsimp only at h; rwa [neg_neg] at h
  · cases n with
    | zero =>
      have h := hpos.2.2.2 (-θ) (neg_pos.2 hθ) 0; dsimp only at h; rwa [neg_neg] at h
    | succ k =>
      have hstat := hpos.2.2.2 (-θ) (neg_pos.2 hθ) (k + 1)
      simp only [neg_neg, chiSqSeqStat, chiSqSeqStatDensity] at hstat
      have hcomp :
          (fun ω ↦ negChiSqSeqStat (k + 1)
            (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess Y) (k + 2) ω)) =
          Neg.neg ∘
            (fun ω ↦ chiSqStat (k + 1)
              (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess Y) (k + 2) ω)) := rfl
      have hstat_meas : Measurable
          (fun ω ↦ chiSqStat (k + 1)
            (prefixObs (E := fun _ ↦ ℝ) (diffObsProcess Y) (k + 2) ω)) :=
        (measurable_chiSqStat (k + 1)).comp
          (measurable_prefixObs (E := fun _ ↦ ℝ) (measurable_diffObsProcess hY_meas) (k + 2))
      rw [hcomp, ← Measure.map_map measurable_neg hstat_meas, hstat]
      dsimp only [chiSqSeqStatMeasure]
      exact map_neg_withDensity_ofReal (measurable_scaledChiSqPDFReal (k + 1 : ℕ) (-θ))

private lemma prefixFiltration_pullback_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) {M_can : ℕ → (ℕ → ℝ) → ℝ}
    (hadp_can : StronglyAdapted
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i)
        (measurable_diffObsProcess fun i ↦ measurable_pi_apply i)) M_can)
    (hint_can : ∀ n, Integrable (M_can n) (P.map fun ω i ↦ Y i ω))
    (hnn_can : ∀ n, 0 ≤ᵐ[P.map fun ω i ↦ Y i ω] M_can n) :
    let Φ : Ω → (ℕ → ℝ) := fun ω i ↦ Y i ω
    let ℱ := prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y)
      (measurable_diffObsProcess hY_meas)
    let ℱ' := prefixFiltration (E := fun _ ↦ ℝ)
      (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i)
      (measurable_diffObsProcess fun i ↦ measurable_pi_apply i)
    (∀ n, ℱ n = (ℱ' n).comap Φ) ∧
      StronglyAdapted ℱ (fun n ω ↦ M_can n (Φ ω)) ∧
      (∀ n, Integrable (fun ω ↦ M_can n (Φ ω)) P) ∧
      (∀ n, 0 ≤ᵐ[P] fun ω ↦ M_can n (Φ ω)) ∧
      (∀ n B, MeasurableSet[ℱ' n] B →
        ∫ ω in Φ ⁻¹' B, M_can (n + 1) (Φ ω) ∂P = ∫ y in B, M_can (n + 1) y ∂P.map Φ) ∧
      (∀ n B, MeasurableSet[ℱ' n] B →
        ∫ ω in Φ ⁻¹' B, M_can n (Φ ω) ∂P = ∫ y in B, M_can n y ∂P.map Φ) ∧
      (∫ ω, M_can 0 (Φ ω) ∂P = ∫ y, M_can 0 y ∂P.map Φ) := by
  let Φ : Ω → (ℕ → ℝ) := fun ω i ↦ Y i ω
  have hΦ : Measurable Φ := Measurable.of_eval hY_meas
  let ℱ := prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y) (measurable_diffObsProcess hY_meas)
  let ℱ' := prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i)
    (measurable_diffObsProcess fun i ↦ measurable_pi_apply i)
  have hℱ_eq : ∀ n, ℱ n = (ℱ' n).comap Φ := fun n ↦ by
    dsimp only [ℱ, ℱ']
    rw [prefixFiltration_apply, prefixFiltration_apply, MeasurableSpace.comap_comp]; rfl
  have hM_meas : ∀ n, Measurable (M_can n) := fun n ↦ (hadp_can n).measurable.mono (ℱ'.le n) le_rfl
  refine ⟨hℱ_eq, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n B hB ↦ ?_, fun n B hB ↦ ?_, ?_⟩
  · rw [hℱ_eq n]; exact (hadp_can n).comp_measurable (Measurable.of_comap_le le_rfl)
  · exact (integrable_map_measure (hM_meas n).aestronglyMeasurable hΦ.aemeasurable).1 (hint_can n)
  · have hae : (Measure.map Φ P) (M_can n ⁻¹' Ici 0)ᶜ = 0 := ae_iff.1 (hnn_can n)
    rw [Measure.map_apply hΦ (measurableSet_Ici.preimage (hM_meas n)).compl] at hae
    exact ae_iff.2 hae
  · exact (setIntegral_map (ℱ'.le (n + 1) B (ℱ'.mono n.le_succ B hB))
      (hM_meas (n + 1)).aestronglyMeasurable hΦ.aemeasurable).symm
  · exact (setIntegral_map (ℱ'.le n B hB) (hM_meas n).aestronglyMeasurable hΦ.aemeasurable).symm
  · exact (integral_map hΦ.aemeasurable (hM_meas 0).aestronglyMeasurable).symm

private lemma isTestSupermartingale_pullback_prefixFiltration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) {M_can : ℕ → (ℕ → ℝ) → ℝ}
    (hM_can : IsTestSupermartingale M_can
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i)
        (measurable_diffObsProcess fun i ↦ measurable_pi_apply i))
      (P.map fun ω i ↦ Y i ω)) :
    IsTestSupermartingale (fun n ω ↦ M_can n (fun i ↦ Y i ω))
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y)
        (measurable_diffObsProcess hY_meas)) P := by
  obtain ⟨hℱ_eq, hadp, hint, hnn, hset1, hset0, h0⟩ := prefixFiltration_pullback_core hY_meas
    hM_can.stronglyAdapted hM_can.integrable hM_can.ae_nonneg
  refine ⟨supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_, hnn, ?_⟩
  · rw [hℱ_eq n] at hA; rcases hA with ⟨B, hB, rfl⟩
    rw [hset1 n B hB, hset0 n B hB]; exact hM_can.supermartingale.setIntegral_le n.le_succ hB
  · rw [h0]; exact hM_can.integral_zero_le_one

private lemma isTestMartingale_pullback_prefixFiltration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) {M_can : ℕ → (ℕ → ℝ) → ℝ}
    (hM_can : IsTestMartingale M_can
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i)
        (measurable_diffObsProcess fun i ↦ measurable_pi_apply i))
      (P.map fun ω i ↦ Y i ω)) :
    IsTestMartingale (fun n ω ↦ M_can n (fun i ↦ Y i ω))
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y)
        (measurable_diffObsProcess hY_meas)) P := by
  obtain ⟨hℱ_eq, hadp, hint, hnn, hset1, hset0, h0⟩ := prefixFiltration_pullback_core hY_meas
    hM_can.stronglyAdapted hM_can.integrable hM_can.ae_nonneg
  refine ⟨martingale_of_setIntegral_eq_succ hadp hint fun n A hA ↦ ?_, hnn, ?_⟩
  · rw [hℱ_eq n] at hA; rcases hA with ⟨B, hB, rfl⟩
    rw [hset0 n B hB, hset1 n B hB]; exact hM_can.martingale.setIntegral_eq n.le_succ hB
  · rw [h0]; exact hM_can.integral_zero_eq_one

private lemma hasCoordinateDensityLaw_canonicalGaussianPi (μ : ℝ) :
    HasCoordinateDensityLaw (E := fun _ ↦ ℝ) (canonicalGaussianPi μ) (Ioi (0 : ℝ))
      (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) chiSqStepMeasure chiSqCondDensity
      chiSqSeqStat chiSqSeqStatMeasure chiSqSeqStatDensity := by
  refine hasCoordinateDensityLaw_diffObsProcess (fun i ↦ measurable_pi_apply i) μ fun s hs ↦ ?_
  rw [canonicalGaussianPi_eq hs]
  exact ⟨iIndepFun_infinitePi_gaussianReal μ ⟨s, hs.le⟩, fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, infinitePi_gaussianReal_eval μ ⟨s, hs.le⟩ i⟩⟩

private lemma hasCoordinateDensityLaw_canonicalGaussianPi_neg (μ : ℝ) :
    HasCoordinateDensityLaw (E := fun _ ↦ ℝ) (fun θ ↦ canonicalGaussianPi μ (-θ)) (Iio (0 : ℝ))
      (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) chiSqStepMeasure negChiSqCondDensity
      negChiSqSeqStat chiSqSeqStatMeasure negChiSqSeqStatDensity := by
  refine hasCoordinateDensityLaw_diffObsProcess_neg (fun i ↦ measurable_pi_apply i) μ
    fun θ hθ ↦ ?_
  have hpos : 0 < -θ := neg_pos.2 hθ
  rw [canonicalGaussianPi_eq hpos]
  exact ⟨iIndepFun_infinitePi_gaussianReal μ ⟨-θ, hpos.le⟩, fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, infinitePi_gaussianReal_eval μ ⟨-θ, hpos.le⟩ i⟩⟩

/-- **First one-sided `χ²`-test supermartingale theorem (`0 < σ₀ ≤ σPlus`, `0 < σ ≤ σ₀`)**:
when testing `σ = σ₀` against a larger variance `σPlus ≥ σ₀ > 0` with nuisance mean `μ ∈ ℝ`, the
coarsened likelihood-ratio process on `(σ(U_0, ..., U_{n-1}))` is a test supermartingale under
every i.i.d. `N(μ, σ^2)` data-generating distribution with `0 < σ ≤ σ₀`. -/
theorem isTestSupermartingale_chiSqTest_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {μ σ σ₀ σPlus : ℝ} (hσ : 0 < σ) (hσ₀ : 0 < σ₀) (hσPlus : 0 < σPlus)
    (hle₀ : σ ≤ σ₀) (hlePlus : σ₀ ≤ σPlus) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IsTestSupermartingale
      (jointLRProcess (E := fun _ ↦ ℝ) (diffObsProcess Y) chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2))
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y) (measurable_diffObsProcess hY_meas))
      P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) (hY 0)
  have hsm_can := isTestSupermartingale_jointLRProcess_of_sufficient_mlr
    hasElementaryCondDensities_chiSqCondDensity hasNeymanFisherSufficiency_chiSqCondDensity
    (hasCoordinateDensityLaw_canonicalGaussianPi μ)
    (sq_pos_of_pos hσ) (sq_pos_of_pos hσ₀) (sq_pos_of_pos hσPlus)
    (sq_le_sq.2 (by rwa [abs_of_pos hσ, abs_of_pos hσ₀]))
    (sq_le_sq.2 (by rwa [abs_of_pos hσ₀, abs_of_pos hσPlus]))
  have hmap : P.map (fun ω i ↦ Y i ω) = canonicalGaussianPi μ (σ ^ 2) := by
    rw [canonicalGaussianPi_eq (sq_pos_of_pos hσ)]
    exact (hind.hasLaw_infinitePi hY (Measurable.of_eval hY_meas).aemeasurable).map_eq
  exact isTestSupermartingale_pullback_prefixFiltration hY_meas (hmap ▸ hsm_can)

/-- At the simple null `σ = σ₀ > 0`, the `χ²`-test likelihood-ratio process is a test martingale
for any alternative `σPlus > 0` and any nuisance mean `μ ∈ ℝ`. -/
theorem isTestMartingale_chiSqTest_at_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {μ σ₀ σPlus : ℝ} (hσ₀ : 0 < σ₀) (hσPlus : 0 < σPlus) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) :
    IsTestMartingale
      (jointLRProcess (E := fun _ ↦ ℝ) (diffObsProcess Y) chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2))
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y) (measurable_diffObsProcess hY_meas))
      P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) (hY 0)
  have hmart_can := (isTestMartingale_jointLRProcess_and_prodCondStatLRProcess
    hasElementaryCondDensities_chiSqCondDensity hasNeymanFisherSufficiency_chiSqCondDensity
    (hasCoordinateDensityLaw_canonicalGaussianPi μ)
    (sq_pos_of_pos hσ₀) (sq_pos_of_pos hσPlus)).1
  have hmap : P.map (fun ω i ↦ Y i ω) = canonicalGaussianPi μ (σ₀ ^ 2) := by
    rw [canonicalGaussianPi_eq (sq_pos_of_pos hσ₀)]
    exact (hind.hasLaw_infinitePi hY (Measurable.of_eval hY_meas).aemeasurable).map_eq
  exact isTestMartingale_pullback_prefixFiltration hY_meas (hmap ▸ hmart_can)

/-- **Second (reversed) one-sided `χ²`-test supermartingale theorem (`0 < σPlus ≤ σ₀`, `σ₀ ≤ σ`)**:
symmetrically, when testing `σ = σ₀` against a smaller variance `0 < σPlus ≤ σ₀` (in particular
`0 < σPlus < σ₀`) with nuisance mean `μ ∈ ℝ`, the coarsened likelihood-ratio process on
`(σ(U_0, ..., U_{n-1}))` is a test supermartingale under every i.i.d. `N(μ, σ^2)`
data-generating distribution with `σ ≥ σ₀`. -/
theorem isTestSupermartingale_chiSqTest_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {μ σ σ₀ σPlus : ℝ} (hσ : 0 < σ) (hσ₀ : 0 < σ₀) (hσPlus : 0 < σPlus)
    (hge₀ : σ₀ ≤ σ) (hlePlus : σPlus ≤ σ₀) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IsTestSupermartingale
      (jointLRProcess (E := fun _ ↦ ℝ) (diffObsProcess Y) chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2))
      (prefixFiltration (E := fun _ ↦ ℝ) (diffObsProcess Y) (measurable_diffObsProcess hY_meas))
      P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_gaussianReal (hY_meas 0) (hY 0)
  have hsm_can := isTestSupermartingale_jointLRProcess_of_sufficient_mlr
    hasElementaryCondDensities_negChiSqCondDensity hasNeymanFisherSufficiency_negChiSqCondDensity
    (hasCoordinateDensityLaw_canonicalGaussianPi_neg μ)
    (neg_lt_zero.2 (sq_pos_of_pos hσ)) (neg_lt_zero.2 (sq_pos_of_pos hσ₀))
    (neg_lt_zero.2 (sq_pos_of_pos hσPlus))
    (neg_le_neg (sq_le_sq.2 (by rwa [abs_of_pos hσ₀, abs_of_pos hσ])))
    (neg_le_neg (sq_le_sq.2 (by rwa [abs_of_pos hσPlus, abs_of_pos hσ₀])))
  have hmap : P.map (fun ω i ↦ Y i ω) = canonicalGaussianPi μ (-(-σ ^ 2)) := by
    rw [neg_neg, canonicalGaussianPi_eq (sq_pos_of_pos hσ)]
    exact (hind.hasLaw_infinitePi hY (Measurable.of_eval hY_meas).aemeasurable).map_eq
  have hpb := isTestSupermartingale_pullback_prefixFiltration hY_meas (hmap ▸ hsm_can)
  have hproc_eq :
      (fun n ω ↦ jointLRProcess (E := fun _ ↦ ℝ)
        (diffObsProcess fun i (y : ℕ → ℝ) ↦ y i) negChiSqCondDensity
        (-σ₀ ^ 2) (-σPlus ^ 2) n (fun i ↦ Y i ω)) =
      jointLRProcess (E := fun _ ↦ ℝ) (diffObsProcess Y) chiSqCondDensity (σ₀ ^ 2) (σPlus ^ 2) := by
    funext n ω
    simp only [jointLRProcess_def, jointLR_def, fJoint_def, negChiSqCondDensity, neg_neg]
    rfl
  rwa [hproc_eq] at hpb

end CoordinateLawAndSupermartingales

end Papers.arxiv_2502_04208

end
