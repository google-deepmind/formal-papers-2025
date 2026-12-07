module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.Convergence
public import Papers.arxiv_2503_23430.DistributionShift
public import Papers.arxiv_2503_23430.SubsamplingER

import PaperLib.Probability.MarkovChain.DensityContraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Formalization Notes Counterexamples

Self-contained genuine-carrier counterexamples for the mathematical discrepancies identified in
Song, Hwang, Lee, Lee, and Lim, *DGSAM: Domain Generalization via Individual Sharpness-Aware
Minimization*, `arXiv:2503.23430v2`, each satisfying all standing and local assumptions of the
corresponding claim.

## Main declarations

* `errata_pinsker_kl_factor_two`: signed bounded loss `counterexampleLoss` (`LossBounds 1 1`)
  violates the `M * √(δ / 2) = G * rhoKL M G δ` KL shift bound at `δ = Real.log 2 > 0` and
  `θ = 2`.
* `errata_lemma_shift_perturb_all_divergences`: nonnegative bounded Lipschitz loss `nonnegTanhLoss`
  (`0 ≤ ℓ ≤ 1`, `LossBounds 1 1`, `DataLipschitz 1`) refutes both the local shift-perturbation
  bound and the first worst-case risk bound simultaneously for `klDiv`, `etvDist`, and
  `TauCeti.wassersteinEDist 1` for every `δ > 0` and every `ρ : ℝ`.
* `paperSamplingWeight`, `integral_paperSamplingWeight_eq`,
  `errata_subsampling_weight_missing_domain_size`: the unnormalized weight `(S * 1_{i ∈ B_r}) / τ`
  has expectation `m⁻¹ < 1` for `2 ≤ m` and yields a biased gradient estimator on linear losses.
* `errata_corollary_er_unbounded_below`: genuine two-level `minibatchMeasure 2 1` (`S = 2`,
  `m = 2`, `τ = 1`) smooth unbiased signed-quadratic losses with finite weight second moment `4`
  violating `ExpectedResidual` for all `M₁, M₂, M₃ : ℝ`.
* `paperTMin`, `paperRhoMax`, `paperGammaMax`, `errata_stationary_M2_missing_S`,
  `errata_stationary_M3_missing_eps_sq`, `errata_stationary_rho_missing_S`: counterexamples to
  the unscaled step-size, perturbation-radius, and iteration-count thresholds in
  `Theorem \ref{thm:stationary}`.

## Source correspondence

Formalizes counterexamples under standard Lean axioms to:
1. Appendix B.2 Case (i) (`main_neurips.tex:795-799`).
2. Theorem `\ref{thm:worst-case}` (`main_neurips.tex:277-283`) and Lemma `\ref{lem:shift-perturb}`
   (`main_neurips.tex:767-772, 820-839`).
3. Definition `\ref{def:subsampling}` (`main_neurips.tex:966-976`).
4. Corollary `\ref{cor:ER}` (`main_neurips.tex:997-1005`).
5. Theorem `\ref{thm:stationary}` (`main_neurips.tex:1102-1203`).
-/

public section
noncomputable section

open MeasureTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_23430

/-! ### 1. Missing Factor of `2` in Signed KL Shift Bound -/

section Discrepancy1

/-- Under `LossBounds 1 1 counterexampleLoss`, `D₀ = uniformBool`, `D = dirac true`, and
`δ = Real.log 2 > 0` (`klDiv D D₀ ≤ ENNReal.ofReal δ`), the expectation shift at `θ = 2` strictly
exceeds `klNonnegShiftBound 1 (Real.log 2) = 1 * rhoKL 1 1 (Real.log 2)`. -/
theorem errata_pinsker_kl_factor_two :
    LossBounds 1 1 counterexampleLoss ∧
    0 < Real.log 2 ∧
    (Measure.dirac true).toProbabilityMeasure ∈
      uncertaintyBall klDiv uniformBool (Real.log 2) ∧
    klNonnegShiftBound 1 (Real.log 2) <
      |expectedLoss counterexampleLoss (Measure.dirac true).toProbabilityMeasure 2 -
        expectedLoss counterexampleLoss uniformBool 2| ∧
    1 * rhoKL 1 1 (Real.log 2) <
      |expectedLoss counterexampleLoss (Measure.dirac true).toProbabilityMeasure 2 -
        expectedLoss counterexampleLoss uniformBool 2| := by
  have hmem : (Measure.dirac true).toProbabilityMeasure ∈
      uncertaintyBall klDiv uniformBool (Real.log 2) := by
    rw [mem_uncertaintyBall_iff, Measure.coe_toProbabilityMeasure, klDiv_dirac_true_uniformBool]
  have he12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have he4 : (6561 / 256 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (8 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (6561 / 256 : ℝ) = (3 / 2) ^ 8).le.trans
      (pow_le_pow_left₀ (by norm_num) he12 8)
  have ht2_eq : Real.tanh 2 * (Real.exp 4 + 1) = Real.exp 4 - 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    have hpos : (Real.exp 2 + Real.exp (-2)) / 2 ≠ 0 := by positivity
    have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_mul_eq_mul_div, div_eq_iff hpos]
    linear_combination -Real.exp 2 * hprod
  have ht2_gt : (9 / 10 : ℝ) < Real.tanh 2 := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hlog : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hsqrt : Real.sqrt (Real.log 2 / 2) < 3 / 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hshift : |expectedLoss counterexampleLoss (Measure.dirac true).toProbabilityMeasure 2 -
      expectedLoss counterexampleLoss uniformBool 2| = Real.tanh 2 := by
    rw [expectedLoss_counterexampleLoss_dirac_true, expectedLoss_counterexampleLoss_uniformBool,
      sub_zero, abs_of_pos (by linarith)]
  have hlt : klNonnegShiftBound 1 (Real.log 2) < Real.tanh 2 := by
    rw [klNonnegShiftBound_def, one_mul]; linarith
  refine ⟨counterexampleLoss_lossBounds, Real.log_pos one_lt_two, hmem, ?_, ?_⟩
  · rwa [hshift]
  · rw [← klNonnegShiftBound_eq_mul_rhoKL one_ne_zero, hshift]; exact hlt

end Discrepancy1

/-! ### 2. Shift-Perturbation Gap Across KL, TV, and `W₁` -/

section Discrepancy2

private lemma expectedLoss_nonnegTanhLoss_uniformBool (θ : ℝ) :
    expectedLoss nonnegTanhLoss uniformBool θ = 1 / 2 := by
  rw [expectedLoss_apply, integral_uniformBool]; simp [nonnegTanhLoss_apply]; ring

private lemma domain_and_worstCase_gt_half {div : Measure Bool → Measure Bool → ℝ≥0∞}
    {D : ProbabilityMeasure Bool} {δ : ℝ} (hmem : D ∈ uncertaintyBall div uniformBool δ)
    (hgt : 1 / 2 < expectedLoss nonnegTanhLoss D 1) (ρ : ℝ) :
    expectedLoss nonnegTanhLoss uniformBool 1 +
        indivSharpness (expectedLoss nonnegTanhLoss uniformBool) ρ 1 <
      domainWorstRisk div nonnegTanhLoss uniformBool δ 1 ∧
    totalLoss (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') 1 +
        avgIndivSharpness (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') ρ 1 <
      worstCaseRisk div nonnegTanhLoss counterexampleSrc δ 1 := by
  have hexp : expectedLoss nonnegTanhLoss uniformBool = fun _ ↦ (1 / 2 : ℝ) := by
    ext θ'; exact expectedLoss_nonnegTanhLoss_uniformBool θ'
  have hdom : expectedLoss nonnegTanhLoss D 1 ≤
      domainWorstRisk div nonnegTanhLoss uniformBool δ 1 := by
    rw [domainWorstRisk_apply]
    exact le_csSup (nonnegTanhLoss_lossBounds.bddAbove_domainWorstRiskSet _ _ _ _) ⟨D, hmem, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [expectedLoss_nonnegTanhLoss_uniformBool, hexp, indivSharpness_const, add_zero]
    exact hgt.trans_le hdom
  · rw [totalLoss_apply, avgIndivSharpness_apply, worstCaseRisk_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [counterexampleSrc_apply, expectedLoss_nonnegTanhLoss_uniformBool]
    rw [indivSharpness_const]
    linarith

/-- Nonnegative bounded Lipschitz loss `nonnegTanhLoss` (`0 ≤ ℓ ≤ 1`, `LossBounds 1 1`, and
`DataLipschitz 1` on `discreteBoolMetric`) with `counterexampleSrc` (`D₀ = uniformBool`) refutes
both the single-domain shift-perturbation bound and the multi-domain worst-case upper bound
simultaneously for `klDiv`, `etvDist`, and `TauCeti.wassersteinEDist 1`, for every `δ > 0` and
every perturbation radius `ρ : ℝ` (including all `ρ ≥ rhoKL 1 1 δ`, `ρ ≥ rhoTV 1 1 δ`, and
`ρ ≥ rhoW1 1 1 δ`). -/
theorem errata_lemma_shift_perturb_all_divergences {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    (∀ θ x, 0 ≤ nonnegTanhLoss θ x ∧ nonnegTanhLoss θ x ≤ 1) ∧
    LossBounds 1 1 nonnegTanhLoss ∧
    @DataLipschitz ℝ Bool discreteBoolMetric.toPseudoMetricSpace.toPseudoEMetricSpace 1
      nonnegTanhLoss ∧
    (expectedLoss nonnegTanhLoss uniformBool 1 +
        indivSharpness (expectedLoss nonnegTanhLoss uniformBool) ρ 1 <
      domainWorstRisk klDiv nonnegTanhLoss uniformBool δ 1 ∧
      totalLoss (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') 1 +
        avgIndivSharpness (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') ρ 1 <
      worstCaseRisk klDiv nonnegTanhLoss counterexampleSrc δ 1) ∧
    (expectedLoss nonnegTanhLoss uniformBool 1 +
        indivSharpness (expectedLoss nonnegTanhLoss uniformBool) ρ 1 <
      domainWorstRisk etvDist nonnegTanhLoss uniformBool δ 1 ∧
      totalLoss (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') 1 +
        avgIndivSharpness (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') ρ 1 <
      worstCaseRisk etvDist nonnegTanhLoss counterexampleSrc δ 1) ∧
    (expectedLoss nonnegTanhLoss uniformBool 1 +
        indivSharpness (expectedLoss nonnegTanhLoss uniformBool) ρ 1 <
      domainWorstRisk
        (@TauCeti.wassersteinEDist Bool _
          discreteBoolMetric.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist 1)
        nonnegTanhLoss uniformBool δ 1 ∧
      totalLoss (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') 1 +
        avgIndivSharpness (fun i θ' ↦ expectedLoss nonnegTanhLoss (counterexampleSrc i) θ') ρ 1 <
      worstCaseRisk
        (@TauCeti.wassersteinEDist Bool _
          discreteBoolMetric.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist 1)
        nonnegTanhLoss counterexampleSrc δ 1) := by
  let _ : MetricSpace Bool := discreteBoolMetric
  let t := min 1 (δ / 2); have ht : 0 < t := lt_min zero_lt_one (half_pos hδ)
  have ht1 : t ≤ 1 := min_le_left _ _; have htδ : t ≤ δ := (min_le_right _ _).trans (by linarith)
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩; let b : ℝ≥0 := ⟨t, ht.le⟩
  have hab : a + b = 1 := by ext; change (1 - t) + t = 1; ring
  let μ := a • (uniformBool : Measure Bool) + b • Measure.dirac true
  let D : ProbabilityMeasure Bool := ⟨μ, ⟨by
    rw [add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add, hab,
      ENNReal.coe_one]⟩⟩
  have hgt : 1 / 2 < expectedLoss nonnegTanhLoss D 1 := by
    have hloss : expectedLoss nonnegTanhLoss D 1 = 1 / 2 + (t / 2) * Real.tanh 1 := by
      rw [expectedLoss_apply]; change ∫ x, nonnegTanhLoss 1 x ∂μ = _
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← expectedLoss_apply,
        expectedLoss_nonnegTanhLoss_uniformBool, integral_dirac, NNReal.smul_def, NNReal.smul_def,
        smul_eq_mul, smul_eq_mul]
      simp only [nonnegTanhLoss_apply, ↓reduceIte, mul_one]
      change (1 - t) * (1 / 2) + t * ((1 + Real.tanh 1) / 2) = _; ring
    have htanh : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr one_pos
    rw [hloss]; linarith [mul_pos (half_pos ht) htanh]
  have hkl : D ∈ uncertaintyBall klDiv uniformBool δ := by
    rw [mem_uncertaintyBall_iff]
    have hc := TauCeti.klDiv_smul_add_smul_le (μ := (uniformBool : Measure Bool))
      (ν := Measure.dirac true) (ρ := (uniformBool : Measure Bool)) hab
    change klDiv μ (uniformBool : Measure Bool) ≤ _ at hc
    rw [klDiv_self, mul_zero, zero_add, klDiv_dirac_true_uniformBool,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg] at hc
    have hlog : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    exact hc.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hlog ht.le).trans (by change t * 1 ≤ δ; linarith)))
  have hetv : D ∈ uncertaintyBall etvDist uniformBool δ := by
    rw [mem_uncertaintyBall_iff, ← ofReal_tvDist]
    apply ENNReal.ofReal_le_ofReal
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool]
    have hreal (x : Bool) : (D : Measure Bool).real {x} =
        (1 - t) * (1 / 2) + t * (if x then 1 else 0) := by
      change μ.real {x} = _
      rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
        uniformBool_real_singleton]
      cases x <;> simp [a, b, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)] <;>
        rfl
    rw [hreal true, hreal false, uniformBool_real_singleton, uniformBool_real_singleton]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (1 - t) * (1 / 2) + t * 1 - 1 / 2 = t / 2 by ring,
      show (1 - t) * (1 / 2) + t * 0 - 1 / 2 = -(t / 2) by ring, abs_neg,
      abs_of_pos (half_pos ht)]
    linarith
  have hw1 : D ∈ uncertaintyBall (TauCeti.wassersteinEDist 1) uniformBool δ := by
    rw [mem_uncertaintyBall_iff]
    have hd : Measurable fun z : Bool × Bool ↦ edist z.1 z.2 := Measurable.of_discrete
    let σ : Measure Bool := (a : ℝ≥0∞) • (uniformBool : Measure Bool)
    let ν : Measure Bool := (b : ℝ≥0∞) • (uniformBool : Measure Bool)
    have hσν : σ + ν = (uniformBool : Measure Bool) := by
      rw [← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
    have hD_eq : σ + ν Set.univ • Measure.dirac true = (D : Measure Bool) := by
      rw [show ν Set.univ = (b : ℝ≥0∞) by simp only [ν, smul_apply, smul_eq_mul, measure_univ,
        mul_one]]; rfl
    rw [@TauCeti.wassersteinEDist_comm Bool _
      discreteBoolMetric.toUniformSpace.toTopologicalSpace inferInstance hd 1, ← hσν, ← hD_eq]
    refine (@TauCeti.wassersteinEDist_add_smul_dirac_le Bool _
      discreteBoolMetric.toUniformSpace.toTopologicalSpace inferInstance hd 1 σ ν true).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      (Measurable.of_discrete : Measurable fun x : Bool ↦ edist x true).aestronglyMeasurable]
    have hed (x : Bool) : ‖edist x true‖ₑ ≤ (1 : ℝ≥0∞) := by
      have h1 : dist false true = 1 := by change dist (0 : ℝ) 1 = 1; norm_num
      cases x <;> simp [edist_dist, h1]
    refine (lintegral_mono hed).trans ?_
    simp only [lintegral_const, one_mul, ν, smul_apply, smul_eq_mul, measure_univ, mul_one, b]
    exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal htδ)
  exact ⟨nonnegTanhLoss_bounds, nonnegTanhLoss_lossBounds, nonnegTanhLoss_dataLipschitz,
    domain_and_worstCase_gt_half hkl hgt ρ, domain_and_worstCase_gt_half hetv hgt ρ,
    domain_and_worstCase_gt_half hw1 hgt ρ⟩

end Discrepancy2

/-! ### 3. Missing Domain Size `m` in Subsampling Weight -/

section Discrepancy3

/-- Unnormalized two-level indicator weight `(S * 1_{i ∈ B_r}) / τ` omitting domain size `m`. -/
def paperSamplingWeight (S m τ : ℕ) (z : (_ : Fin S) × Finset (Fin m)) (i : Fin S × Fin m) : ℝ :=
  if z.1 = i.1 ∧ i.2 ∈ z.2 then (S : ℝ) / (τ : ℝ) else 0

/-- Defining equation for `paperSamplingWeight`. -/
theorem paperSamplingWeight_def (S m τ : ℕ) :
    paperSamplingWeight S m τ =
      fun z i ↦ if z.1 = i.1 ∧ i.2 ∈ z.2 then (S : ℝ) / (τ : ℝ) else 0 := by rfl

/-- Evaluation formula for `paperSamplingWeight`. -/
@[simp]
theorem paperSamplingWeight_apply (S m τ : ℕ) (z : (_ : Fin S) × Finset (Fin m))
    (i : Fin S × Fin m) :
    paperSamplingWeight S m τ z i =
      if z.1 = i.1 ∧ i.2 ∈ z.2 then (S : ℝ) / (τ : ℝ) else 0 := by rfl

private lemma paperSamplingWeight_eq_inv_mul {S m τ : ℕ} (hm : m ≠ 0)
    (z : (_ : Fin S) × Finset (Fin m)) (i : Fin S × Fin m) :
    paperSamplingWeight S m τ z i = (m : ℝ)⁻¹ * samplingWeight S m τ z i := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [paperSamplingWeight_apply, samplingWeight_def]
  split_ifs
  · rw [Nat.cast_mul]; field_simp [hm0]
  · simp

/-- Expectation of `paperSamplingWeight S m τ z i` equals `(m : ℝ)⁻¹`, which is strictly `< 1`
(hence `≠ 1`) whenever `0 < S`, `2 ≤ m`, and `1 ≤ τ ≤ m`. -/
theorem integral_paperSamplingWeight_eq {S m τ : ℕ} (hS : 0 < S) (hm : 2 ≤ m) (hτ1 : 1 ≤ τ)
    (hτm : τ ≤ m) (i : Fin S × Fin m) :
    ∫ z, paperSamplingWeight S m τ z i
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) = (m : ℝ)⁻¹ ∧
      (m : ℝ)⁻¹ < 1 ∧
      ∫ z, paperSamplingWeight S m τ z i
          ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) ≠ 1 := by
  have hexp : ∫ z, paperSamplingWeight S m τ z i
      ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) = (m : ℝ)⁻¹ := by
    simp_rw [paperSamplingWeight_eq_inv_mul (by omega : m ≠ 0)]
    rw [integral_const_mul, integral_samplingWeight_eq_one hS hτ1 hτm i, mul_one]
  have hlt : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
  exact ⟨hexp, hlt, hexp ▸ hlt.ne⟩

/-- On any multi-domain instance (`2 ≤ S`, `2 ≤ m`, `1 ≤ τ ≤ m`) with linear sample losses
`L^{(i)}(θ) = θ`, `paperSamplingWeight` has expectation `(m : ℝ)⁻¹ < 1` and produces a biased
stochastic gradient estimator under both the unscaled sum `∑ i, v_i^Q • ∇ L^{(i)}(θ)` and the
`1 / (S * m)`-normalized sum. -/
theorem errata_subsampling_weight_missing_domain_size {S m τ : ℕ} (hS : 2 ≤ S) (hm : 2 ≤ m)
    (hτ1 : 1 ≤ τ) (hτm : τ ≤ m) (i : Fin S × Fin m) (θ : ℝ) :
    ∫ z, paperSamplingWeight S m τ z i
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) = (m : ℝ)⁻¹ ∧
    ∫ z, paperSamplingWeight S m τ z i
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) < 1 ∧
    ∫ z, ∑ j : Fin S × Fin m, paperSamplingWeight S m τ z j • deriv (fun θ' : ℝ ↦ θ') θ
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) ≠
      deriv (fun θ' : ℝ ↦ ((S * m : ℕ) : ℝ)⁻¹ * ∑ _ : Fin S × Fin m, θ') θ ∧
    ∫ z, ((S * m : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin S × Fin m, paperSamplingWeight S m τ z j • deriv (fun θ' : ℝ ↦ θ') θ
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) ≠
      deriv (fun θ' : ℝ ↦ ((S * m : ℕ) : ℝ)⁻¹ * ∑ _ : Fin S × Fin m, θ') θ := by
  have hS0 : 0 < S := by omega
  have : IsProbabilityMeasure (minibatchMeasure m τ) := isProbabilityMeasure_minibatchMeasure hτm
  obtain ⟨hexp, hlt, _⟩ := integral_paperSamplingWeight_eq hS0 hm hτ1 hτm i
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0.ne'
  have htot_eq : (fun θ' : ℝ ↦ ((S * m : ℕ) : ℝ)⁻¹ * ∑ _ : Fin S × Fin m, θ') = id := by
    ext θ'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, id_eq]
    field_simp [hS_ne, hm_ne]
  have hsum_int : ∫ z, ∑ j : Fin S × Fin m,
        paperSamplingWeight S m τ z j • deriv (fun θ' : ℝ ↦ θ') θ
        ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) = (S : ℝ) := by
    rw [integral_finsetSum _ fun j _ ↦
      (integrable_subsamplingMeasure_iff hS0 _ _).mpr fun _ ↦ Integrable.of_finite]
    have hj (j : Fin S × Fin m) :
        ∫ z, paperSamplingWeight S m τ z j • deriv (fun θ' : ℝ ↦ θ') θ
          ∂(subsamplingMeasure (fun _ : Fin S ↦ minibatchMeasure m τ)) = (m : ℝ)⁻¹ := by
      simp only [deriv_id'', smul_eq_mul, mul_one]
      exact (integral_paperSamplingWeight_eq hS0 hm hτ1 hτm j).1
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hm_ne]
  refine ⟨hexp, hexp ▸ hlt, ?_, ?_⟩
  · rw [hsum_int, htot_eq, deriv_id]
    exact (by exact_mod_cast (by omega : 1 < S) : (1 : ℝ) < S).ne'
  · rw [integral_const_mul, hsum_int, htot_eq, deriv_id, Nat.cast_mul]
    have hval : ((S : ℝ) * (m : ℝ))⁻¹ * (S : ℝ) = (m : ℝ)⁻¹ := by field_simp [hS_ne, hm_ne]
    rw [hval]; exact hlt.ne

end Discrepancy3

/-! ### 4. Unbounded-Below Components Break Expected Residual -/

section Discrepancy4

/-- Genuine two-level subsampling counterexample on `minibatchMeasure 2 1` (`S = 2`, `m = 2`,
`τ = 1`): signed quadratic sample losses `±θ ^ 2 / 2` satisfy `BatchLSmooth batchLoss batchGrad 2`,
global optimality `IsMinOn (totalDomLoss Q batchLoss) Set.univ 0`, unbiasedness of the indicator
stochastic gradient, and finite weight second moment `E[(v_i^Q)^2] = 4`, yet `ExpectedResidual`
fails for every triple `(M₁, M₂, M₃)`. -/
theorem errata_corollary_er_unbounded_below :
    let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
    let sampleLoss : Fin 2 → Fin 2 → ℝ → ℝ :=
      fun r _ θ ↦ if r = 0 then θ ^ 2 / 2 else -(θ ^ 2 / 2)
    let sampleGrad : Fin 2 → Fin 2 → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ else -θ
    let batchLoss : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ :=
      fun r B θ ↦ ∑ k ∈ B, sampleLoss r k θ
    let batchGrad : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ :=
      fun r B θ ↦ ∑ k ∈ B, sampleGrad r k θ
    BatchLSmooth batchLoss batchGrad 2 ∧
      IsMinOn (totalDomLoss Q batchLoss) Set.univ 0 ∧
      (∀ z θ, batchGrad z.1 z.2 θ = ((2 * 2 : ℕ) : ℝ)⁻¹ •
        ∑ i : Fin 2 × Fin 2, samplingWeight 2 2 1 z i • sampleGrad i.1 i.2 θ) ∧
      (∀ θ, ∫ z, batchGrad z.1 z.2 θ ∂(subsamplingMeasure Q) = totalDomGrad Q batchGrad θ) ∧
      (∀ i : Fin 2 × Fin 2,
        Integrable (fun z ↦ (samplingWeight 2 2 1 z i) ^ 2) (subsamplingMeasure Q) ∧
        ∫ z, (samplingWeight 2 2 1 z i) ^ 2 ∂(subsamplingMeasure Q) = 4) ∧
      ¬ ∃ M₁ M₂ M₃ : ℝ, ExpectedResidual Q batchLoss batchGrad 0 M₁ M₂ M₃ := by
  let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
  have : IsProbabilityMeasure (minibatchMeasure 2 1) :=
    isProbabilityMeasure_minibatchMeasure (by decide)
  let sL : Fin 2 → Fin 2 → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ ^ 2 / 2 else -(θ ^ 2 / 2)
  let sG : Fin 2 → Fin 2 → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ else -θ
  let bL : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ := fun r B θ ↦ ∑ k ∈ B, sL r k θ
  let bG : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ := fun r B θ ↦ ∑ k ∈ B, sG r k θ
  have hsmooth : BatchLSmooth bL bG 2 := batchLSmooth_iff.mpr fun r B ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by norm_num, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
    · have hder (k : Fin 2) : HasFDerivAt (sL r k) (innerSL ℝ (sG r k θ)) θ := by
        by_cases hr : r = 0
        · have hd : HasDerivAt (sL r k) θ θ := by
            rw [show sL r k = fun t : ℝ ↦ t ^ 2 / 2 by ext t; simp [sL, hr]]
            exact ((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by ring)
          exact hd.hasFDerivAt.congr_fderiv (by ext; simp [sG, hr, innerSL_apply_apply ℝ])
        · have hd : HasDerivAt (sL r k) (-θ) θ := by
            rw [show sL r k = fun t : ℝ ↦ -(t ^ 2 / 2) by ext t; simp [sL, hr]]
            exact (((hasDerivAt_pow 2 θ).div_const 2).neg).congr_deriv (by ring)
          exact hd.hasFDerivAt.congr_fderiv (by ext; simp [sG, hr, innerSL_apply_apply ℝ])
      exact (HasFDerivAt.fun_sum fun k _ ↦ hder k).congr_fderiv
        (by ext; simp [bG, innerSL_apply_apply ℝ])
    · have hcard : (B.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_univ B).trans (by simp)
      by_cases hr : r = 0
      · rw [show bG r B θ - bG r B θ' = (B.card : ℝ) * (θ - θ') by
          simp only [bG, sG, hr, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]; ring,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
      · rw [show bG r B θ - bG r B θ' = -((B.card : ℝ) * (θ - θ')) by
          simp only [bG, sG, hr, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]; ring,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
  have hint_minibatch (f : Finset (Fin 2) → ℝ) :
      ∫ B, f B ∂(minibatchMeasure 2 1) = (2 : ℝ)⁻¹ * (f {0} + f {1}) := by
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hdisj : ({0} : Finset (Fin 2)) ∉ ({{1}} : Finset (Finset (Fin 2))) := by decide
    let s := (Finset.univ : Finset (Fin 2)).powersetCard 1
    have hint : ∀ B ∈ s, Integrable f (((s.card : ℝ≥0∞)⁻¹) • Measure.dirac B) := fun B _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp [s, hpc])
    rw [minibatchMeasure_def, Measure.uniformOfFinset, integral_finsetSum_measure hint]
    simp [s, hpc, Finset.sum_insert hdisj, mul_add]
  have htot (θ : ℝ) : totalDomLoss Q bL θ = 0 := by
    rw [totalDomLoss_apply, Fin.sum_univ_two, domLoss_apply, domLoss_apply]
    change (2 : ℝ)⁻¹ * ((∫ b, bL 0 b θ ∂minibatchMeasure 2 1) +
      ∫ b, bL 1 b θ ∂minibatchMeasure 2 1) = 0
    rw [hint_minibatch (fun b ↦ bL 0 b θ), hint_minibatch (fun b ↦ bL 1 b θ)]
    simp [bL, sL]; ring
  have hgrad (θ : ℝ) : totalDomGrad Q bG θ = 0 := by
    rw [totalDomGrad_apply, Fin.sum_univ_two, domGrad_apply, domGrad_apply]
    change (2 : ℝ)⁻¹ • ((∫ b, bG 0 b θ ∂minibatchMeasure 2 1) +
      ∫ b, bG 1 b θ ∂minibatchMeasure 2 1) = 0
    rw [hint_minibatch (fun b ↦ bG 0 b θ), hint_minibatch (fun b ↦ bG 1 b θ)]
    simp [bG, sG]; ring
  have hind (z : (_ : Fin 2) × Finset (Fin 2)) (θ : ℝ) :
      bG z.1 z.2 θ = ((2 * 2 : ℕ) : ℝ)⁻¹ •
        ∑ i : Fin 2 × Fin 2, samplingWeight 2 2 1 z i • sG i.1 i.2 θ := by
    rcases z with ⟨r, B⟩
    rw [Fintype.sum_prod_type]
    simp only [bG, samplingWeight_def, smul_eq_mul, Fin.sum_univ_two]
    fin_cases r <;>
      · simp only [Fin.isValue, true_and, one_ne_zero, Fin.zero_eta, Fin.mk_one, false_and,
          ↓reduceIte, zero_mul, add_zero, zero_add]
        by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B
        · rw [show B = {0, 1} by ext x; fin_cases x <;> simp [h0, h1]]; simp; ring
        · rw [show B = {0} by ext x; fin_cases x <;> simp [h0, h1]]; simp
        · rw [show B = {1} by ext x; fin_cases x <;> simp [h0, h1]]; simp
        · rw [show B = ∅ by ext x; fin_cases x <;> simp [h0, h1]]; simp
  refine ⟨hsmooth, fun θ _ ↦ by change totalDomLoss Q bL 0 ≤ totalDomLoss Q bL θ; rw [htot, htot],
    hind, fun θ ↦ by rw [integral_subsamplingMeasure Q fun _ ↦ Integrable.of_finite,
      totalDomGrad_apply]; simp only [domGrad_apply, Q], fun i ↦ ?_, ?_⟩
  · obtain ⟨hInt, hSq⟩ := integral_samplingWeight_sq_eq (by decide : 0 < 2) (by decide : 1 ≤ 1)
      (by decide : 1 ≤ 2) i
    exact ⟨hInt, by simpa using hSq⟩
  · rintro ⟨M₁, M₂, M₃, hER⟩
    rw [expectedResidual_iff] at hER
    let θ : ℝ := M₃ + 1
    have hbound := hER.2.2.2.2 θ
    rw [integral_subsamplingMeasure Q (fun _ ↦ Integrable.of_finite), Fin.sum_univ_two,
      htot θ, htot 0, hgrad θ] at hbound
    change (2 : ℝ)⁻¹ • ((∫ b, ‖bG 0 b θ‖ ^ 2 ∂minibatchMeasure 2 1) +
      ∫ b, ‖bG 1 b θ‖ ^ 2 ∂minibatchMeasure 2 1) ≤ _ at hbound
    rw [hint_minibatch (fun b ↦ ‖bG 0 b θ‖ ^ 2), hint_minibatch (fun b ↦ ‖bG 1 b θ‖ ^ 2)] at hbound
    simp only [bG, sG, Finset.sum_singleton, ↓reduceIte,
      (by decide : ((1 : Fin 2) = 0) ↔ False), Real.norm_eq_abs, abs_neg, sq_abs, smul_eq_mul,
      sub_self, mul_zero, abs_zero, zero_pow two_ne_zero, zero_add] at hbound
    have hM3 : 0 ≤ M₃ := hER.2.2.1
    nlinarith [show (M₃ + 1) ^ 2 ≤ M₃ by
      have : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (θ ^ 2 + θ ^ 2) + (2 : ℝ)⁻¹ * (θ ^ 2 + θ ^ 2)) =
          (M₃ + 1) ^ 2 := by dsimp [θ]; ring
      linarith]

end Discrepancy4

/-! ### 5. Unscaled Constants in Stationarity Theorem (`thm:stationary`) -/

section Discrepancy5

/-- Unscaled minimum iteration count `T_min` from `Theorem \ref{thm:stationary}`
(`main_neurips.tex:1105`). -/
def paperTMin (S : ℕ) (L M₁ M₂ M₃ M₄ ε : ℝ) : ℝ :=
  (12 * M₄ / (ε ^ 2 * (S : ℝ))) *
    max (max 1 (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2))
      (max (4 * M₂ * L) (12 * M₃ * (S : ℝ) * L))

/-- Defining equation for `paperTMin`. -/
theorem paperTMin_def (S : ℕ) (L M₁ M₂ M₃ M₄ ε : ℝ) :
    paperTMin S L M₁ M₂ M₃ M₄ ε =
      (12 * M₄ / (ε ^ 2 * (S : ℝ))) *
        max (max 1 (24 * M₁ * M₄ * (S : ℝ) * L / ε ^ 2))
          (max (4 * M₂ * L) (12 * M₃ * (S : ℝ) * L)) := by rfl

/-- Unscaled perturbation-radius upper bound `\overline{\rho}` from
`Theorem \ref{thm:stationary}` (`main_neurips.tex:1106`). -/
def paperRhoMax (S : ℕ) (L ε : ℝ) : ℝ :=
  ((S : ℝ) * L)⁻¹ * min 1 (min (ε ^ 2 / 12) (ε / (2 * Real.sqrt (6 * L))))

/-- Defining equation for `paperRhoMax`. -/
theorem paperRhoMax_def (S : ℕ) (L ε : ℝ) :
    paperRhoMax S L ε =
      ((S : ℝ) * L)⁻¹ * min 1 (min (ε ^ 2 / 12) (ε / (2 * Real.sqrt (6 * L)))) := by rfl

/-- Unscaled step-size upper bound `\overline{\gamma}` from `Theorem \ref{thm:stationary}`
(`main_neurips.tex:1107`). -/
def paperGammaMax (S : ℕ) (L M₁ M₂ M₃ ε : ℝ) (T : ℕ) : ℝ :=
  min (min 1 (((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹))
    (min ((4 * M₂ * L)⁻¹) (ε ^ 2 / (12 * M₃ * (S : ℝ) * L)))

/-- Defining equation for `paperGammaMax`. -/
theorem paperGammaMax_def (S : ℕ) (L M₁ M₂ M₃ ε : ℝ) (T : ℕ) :
    paperGammaMax S L M₁ M₂ M₃ ε T =
      min (min 1 (((S : ℝ) * Real.sqrt (2 * M₁ * L * (T : ℝ)))⁻¹))
        (min ((4 * M₂ * L)⁻¹) (ε ^ 2 / (12 * M₃ * (S : ℝ) * L))) := by rfl

/-- Discrete measurable space on `Equiv.Perm (Fin 10)` for the `S = 10` counterexample. -/
local instance instMeasurableSpacePermFin10 : MeasurableSpace (Equiv.Perm (Fin 10)) := ⊤

local instance instMeasurableSingletonClassPermFin10 :
    MeasurableSingletonClass (Equiv.Perm (Fin 10)) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on `Equiv.Perm (Fin 2)` for the `S = 2` counterexample. -/
local instance instMeasurableSpacePermFin2Errata : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤

local instance instMeasurableSingletonClassPermFin2Errata :
    MeasurableSingletonClass (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩

/-- Counterexample showing the missing factor of `S` in `(4 * M₂ * L)⁻¹` of
`Theorem \ref{thm:stationary}`: on `S = 10` identical `1`-smooth quadratic domains
`L_r(θ) = θ ^ 2 / 2` with strictly positive ER constants `(M₁, M₂, M₃) = (1 / 200, 1, 1 / 40)`,
`θ₀ = 2`, `ε = 1`, `T = 10 ≥ paperTMin`, `ρ = 0 ≤ paperRhoMax`, and `γ = 1 / 4 ≤ paperGammaMax`,
the DGSAM iterates satisfy `|θ_t| = 2 * (3 / 2) ^ t ≥ 2 > ε` at every `t < T`. -/
theorem errata_stationary_M2_missing_S :
    let Q : Fin 10 → Measure Unit := fun _ ↦ Measure.dirac ()
    let batchLoss : (r : Fin 10) → Unit → ℝ → ℝ := fun _ _ θ ↦ θ ^ 2 / 2
    let batchGrad : (r : Fin 10) → Unit → ℝ → ℝ := fun _ _ θ ↦ θ
    let θ₀ : ℝ := 2
    let θ_star : ℝ := 0
    let M₁ : ℝ := 1 / 200
    let M₂ : ℝ := 1
    let M₃ : ℝ := 1 / 40
    let ε : ℝ := 1
    let T : ℕ := 10
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 4
    BatchLSmooth batchLoss batchGrad 1 ∧
      ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃ ∧
      paperTMin 10 1 M₁ M₂ M₃ (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) ε ≤
        (T : ℝ) ∧
      0 ≤ ρ ∧ ρ ≤ paperRhoMax 10 1 ε ∧
      0 < γ ∧ γ ≤ paperGammaMax 10 1 M₁ M₂ M₃ ε T ∧
      ε < (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad
          (dgsamTraj (by decide : 0 < 10) batchGrad ρ γ θ₀ ω t)‖ ∂(trajMeasure Q)) := by
  let Q : Fin 10 → Measure Unit := fun _ ↦ Measure.dirac ()
  let bL : (r : Fin 10) → Unit → ℝ → ℝ := fun _ _ θ ↦ θ ^ 2 / 2
  let bG : (r : Fin 10) → Unit → ℝ → ℝ := fun _ _ θ ↦ θ
  let θ₀ : ℝ := 2
  let θ_star : ℝ := 0
  let M₁ : ℝ := 1 / 200
  let M₂ : ℝ := 1
  let M₃ : ℝ := 1 / 40
  let ε : ℝ := 1
  let T : ℕ := 10
  let ρ : ℝ := 0
  let γ : ℝ := 1 / 4
  have hsmooth : BatchLSmooth bL bG 1 := batchLSmooth_iff.mpr fun _ _ ↦ by
    simpa [bL, bG] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have htot (θ : ℝ) : totalDomLoss Q bL θ = θ ^ 2 / 2 := by
    simp [totalDomLoss_apply, domLoss_apply, Q, bL, Finset.sum_const]
  have hgrad (θ : ℝ) : totalDomGrad Q bG θ = θ := by
    simp [totalDomGrad_apply, domGrad_apply, Q, bG, Finset.sum_const]
  have her : ExpectedResidual Q bL bG θ_star M₁ M₂ M₃ := by
    rw [expectedResidual_iff]
    refine ⟨by norm_num [M₁], by norm_num [M₂], by norm_num [M₃], fun θ _ ↦ ?_, fun θ ↦ ?_⟩
    · change totalDomLoss Q bL θ_star ≤ totalDomLoss Q bL θ
      rw [htot, htot]; dsimp [θ_star]; nlinarith [sq_nonneg θ]
    · rw [integral_subsamplingMeasure Q fun _ ↦ Integrable.of_finite, htot θ, htot θ_star,
        hgrad θ]
      simp [bG, Q, Finset.sum_const, θ_star, M₁, M₂, M₃]
      nlinarith [sq_nonneg θ]
  have hTmin : paperTMin 10 1 M₁ M₂ M₃ (totalDomLoss Q bL θ₀ - totalDomLoss Q bL θ_star) ε ≤
      (T : ℝ) := by
    rw [paperTMin_def, htot θ₀, htot θ_star]
    norm_num [θ₀, θ_star, M₁, M₂, M₃, ε, T]
  have hρ_le : ρ ≤ paperRhoMax 10 1 ε := by
    rw [paperRhoMax_def]
    have hsqrt : 0 ≤ Real.sqrt (6 * 1) := Real.sqrt_nonneg _
    have hdiv : 0 ≤ ε / (2 * Real.sqrt (6 * 1)) := div_nonneg (by norm_num [ε]) (by linarith)
    refine mul_nonneg (by norm_num) (le_min (by norm_num) (le_min (by norm_num [ε]) hdiv))
  have hγ_le : γ ≤ paperGammaMax 10 1 M₁ M₂ M₃ ε T := by
    rw [paperGammaMax_def]
    have hrad : (10 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)) ≤ 4 := by
      rw [show (4 : ℝ) = (10 : ℝ) * (2 / 5) by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [M₁, T]⟩
    have hsqrt_pos : 0 < (10 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)) := by
      refine mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num [M₁, T]))
    have hM1 : γ ≤ ((10 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num [γ]) hsqrt_pos]
      exact hrad.trans_eq (by norm_num [γ])
    refine le_min (le_min (by norm_num [γ]) hM1)
      (le_min (by norm_num [γ, M₂]) (by norm_num [γ, M₃, ε]))
  have htraj (ω : ℕ → Equiv.Perm (Fin 10) × (Fin 10 → Unit)) (t : ℕ) :
      dgsamTraj (by decide : 0 < 10) bG ρ γ θ₀ ω t = (-(3 / 2 : ℝ)) ^ t * 2 := by
    induction t with
    | zero => simp [θ₀]
    | succ t ih =>
      rw [dgsamTraj_succ, ih, dgsamStep_apply]
      have hg (j : Fin 11) : dgsamGrad (by decide : 0 < 10) bG (ω t).1 (ω t).2 ρ
          ((-(3 / 2 : ℝ)) ^ t * 2) j = (-(3 / 2 : ℝ)) ^ t * 2 := by
        rw [show ρ = 0 from rfl, dgsamGrad_rho_zero]
      simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        smul_eq_mul]
      norm_num [γ]; ring
  refine ⟨hsmooth, her, hTmin, le_rfl, hρ_le, by norm_num [γ], hγ_le, ?_⟩
  have hterm (t : ℕ) :
      2 ≤ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 10) bG ρ γ θ₀ ω t)‖
        ∂(trajMeasure Q) := by
    have hfun : (fun ω ↦ ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 10) bG ρ γ θ₀ ω t)‖) =
        fun _ ↦ (3 / 2 : ℝ) ^ t * 2 := by
      ext ω
      rw [htraj ω t, hgrad, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hfun, integral_const, probReal_univ, one_smul]
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    linarith
  have hinf : 2 ≤ (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
      (fun t ↦ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 10) bG ρ γ θ₀ ω t)‖
        ∂(trajMeasure Q)) :=
    (Finset.le_inf'_iff _ _).mpr fun t _ ↦ hterm t
  linarith [show ε = 1 from rfl]

/-- Counterexample showing the missing `ε ^ (-2)` factor on `12 * M₃ * S * L` in
`paperTMin` of `Theorem \ref{thm:stationary}`: on `S = 2` domains with noisy balanced
`1`-smooth losses `L_r(±, θ) = θ ^ 2 / 2 ± θ` (`M₃ = 1` irreducible), `θ₀ = 1 / 3`, `ε = 1 / 10`,
`T = 800 ≥ paperTMin`, `ρ = 0 ≤ paperRhoMax`, and `γ = 1 / 2400 ≤ paperGammaMax`, every iterate
`t < T` satisfies `E‖∇ L_s(θ_t)‖ ≥ 1 / 9 > ε` (and `E‖∇ L_s(θ_t)‖ ^ 2 ≥ 1 / 81 > ε ^ 2`). -/
theorem errata_stationary_M3_missing_eps_sq :
    let Q : Fin 2 → Measure Bool := fun _ ↦ (uniformBool : Measure Bool)
    let batchLoss : (r : Fin 2) → Bool → ℝ → ℝ :=
      fun _ b θ ↦ θ ^ 2 / 2 + (if b then (1 : ℝ) else -1) * θ
    let batchGrad : (r : Fin 2) → Bool → ℝ → ℝ :=
      fun _ b θ ↦ θ + (if b then (1 : ℝ) else -1)
    let θ₀ : ℝ := 1 / 3
    let θ_star : ℝ := 0
    let M₁ : ℝ := 1 / 1000
    let M₂ : ℝ := 1
    let M₃ : ℝ := 1
    let ε : ℝ := 1 / 10
    let T : ℕ := 800
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 2400
    BatchLSmooth batchLoss batchGrad 1 ∧
      ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃ ∧
      (∀ m₁ m₂ m₃ : ℝ, ExpectedResidual Q batchLoss batchGrad θ_star m₁ m₂ m₃ → 1 ≤ m₃) ∧
      paperTMin 2 1 M₁ M₂ M₃ (totalDomLoss Q batchLoss θ₀ - totalDomLoss Q batchLoss θ_star) ε ≤
        (T : ℝ) ∧
      0 ≤ ρ ∧ ρ ≤ paperRhoMax 2 1 ε ∧
      0 < γ ∧ γ ≤ paperGammaMax 2 1 M₁ M₂ M₃ ε T ∧
      ε < (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad
          (dgsamTraj (by decide : 0 < 2) batchGrad ρ γ θ₀ ω t)‖ ∂(trajMeasure Q)) ∧
      ε ^ 2 < (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
        (fun t ↦ ∫ ω, ‖totalDomGrad Q batchGrad
          (dgsamTraj (by decide : 0 < 2) batchGrad ρ γ θ₀ ω t)‖ ^ 2 ∂(trajMeasure Q)) := by
  let Q : Fin 2 → Measure Bool := fun _ ↦ (uniformBool : Measure Bool)
  let bL : (r : Fin 2) → Bool → ℝ → ℝ :=
    fun _ b θ ↦ θ ^ 2 / 2 + (if b then (1 : ℝ) else -1) * θ
  let bG : (r : Fin 2) → Bool → ℝ → ℝ :=
    fun _ b θ ↦ θ + (if b then (1 : ℝ) else -1)
  let θ₀ : ℝ := 1 / 3
  let θ_star : ℝ := 0
  let M₁ : ℝ := 1 / 1000
  let M₂ : ℝ := 1
  let M₃ : ℝ := 1
  let ε : ℝ := 1 / 10
  let T : ℕ := 800
  let ρ : ℝ := 0
  let γ : ℝ := 1 / 2400
  have hsmooth : BatchLSmooth bL bG 1 := batchLSmooth_iff.mpr fun r b ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨zero_le_one, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
    · have hd : HasDerivAt (bL r b) (bG r b θ) θ := by
        rw [show bL r b = fun t : ℝ ↦ t ^ 2 / 2 + (if b then (1 : ℝ) else -1) * t from rfl]
        exact (((hasDerivAt_pow 2 θ).div_const 2).add
          ((hasDerivAt_id θ).const_mul _)).congr_deriv (by simp [bG])
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp [innerSL_apply_apply ℝ])
    · rw [show bG r b θ - bG r b θ' = θ - θ' by dsimp [bG]; ring, one_mul]
  have hdomL (r : Fin 2) (θ : ℝ) : domLoss Q bL r θ = θ ^ 2 / 2 := by
    rw [domLoss_apply]; change ∫ b, bL r b θ ∂(uniformBool : Measure Bool) = _
    rw [integral_uniformBool]; simp [bL]; ring
  have hdomG (r : Fin 2) (θ : ℝ) : domGrad Q bG r θ = θ := by
    rw [domGrad_apply]; change ∫ b, bG r b θ ∂(uniformBool : Measure Bool) = _
    rw [integral_uniformBool]; simp [bG]; ring
  have htot (θ : ℝ) : totalDomLoss Q bL θ = θ ^ 2 / 2 := by
    rw [totalDomLoss_apply, Fin.sum_univ_two, hdomL, hdomL]; ring
  have hgrad (θ : ℝ) : totalDomGrad Q bG θ = θ := by
    rw [totalDomGrad_apply, Fin.sum_univ_two, hdomG, hdomG, smul_eq_mul]; ring
  have hsub_sq (θ : ℝ) :
      ∫ z, ‖bG z.1 z.2 θ‖ ^ 2 ∂(subsamplingMeasure Q) = θ ^ 2 + 1 := by
    rw [integral_subsamplingMeasure Q fun _ ↦ Integrable.of_finite, Fin.sum_univ_two]
    have hi (r : Fin 2) : ∫ b, ‖bG r b θ‖ ^ 2 ∂(Q r) = θ ^ 2 + 1 := by
      change ∫ b, ‖bG r b θ‖ ^ 2 ∂(uniformBool : Measure Bool) = _
      rw [integral_uniformBool]; simp [bG, Real.norm_eq_abs, sq_abs]; ring
    simp only [hi, smul_eq_mul]; ring
  have her : ExpectedResidual Q bL bG θ_star M₁ M₂ M₃ := by
    rw [expectedResidual_iff]
    refine ⟨by norm_num [M₁], by norm_num [M₂], by norm_num [M₃], fun θ _ ↦ ?_, fun θ ↦ ?_⟩
    · change totalDomLoss Q bL θ_star ≤ totalDomLoss Q bL θ
      rw [htot, htot]; dsimp [θ_star]; nlinarith [sq_nonneg θ]
    · rw [hsub_sq θ, htot θ, htot θ_star, hgrad θ, Real.norm_eq_abs, sq_abs]
      dsimp [θ_star, M₁, M₂, M₃]; nlinarith [sq_nonneg θ]
  have hm3_min : ∀ m₁ m₂ m₃ : ℝ,
      ExpectedResidual Q bL bG θ_star m₁ m₂ m₃ → 1 ≤ m₃ := by
    intro m₁ m₂ m₃ hm
    have h0 := (expectedResidual_iff.mp hm).2.2.2.2 0
    rw [hsub_sq 0, htot 0, hgrad 0] at h0
    dsimp [θ_star] at h0; linarith [show ‖(0 : ℝ)‖ ^ 2 = 0 by simp]
  have hTmin : paperTMin 2 1 M₁ M₂ M₃ (totalDomLoss Q bL θ₀ - totalDomLoss Q bL θ_star) ε ≤
      (T : ℝ) := by
    rw [paperTMin_def, htot θ₀, htot θ_star]
    norm_num [θ₀, θ_star, M₁, M₂, M₃, ε, T]
  have hρ_le : ρ ≤ paperRhoMax 2 1 ε := by
    rw [paperRhoMax_def]
    have hsqrt : 0 ≤ Real.sqrt (6 * 1) := Real.sqrt_nonneg _
    have hdiv : 0 ≤ ε / (2 * Real.sqrt (6 * 1)) := div_nonneg (by norm_num [ε]) (by linarith)
    refine mul_nonneg (by norm_num) (le_min (by norm_num) (le_min (by norm_num [ε]) hdiv))
  have hγ_le : γ ≤ paperGammaMax 2 1 M₁ M₂ M₃ ε T := by
    rw [paperGammaMax_def]
    have hrad : (2 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)) ≤ 2400 := by
      rw [show (2400 : ℝ) = (2 : ℝ) * 1200 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [M₁, T]⟩
    have hsqrt_pos : 0 < (2 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)) := by
      refine mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num [M₁, T]))
    have hM1 : γ ≤ ((2 : ℝ) * Real.sqrt (2 * M₁ * 1 * (T : ℝ)))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num [γ]) hsqrt_pos]
      exact hrad.trans_eq (by norm_num [γ])
    refine le_min (le_min (by norm_num [γ]) hM1)
      (le_min (by norm_num [γ, M₂]) (by norm_num [γ, M₃, ε]))
  have hIntTraj (t : ℕ) :
      Integrable (fun ω ↦ dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t) (trajMeasure Q) := by
    have hsq := integrable_dgsamTraj_sub_norm_sq (by decide : 0 < 2) Q hsmooth
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite) ρ γ θ₀ t
    have hasm : AEStronglyMeasurable
        (fun ω ↦ dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t) (trajMeasure Q) :=
      aestronglyMeasurable_dgsamTraj (by decide : 0 < 2) Q hsmooth
        (fun _ _ ↦ Integrable.of_finite) ρ γ θ₀ t
    refine ((integrable_const (1 + |θ₀|)).add hsq).mono' hasm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    let x := dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t
    have hsq_abs : |x - θ₀| ^ 2 = (x - θ₀) ^ 2 := sq_abs _
    have h1 : |x - θ₀| ≤ 1 + (x - θ₀) ^ 2 := by
      nlinarith [sq_nonneg (|x - θ₀| - 1), abs_nonneg (x - θ₀)]
    have htri : |x| ≤ |x - θ₀| + |θ₀| := by simpa using abs_add_le (x - θ₀) θ₀
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
    change |x| ≤ 1 + |θ₀| + (x - θ₀) ^ 2
    linarith
  have hstep_int (θ : ℝ) :
      ∫ p, dgsamStep (by decide : 0 < 2) bG ρ γ θ p.1 p.2 ∂(stepMeasure Q) =
        (1199 / 1200 : ℝ) * θ := by
    have hIntGrad (j : Fin 3) :
        Integrable (fun p ↦ dgsamGrad (by decide : 0 < 2) bG p.1 p.2 ρ θ j) (stepMeasure Q) :=
      integrable_dgsamGrad (by decide : 0 < 2) Q hsmooth (fun _ _ ↦ Integrable.of_finite) ρ θ j
    have hIntSum :
        Integrable (fun p ↦ ∑ j : Fin 3, dgsamGrad (by decide : 0 < 2) bG p.1 p.2 ρ θ j)
          (stepMeasure Q) := integrable_finsetSum Finset.univ fun j _ ↦ hIntGrad j
    have hstepEq : (fun p : Equiv.Perm (Fin 2) × (Fin 2 → Bool) ↦
          dgsamStep (by decide : 0 < 2) bG ρ γ θ p.1 p.2) =
        fun p ↦ θ - (γ * ((2 : ℝ) / ((2 : ℝ) + 1))) *
          ∑ j : Fin 3, dgsamGrad (by decide : 0 < 2) bG p.1 p.2 ρ θ j := by
      ext p; simp [dgsamStep_apply, smul_eq_mul]
    rw [hstepEq, integral_sub (integrable_const _) (hIntSum.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hIntGrad j]
    have hj (j : Fin 3) :
        ∫ p, dgsamGrad (by decide : 0 < 2) bG p.1 p.2 ρ θ j ∂(stepMeasure Q) = θ := by
      have heq : (fun p : Equiv.Perm (Fin 2) × (Fin 2 → Bool) ↦
            dgsamGrad (by decide : 0 < 2) bG p.1 p.2 ρ θ j) =
          fun p ↦ bG (p.1 (stepDomainIdx (by decide : 0 < 2) j))
            (p.2 (p.1 (stepDomainIdx (by decide : 0 < 2) j))) θ := by
        ext p; exact dgsamGrad_rho_zero (by decide : 0 < 2) bG p.1 p.2 θ j
      rw [heq, (subsampling_unbiased Q bG θ (stepDomainIdx (by decide : 0 < 2) j)
        fun _ ↦ Integrable.of_finite).1, hgrad θ]
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [γ]; ring
  have hexp (t : ℕ) :
      ∫ ω, dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t ∂(trajMeasure Q) =
        (1199 / 1200 : ℝ) ^ t * (1 / 3) := by
    induction t with
    | zero => simp [θ₀]
    | succ t ih =>
      let Φ : (Equiv.Perm (Fin 2) × (Fin 2 → Bool)) × ℝ → ℝ :=
        fun q ↦ dgsamStep (by decide : 0 < 2) bG ρ γ q.2 q.1.1 q.1.2
      have hΦ_meas : AEStronglyMeasurable
          (fun q : (Equiv.Perm (Fin 2) × (Fin 2 → Bool)) ×
              (Fin t → Equiv.Perm (Fin 2) × (Fin 2 → Bool)) ↦
            Φ (q.1, dgsamFinTraj (by decide : 0 < 2) bG ρ γ θ₀ t q.2))
          ((stepMeasure Q).prod (Measure.pi fun _ : Fin t ↦ stepMeasure Q)) :=
        Measurable.aestronglyMeasurable fun s _ ↦ (Set.toFinite _).measurableSet
      have hpeel := integral_trajMeasure_step_peel (by decide : 0 < 2) Q bG ρ γ θ₀ t hΦ_meas
        (by simpa [Φ, dgsamTraj_succ] using hIntTraj (t + 1))
      have heq_peel : ∫ ω, dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω (t + 1) ∂(trajMeasure Q) =
          ∫ ω, (∫ p, dgsamStep (by decide : 0 < 2) bG ρ γ
            (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t) p.1 p.2 ∂(stepMeasure Q))
            ∂(trajMeasure Q) := by
        simpa [Φ, dgsamTraj_succ] using hpeel.2
      rw [heq_peel]
      simp_rw [hstep_int]
      rw [integral_const_mul, ih]
      ring
  have hbern (t : ℕ) (ht : t < T) :
      (1 / 3 : ℝ) ≤ (1199 / 1200 : ℝ) ^ t := by
    have hle : (1199 / 1200 : ℝ) ^ T ≤ (1199 / 1200 : ℝ) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht.le
    have h1 : (1 : ℝ) + (T : ℝ) * (-1 / 1200 : ℝ) ≤ (1 + (-1 / 1200 : ℝ)) ^ T :=
      one_add_mul_le_pow (by norm_num) T
    have h2 : (1 / 3 : ℝ) ≤ (1199 / 1200 : ℝ) ^ T := by
      norm_num [T] at h1 ⊢; exact h1
    exact h2.trans hle
  have htermL1 (t : ℕ) (ht : t < T) :
      1 / 9 ≤ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖
        ∂(trajMeasure Q) := by
    have hge : 1 / 9 ≤ ∫ ω, dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t ∂(trajMeasure Q) := by
      rw [hexp t]; linarith [hbern t ht]
    have hmono : ∫ ω, dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t ∂(trajMeasure Q) ≤
        ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖
          ∂(trajMeasure Q) := by
      refine integral_mono (hIntTraj t) ?_ fun ω ↦ ?_
      · have hasm : AEStronglyMeasurable
            (fun ω ↦ ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖)
            (trajMeasure Q) := by
          simp_rw [hgrad]
          exact (hIntTraj t).aestronglyMeasurable.norm
        refine (hIntTraj t).norm.mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [hgrad, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [hgrad, Real.norm_eq_abs]; exact le_abs_self _
    exact hge.trans hmono
  have htermL2 (t : ℕ) (ht : t < T) :
      1 / 81 ≤ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖ ^ 2
        ∂(trajMeasure Q) := by
    have hIntNorm : Integrable
        (fun ω ↦ ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖)
        (trajMeasure Q) := by
      simp_rw [hgrad]; exact (hIntTraj t).norm
    have hIntSq : Integrable
        (fun ω ↦ ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖ ^ 2)
        (trajMeasure Q) := by
      simpa [hgrad] using integrable_dgsamTraj_totalDomGrad_norm_sq (by decide : 0 < 2) Q hsmooth
        (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
        (fun _ _ ↦ Integrable.of_finite) ρ γ θ₀ t
    have hjensen := PaperLib.MeasureTheory.sq_integral_le_integral_sq hIntNorm hIntSq
    have h1 := htermL1 t ht
    nlinarith
  refine ⟨hsmooth, her, hm3_min, hTmin, le_rfl, hρ_le, by norm_num [γ], hγ_le, ?_, ?_⟩
  · have hinf : 1 / 9 ≤ (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
        (fun t ↦ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖
          ∂(trajMeasure Q)) :=
      (Finset.le_inf'_iff _ _).mpr fun t ht ↦ htermL1 t (Finset.mem_range.mp ht)
    linarith [show ε = 1 / 10 from rfl]
  · have hinf : 1 / 81 ≤ (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by decide))
        (fun t ↦ ∫ ω, ‖totalDomGrad Q bG (dgsamTraj (by decide : 0 < 2) bG ρ γ θ₀ ω t)‖ ^ 2
          ∂(trajMeasure Q)) :=
      (Finset.le_inf'_iff _ _).mpr fun t ht ↦ htermL2 t (Finset.mem_range.mp ht)
    linarith [show ε ^ 2 = 1 / 100 from by norm_num [ε]]

/-- Witness showing the missing factor of `S` under the radical in `paperRhoMax` of
`Theorem \ref{thm:stationary}`: at `S = 16`, `L = 1`, `ε = 3`, `γ = 1`, and
`ρ = paperRhoMax 16 1 3`, both `0 < ρ` and `dgsamRhoMax 16 1 3 < ρ` hold, while the proof's
quadratic perturbation bound `2 * S ^ 3 * L ^ 3 * γ * ρ ^ 2 ≤ ε ^ 2 / 6` and the total floor
`2 * S * L * (ρ + S ^ 2 * L ^ 2 * γ * ρ ^ 2) ≤ ε ^ 2` (`main_neurips.tex:1172,1178`) both fail
strictly (`2 * S ^ 3 * L ^ 3 * γ * ρ ^ 2 = 12 > 9 = ε ^ 2`). -/
theorem errata_stationary_rho_missing_S :
    let S : ℕ := 16
    let L : ℝ := 1
    let ε : ℝ := 3
    let γ : ℝ := 1
    let ρ : ℝ := paperRhoMax S L ε
    0 < ρ ∧
      dgsamRhoMax S L ε < ρ ∧
      ε ^ 2 / 6 < 2 * (S : ℝ) ^ 3 * L ^ 3 * γ * ρ ^ 2 ∧
      ε ^ 2 < 2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2) := by
  let S : ℕ := 16
  let L : ℝ := 1
  let ε : ℝ := 3
  let γ : ℝ := 1
  let ρ : ℝ := paperRhoMax S L ε
  have hsqrt6_lo : (2 : ℝ) < Real.sqrt 6 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt6_hi : Real.sqrt 6 < 5 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt48_lo : (6 : ℝ) < Real.sqrt 48 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hρ_eq : ρ = 3 / (32 * Real.sqrt 6) := by
    dsimp [ρ, paperRhoMax, S, L, ε]
    have h1 : 3 / (2 * Real.sqrt 6) ≤ (3 : ℝ) ^ 2 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 / (2 * Real.sqrt 6) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [show (6 : ℝ) * 1 = 6 by norm_num, min_eq_right h1, min_eq_right h2]
    ring
  have hdgsam_le : dgsamRhoMax S L ε ≤ 3 / (32 * Real.sqrt 48) := by
    rw [dgsamRhoMax_def]
    dsimp [S, L, ε]
    rw [show 3 * (16 : ℝ) * 1 = 48 by norm_num]
    have hmin : min 1 (min ((3 : ℝ) ^ 2 / 12) (3 / (2 * Real.sqrt 48))) ≤
        3 / (2 * Real.sqrt 48) := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans_eq (by ring)
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hdgsam_lt : dgsamRhoMax S L ε < ρ := by
    refine hdgsam_le.trans_lt ?_
    rw [hρ_eq]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hρ_sq : ρ ^ 2 = 3 / 2048 := by
    rw [hρ_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hquad_val : 2 * (S : ℝ) ^ 3 * L ^ 3 * γ * ρ ^ 2 = 12 := by
    rw [hρ_sq]; norm_num [S, L, γ]
  have hquad : ε ^ 2 / 6 < 2 * (S : ℝ) ^ 3 * L ^ 3 * γ * ρ ^ 2 := by
    rw [hquad_val]; norm_num [ε]
  have htot : ε ^ 2 < 2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2) := by
    have h2 : 2 * (S : ℝ) * L * (ρ + (S : ℝ) ^ 2 * L ^ 2 * γ * ρ ^ 2) =
        2 * (S : ℝ) * L * ρ + 2 * (S : ℝ) ^ 3 * L ^ 3 * γ * ρ ^ 2 := by ring
    rw [h2, hquad_val]
    have hpos : 0 < 2 * (S : ℝ) * L * ρ := by positivity
    norm_num [ε]; linarith
  exact ⟨hρ_pos, hdgsam_lt, hquad, htot⟩

end Discrepancy5

end Papers.arxiv_2503_23430
