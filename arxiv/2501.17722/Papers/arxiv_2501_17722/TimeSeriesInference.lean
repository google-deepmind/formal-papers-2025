module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.SMixingInference
public import PaperLib.Statistics.TimeSeries.MMixingCLT

import PaperLib.Statistics.TimeSeries.MMixingMoments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Covariance

/-!
# Stationary Time Series Inference for Empirical Integrated Quantiles

Asymptotic inference for empirical upper-, lower-, and middle-layer integrated quantiles of
strictly stationary real-valued time series $X : \mathbb{Z} \to \Omega \to \mathbb{R}$. Together
with `Papers.«arxiv-2501.17722».SMixingInference` (which establishes the $S$-mixing tightness and
$o_{\mathbb{P}}(1)$ linearizations together with counterexamples refuting the un-negated lower- and
middle-layer formulas), this module establishes $L^r$ moment-class membership from $M_r$-mixing,
causal AR(1) $M_r$-mixing truncation bounds, the Berkes–Hörmann–Schauer stationary $M_r$-mixing
central limit theorem, $1$-Lipschitz permanence of the excess observables, asymptotic Gaussian
normality of all three empirical integrated quantile layers with two-sided autocovariance-series
variances, and a genuinely dependent causal AR(1) joint witness (`φ = 1 / 4`, `0 < cov[X 1, X 0]`).

## Main declarations

* `Papers.«arxiv-2501.17722».isMomentCdf_of_memLp`,
  `Papers.«arxiv-2501.17722».isMomentCdf_of_isMMixingWith`: marginal moment-class membership
  `IsMomentCdf r F` (`F ∈ ℱ_r = ℱ^+_r ∩ ℱ^-_r`) from `L^r(P)` integrability and `IsMMixingWith r`.
* `Papers.«arxiv-2501.17722».ar1Process_integral_rpow_sub_ar1Approx_le`,
  `Papers.«arxiv-2501.17722».ar1Process_isMMixingWith_and_isBigO`,
  `Papers.«arxiv-2501.17722».exists_bhs_mmix_rate_iff_one_lt`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_tsAvg_of_isMMixingWith`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_tsAvg_of_isMMixingWith_eta`: causal AR(1)
  $M_r$-mixing verification and stationary $M_r$-mixing central limit theorems (`2 < r`).
* `Papers.«arxiv-2501.17722».isIntStationary_upperExcessRV`,
  `Papers.«arxiv-2501.17722».isMMixingWith_upperExcessRV`,
  `Papers.«arxiv-2501.17722».isIntStationary_lowerExcessRV`,
  `Papers.«arxiv-2501.17722».isMMixingWith_lowerExcessRV`,
  `Papers.«arxiv-2501.17722».isIntStationary_middleExcessRV`,
  `Papers.«arxiv-2501.17722».isMMixingWith_middleExcessRV`: strict stationarity and $1$-Lipschitz
  $M_r$-mixing permanence for the upper-, lower-, and middle-layer excess processes.
* `Papers.«arxiv-2501.17722».tendstoInDistribution_upperLayerInt_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_middleLayerInt_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_upperLayerInt_tsEmpiricalCdf_eta`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf_eta`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_middleLayerInt_tsEmpiricalCdf_eta`: asymptotic
  Gaussian normality of empirical upper-, lower-, and middle-layer integrated quantiles under
  joint $S$- and $M_r$-mixing.
* `Papers.«arxiv-2501.17722».exists_nontrivial_ar1_timeSeries_inference_witness`: dependent causal
  AR(1) process (`φ = 1 / 4`, `0 < cov[X 1, X 0; P]`) simultaneously satisfying all time-series
  tightness, $o_{\mathbb{P}}(1)$ expansion, and Gaussian limit theorems.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3` (Section 8, with Subsection
8.1 re-exported from `Papers.«arxiv-2501.17722».SMixingInference` and Subsection 8.2 proved below,
`IntegratedQ-21.tex`):
* `\label{section-mmix}`, `\eqref{eq-1dupper-bbb}`, `\eqref{eq-1da-bbb}`, `\eqref{eq-1db-bbb}`,
  `\label{cond-c}`, `\eqref{cond-c1}`, `\label{cond-d}`, `\eqref{cond-d1}`:
  `isMomentCdf_of_memLp`, `isMomentCdf_of_isMMixingWith`,
  `ar1Process_integral_rpow_sub_ar1Approx_le`, `ar1Process_isMMixingWith_and_isBigO`.
* `\label{bhs-theorem-mmix}`, `\eqref{bhs-1-mmix}`, `\eqref{bhs-2-mmix}`, `\eqref{bhs-3-mmix}`:
  `exists_bhs_mmix_rate_iff_one_lt`, `tendstoInDistribution_tsAvg_of_isMMixingWith`,
  `tendstoInDistribution_tsAvg_of_isMMixingWith_eta`.
* `\label{cor-mmix}` (parts (1), (2), and (3)):
  `isIntStationary_upperExcessRV`, `isMMixingWith_upperExcessRV`,
  `isIntStationary_lowerExcessRV`, `isMMixingWith_lowerExcessRV`,
  `isIntStationary_middleExcessRV`, `isMMixingWith_middleExcessRV`,
  `tendstoInDistribution_upperLayerInt_tsEmpiricalCdf`,
  `tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf`,
  `tendstoInDistribution_middleLayerInt_tsEmpiricalCdf`,
  `tendstoInDistribution_upperLayerInt_tsEmpiricalCdf_eta`,
  `tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf_eta`,
  `tendstoInDistribution_middleLayerInt_tsEmpiricalCdf_eta`.

## Formalization notes

See `Papers.«arxiv-2501.17722».SMixingInference` and `README.md#formalization-notes` for the sign
repair and
counterexamples (`cor_smix_2_sign_counterexample`, `cor_smix_3_sign_counterexample`) on
`\label{cor-smix-2}` (`\eqref{eq-1da-smix}`) and `\label{cor-smix-3}` (`\eqref{eq-1db-smix}`).
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Private measurability and index helpers -/

private lemma sum_Icc_one_natCast_eq_sum_range_mmix (g : ℤ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t =
      ∑ k ∈ Finset.range n, g ((k : ℤ) + 1) :=
  (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) + 1)
    (fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨(t - 1).toNat, by
      simp only [Finset.mem_Icc] at ht
      simp only [Finset.mem_range]; omega, by
      simp only [Finset.mem_Icc] at ht; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma isCdf_of_measureReal_le_mmix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {F : ℝ → ℝ}
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) : IsCdf F := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have heq : (cdf (P.map X) : ℝ → ℝ) = F :=
    funext fun x ↦ (Measure.cdf_map P X hX x).trans (hFX x)
  exact heq ▸ isCdf_cdf (P.map X)

private lemma aemeasurable_scaled_excess_avg_mmix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t)) {h : ℝ → ℝ} (hh : Measurable h) (c : ℝ)
    (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, h (X ((k : ℤ) + 1) ω)) -
      c)) P :=
  (measurable_const.mul ((measurable_const.mul
    (Finset.measurable_sum (Finset.range n) fun k _ ↦ hh.comp (hX ((k : ℤ) + 1)))).sub_const
    c)).aemeasurable

private lemma aemeasurable_neg_scaled_excess_avg_mmix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t)) {h : ℝ → ℝ}
    (hh : Measurable h) (c : ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ -√(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, h (X ((k : ℤ) + 1) ω)) -
      c)) P :=
  (measurable_const.mul ((measurable_const.mul
    (Finset.measurable_sum (Finset.range n) fun k _ ↦ hh.comp (hX ((k : ℤ) + 1)))).sub_const
    c)).aemeasurable

private lemma aemeasurable_scaled_upperLayer_mmix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t)) (F : ℝ → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * (upperLayerInt (tsEmpiricalCdf X n ω) p - upperLayerInt F p))
      P := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [aemeasurable_const]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact (measurable_const.mul ((measurable_upperLayerInt_eval (isCdf_tsEmpiricalCdf X hn)
      (measurable_tsEmpiricalCdf hX n) hp).sub_const _)).aemeasurable

private lemma aemeasurable_scaled_lowerLayer_mmix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t)) (F : ℝ → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * (lowerLayerInt (tsEmpiricalCdf X n ω) p - lowerLayerInt F p))
      P := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [aemeasurable_const]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact (measurable_const.mul ((measurable_lowerLayerInt_eval (isCdf_tsEmpiricalCdf X hn)
      (measurable_tsEmpiricalCdf hX n) hp).sub_const _)).aemeasurable

private lemma aemeasurable_scaled_middleLayer_mmix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t)) (F : ℝ → ℝ) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : p₂ < 1) (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * (middleLayerInt (tsEmpiricalCdf X n ω) p₁ p₂ -
      middleLayerInt F p₁ p₂)) P := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [aemeasurable_const]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact (measurable_const.mul ((measurable_middleLayerInt_eval (isCdf_tsEmpiricalCdf X hn)
      (measurable_tsEmpiricalCdf hX n) hp₁ hp₂).sub_const _)).aemeasurable

/-! ### Moment-class bridge, causal AR(1) $M_r$-mixing, stationary CLT, and layer normality -/

section MMixingInference

/-- If `X : Ω → ℝ` belongs to `L^r(P)` (`0 < r`) on a probability space with cumulative
distribution function `F`, then `IsMomentCdf r F` holds (`F ∈ ℱ_r = ℱ^+_r ∩ ℱ^-_r`). -/
theorem isMomentCdf_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {X : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal r) P) {F : ℝ → ℝ}
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) :
    IsMomentCdf r F := by
  have hXaem : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hF : IsCdf F := isCdf_of_measureReal_le_mmix hXaem hFX
  rw [isMomentCdf_iff_integrable_abs_rpow hr hF, ← map_eq_stieltjesMeasure_of_cdf_eq hF hXaem hFX]
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hint := hX.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hint
  have hg_meas : Measurable (fun x : ℝ ↦ |x| ^ r) := continuous_abs.measurable.pow_const r
  exact (integrable_map_measure hg_meas.aestronglyMeasurable hXaem).mpr
    (hint.congr (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))

/-- Any `M_r`-mixing time series `X` on a probability space automatically has marginal cumulative
distribution function `F ∈ IsMomentCdf r`. -/
theorem isMomentCdf_of_isMMixingWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {X : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    (hmix : IsMMixingWith r X P ϱ) {F : ℝ → ℝ} (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x) :
    IsMomentCdf r F := by
  obtain ⟨Ψ, hfam⟩ := hmix
  exact isMomentCdf_of_memLp (zero_lt_one.trans_le hfam.one_le_exponent) (hfam.memLp_process 0) hFX

/-- Minkowski $L^r$ truncation-error bound (`2 ≤ r`, `1 ≤ m`) for the causal AR(1) process:
`(E[|X_t - Ψ_t^(m)|^r])^(1/r) ≤ |φ|^(m+1) / (1 - |φ|) * (E[|ε_0|^r])^(1/r)`. -/
theorem ar1Process_integral_rpow_sub_ar1Approx_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r φ : ℝ} (hr : 2 ≤ r) (hφ : |φ| < 1) {ε : ℤ → Ω → ℝ}
    (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε P)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P) (hmean0 : ∫ ω, ε 0 ω ∂P = 0)
    (hmem0 : MemLp (ε 0) (ENNReal.ofReal r) P) {m : ℕ} (hm : 1 ≤ m) (t : ℤ) :
    (∫ ω, |ar1Process φ ε t ω - ar1Approx φ ε m t ω| ^ r ∂P) ^ (1 / r) ≤
      |φ| ^ (m + 1) / (1 - |φ|) * (∫ ω, |ε 0 ω| ^ r ∂P) ^ (1 / r) := by
  have hfam := isMMixingFamily_causalLinearProcess_pow (p := r) hr hφ hmeas hindep hident hmean0
    hmem0
  rw [← ar1Process_eq_causalLinearProcess, ← ar1Approx_def,
    eLpNorm_toReal_eq_integral_rpow (by linarith : 0 < r) (hmeas 0).aestronglyMeasurable] at hfam
  exact hfam.integral_rpow_le hm t

/-- Causal AR(1) $M_r$-mixing (`2 ≤ r`) with geometric rate decaying faster than `(m : ℝ) ^ (-A)`
for every `A : ℝ`. -/
theorem ar1Process_isMMixingWith_and_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r φ : ℝ} (hr : 2 ≤ r) (hφ : |φ| < 1) {ε : ℤ → Ω → ℝ}
    (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε P)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P) (hmean0 : ∫ ω, ε 0 ω ∂P = 0)
    (hmem0 : MemLp (ε 0) (ENNReal.ofReal r) P) (A : ℝ) :
    let ϱ : ℕ → ℝ :=
      fun m ↦ |φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal r) P).toReal
    IsMMixingFamily r (ar1Process φ ε) P (ar1Approx φ ε) ϱ ∧
      IsMMixingWith r (ar1Process φ ε) P ϱ ∧
      (ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) := by
  have hfam := isMMixingFamily_causalLinearProcess_pow (p := r) hr hφ hmeas hindep hident hmean0
    hmem0
  rw [← ar1Process_eq_causalLinearProcess, ← ar1Approx_def] at hfam
  exact ⟨hfam, hfam.isMMixingWith,
    isBigO_ar1_mMixingRate_rpow hφ (eLpNorm (ε 0) (ENNReal.ofReal r) P).toReal A⟩

/-- For `2 < r`, the $\eta$-parameterized Berkes–Hörmann–Schauer exponent condition
`∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A ∧ (1 + η) / r < 1 / 2` is equivalent to
`1 < A`. -/
theorem exists_bhs_mmix_rate_iff_one_lt {r A : ℝ} (hr : 2 < r) :
    (∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A ∧ (1 + η) / r < 1 / 2) ↔
      1 < A := by
  refine ⟨fun ⟨_, _, hA, _⟩ ↦ (le_max_left 1 _).trans_lt hA, fun hA ↦ ?_⟩
  refine ⟨(r - 2) / 3, by linarith, max_lt hA ?_, ?_⟩
  · have hr0 : r ≠ 0 := by linarith
    have hr2 : r - 2 ≠ 0 := by linarith
    have heq : (r - 2) / (2 * ((r - 2) / 3)) * (1 - (1 + (r - 2) / 3) / r) =
        1 - 1 / (2 * r) := by field_simp [hr0, hr2]; ring
    rw [heq]
    have hpos : 0 < 1 / (2 * r) := by positivity
    linarith
  · rw [div_lt_iff₀ (by linarith : 0 < r)]
    linarith

/-- Stationary $M_r$-mixing central limit theorem (`2 < r`, `1 < A`) with absolutely summable
covariances `∑' h : ℤ, cov[X 0, X h; P] = longRunVariance X P ≥ 0`. -/
theorem tendstoInDistribution_tsAvg_of_isMMixingWith {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ} {r A : ℝ} {ϱ : ℕ → ℝ}
    (hstat : IsIntStationary X P) (hmix : IsMMixingWith r X P ϱ) (hr : 2 < r) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hZ : HasLaw Z (gaussianReal 0 (longRunVariance X P).toNNReal) P') :
    Summable (fun h : ℤ ↦ |cov[X 0, X h; P]|) ∧
      0 ≤ longRunVariance X P ∧
      longRunVariance X P = (∑' h : ℤ, cov[X 0, X h; P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
          ∫ ω', X 0 ω' ∂P)) atTop Z (fun _ ↦ P) P' := by
  obtain ⟨Ψ, hfam⟩ := hmix
  have hX0_2 : MemLp (X 0) 2 P := by
    have hm := (hfam.memLp_process 0).mono_exponent (ENNReal.ofReal_le_ofReal hr.le)
    rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hm
  have hws : IsWeaklyStationary X P := hstat.isWeaklyStationary hX0_2
  have hcov_eq : ∀ h : ℤ, cov[X 0, X h; P] = autocovariance X P h := fun h ↦ by
    rw [hws.cov_eq_autocovariance 0 h, zero_sub, hws.autocovariance_neg h]
  have hsum_abs := hstat.summable_abs_autocovariance_of_isMMixingWith hfam.isMMixingWith hr.le hA
    hO
  have hclt := hstat.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith
    hfam.isMMixingWith hr hA hO hZ
  simp_rw [sum_Icc_one_natCast_eq_sum_range_mmix] at hclt
  exact ⟨hsum_abs.congr fun h ↦ by rw [hcov_eq], hws.longRunVariance_nonneg hsum_abs,
    by rw [longRunVariance_def]; exact tsum_congr fun h ↦ (hcov_eq h).symm, hclt⟩

/-- $\eta$-parameterized stationary $M_r$-mixing central limit theorem under
`max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A` and `(1 + η) / r < 1 / 2` (`η > 0`). -/
theorem tendstoInDistribution_tsAvg_of_isMMixingWith_eta {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℤ → Ω → ℝ} {Z : Ω' → ℝ} {r A : ℝ} {ϱ : ℕ → ℝ}
    (hstat : IsIntStationary X P) (hmix : IsMMixingWith r X P ϱ) (hr : 2 < r)
    (h_eta : ∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A ∧ (1 + η) / r < 1 / 2)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hZ : HasLaw Z (gaussianReal 0 (longRunVariance X P).toNNReal) P') :
    Summable (fun h : ℤ ↦ |cov[X 0, X h; P]|) ∧
      0 ≤ longRunVariance X P ∧
      longRunVariance X P = (∑' h : ℤ, cov[X 0, X h; P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
          ∫ ω', X 0 ω' ∂P)) atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_tsAvg_of_isMMixingWith hstat hmix hr
    ((exists_bhs_mmix_rate_iff_one_lt hr).mp h_eta) hO hZ

/-- Strict stationarity of the transformed upper-excess process `t ↦ upperExcessRV F p (X t ·)`. -/
theorem isIntStationary_upperExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hstat : IsIntStationary X P) (F : ℝ → ℝ) (p : ℝ) :
    IsIntStationary (fun t ω ↦ upperExcessRV F p (X t ω)) P :=
  hstat.comp_measurable (measurable_upperExcessRV F p)

/-- $1$-Lipschitz permanence of `IsMMixingWith` under `upperExcessRV F p`. -/
theorem isMMixingWith_upperExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} {X : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (hmix : IsMMixingWith r X P ϱ)
    (F : ℝ → ℝ) (p : ℝ) :
    IsMMixingWith r (fun t ω ↦ upperExcessRV F p (X t ω)) P ϱ :=
  hmix.comp_lipschitz_one (abs_upperExcessRV_sub_le F p)

/-- Strict stationarity of the transformed lower-excess process `t ↦ lowerExcessRV F p (X t ·)`. -/
theorem isIntStationary_lowerExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hstat : IsIntStationary X P) (F : ℝ → ℝ) (p : ℝ) :
    IsIntStationary (fun t ω ↦ lowerExcessRV F p (X t ω)) P :=
  hstat.comp_measurable (measurable_lowerExcessRV F p)

/-- $1$-Lipschitz permanence of `IsMMixingWith` under `lowerExcessRV F p`. -/
theorem isMMixingWith_lowerExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} {X : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (hmix : IsMMixingWith r X P ϱ)
    (F : ℝ → ℝ) (p : ℝ) :
    IsMMixingWith r (fun t ω ↦ lowerExcessRV F p (X t ω)) P ϱ :=
  hmix.comp_lipschitz_one (abs_lowerExcessRV_sub_le F p)

/-- Strict stationarity of the transformed middle-excess process
`t ↦ middleExcessRV F p₁ p₂ (X t ·)`. -/
theorem isIntStationary_middleExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hstat : IsIntStationary X P) (F : ℝ → ℝ) (p₁ p₂ : ℝ) :
    IsIntStationary (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P :=
  hstat.comp_measurable (measurable_middleExcessRV F p₁ p₂)

/-- $1$-Lipschitz permanence of `IsMMixingWith` under `middleExcessRV F p₁ p₂` when `IsCdf F` and
`0 < p₁ ≤ p₂ < 1`. -/
theorem isMMixingWith_middleExcessRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} {X : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (hmix : IsMMixingWith r X P ϱ)
    {F : ℝ → ℝ} (hF : IsCdf F) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    IsMMixingWith r (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P ϱ :=
  hmix.comp_lipschitz_one (abs_middleExcessRV_sub_le F (hF.genInvCdf_mono hp₁ hp₁₂ hp₂))

/-- Asymptotic normality of the empirical upper-layer integrated quantile under stationary $S$-
and $M_r$-mixing (`2 < r`, `4 < A_s`, `1 < A_m`): `longRunVariance (upperExcessRV F p ∘ X) P`
equals the absolutely summable series `∑' h : ℤ, cov[h_1(X 0), h_1(X h); P]`, and both the
excess-sum statistic and `√n * (upperLayerInt (tsEmpiricalCdf X n ω) p - upperLayerInt F p)`
converge in distribution to `Z ~ N(0, longRunVariance (upperExcessRV F p ∘ X))`. -/
theorem tendstoInDistribution_upperLayerInt_tsEmpiricalCdf {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {Z : Ω' → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hAm : 1 < A_m) (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ) (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    (hZ : HasLaw Z (gaussianReal 0
      (longRunVariance (fun t ω ↦ upperExcessRV F p (X t ω)) P).toNNReal) P') :
    Summable (fun h : ℤ ↦
        |cov[fun ω ↦ upperExcessRV F p (X 0 ω), fun ω ↦ upperExcessRV F p (X h ω); P]|) ∧
      longRunVariance (fun t ω ↦ upperExcessRV F p (X t ω)) P =
        (∑' h : ℤ,
          cov[fun ω ↦ upperExcessRV F p (X 0 ω), fun ω ↦ upperExcessRV F p (X h ω); P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ *
          (∑ k ∈ Finset.range n, upperExcessRV F p (X ((k : ℤ) + 1) ω)) -
            ∫ ω', upperExcessRV F p (X 0 ω') ∂P)) atTop Z (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (tsEmpiricalCdf X n ω) p - upperLayerInt F p))
        atTop Z (fun _ ↦ P) P' := by
  obtain ⟨Υ, hfam_s⟩ := hmix_s
  have hX_meas : ∀ t : ℤ, Measurable (X t) := hfam_s.measurable_process
  have hF1 : IsMomentCdf 1 F :=
    (isMomentCdf_of_isMMixingWith hmix_m hFX).mono_exponent zero_lt_one (by linarith)
  obtain ⟨hsum, _, hlrv_eq, hclt⟩ := tendstoInDistribution_tsAvg_of_isMMixingWith
    (isIntStationary_upperExcessRV hstat F p) (isMMixingWith_upperExcessRV hmix_m F p)
    hr hAm hϱ hZ
  have hexp := sqrt_mul_upperLayerInt_tsEmpiricalCdf_tendstoInMeasure hθ hc hAs hstat hFX
    hF1.upper hholder hfam_s.isSMixingWith hδ hp hcont
  exact ⟨hsum, hlrv_eq, hclt, (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (aemeasurable_scaled_upperLayer_mmix hX_meas F hp)
    (aemeasurable_scaled_excess_avg_mmix hX_meas (measurable_upperExcessRV F p) _) hexp).mpr hclt⟩

/-- Asymptotic normality of the empirical lower-layer integrated quantile under stationary $S$-
and $M_r$-mixing (`2 < r`, `4 < A_s`, `1 < A_m`): `longRunVariance (lowerExcessRV F p ∘ X) P`
equals the absolutely summable series `∑' h : ℤ, cov[h_0(X 0), h_0(X h); P]`, the centered lower
excess sum converges in distribution to `-Z`, and
`√n * (lowerLayerInt (tsEmpiricalCdf X n ω) p - lowerLayerInt F p)` converges in distribution to
`Z ~ N(0, longRunVariance (lowerExcessRV F p ∘ X))`. -/
theorem tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {Z : Ω' → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hAm : 1 < A_m) (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ) (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    (hZ : HasLaw Z (gaussianReal 0
      (longRunVariance (fun t ω ↦ lowerExcessRV F p (X t ω)) P).toNNReal) P') :
    Summable (fun h : ℤ ↦
        |cov[fun ω ↦ lowerExcessRV F p (X 0 ω), fun ω ↦ lowerExcessRV F p (X h ω); P]|) ∧
      longRunVariance (fun t ω ↦ lowerExcessRV F p (X t ω)) P =
        (∑' h : ℤ,
          cov[fun ω ↦ lowerExcessRV F p (X 0 ω), fun ω ↦ lowerExcessRV F p (X h ω); P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ *
          (∑ k ∈ Finset.range n, lowerExcessRV F p (X ((k : ℤ) + 1) ω)) -
            ∫ ω', lowerExcessRV F p (X 0 ω') ∂P)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (tsEmpiricalCdf X n ω) p - lowerLayerInt F p))
        atTop Z (fun _ ↦ P) P' := by
  obtain ⟨Υ, hfam_s⟩ := hmix_s
  have hX_meas : ∀ t : ℤ, Measurable (X t) := hfam_s.measurable_process
  have hF1 : IsMomentCdf 1 F :=
    (isMomentCdf_of_isMMixingWith hmix_m hFX).mono_exponent zero_lt_one (by linarith)
  have hnegZ : HasLaw (fun ω' ↦ -Z ω')
      (gaussianReal 0 (longRunVariance (fun t ω ↦ lowerExcessRV F p (X t ω)) P).toNNReal) P' := by
    have hg := gaussianReal_neg hZ
    rw [neg_zero] at hg
    exact hg
  obtain ⟨hsum, _, hlrv_eq, hclt⟩ := tendstoInDistribution_tsAvg_of_isMMixingWith
    (isIntStationary_lowerExcessRV hstat F p) (isMMixingWith_lowerExcessRV hmix_m F p)
    hr hAm hϱ hnegZ
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -√(n : ℝ) * ((n : ℝ)⁻¹ *
        (∑ k ∈ Finset.range n, lowerExcessRV F p (X ((k : ℤ) + 1) ω)) -
          ∫ ω', lowerExcessRV F p (X 0 ω') ∂P)) atTop Z (fun _ ↦ P) P' := by
    have hc_neg := hclt.continuous_comp continuous_neg
    simpa only [Function.comp_def, neg_mul, neg_neg] using hc_neg
  have hexp := sqrt_mul_lowerLayerInt_tsEmpiricalCdf_tendstoInMeasure hθ hc hAs hstat hFX
    hF1.lower hholder hfam_s.isSMixingWith hδ hp hcont
  exact ⟨hsum, hlrv_eq, hclt, (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (aemeasurable_scaled_lowerLayer_mmix hX_meas F hp)
    (aemeasurable_neg_scaled_excess_avg_mmix hX_meas (measurable_lowerExcessRV F p) _) hexp).mpr
    hclt_neg⟩

/-- Asymptotic normality of the empirical middle-layer integrated quantile under stationary $S$-
and $M_r$-mixing (`2 < r`, `4 < A_s`, `1 < A_m`): `longRunVariance (middleExcessRV F p₁ p₂ ∘ X) P`
equals the absolutely summable series `∑' h : ℤ, cov[h_{1/2}(X 0), h_{1/2}(X h); P]`, the centered
middle excess sum converges in distribution to `-Z`, and
`√n * (middleLayerInt (tsEmpiricalCdf X n ω) p₁ p₂ - middleLayerInt F p₁ p₂)` converges in
distribution to `Z ~ N(0, longRunVariance (middleExcessRV F p₁ p₂ ∘ X))`. -/
theorem tendstoInDistribution_middleLayerInt_tsEmpiricalCdf {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {Z : Ω' → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p₁ p₂ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hAm : 1 < A_m) (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ) (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂)
    (hZ : HasLaw Z (gaussianReal 0
      (longRunVariance (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P).toNNReal) P') :
    Summable (fun h : ℤ ↦
        |cov[fun ω ↦ middleExcessRV F p₁ p₂ (X 0 ω),
          fun ω ↦ middleExcessRV F p₁ p₂ (X h ω); P]|) ∧
      longRunVariance (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P =
        (∑' h : ℤ,
          cov[fun ω ↦ middleExcessRV F p₁ p₂ (X 0 ω),
            fun ω ↦ middleExcessRV F p₁ p₂ (X h ω); P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ *
          (∑ k ∈ Finset.range n, middleExcessRV F p₁ p₂ (X ((k : ℤ) + 1) ω)) -
            ∫ ω', middleExcessRV F p₁ p₂ (X 0 ω') ∂P)) atTop (fun ω' ↦ -Z ω') (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (middleLayerInt (tsEmpiricalCdf X n ω) p₁ p₂ -
          middleLayerInt F p₁ p₂))
        atTop Z (fun _ ↦ P) P' := by
  obtain ⟨Υ, hfam_s⟩ := hmix_s
  have hX_meas : ∀ t : ℤ, Measurable (X t) := hfam_s.measurable_process
  have hFc : IsCdf F := isCdf_of_measureReal_le_mmix (hX_meas 0).aemeasurable hFX
  have hnegZ : HasLaw (fun ω' ↦ -Z ω')
      (gaussianReal 0 (longRunVariance (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P).toNNReal)
      P' := by
    have hg := gaussianReal_neg hZ
    rw [neg_zero] at hg
    exact hg
  obtain ⟨hsum, _, hlrv_eq, hclt⟩ := tendstoInDistribution_tsAvg_of_isMMixingWith
    (isIntStationary_middleExcessRV hstat F p₁ p₂)
    (isMMixingWith_middleExcessRV hmix_m hFc hp₁ hp₁₂.le hp₂) hr hAm hϱ hnegZ
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ -√(n : ℝ) * ((n : ℝ)⁻¹ *
        (∑ k ∈ Finset.range n, middleExcessRV F p₁ p₂ (X ((k : ℤ) + 1) ω)) -
          ∫ ω', middleExcessRV F p₁ p₂ (X 0 ω') ∂P)) atTop Z (fun _ ↦ P) P' := by
    have hc_neg := hclt.continuous_comp continuous_neg
    simpa only [Function.comp_def, neg_mul, neg_neg] using hc_neg
  have hexp := sqrt_mul_middleLayerInt_tsEmpiricalCdf_tendstoInMeasure hθ hc hAs hstat hFX
    hholder hfam_s.isSMixingWith hδ hp₁ hp₁₂ hp₂ hcont₁ hcont₂
  exact ⟨hsum, hlrv_eq, hclt, (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (aemeasurable_scaled_middleLayer_mmix hX_meas F hp₁ hp₂)
    (aemeasurable_neg_scaled_excess_avg_mmix hX_meas (measurable_middleExcessRV F p₁ p₂) _)
    hexp).mpr hclt_neg⟩

/-- $\eta$-parameterized canonical Gaussian-measure form of upper-layer asymptotic normality under
joint $S$- and $M_r$-mixing (`2 < r`; `IsMomentCdf r F` follows from `IsMMixingWith r X P ϱ` via
`isMomentCdf_of_isMMixingWith`). -/
theorem tendstoInDistribution_upperLayerInt_tsEmpiricalCdf_eta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ)
    (h_eta : ∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A_m ∧ (1 + η) / r < 1 / 2)
    (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (tsEmpiricalCdf X n ω) p - upperLayerInt F p))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (longRunVariance (fun t ω ↦ upperExcessRV F p (X t ω)) P).toNNReal) :=
  (tendstoInDistribution_upperLayerInt_tsEmpiricalCdf hθ hc hAs hr
    ((exists_bhs_mmix_rate_iff_one_lt hr).mp h_eta) hstat hFX hholder hmix_s hδ hmix_m hϱ hp hcont
    ⟨aemeasurable_id, Measure.map_id⟩).2.2.2

/-- $\eta$-parameterized canonical Gaussian-measure form of lower-layer asymptotic normality under
joint $S$- and $M_r$-mixing (`2 < r`; `IsMomentCdf r F` follows from `IsMMixingWith r X P ϱ` via
`isMomentCdf_of_isMMixingWith`). -/
theorem tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf_eta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ)
    (h_eta : ∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A_m ∧ (1 + η) / r < 1 / 2)
    (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (tsEmpiricalCdf X n ω) p - lowerLayerInt F p))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (longRunVariance (fun t ω ↦ lowerExcessRV F p (X t ω)) P).toNNReal) :=
  (tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf hθ hc hAs hr
    ((exists_bhs_mmix_rate_iff_one_lt hr).mp h_eta) hstat hFX hholder hmix_s hδ hmix_m hϱ hp hcont
    ⟨aemeasurable_id, Measure.map_id⟩).2.2.2

/-- $\eta$-parameterized canonical Gaussian-measure form of middle-layer asymptotic normality under
joint $S$- and $M_r$-mixing (`2 < r`; `IsMomentCdf r F` follows from `IsMMixingWith r X P ϱ` via
`isMomentCdf_of_isMMixingWith`). -/
theorem tendstoInDistribution_middleLayerInt_tsEmpiricalCdf_eta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ ϱ : ℕ → ℝ}
    {θ c A_s r A_m p₁ p₂ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hAs : 4 < A_s) (hr : 2 < r)
    (hstat : IsIntStationary X P) (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix_s : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A_s / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_s))
    (hmix_m : IsMMixingWith r X P ϱ)
    (h_eta : ∃ η > 0, max 1 ((r - 2) / (2 * η) * (1 - (1 + η) / r)) < A_m ∧ (1 + η) / r < 1 / 2)
    (hϱ : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A_m))
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (middleLayerInt (tsEmpiricalCdf X n ω) p₁ p₂ -
        middleLayerInt F p₁ p₂))
      atTop id (fun _ ↦ P)
      (gaussianReal 0
        (longRunVariance (fun t ω ↦ middleExcessRV F p₁ p₂ (X t ω)) P).toNNReal) :=
  (tendstoInDistribution_middleLayerInt_tsEmpiricalCdf hθ hc hAs hr
    ((exists_bhs_mmix_rate_iff_one_lt hr).mp h_eta) hstat hFX hholder hmix_s hδ hmix_m hϱ hp₁ hp₁₂
    hp₂ hcont₁ hcont₂ ⟨aemeasurable_id, Measure.map_id⟩).2.2.2

end MMixingInference

/-! ### Non-degenerate dependent causal AR(1) joint witness -/

section DependentAr1Witness

private lemma genInvCdf_eq_two_mul_sub_one_of_cdf_affine {F : ℝ → ℝ} (hF : IsCdf F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (haff : ∀ x ∈ Set.Icc (2 * a - 1) (2 * b - 1), F x = (x + 1) / 2)
    {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    genInvCdf F u = 2 * u - 1 := by
  have hu0 : 0 < u := ha.trans_lt hu.1
  have hu1 : u < 1 := hu.2.trans_le hb
  refine le_antisymm ?_ ?_
  · rw [hF.genInvCdf_le_iff hu0 hu1,
      haff (2 * u - 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    linarith
  · by_contra! hlt
    let y : ℝ := max (2 * a - 1) (genInvCdf F u)
    have hy_mem : y ∈ Set.Icc (2 * a - 1) (2 * b - 1) :=
      ⟨le_max_left _ _, max_le (by linarith [hu.1, hu.2]) (by linarith [hu.2])⟩
    have hFy_ge : u ≤ F y := (hF.genInvCdf_le_iff hu0 hu1).mp (le_max_right _ _)
    have hFy_lt : F y < u := by
      rw [haff y hy_mem]
      have hy_lt : y < 2 * u - 1 := max_lt (by linarith [hu.1]) hlt
      linarith
    linarith

/-- Non-degenerate dependent causal AR(1) joint witness (`φ = 1 / 4`) on a `[Nontrivial]`
probability space simultaneously inhabiting and satisfying all time-series tightness,
$o_{\mathbb{P}}(1)$ expansion, and Gaussian central limit theorems at `p = 1 / 2` and
`(p₁, p₂) = (3 / 8, 5 / 8)` with strictly positive lag-$1$ autocovariance `0 < cov[X 1, X 0; P]`. -/
theorem exists_nontrivial_ar1_timeSeries_inference_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ε : ℤ → Ω → ℝ) (δ ϱ : ℕ → ℝ),
      let X := ar1Process (1 / 4) ε
      let F := (cdf (P.map (X 0)) : ℝ → ℝ)
      IsIntStationary X P ∧
        0 < cov[X 1, X 0; P] ∧
        IsMomentCdf 4 F ∧
        (∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
        IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ ∧
        (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) ∧
        IsMMixingWith 4 X P ϱ ∧
        (ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) ∧
        (∀ u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), genInvCdf F u = 2 * u - 1) ∧
        ContinuousAt (genInvCdf F) (1 / 2) ∧
        ContinuousAt (genInvCdf F) (3 / 8) ∧
        ContinuousAt (genInvCdf F) (5 / 8) ∧
        (∀ η > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
          P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n ω) F} < η) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (tsEmpiricalCdf X n ω) (1 / 2) -
            upperLayerInt F (1 / 2)))
          atTop id (fun _ ↦ P)
          (gaussianReal 0
            (longRunVariance (fun t ω ↦ upperExcessRV F (1 / 2) (X t ω)) P).toNNReal) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (tsEmpiricalCdf X n ω) (1 / 2) -
            lowerLayerInt F (1 / 2)))
          atTop id (fun _ ↦ P)
          (gaussianReal 0
            (longRunVariance (fun t ω ↦ lowerExcessRV F (1 / 2) (X t ω)) P).toNNReal) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) * (middleLayerInt (tsEmpiricalCdf X n ω) (3 / 8) (5 / 8) -
            middleLayerInt F (3 / 8) (5 / 8)))
          atTop id (fun _ ↦ P)
          (gaussianReal 0
            (longRunVariance (fun t ω ↦ middleExcessRV F (3 / 8) (5 / 8) (X t ω)) P).toNNReal) := by
  let U₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure U₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ U₁)
  let ε : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t
  let φ : ℝ := 1 / 4
  have hφ_lt : |φ| < 1 := by norm_num [φ]
  have hφ_le : |φ| ≤ 1 / 3 := by norm_num [φ]
  have hmeas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ measurable_pi_apply t
  have hindep : iIndepFun ε P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ U₁)
  have hmap : ∀ t : ℤ, P.map (ε t) = U₁ :=
    fun t ↦ (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ U₁) t).map_eq
  have hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P :=
    fun t ↦ ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap t, hmap 0]⟩
  have hae_abs : ∀ᵐ ω ∂P, |ε 0 ω| ≤ 1 := by
    have hmem : ∀ᵐ x ∂(P.map (ε 0)), x ∈ Set.Ioc (-1 : ℝ) 1 :=
      (hmap 0).symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [(ae_map_iff (hmeas 0).aemeasurable measurableSet_Ioc).mp hmem] with ω hω
    exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hmean0 : ∫ ω, ε 0 ω ∂P = 0 := by
    have h : ∫ x, x ∂(P.map (ε 0)) = ∫ ω, ε 0 ω ∂P :=
      integral_map (hmeas 0).aemeasurable aestronglyMeasurable_id
    rw [hmap 0, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at h
    simpa using h.symm
  have hmem2 : MemLp (ε 0) 2 P :=
    MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hae_abs)
  have hmem4 : MemLp (ε 0) (ENNReal.ofReal 4) P :=
    MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hae_abs)
  let X := ar1Process φ ε
  let F : ℝ → ℝ := cdf (P.map (X 0))
  let δ : ℕ → ℝ := fun m ↦
    φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-(8 : ℝ))) ^ 2 * (Var[ε 0; P] / (1 - φ ^ 2))
  let ϱ : ℕ → ℝ :=
    fun m ↦ |φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal 4) P).toReal
  have hstat := isIntStationary_ar1Process (φ := φ) hmeas hindep hident
  have hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x := fun x ↦
    (Measure.cdf_map P (X 0) (measurable_ar1Process hmeas 0).aemeasurable x).symm
  have hmix_s : IsSMixingWith X P (fun m ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ := by
    simpa only [div_one] using
      isSMixingWith_ar1Process_rpow hφ_lt hmeas hindep hident hmean0 hmem2 (by norm_num)
  have hδ_O : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ) :=
    isBigO_ar1_sMixingDelta_rpow hφ_lt 8 (Var[ε 0; P] / (1 - φ ^ 2)) 8
  obtain ⟨_, hmix_m, hϱ_O⟩ :=
    ar1Process_isMMixingWith_and_isBigO (r := 4) (by norm_num) hφ_lt hmeas hindep hident hmean0
      hmem4 2
  have hF4 : IsMomentCdf 4 F := isMomentCdf_of_isMMixingWith hmix_m hFX
  have hholder : ∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ) := fun x y ↦ by
    rw [Real.rpow_one]
    exact abs_cdf_ar1Process_uniform_sub_le hφ_lt hmeas hindep hmap x y
  have hF_aff : ∀ x ∈ Set.Icc (2 * (1 / 4 : ℝ) - 1) (2 * (3 / 4 : ℝ) - 1),
      F x = (x + 1) / 2 := fun x hx ↦
    cdf_ar1Process_uniform_eq_on_Icc hφ_le hmeas hindep hmap
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq_eq : ∀ u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), genInvCdf F u = 2 * u - 1 := fun _ hu ↦
    genInvCdf_eq_two_mul_sub_one_of_cdf_affine hF4.isCdf (by norm_num) (by norm_num) hF_aff hu
  have hcont_of_mem : ∀ {p : ℝ}, p ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) → ContinuousAt (genInvCdf F) p :=
    fun hp ↦ ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hp.1 hp.2) fun u hu ↦ (hq_eq u hu).symm)
  have hcont12 : ContinuousAt (genInvCdf F) (1 / 2) := hcont_of_mem ⟨by norm_num, by norm_num⟩
  have hcont38 : ContinuousAt (genInvCdf F) (3 / 8) := hcont_of_mem ⟨by norm_num, by norm_num⟩
  have hcont58 : ContinuousAt (genInvCdf F) (5 / 8) := hcont_of_mem ⟨by norm_num, by norm_num⟩
  have hcov_pos : 0 < cov[X 1, X 0; P] := by
    have hae_rec : X 1 =ᵐ[P] (fun ω ↦ φ * X 0 ω) + ε 1 :=
      (ar1Process_ae_eq_mul_add hφ_lt hindep hident hmean0 hmem2 1).trans
        (Eventually.of_forall fun ω ↦ by simp [X])
    have hX0_2 : MemLp (X 0) 2 P := memLp_ar1Process hφ_lt hindep hident hmean0 hmem2 0
    have hε1_2 : MemLp (ε 1) 2 P := (hident 1).memLp_iff.mpr hmem2
    have hind_X0_ε1 : IndepFun (X 0) (ε 1) P := by
      let S : Set ℤ := Set.Iic 0
      let T : Set ℤ := {1}
      have hST : Disjoint S T := by
        rw [Set.disjoint_left]; intro z hz h1
        simp only [S, T, Set.mem_Iic, Set.mem_singleton_iff] at hz h1; omega
      let g₁ : (S → ℝ) → ℝ := fun v ↦ ∑' k : ℕ, φ ^ k * v ⟨0 - (k : ℤ), by simp [S]⟩
      have hg₁ : Measurable g₁ := Measurable.tsum fun k ↦
        measurable_const.mul (measurable_pi_apply (⟨0 - (k : ℤ), by simp [S]⟩ : S))
      exact (hindep.indepFun_set S T hST hmeas).comp hg₁ (measurable_pi_apply (⟨1, rfl⟩ : T))
    rw [TauCeti.covariance_congr_ae hae_rec EventuallyEq.rfl,
      covariance_add_left (hX0_2.const_mul φ) hε1_2 hX0_2,
      covariance_const_mul_left φ, covariance_self hX0_2.aemeasurable,
      hind_X0_ε1.symm.covariance_eq_zero hε1_2 hX0_2, add_zero]
    have hvar_ε0 : Var[ε 0; P] = 1 / 3 := by
      have hv : Var[id; P.map (ε 0)] = Var[ε 0; P] :=
        variance_map aemeasurable_id (hmeas 0).aemeasurable
      rw [hmap 0, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)] at hv
      linarith
    have hwn : IsWhiteNoise ε (1 / 3) P :=
      ⟨fun t ↦ (hident t).memLp_iff.mpr hmem2, fun t ↦ (hident t).integral_eq.trans hmean0,
        fun t ↦ (hident t).variance_eq.trans hvar_ε0,
        fun t s hts ↦ (hindep.indepFun hts).covariance_eq_zero
          ((hident t).memLp_iff.mpr hmem2) ((hident s).memLp_iff.mpr hmem2)⟩
    have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
      simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ_lt
    have hvar_X0 : 0 < Var[X 0; P] := by
      dsimp only [X]
      rw [ar1Process_eq_causalLinearProcess, hwn.variance_causalLinearProcess_eq hsumm 0]
      have h2 : Summable (fun k : ℕ ↦ (φ ^ k) ^ 2) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num [φ] : φ ^ 2 < 1)).congr
          fun k ↦ pow_right_comm φ 2 k
      have hle := h2.le_tsum 0 fun k _ ↦ sq_nonneg (φ ^ k)
      simp only [pow_zero, one_pow] at hle
      nlinarith
    have hφ_pos : 0 < φ := by norm_num [φ]
    positivity
  have hnt : Nontrivial (ℤ → ℝ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩
  have h_eta : ∃ η > 0, max 1 (((4 : ℝ) - 2) / (2 * η) * (1 - (1 + η) / 4)) < 2 ∧
      (1 + η) / 4 < 1 / 2 :=
    (exists_bhs_mmix_rate_iff_one_lt (by norm_num)).mpr (by norm_num)
  exact ⟨ℤ → ℝ, inferInstance, hnt, P, inferInstance, ε, δ, ϱ, hstat, hcov_pos, hF4, hholder,
    hmix_s, hδ_O, hmix_m, hϱ_O, hq_eq, hcont12, hcont38, hcont58,
    fun _ hη ↦ isTight_kolmogorovCdfDist_tsEmpiricalCdf zero_lt_one (by norm_num) (by norm_num)
      hstat hFX hholder hmix_s hδ_O hη,
    tendstoInDistribution_upperLayerInt_tsEmpiricalCdf_eta zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hstat hFX hholder hmix_s hδ_O hmix_m h_eta hϱ_O
      ⟨by norm_num, by norm_num⟩ hcont12,
    tendstoInDistribution_lowerLayerInt_tsEmpiricalCdf_eta zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hstat hFX hholder hmix_s hδ_O hmix_m h_eta hϱ_O
      ⟨by norm_num, by norm_num⟩ hcont12,
    tendstoInDistribution_middleLayerInt_tsEmpiricalCdf_eta zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hstat hFX hholder hmix_s hδ_O hmix_m h_eta hϱ_O
      (by norm_num) (by norm_num) (by norm_num) hcont38 hcont58⟩

end DependentAr1Witness

end Papers.arxiv_2501_17722
