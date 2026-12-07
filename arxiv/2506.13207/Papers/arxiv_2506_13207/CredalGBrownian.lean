module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.SublinearExpectation.WeakLaw

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Credal $G$-Brownian Representation and Sublinear Empirical Interval Laws

This module formalizes the Denis–Hu–Peng volatility-uncertainty representation of one-dimensional
$G$-Brownian motion on canonical Wiener space
`(SingleWienerSpace, singleWienerFiltration, stdWienerInfinitePi, gluedWienerProcess)` together
with the sublinear Law of Large Numbers empirical-average interval laws motivating exploratory
stochastic dynamics and exploratory rewards under Knightian uncertainty in `arXiv:2506.13207v2`:

1. **Denis–Hu–Peng volatility-uncertainty set, $G$-Brownian path, and quasi-sure calculus**:
   strongly predictable volatility scenarios valued in `[\underline{\sigma}, \overline{\sigma}]`
   (`IsAdmissibleVolatility`), scenario $G$-Brownian realizations (`gBrownianPath`), upper and
   lower credal expectations (`gUpperExp`, `gLowerExp`), upper capacity and quasi-sure validity
   (`gUpperCapacity`, `HoldsQuasiSurely`), Peng's sublinear expectation axioms on
   `scenarioIntegrableSubmodule`, and exact $G$-normal first- and second-moment benchmarks.
2. **Sublinear Law of Large Numbers for repeated-learning empirical intervals**:
   quantitative $O(1/N)$ mean-square interval distance decay and asymptotic Lipschitz
   `[lowerExpectation ε, ε]` interval bounds (`sublinear_empiricalMean_scaled_interval_law`,
   `sublinear_empiricalMean_drift_plus_zeroMean_interval_law`,
   `sublinear_empiricalMean_scaled_no_ambiguity`) connecting $N$-round repeated learning of
   scaled drift + zero-mean diffusion increments, quadratic state increments, and discounted
   rewards to their Knightian upper and lower expectation intervals.

## Main declarations

* `VolatilityProcess`, `IsAdmissibleVolatility`, `constVolatility`, `gBrownianPath`
* `gUpperExp`, `gLowerExp`, `gUpperCapacity`, `HoldsQuasiSurely`,
  `holdsQuasiSurely_iff_gUpperCapacity_compl_eq_zero`
* `IsScenarioIntegrable`, `scenarioIntegrableSubmodule`, `scenarioUnit`,
  `isSublinearExpectation_gUpperExp`, `gLowerExp_le_gUpperExp`
* `gUpperExp_sub_gBrownianPath`, `gLowerExp_sub_gBrownianPath`,
  `gUpperExp_sq_gBrownianPath_one`, `gLowerExp_sq_gBrownianPath_one`,
  `gLowerExp_lt_gUpperExp_sq_gBrownianPath_one`,
  `half_gUpperExp_mul_sq_gBrownianPath_one`, `half_gLowerExp_mul_sq_gBrownianPath_one`,
  `gUpperExp_sq_sub_gBrownianPath`, `gLowerExp_sq_sub_gBrownianPath`
* `sublinear_empiricalMean_scaled_interval_law`,
  `sublinear_empiricalMean_drift_plus_zeroMean_interval_law`,
  `sublinear_empiricalMean_scaled_no_ambiguity`

## Source correspondence

* `document.tex` (`arXiv:2506.13207v2`), Section II-A
  (Definition 1, Remark 1, $G$-normal moments and quasi-sure capacity): `IsAdmissibleVolatility`,
  `gBrownianPath`, `gUpperExp`, `gLowerExp`, `gUpperCapacity`, `HoldsQuasiSurely`,
  `holdsQuasiSurely_iff_gUpperCapacity_compl_eq_zero`, `isSublinearExpectation_gUpperExp`,
  `gLowerExp_le_gUpperExp`, `gUpperExp_sub_gBrownianPath`, `gLowerExp_sub_gBrownianPath`,
  `gUpperExp_sq_gBrownianPath_one`, `gLowerExp_sq_gBrownianPath_one`,
  `half_gUpperExp_mul_sq_gBrownianPath_one`, `half_gLowerExp_mul_sq_gBrownianPath_one`,
  `gLowerExp_lt_gUpperExp_sq_gBrownianPath_one`, `gUpperExp_sq_sub_gBrownianPath`,
  `gLowerExp_sq_sub_gBrownianPath`.
* `document.tex` (`arXiv:2506.13207v2`), Section II-B
  (`\label{eq:4}`, lines 226–258, discounted reward empirical interval lines
  280–288, and zero-ambiguity reduction line 295):
  `sublinear_empiricalMean_scaled_interval_law`,
  `sublinear_empiricalMean_drift_plus_zeroMean_interval_law`,
  `sublinear_empiricalMean_scaled_no_ambiguity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Denis–Hu–Peng Volatility Scenarios, $G$-Brownian Path, and Credal Sublinear Calculus -/

section CredalGBrownian

/-- Real-valued volatility scenario process `ℝ≥0 → SingleWienerSpace → ℝ` on canonical Wiener
space. -/
abbrev VolatilityProcess : Type := ℝ≥0 → SingleWienerSpace → ℝ

/-- Admissible Denis–Hu–Peng volatility scenario valued in `[σLow, σHigh]`: a strongly predictable
process relative to `singleWienerFiltration` taking all values in `Set.Icc σLow σHigh`. -/
def IsAdmissibleVolatility (σLow σHigh : ℝ) (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) : Prop :=
  IsStronglyPredictable singleWienerFiltration ϑ ∧
    ∀ (t : ℝ≥0) (ω : SingleWienerSpace), ϑ t ω ∈ Set.Icc σLow σHigh

/-- Definitional unfolding of `IsAdmissibleVolatility`. -/
theorem isAdmissibleVolatility_def (σLow σHigh : ℝ) (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) :
    IsAdmissibleVolatility σLow σHigh ϑ =
      (IsStronglyPredictable singleWienerFiltration ϑ ∧
        ∀ (t : ℝ≥0) (ω : SingleWienerSpace), ϑ t ω ∈ Set.Icc σLow σHigh) := by rfl

@[simp, grind =]
theorem isAdmissibleVolatility_iff {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} :
    IsAdmissibleVolatility σLow σHigh ϑ ↔
      IsStronglyPredictable singleWienerFiltration ϑ ∧
        ∀ (t : ℝ≥0) (ω : SingleWienerSpace), ϑ t ω ∈ Set.Icc σLow σHigh := by rfl

/-- Strong predictability of an admissible volatility scenario. -/
theorem IsAdmissibleVolatility.isStronglyPredictable {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
    IsStronglyPredictable singleWienerFiltration ϑ := hϑ.1

/-- Pointwise interval membership `ϑ t ω ∈ Set.Icc σLow σHigh` of an admissible volatility. -/
theorem IsAdmissibleVolatility.mem_Icc {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    ϑ t ω ∈ Set.Icc σLow σHigh := hϑ.2 t ω

/-- Existence of any admissible volatility scenario forces `σLow ≤ σHigh`. -/
theorem IsAdmissibleVolatility.le {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) : σLow ≤ σHigh :=
  (hϑ.mem_Icc 0 0).1.trans (hϑ.mem_Icc 0 0).2

/-- Uniform pointwise absolute-value bound `|ϑ t ω| ≤ max |σLow| |σHigh|` for an admissible
volatility scenario. -/
theorem IsAdmissibleVolatility.abs_le {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    |ϑ t ω| ≤ max |σLow| |σHigh| := by
  obtain ⟨hlo, hhi⟩ := hϑ.mem_Icc t ω
  exact _root_.abs_le.mpr ⟨by linarith [neg_abs_le σLow, le_max_left |σLow| |σHigh|],
    by linarith [le_abs_self σHigh, le_max_right |σLow| |σHigh|]⟩

/-- When `0 ≤ σLow`, the squared volatility `(ϑ t ω) ^ 2` lies in `[σLow ^ 2, σHigh ^ 2]`. -/
theorem IsAdmissibleVolatility.sq_mem_Icc {σLow σHigh : ℝ} {ϑ : ℝ≥0 → SingleWienerSpace → ℝ}
    (h₀ : 0 ≤ σLow) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0)
    (ω : SingleWienerSpace) : (ϑ t ω) ^ 2 ∈ Set.Icc (σLow ^ 2) (σHigh ^ 2) := by
  obtain ⟨hlo, hhi⟩ := hϑ.mem_Icc t ω
  exact ⟨pow_le_pow_left₀ h₀ hlo 2, pow_le_pow_left₀ (h₀.trans hlo) hhi 2⟩

/-- Every admissible volatility scenario is `BrownianIntegrable` on canonical Wiener space. -/
theorem IsAdmissibleVolatility.brownianIntegrable {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi ϑ :=
  brownianIntegrable_of_bound hϑ.isStronglyPredictable hϑ.abs_le

/-- Constant deterministic volatility process `(t, ω) ↦ c`. -/
def constVolatility (c : ℝ) : ℝ≥0 → SingleWienerSpace → ℝ := fun _ _ ↦ c

/-- Definitional unfolding of `constVolatility`. -/
theorem constVolatility_def (c : ℝ) : constVolatility c = fun _ _ ↦ c := by rfl

@[simp, grind =]
theorem constVolatility_apply (c : ℝ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    constVolatility c t ω = c := by rfl

/-- Constant volatility `c` is admissible whenever `c ∈ Set.Icc σLow σHigh`. -/
theorem isAdmissibleVolatility_const {σLow σHigh c : ℝ} (hc : c ∈ Set.Icc σLow σHigh) :
    IsAdmissibleVolatility σLow σHigh (constVolatility c) :=
  ⟨StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const), fun _ _ ↦ hc⟩

/-- Nonemptiness of the admissible volatility set whenever `σLow ≤ σHigh`. -/
theorem nonempty_admissibleVolatility {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) :
    {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}.Nonempty :=
  ⟨constVolatility σLow, isAdmissibleVolatility_const ⟨le_rfl, hσ⟩⟩

/-- Scenario realization $B^\vartheta_t = \int_0^t \vartheta_s\,dW_s$ of 1D $G$-Brownian motion on
canonical Wiener space. -/
def gBrownianPath (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) : ℝ≥0 → SingleWienerSpace → ℝ :=
  isFilteredPreBrownianReal_singleGluedWiener.itoIntegral ϑ

/-- Definitional unfolding of `gBrownianPath`. -/
theorem gBrownianPath_def (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) :
    gBrownianPath ϑ = isFilteredPreBrownianReal_singleGluedWiener.itoIntegral ϑ := by rfl

@[grind =]
theorem gBrownianPath_apply (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (t : ℝ≥0) (ω : SingleWienerSpace) :
    gBrownianPath ϑ t ω = isFilteredPreBrownianReal_singleGluedWiener.itoIntegral ϑ t ω := by rfl

private lemma ae_continuous_gluedWiener :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  Filter.Eventually.of_forall continuous_gluedWienerProcess

/-- Under any admissible volatility `ϑ`, `gBrownianPath ϑ` is an `(ℱ, P)`-martingale. -/
theorem IsAdmissibleVolatility.martingale_gBrownianPath {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
    Martingale (gBrownianPath ϑ) singleWienerFiltration stdWienerInfinitePi :=
  isFilteredPreBrownianReal_singleGluedWiener.martingale_itoIntegral ae_continuous_gluedWiener
    hϑ.brownianIntegrable

/-- Each marginal `gBrownianPath ϑ t` belongs to `L²(stdWienerInfinitePi)` for admissible `ϑ`. -/
theorem IsAdmissibleVolatility.memLp_gBrownianPath {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) :
    MemLp (gBrownianPath ϑ t) 2 stdWienerInfinitePi :=
  isFilteredPreBrownianReal_singleGluedWiener.memLp_itoIntegral ae_continuous_gluedWiener
    hϑ.brownianIntegrable t

/-- Zero expectation of `gBrownianPath ϑ t` for every admissible volatility `ϑ`. -/
theorem IsAdmissibleVolatility.integral_gBrownianPath_eq_zero {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) :
    ∫ ω, gBrownianPath ϑ t ω ∂stdWienerInfinitePi = 0 :=
  isFilteredPreBrownianReal_singleGluedWiener.integral_itoIntegral_eq_zero
    ae_continuous_gluedWiener hϑ.brownianIntegrable t

/-- Second-moment Itô isometry for `gBrownianPath ϑ t` under an admissible volatility `ϑ`. -/
theorem IsAdmissibleVolatility.integral_sq_gBrownianPath {σLow σHigh : ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) :
    ∫ ω, (gBrownianPath ϑ t ω) ^ 2 ∂stdWienerInfinitePi =
      ∫ p, (ϑ p.1 p.2) ^ 2 ∂((timeMeasure t).prod stdWienerInfinitePi) :=
  isFilteredPreBrownianReal_singleGluedWiener.integral_sq_itoIntegral ae_continuous_gluedWiener
    hϑ.brownianIntegrable t

/-- Denis–Hu–Peng sublinear (upper) expectation $\hat{\mathbb{E}}_{[\underline{\sigma},
\overline{\sigma}]}[\xi] = \sup_{\vartheta \in \mathcal{V}} \mathbb{E}_P[\xi^\vartheta]$. -/
def gUpperExp (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) : ℝ :=
  sSup ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
    {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})

/-- Definitional unfolding of `gUpperExp`. -/
theorem gUpperExp_def (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) :
    gUpperExp σLow σHigh ξ =
      sSup ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) := by rfl

/-- Denis–Hu–Peng conjugate lower expectation $\mathcal{E}_{[\underline{\sigma},
\overline{\sigma}]}[\xi] = \inf_{\vartheta \in \mathcal{V}} \mathbb{E}_P[\xi^\vartheta]$. -/
def gLowerExp (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) : ℝ :=
  sInf ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
    {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})

/-- Definitional unfolding of `gLowerExp`. -/
theorem gLowerExp_def (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) :
    gLowerExp σLow σHigh ξ =
      sInf ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) := by rfl

/-- Denis–Hu–Peng upper capacity $\mathbb{V}(E) = \sup_{\vartheta \in \mathcal{V}} P(E^\vartheta)$
of a scenario-indexed event family `E`. -/
def gUpperCapacity (σLow σHigh : ℝ)
    (E : (ℝ≥0 → SingleWienerSpace → ℝ) → Set SingleWienerSpace) : ℝ :=
  sSup ((fun ϑ ↦ stdWienerInfinitePi.real (E ϑ)) ''
    {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})

/-- Definitional unfolding of `gUpperCapacity`. -/
theorem gUpperCapacity_def (σLow σHigh : ℝ)
    (E : (ℝ≥0 → SingleWienerSpace → ℝ) → Set SingleWienerSpace) :
    gUpperCapacity σLow σHigh E =
      sSup ((fun ϑ ↦ stdWienerInfinitePi.real (E ϑ)) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) := by rfl

/-- A scenario-indexed sample-path property `P` holds quasi-surely (`q.s.`) over `[σLow, σHigh]` if
it holds `stdWienerInfinitePi`-almost everywhere under every admissible volatility `ϑ`. -/
def HoldsQuasiSurely (σLow σHigh : ℝ)
    (P : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → Prop) : Prop :=
  ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → ∀ᵐ ω ∂stdWienerInfinitePi, P ϑ ω

/-- Definitional unfolding of `HoldsQuasiSurely`. -/
theorem holdsQuasiSurely_def (σLow σHigh : ℝ)
    (P : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → Prop) :
    HoldsQuasiSurely σLow σHigh P =
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → ∀ᵐ ω ∂stdWienerInfinitePi, P ϑ ω) := by rfl

@[simp, grind =]
theorem holdsQuasiSurely_iff {σLow σHigh : ℝ}
    {P : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → Prop} :
    HoldsQuasiSurely σLow σHigh P ↔
      ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → ∀ᵐ ω ∂stdWienerInfinitePi, P ϑ ω := by rfl

/-- Characterization of `HoldsQuasiSurely` by vanishing upper capacity of the polar complement
`ϑ ↦ {ω | P ϑ ω}ᶜ`. -/
theorem holdsQuasiSurely_iff_gUpperCapacity_compl_eq_zero {σLow σHigh : ℝ}
    {P : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → Prop} :
    HoldsQuasiSurely σLow σHigh P ↔
      gUpperCapacity σLow σHigh (fun ϑ ↦ {ω | P ϑ ω}ᶜ) = 0 := by
  let A := {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}
  have hbdd : BddAbove ((fun ϑ ↦ stdWienerInfinitePi.real {ω | P ϑ ω}ᶜ) '' A) :=
    ⟨1, by
      rintro _ ⟨ϑ, -, rfl⟩
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using
        ENNReal.toReal_mono (measure_ne_top stdWienerInfinitePi Set.univ)
          (measure_mono (Set.subset_univ {ω | P ϑ ω}ᶜ))⟩
  constructor
  · intro hqs
    rcases A.eq_empty_or_nonempty with hA | hA
    · rw [gUpperCapacity_def]
      change sSup ((fun ϑ ↦ stdWienerInfinitePi.real {ω | P ϑ ω}ᶜ) '' A) = 0
      simp [hA]
    · refine le_antisymm (csSup_le (hA.image _) ?_) ?_
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        have h0 : stdWienerInfinitePi {ω | P ϑ ω}ᶜ = 0 := ae_iff.mp (hqs ϑ hϑ)
        simp [Measure.real, h0]
      · obtain ⟨ϑ₀, hϑ₀⟩ := hA
        exact measureReal_nonneg.trans (le_csSup hbdd ⟨ϑ₀, hϑ₀, rfl⟩)
  · intro hcap ϑ hϑ
    have hle : stdWienerInfinitePi.real {ω | P ϑ ω}ᶜ ≤ 0 :=
      (le_csSup hbdd ⟨ϑ, hϑ, rfl⟩).trans_eq hcap
    have hmr0 : stdWienerInfinitePi.real {ω | P ϑ ω}ᶜ = 0 :=
      le_antisymm hle measureReal_nonneg
    have hm0 : stdWienerInfinitePi {ω | P ϑ ω}ᶜ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hmr0).resolve_right (measure_ne_top _ _)
    exact ae_iff.mpr hm0

/-- Exact conjugacy `gLowerExp σLow σHigh ξ = -gUpperExp σLow σHigh (-ξ)`. -/
theorem gLowerExp_eq_neg_gUpperExp_neg (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) :
    gLowerExp σLow σHigh ξ = -gUpperExp σLow σHigh (fun ϑ ω ↦ -ξ ϑ ω) := by
  rw [gLowerExp_def, gUpperExp_def, Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_image, integral_neg]
  exact ⟨fun ⟨ϑ, hϑ, heq⟩ ↦ ⟨ϑ, hϑ, by linarith⟩,
    fun ⟨ϑ, hϑ, heq⟩ ↦ ⟨ϑ, hϑ, by linarith⟩⟩

/-- Symmetric conjugacy `gUpperExp σLow σHigh ξ = -gLowerExp σLow σHigh (-ξ)`. -/
theorem gUpperExp_eq_neg_gLowerExp_neg (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) :
    gUpperExp σLow σHigh ξ = -gLowerExp σLow σHigh (fun ϑ ω ↦ -ξ ϑ ω) := by
  rw [gLowerExp_eq_neg_gUpperExp_neg, neg_neg]
  congr 1; ext ϑ ω; exact (neg_neg (ξ ϑ ω)).symm

/-- Every admissible scenario expectation is bounded above by `gUpperExp` when expectations are
`BddAbove`. -/
theorem le_gUpperExp_of_isAdmissibleVolatility {σLow σHigh : ℝ}
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    (hbdd : BddAbove ((fun ϑ' ↦ ∫ ω, ξ ϑ' ω ∂stdWienerInfinitePi) ''
      {ϑ' | IsAdmissibleVolatility σLow σHigh ϑ'})) :
    (∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ≤ gUpperExp σLow σHigh ξ :=
  le_csSup hbdd ⟨ϑ, hϑ, rfl⟩

/-- Every admissible scenario expectation is bounded below by `gLowerExp` when expectations are
`BddBelow`. -/
theorem gLowerExp_le_of_isAdmissibleVolatility {σLow σHigh : ℝ}
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    (hbdd : BddBelow ((fun ϑ' ↦ ∫ ω, ξ ϑ' ω ∂stdWienerInfinitePi) ''
      {ϑ' | IsAdmissibleVolatility σLow σHigh ϑ'})) :
    gLowerExp σLow σHigh ξ ≤ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi :=
  csInf_le hbdd ⟨ϑ, hϑ, rfl⟩

/-- Least-upper-bound rule for `gUpperExp`: if every admissible scenario expectation is at most `C`
and `σLow ≤ σHigh`, then `gUpperExp σLow σHigh ξ ≤ C`. -/
theorem gUpperExp_le_of_forall_le {σLow σHigh C : ℝ} (hσ : σLow ≤ σHigh)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hle : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi ≤ C) :
    gUpperExp σLow σHigh ξ ≤ C := by
  refine csSup_le ((nonempty_admissibleVolatility hσ).image _) ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  exact hle ϑ hϑ

/-- Greatest-lower-bound rule for `gLowerExp`: if every admissible scenario expectation is at least
`C` and `σLow ≤ σHigh`, then `C ≤ gLowerExp σLow σHigh ξ`. -/
theorem le_gLowerExp_of_forall_le {σLow σHigh C : ℝ} (hσ : σLow ≤ σHigh)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hle : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → C ≤ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) :
    C ≤ gLowerExp σLow σHigh ξ := by
  refine le_csInf ((nonempty_admissibleVolatility hσ).image _) ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  exact hle ϑ hϑ

/-- Domain of scenario-integrable observables with uniformly bounded scenario expectations over
`[σLow, σHigh]`. -/
def IsScenarioIntegrable (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) : Prop :=
  (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ ϑ) stdWienerInfinitePi) ∧
    BddBelow ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) ∧
    BddAbove ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})

/-- Definitional unfolding of `IsScenarioIntegrable`. -/
theorem isScenarioIntegrable_def (σLow σHigh : ℝ)
    (ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) :
    IsScenarioIntegrable σLow σHigh ξ =
      ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ ϑ) stdWienerInfinitePi) ∧
        BddBelow ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
          {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) ∧
        BddAbove ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
          {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) := by rfl

@[simp, grind =]
theorem isScenarioIntegrable_iff {σLow σHigh : ℝ}
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ} :
    IsScenarioIntegrable σLow σHigh ξ ↔
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ ϑ) stdWienerInfinitePi) ∧
        BddBelow ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
          {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) ∧
        BddAbove ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
          {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) := by rfl

/-- Constant observables belong to `IsScenarioIntegrable`. -/
theorem isScenarioIntegrable_const (σLow σHigh c : ℝ) :
    IsScenarioIntegrable σLow σHigh (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ integrable_const c,
    ⟨c, by rintro _ ⟨ϑ, -, rfl⟩; simp⟩,
    ⟨c, by rintro _ ⟨ϑ, -, rfl⟩; simp⟩⟩

/-- Closure of `IsScenarioIntegrable` under addition. -/
theorem IsScenarioIntegrable.add {σLow σHigh : ℝ}
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : IsScenarioIntegrable σLow σHigh ξ₁) (h₂ : IsScenarioIntegrable σLow σHigh ξ₂) :
    IsScenarioIntegrable σLow σHigh (ξ₁ + ξ₂) := by
  obtain ⟨hi₁, ⟨m₁, hm₁⟩, ⟨M₁, hM₁⟩⟩ := h₁
  obtain ⟨hi₂, ⟨m₂, hm₂⟩, ⟨M₂, hM₂⟩⟩ := h₂
  refine ⟨fun ϑ hϑ ↦ (hi₁ ϑ hϑ).add (hi₂ ϑ hϑ),
    ⟨m₁ + m₂, ?_⟩, ⟨M₁ + M₂, ?_⟩⟩
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    change m₁ + m₂ ≤ ∫ ω, (ξ₁ ϑ ω + ξ₂ ϑ ω) ∂stdWienerInfinitePi
    rw [integral_add (hi₁ ϑ hϑ) (hi₂ ϑ hϑ)]
    exact add_le_add (hm₁ ⟨ϑ, hϑ, rfl⟩) (hm₂ ⟨ϑ, hϑ, rfl⟩)
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    change ∫ ω, (ξ₁ ϑ ω + ξ₂ ϑ ω) ∂stdWienerInfinitePi ≤ M₁ + M₂
    rw [integral_add (hi₁ ϑ hϑ) (hi₂ ϑ hϑ)]
    exact add_le_add (hM₁ ⟨ϑ, hϑ, rfl⟩) (hM₂ ⟨ϑ, hϑ, rfl⟩)

/-- Closure of `IsScenarioIntegrable` under real scalar multiplication. -/
theorem IsScenarioIntegrable.smul {σLow σHigh : ℝ} (c : ℝ)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hξ : IsScenarioIntegrable σLow σHigh ξ) :
    IsScenarioIntegrable σLow σHigh (c • ξ) := by
  obtain ⟨hi, ⟨m, hm⟩, ⟨M, hM⟩⟩ := hξ
  refine ⟨fun ϑ hϑ ↦ (hi ϑ hϑ).smul c,
    ⟨min (c * m) (c * M), ?_⟩, ⟨max (c * m) (c * M), ?_⟩⟩
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    change min (c * m) (c * M) ≤ ∫ ω, c * ξ ϑ ω ∂stdWienerInfinitePi
    rw [integral_const_mul]
    rcases le_or_gt 0 c with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hm ⟨ϑ, hϑ, rfl⟩) hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hM ⟨ϑ, hϑ, rfl⟩) hc.le)
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    change ∫ ω, c * ξ ϑ ω ∂stdWienerInfinitePi ≤ max (c * m) (c * M)
    rw [integral_const_mul]
    rcases le_or_gt 0 c with hc | hc
    · exact (mul_le_mul_of_nonneg_left (hM ⟨ϑ, hϑ, rfl⟩) hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hm ⟨ϑ, hϑ, rfl⟩) hc.le).trans (le_max_left _ _)

/-- Closure of `IsScenarioIntegrable` under negation. -/
theorem IsScenarioIntegrable.neg {σLow σHigh : ℝ}
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hξ : IsScenarioIntegrable σLow σHigh ξ) :
    IsScenarioIntegrable σLow σHigh (-ξ) := by
  simpa only [neg_one_smul] using hξ.smul (-1)

/-- Constant preservation `gUpperExp σLow σHigh (fun _ _ ↦ c) = c` when `σLow ≤ σHigh`. -/
theorem gUpperExp_const {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) (c : ℝ) :
    gUpperExp σLow σHigh (fun _ _ ↦ c) = c := by
  refine le_antisymm (gUpperExp_le_of_forall_le hσ fun _ _ ↦ by simp) ?_
  obtain ⟨ϑ₀, hϑ₀⟩ := nonempty_admissibleVolatility hσ
  have h := le_gUpperExp_of_isAdmissibleVolatility hϑ₀ (isScenarioIntegrable_const _ _ c).2.2
  simpa using h

/-- Constant preservation `gLowerExp σLow σHigh (fun _ _ ↦ c) = c` when `σLow ≤ σHigh`. -/
theorem gLowerExp_const {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) (c : ℝ) :
    gLowerExp σLow σHigh (fun _ _ ↦ c) = c := by
  rw [gLowerExp_eq_neg_gUpperExp_neg, gUpperExp_const hσ (-c), neg_neg]

/-- Quasi-sure monotonicity of `gUpperExp`. -/
theorem gUpperExp_mono_qs {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₂ : BddAbove ((fun ϑ ↦ ∫ ω, ξ₂ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hle : HoldsQuasiSurely σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω ≤ ξ₂ ϑ ω)) :
    gUpperExp σLow σHigh ξ₁ ≤ gUpperExp σLow σHigh ξ₂ :=
  gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
    (integral_mono_ae (h₁ ϑ hϑ) (h₂ ϑ hϑ) (hle ϑ hϑ)).trans
      (le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd₂)

/-- Pointwise monotonicity of `gUpperExp`. -/
theorem gUpperExp_mono {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₂ : BddAbove ((fun ϑ ↦ ∫ ω, ξ₂ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hle : ∀ ϑ ω, ξ₁ ϑ ω ≤ ξ₂ ϑ ω) :
    gUpperExp σLow σHigh ξ₁ ≤ gUpperExp σLow σHigh ξ₂ :=
  gUpperExp_mono_qs hσ h₁ h₂ hbdd₂ fun ϑ _ ↦ Filter.Eventually.of_forall (hle ϑ)

/-- Quasi-sure monotonicity of `gLowerExp`. -/
theorem gLowerExp_mono_qs {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₁ : BddBelow ((fun ϑ ↦ ∫ ω, ξ₁ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hle : HoldsQuasiSurely σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω ≤ ξ₂ ϑ ω)) :
    gLowerExp σLow σHigh ξ₁ ≤ gLowerExp σLow σHigh ξ₂ :=
  le_gLowerExp_of_forall_le hσ fun ϑ hϑ ↦
    (gLowerExp_le_of_isAdmissibleVolatility hϑ hbdd₁).trans
      (integral_mono_ae (h₁ ϑ hϑ) (h₂ ϑ hϑ) (hle ϑ hϑ))

/-- Pointwise monotonicity of `gLowerExp`. -/
theorem gLowerExp_mono {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₁ : BddBelow ((fun ϑ ↦ ∫ ω, ξ₁ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hle : ∀ ϑ ω, ξ₁ ϑ ω ≤ ξ₂ ϑ ω) :
    gLowerExp σLow σHigh ξ₁ ≤ gLowerExp σLow σHigh ξ₂ :=
  gLowerExp_mono_qs hσ h₁ h₂ hbdd₁ fun ϑ _ ↦ Filter.Eventually.of_forall (hle ϑ)

/-- Subadditivity `gUpperExp (ξ₁ + ξ₂) ≤ gUpperExp ξ₁ + gUpperExp ξ₂`. -/
theorem gUpperExp_add_le {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₁ : BddAbove ((fun ϑ ↦ ∫ ω, ξ₁ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hbdd₂ : BddAbove ((fun ϑ ↦ ∫ ω, ξ₂ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω + ξ₂ ϑ ω) ≤
      gUpperExp σLow σHigh ξ₁ + gUpperExp σLow σHigh ξ₂ :=
  gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦ by
    rw [integral_add (h₁ ϑ hϑ) (h₂ ϑ hϑ)]
    exact add_le_add (le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd₁)
      (le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd₂)

/-- Superadditivity `gLowerExp ξ₁ + gLowerExp ξ₂ ≤ gLowerExp (ξ₁ + ξ₂)`. -/
theorem add_gLowerExp_le {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd₁ : BddBelow ((fun ϑ ↦ ∫ ω, ξ₁ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hbdd₂ : BddBelow ((fun ϑ ↦ ∫ ω, ξ₂ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gLowerExp σLow σHigh ξ₁ + gLowerExp σLow σHigh ξ₂ ≤
      gLowerExp σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω + ξ₂ ϑ ω) :=
  le_gLowerExp_of_forall_le hσ fun ϑ hϑ ↦ by
    rw [integral_add (h₁ ϑ hϑ) (h₂ ϑ hϑ)]
    exact add_le_add (gLowerExp_le_of_isAdmissibleVolatility hϑ hbdd₁)
      (gLowerExp_le_of_isAdmissibleVolatility hϑ hbdd₂)

/-- Mixed lower-upper inequality `gUpperExp ξ₁ + gLowerExp ξ₂ ≤ gUpperExp (ξ₁ + ξ₂)`. -/
theorem gUpperExp_add_gLowerExp_le {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ₁ ξ₂ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (h₁ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₁ ϑ) stdWienerInfinitePi)
    (h₂ : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Integrable (ξ₂ ϑ) stdWienerInfinitePi)
    (hbdd_sum : BddAbove ((fun ϑ ↦ ∫ ω, (ξ₁ ϑ ω + ξ₂ ϑ ω) ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hbdd₂ : BddBelow ((fun ϑ ↦ ∫ ω, ξ₂ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gUpperExp σLow σHigh ξ₁ + gLowerExp σLow σHigh ξ₂ ≤
      gUpperExp σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω + ξ₂ ϑ ω) := by
  have hle : gUpperExp σLow σHigh ξ₁ ≤
      gUpperExp σLow σHigh (fun ϑ ω ↦ ξ₁ ϑ ω + ξ₂ ϑ ω) - gLowerExp σLow σHigh ξ₂ :=
    gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦ by
      have hsum := le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd_sum
      rw [integral_add (h₁ ϑ hϑ) (h₂ ϑ hϑ)] at hsum
      linarith [gLowerExp_le_of_isAdmissibleVolatility hϑ hbdd₂]
  linarith

/-- Conservative lower-upper sandwich `gLowerExp σLow σHigh ξ ≤ gUpperExp σLow σHigh ξ`
comparing worst-case ambiguity-averse valuation against best-case valuation. -/
theorem gLowerExp_le_gUpperExp {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hbdd_lo : BddBelow ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}))
    (hbdd_hi : BddAbove ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gLowerExp σLow σHigh ξ ≤ gUpperExp σLow σHigh ξ := by
  obtain ⟨ϑ₀, hϑ₀⟩ := nonempty_admissibleVolatility hσ
  exact (gLowerExp_le_of_isAdmissibleVolatility hϑ₀ hbdd_lo).trans
    (le_gUpperExp_of_isAdmissibleVolatility hϑ₀ hbdd_hi)

/-- Positive homogeneity `gUpperExp (c • ξ) = c * gUpperExp ξ` for `0 ≤ c`. -/
theorem gUpperExp_smul_of_nonneg {σLow σHigh c : ℝ} (hσ : σLow ≤ σHigh) (hc : 0 ≤ c)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hbdd : BddAbove ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ c * ξ ϑ ω) = c * gUpperExp σLow σHigh ξ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_mul] using gUpperExp_const hσ 0
  · refine le_antisymm ?_ ?_
    · exact gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦ by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd) hc
    · obtain ⟨M, hM⟩ := hbdd
      have hbdd_c : BddAbove ((fun ϑ ↦ ∫ ω, c * ξ ϑ ω ∂stdWienerInfinitePi) ''
          {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
        ⟨c * M, by
          rintro _ ⟨ϑ, hϑ, rfl⟩
          change ∫ ω, c * ξ ϑ ω ∂stdWienerInfinitePi ≤ c * M
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hM ⟨ϑ, hϑ, rfl⟩) hc⟩
      have hdiv : gUpperExp σLow σHigh ξ ≤
          gUpperExp σLow σHigh (fun ϑ ω ↦ c * ξ ϑ ω) / c :=
        gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
          (le_div_iff₀' hc_pos).mpr (by
            simpa only [integral_const_mul] using
              le_gUpperExp_of_isAdmissibleVolatility hϑ hbdd_c)
      exact (le_div_iff₀' hc_pos).mp hdiv

/-- Positive homogeneity `gLowerExp (c • ξ) = c * gLowerExp ξ` for `0 ≤ c`. -/
theorem gLowerExp_smul_of_nonneg {σLow σHigh c : ℝ} (hσ : σLow ≤ σHigh) (hc : 0 ≤ c)
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ}
    (hbdd : BddBelow ((fun ϑ ↦ ∫ ω, ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ})) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ c * ξ ϑ ω) = c * gLowerExp σLow σHigh ξ := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_neg : BddAbove ((fun ϑ ↦ ∫ ω, -ξ ϑ ω ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
    ⟨-m, by
      rintro _ ⟨ϑ, hϑ, rfl⟩
      change ∫ ω, -ξ ϑ ω ∂stdWienerInfinitePi ≤ -m
      rw [integral_neg]
      exact neg_le_neg (hm ⟨ϑ, hϑ, rfl⟩)⟩
  rw [gLowerExp_eq_neg_gUpperExp_neg, gLowerExp_eq_neg_gUpperExp_neg]
  have hfn : (fun (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) ↦ -(c * ξ ϑ ω)) =
      fun ϑ ω ↦ c * (-ξ ϑ ω) := by ext ϑ ω; ring
  rw [hfn, gUpperExp_smul_of_nonneg hσ hc hbdd_neg]
  ring

/-- Real vector space of scenario-integrable observables with bounded scenario expectations. -/
def scenarioIntegrableSubmodule (σLow σHigh : ℝ) :
    Submodule ℝ ((ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) where
  carrier := {ξ | IsScenarioIntegrable σLow σHigh ξ}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isScenarioIntegrable_const σLow σHigh 0
  smul_mem' c _ hξ := hξ.smul c

/-- Definitional membership characterization of `scenarioIntegrableSubmodule`. -/
@[simp, grind =]
theorem mem_scenarioIntegrableSubmodule_iff {σLow σHigh : ℝ}
    {ξ : (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ} :
    ξ ∈ scenarioIntegrableSubmodule σLow σHigh ↔ IsScenarioIntegrable σLow σHigh ξ := by rfl

/-- Constant unit `1` inside `scenarioIntegrableSubmodule σLow σHigh`. -/
def scenarioUnit (σLow σHigh : ℝ) : scenarioIntegrableSubmodule σLow σHigh :=
  ⟨fun _ _ ↦ 1, (mem_scenarioIntegrableSubmodule_iff).mpr (isScenarioIntegrable_const _ _ 1)⟩

/-- Definitional unfolding of `scenarioUnit`. -/
theorem scenarioUnit_def (σLow σHigh : ℝ) :
    scenarioUnit σLow σHigh =
      ⟨fun _ _ ↦ 1, (mem_scenarioIntegrableSubmodule_iff).mpr (isScenarioIntegrable_const _ _ 1)⟩ :=
  by rfl

/-- Underlying observable of `scenarioUnit σLow σHigh` is the constant function `1`. -/
@[simp, grind =]
theorem coe_scenarioUnit (σLow σHigh : ℝ) :
    ((scenarioUnit σLow σHigh : scenarioIntegrableSubmodule σLow σHigh) :
      (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) = fun _ _ ↦ 1 := by rfl

/-- When `σLow ≤ σHigh`, `gUpperExp σLow σHigh` restricted to `scenarioIntegrableSubmodule`
satisfies Peng's sublinear expectation axioms (`IsSublinearExpectation`), and its conjugate
`lowerExpectation` coincides with `gLowerExp σLow σHigh`. -/
theorem isSublinearExpectation_gUpperExp {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) :
    IsSublinearExpectation (scenarioUnit σLow σHigh)
      (fun x : scenarioIntegrableSubmodule σLow σHigh ↦ gUpperExp σLow σHigh x.1) ∧
    ∀ x : scenarioIntegrableSubmodule σLow σHigh,
      lowerExpectation (fun y : scenarioIntegrableSubmodule σLow σHigh ↦
        gUpperExp σLow σHigh y.1) x = gLowerExp σLow σHigh x.1 := by
  refine ⟨isSublinearExpectation_iff.mpr ⟨isNonlinearExpectation_iff.mpr ⟨?_, ?_⟩,
      Subadditive.isSublinear_iff.mpr ⟨?_, ?_⟩⟩, fun x ↦ ?_⟩
  · intro x y hxy
    exact gUpperExp_mono hσ x.2.1 y.2.1 y.2.2.2 hxy
  · intro c
    have hsm : ((c • scenarioUnit σLow σHigh : scenarioIntegrableSubmodule σLow σHigh) :
        (ℝ≥0 → SingleWienerSpace → ℝ) → SingleWienerSpace → ℝ) = fun _ _ ↦ c := by
      ext ϑ ω
      simp [scenarioUnit_def]
    change gUpperExp σLow σHigh ((c • scenarioUnit σLow σHigh : _).1) = c
    rw [hsm, gUpperExp_const hσ c]
  · intro x y
    exact gUpperExp_add_le hσ x.2.1 y.2.1 x.2.2.2 y.2.2.2
  · intro c x hc
    exact gUpperExp_smul_of_nonneg hσ hc x.2.2.2
  · rw [lowerExpectation_apply, gLowerExp_eq_neg_gUpperExp_neg]
    rfl

/-! #### Exact $G$-Normal Moment Benchmarks -/

private lemma integral_sq_gBrownianPath_const {σLow σHigh c : ℝ}
    (hc : c ∈ Set.Icc σLow σHigh) (t : ℝ≥0) :
    ∫ ω, (gBrownianPath (constVolatility c) t ω) ^ 2 ∂stdWienerInfinitePi = c ^ 2 * (t : ℝ) := by
  have hϑ := isAdmissibleVolatility_const hc
  rw [hϑ.integral_sq_gBrownianPath t]
  have huniv : ((timeMeasure t).prod stdWienerInfinitePi) Set.univ = (t : ℝ≥0∞) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
  simp only [constVolatility_apply, integral_const, smul_eq_mul, Measure.real, huniv,
    ENNReal.coe_toReal]
  ring

private lemma integral_sq_gBrownianPath_mem_Icc {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (t : ℝ≥0) :
    (∫ ω, (gBrownianPath ϑ t ω) ^ 2 ∂stdWienerInfinitePi) ∈
      Set.Icc (σLow ^ 2 * (t : ℝ)) (σHigh ^ 2 * (t : ℝ)) := by
  rw [hϑ.integral_sq_gBrownianPath t]
  let μ := (timeMeasure t).prod stdWienerInfinitePi
  have huniv : μ.real Set.univ = (t : ℝ) := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
      mul_one, ENNReal.coe_toReal]
  have hsq_int : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (ϑ p.1 p.2) ^ 2) μ :=
    (hϑ.brownianIntegrable.memLp_timeMeasure t).integrable_sq
  constructor
  · calc σLow ^ 2 * (t : ℝ)
        = ∫ _p, σLow ^ 2 ∂μ := by rw [integral_const, smul_eq_mul, huniv, mul_comm]
      _ ≤ ∫ p, (ϑ p.1 p.2) ^ 2 ∂μ :=
          integral_mono (integrable_const _) hsq_int fun p ↦ (hϑ.sq_mem_Icc h₀ p.1 p.2).1
  · calc ∫ p, (ϑ p.1 p.2) ^ 2 ∂μ
        ≤ ∫ _p, σHigh ^ 2 ∂μ :=
          integral_mono hsq_int (integrable_const _) fun p ↦ (hϑ.sq_mem_Icc h₀ p.1 p.2).2
      _ = σHigh ^ 2 * (t : ℝ) := by rw [integral_const, smul_eq_mul, huniv, mul_comm]

/-- Zero upper expectation $\hat{\mathbb{E}}[B_t - B_s] = 0$ of $G$-Brownian increments. -/
theorem gUpperExp_sub_gBrownianPath {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) (s t : ℝ≥0) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) = 0 := by
  have h0 : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∫ ω, (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ∂stdWienerInfinitePi = 0 := fun ϑ hϑ ↦ by
    rw [integral_sub ((hϑ.memLp_gBrownianPath t).integrable one_le_two)
      ((hϑ.memLp_gBrownianPath s).integrable one_le_two),
      hϑ.integral_gBrownianPath_eq_zero t, hϑ.integral_gBrownianPath_eq_zero s, sub_self]
  refine le_antisymm (gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦ (h0 ϑ hϑ).le) ?_
  obtain ⟨ϑ₀, hϑ₀⟩ := nonempty_admissibleVolatility hσ
  exact (h0 ϑ₀ hϑ₀).symm.trans_le
    (le_gUpperExp_of_isAdmissibleVolatility hϑ₀ ⟨0, by rintro _ ⟨ϑ, hϑ, rfl⟩; exact (h0 ϑ hϑ).le⟩)

/-- Zero lower expectation $\mathcal{E}[B_t - B_s] = 0$ of $G$-Brownian increments. -/
theorem gLowerExp_sub_gBrownianPath {σLow σHigh : ℝ} (hσ : σLow ≤ σHigh) (s t : ℝ≥0) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) = 0 := by
  rw [gLowerExp_eq_neg_gUpperExp_neg]
  have hfn : (fun (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) ↦
      -(gBrownianPath ϑ t ω - gBrownianPath ϑ s ω)) =
      fun ϑ ω ↦ gBrownianPath ϑ s ω - gBrownianPath ϑ t ω := by ext ϑ ω; ring
  rw [hfn, gUpperExp_sub_gBrownianPath hσ t s, neg_zero]

/-- Upper variance benchmark $\hat{\mathbb{E}}[B(1)^2] = \overline{\sigma}^2$ for $0 \le
\underline{\sigma} \le \overline{\sigma}$. -/
theorem gUpperExp_sq_gBrownianPath_one {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2) = σHigh ^ 2 := by
  refine le_antisymm (gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦ ?_) ?_
  · simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).2
  · have hhi : IsAdmissibleVolatility σLow σHigh (constVolatility σHigh) :=
      isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
    have heval : ∫ ω, (gBrownianPath (constVolatility σHigh) 1 ω) ^ 2 ∂stdWienerInfinitePi =
        σHigh ^ 2 := by
      simpa only [NNReal.coe_one, mul_one] using
        integral_sq_gBrownianPath_const (σLow := σLow) (σHigh := σHigh) ⟨hσ, le_rfl⟩ 1
    have hbdd : BddAbove ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ 1 ω) ^ 2 ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
      ⟨σHigh ^ 2, by
        rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).2⟩
    exact heval.symm.trans_le
      (le_gUpperExp_of_isAdmissibleVolatility (ξ := fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2) hhi hbdd)

/-- Lower variance benchmark $\mathcal{E}[B(1)^2] = \underline{\sigma}^2$ for $0 \le
\underline{\sigma} \le \overline{\sigma}$. -/
theorem gLowerExp_sq_gBrownianPath_one {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2) = σLow ^ 2 := by
  refine le_antisymm ?_ (le_gLowerExp_of_forall_le hσ fun ϑ hϑ ↦ ?_)
  · have hlo : IsAdmissibleVolatility σLow σHigh (constVolatility σLow) :=
      isAdmissibleVolatility_const ⟨le_rfl, hσ⟩
    have heval : ∫ ω, (gBrownianPath (constVolatility σLow) 1 ω) ^ 2 ∂stdWienerInfinitePi =
        σLow ^ 2 := by
      simpa only [NNReal.coe_one, mul_one] using
        integral_sq_gBrownianPath_const (σLow := σLow) (σHigh := σHigh) ⟨le_rfl, hσ⟩ 1
    have hbdd : BddBelow ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ 1 ω) ^ 2 ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
      ⟨σLow ^ 2, by
        rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).1⟩
    exact (gLowerExp_le_of_isAdmissibleVolatility (ξ := fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2)
      hlo hbdd).trans_eq heval
  · simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).1

/-- Strict ambiguity gap $\mathcal{E}[B(1)^2] < \hat{\mathbb{E}}[B(1)^2]$ whenever
$0 \le \underline{\sigma} < \overline{\sigma}$. -/
theorem gLowerExp_lt_gUpperExp_sq_gBrownianPath_one {σLow σHigh : ℝ}
    (h₀ : 0 ≤ σLow) (hlt : σLow < σHigh) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2) <
      gUpperExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ 1 ω) ^ 2) := by
  rw [gLowerExp_sq_gBrownianPath_one h₀ hlt.le, gUpperExp_sq_gBrownianPath_one h₀ hlt.le]
  exact pow_lt_pow_left₀ hlt h₀ two_ne_zero

/-- Upper quadratic $G$-generator identity
$\frac{1}{2}\hat{\mathbb{E}}[\alpha B(1)^2] = \frac{1}{2}(\overline{\sigma}^2 \alpha^+ -
\underline{\sigma}^2 \alpha^-)$ for $0 \le \underline{\sigma} \le \overline{\sigma}$ and any
$\alpha \in \mathbb{R}$. -/
theorem half_gUpperExp_mul_sq_gBrownianPath_one {σLow σHigh : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (α : ℝ) :
    (1 / 2 : ℝ) * gUpperExp σLow σHigh (fun ϑ ω ↦ α * (gBrownianPath ϑ 1 ω) ^ 2) =
      (1 / 2 : ℝ) * (σHigh ^ 2 * max α 0 - σLow ^ 2 * max (-α) 0) := by
  congr 1
  rcases le_or_gt 0 α with hα | hα
  · have hbdd : BddAbove ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ 1 ω) ^ 2 ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
      ⟨σHigh ^ 2, by
        rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).2⟩
    rw [gUpperExp_smul_of_nonneg hσ hα hbdd, gUpperExp_sq_gBrownianPath_one h₀ hσ,
      max_eq_left hα, max_eq_right (neg_nonpos.mpr hα)]
    ring
  · have hbdd_lo : BddBelow ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ 1 ω) ^ 2 ∂stdWienerInfinitePi) ''
        {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
      ⟨σLow ^ 2, by
        rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [NNReal.coe_one, mul_one] using (integral_sq_gBrownianPath_mem_Icc h₀ hϑ 1).1⟩
    have hneg : 0 ≤ -α := neg_nonneg.mpr hα.le
    rw [gUpperExp_eq_neg_gLowerExp_neg]
    have hfn : (fun (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) ↦
        -(α * (gBrownianPath ϑ 1 ω) ^ 2)) =
        fun ϑ ω ↦ (-α) * (gBrownianPath ϑ 1 ω) ^ 2 := by ext ϑ ω; ring
    rw [hfn, gLowerExp_smul_of_nonneg hσ hneg hbdd_lo, gLowerExp_sq_gBrownianPath_one h₀ hσ,
      max_eq_right hα.le, max_eq_left hneg]
    ring

/-- Lower quadratic $\widetilde{G}$-generator identity
$\frac{1}{2}\mathcal{E}[\alpha B(1)^2] = \frac{1}{2}(\underline{\sigma}^2 \alpha^+ -
\overline{\sigma}^2 \alpha^-)$ for $0 \le \underline{\sigma} \le \overline{\sigma}$ and any
$\alpha \in \mathbb{R}$. -/
theorem half_gLowerExp_mul_sq_gBrownianPath_one {σLow σHigh : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (α : ℝ) :
    (1 / 2 : ℝ) * gLowerExp σLow σHigh (fun ϑ ω ↦ α * (gBrownianPath ϑ 1 ω) ^ 2) =
      (1 / 2 : ℝ) * (σLow ^ 2 * max α 0 - σHigh ^ 2 * max (-α) 0) := by
  have hup := half_gUpperExp_mul_sq_gBrownianPath_one h₀ hσ (-α)
  have hfn : (fun (ϑ : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) ↦
      -(α * (gBrownianPath ϑ 1 ω) ^ 2)) =
      fun ϑ ω ↦ (-α) * (gBrownianPath ϑ 1 ω) ^ 2 := by ext ϑ ω; ring
  rw [gLowerExp_eq_neg_gUpperExp_neg, hfn]
  rw [neg_neg] at hup
  linarith

private lemma integral_sq_sub_gBrownianPath_mem_Icc {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ^ 2 ∂stdWienerInfinitePi) ∈
      Set.Icc (σLow ^ 2 * ((t : ℝ) - (s : ℝ))) (σHigh ^ 2 * ((t : ℝ) - (s : ℝ))) := by
  rw [gBrownianPath_def,
    isFilteredPreBrownianReal_singleGluedWiener.integral_sq_itoIntegral_sub
      ae_continuous_gluedWiener hϑ.brownianIntegrable hst]
  let μ := (timeMeasure t).prod stdWienerInfinitePi
  let E : Set (ℝ≥0 × SingleWienerSpace) := Set.Ioc 0 s ×ˢ Set.univ
  have hE : MeasurableSet E := measurableSet_Ioc.prod MeasurableSet.univ
  have hrest : (timeMeasure s).prod stdWienerInfinitePi = μ.restrict E := by
    rw [← Measure.restrict_univ (μ := stdWienerInfinitePi), ← Measure.prod_restrict,
      Measure.restrict_univ, timeMeasure_restrict, min_eq_left hst]
  have hsq_int : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (ϑ p.1 p.2) ^ 2) μ :=
    (hϑ.brownianIntegrable.memLp_timeMeasure t).integrable_sq
  have hdiff : (∫ p, (ϑ p.1 p.2) ^ 2 ∂μ) -
      ∫ p, (ϑ p.1 p.2) ^ 2 ∂((timeMeasure s).prod stdWienerInfinitePi) =
      ∫ p in Eᶜ, (ϑ p.1 p.2) ^ 2 ∂μ := by
    rw [hrest]; linarith [integral_add_compl hE hsq_int]
  have hconst : ∀ c : ℝ, ∫ _p in Eᶜ, c ∂μ = c * ((t : ℝ) - (s : ℝ)) := fun c ↦ by
    have hc_add := integral_add_compl hE (integrable_const (μ := μ) c)
    have hct : ∫ _p, c ∂μ = c * (t : ℝ) := by
      have ht : μ Set.univ = (t : ℝ≥0∞) := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
      simp [integral_const, Measure.real, ht, mul_comm]
    have hcs : ∫ _p in E, c ∂μ = c * (s : ℝ) := by
      rw [← hrest]
      have hs : ((timeMeasure s).prod stdWienerInfinitePi) Set.univ = (s : ℝ≥0∞) := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
      simp [integral_const, Measure.real, hs, mul_comm]
    linarith
  rw [hdiff]
  exact ⟨(hconst (σLow ^ 2)).symm.trans_le
      (integral_mono (integrable_const _) hsq_int.integrableOn
        fun p ↦ (hϑ.sq_mem_Icc h₀ p.1 p.2).1),
    (integral_mono hsq_int.integrableOn (integrable_const _)
      fun p ↦ (hϑ.sq_mem_Icc h₀ p.1 p.2).2).trans_eq (hconst (σHigh ^ 2))⟩

/-- Upper quadratic increment identity $\hat{\mathbb{E}}[(B_t - B_s)^2] =
\overline{\sigma}^2 (t - s)$ for $0 \le \underline{\sigma} \le \overline{\sigma}$ and $s \le t$. -/
theorem gUpperExp_sq_sub_gBrownianPath {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh)
    {s t : ℝ≥0} (hst : s ≤ t) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ^ 2) =
      σHigh ^ 2 * ((t : ℝ) - (s : ℝ)) := by
  refine le_antisymm (gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
    (integral_sq_sub_gBrownianPath_mem_Icc h₀ hϑ hst).2) ?_
  have hhi : IsAdmissibleVolatility σLow σHigh (constVolatility σHigh) :=
    isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  have heval : ∫ ω, (gBrownianPath (constVolatility σHigh) t ω -
      gBrownianPath (constVolatility σHigh) s ω) ^ 2 ∂stdWienerInfinitePi =
      σHigh ^ 2 * ((t : ℝ) - (s : ℝ)) := by
    rw [gBrownianPath_def,
      isFilteredPreBrownianReal_singleGluedWiener.integral_sq_itoIntegral_sub
        ae_continuous_gluedWiener hhi.brownianIntegrable hst,
      ← hhi.integral_sq_gBrownianPath t, ← hhi.integral_sq_gBrownianPath s,
      integral_sq_gBrownianPath_const ⟨hσ, le_rfl⟩ t,
      integral_sq_gBrownianPath_const ⟨hσ, le_rfl⟩ s]
    ring
  have hbdd : BddAbove ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ^ 2
      ∂stdWienerInfinitePi) '' {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
    ⟨σHigh ^ 2 * ((t : ℝ) - (s : ℝ)), by
      rintro _ ⟨ϑ, hϑ, rfl⟩; exact (integral_sq_sub_gBrownianPath_mem_Icc h₀ hϑ hst).2⟩
  exact heval.symm.trans_le (le_gUpperExp_of_isAdmissibleVolatility hhi hbdd)

/-- Lower quadratic increment identity $\mathcal{E}[(B_t - B_s)^2] =
\underline{\sigma}^2 (t - s)$ for $0 \le \underline{\sigma} \le \overline{\sigma}$ and $s \le t$. -/
theorem gLowerExp_sq_sub_gBrownianPath {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh)
    {s t : ℝ≥0} (hst : s ≤ t) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ^ 2) =
      σLow ^ 2 * ((t : ℝ) - (s : ℝ)) := by
  refine le_antisymm ?_ (le_gLowerExp_of_forall_le hσ fun ϑ hϑ ↦
    (integral_sq_sub_gBrownianPath_mem_Icc h₀ hϑ hst).1)
  have hlo : IsAdmissibleVolatility σLow σHigh (constVolatility σLow) :=
    isAdmissibleVolatility_const ⟨le_rfl, hσ⟩
  have heval : ∫ ω, (gBrownianPath (constVolatility σLow) t ω -
      gBrownianPath (constVolatility σLow) s ω) ^ 2 ∂stdWienerInfinitePi =
      σLow ^ 2 * ((t : ℝ) - (s : ℝ)) := by
    rw [gBrownianPath_def,
      isFilteredPreBrownianReal_singleGluedWiener.integral_sq_itoIntegral_sub
        ae_continuous_gluedWiener hlo.brownianIntegrable hst,
      ← hlo.integral_sq_gBrownianPath t, ← hlo.integral_sq_gBrownianPath s,
      integral_sq_gBrownianPath_const ⟨le_rfl, hσ⟩ t,
      integral_sq_gBrownianPath_const ⟨le_rfl, hσ⟩ s]
    ring
  have hbdd : BddBelow ((fun ϑ ↦ ∫ ω, (gBrownianPath ϑ t ω - gBrownianPath ϑ s ω) ^ 2
      ∂stdWienerInfinitePi) '' {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
    ⟨σLow ^ 2 * ((t : ℝ) - (s : ℝ)), by
      rintro _ ⟨ϑ, hϑ, rfl⟩; exact (integral_sq_sub_gBrownianPath_mem_Icc h₀ hϑ hst).1⟩
  exact (gLowerExp_le_of_isAdmissibleVolatility hlo hbdd).trans_eq heval

end CredalGBrownian

/-! ### 2. Sublinear Law of Large Numbers for Repeated-Learning Empirical Intervals -/

section SublinearEmpiricalIntervals

private lemma isSeqSublinearIndep_smul {Ω : Type*} [TopologicalSpace Ω] {ε : (Ω →ᵇ ℝ) → ℝ}
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X) (c : ℝ) :
    IsSeqSublinearIndep ε (fun i ↦ c • X i) := by
  rw [isSeqSublinearIndep_iff] at hind ⊢
  intro k hk
  have hc_pi : Continuous (fun v : Fin k → ℝ ↦ c • v) :=
    continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
  have hc := (hind k hk).comp_continuous ⟨fun v : Fin k → ℝ ↦ c • v, hc_pi⟩
    ⟨fun y : ℝ ↦ c * y, continuous_const.mul continuous_id⟩
  have hL : (ContinuousMap.mk (fun v : Fin k → ℝ ↦ c • v) hc_pi).comp
        (bcfTuple fun i : Fin k ↦ X i.1).toContinuousMap =
      (bcfTuple fun i : Fin k ↦ c • X i.1).toContinuousMap := by
    ext ω j; simp [bcfTuple_apply]
  have hR : (ContinuousMap.mk (fun y : ℝ ↦ c * y) (continuous_const.mul continuous_id)).comp
      (X k).toContinuousMap = (c • X k).toContinuousMap := by ext ω; simp
  rwa [hL, hR] at hc

private lemma centered_sq_le_four_mul_sq {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    {Y : Ω →ᵇ ℝ} {m R : ℝ} (hR : 0 ≤ R) (hm : |m| ≤ R) (hY : ‖Y‖ ≤ R) :
    ε ((Y - m • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ 4 * R ^ 2 ∧
      ε ((m • (1 : Ω →ᵇ ℝ) - Y) ^ 2) ≤ 4 * R ^ 2 := by
  have h1 : ε ((Y - m • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ 4 * R ^ 2 := by
    refine (hε.monotone fun ω ↦ ?_).trans_eq (hε.map_smul_unit (4 * R ^ 2))
    change ((Y - m • (1 : Ω →ᵇ ℝ)) ^ 2) ω ≤ ((4 * R ^ 2) • (1 : Ω →ᵇ ℝ)) ω
    simp only [FunLike.coe_pow, Pi.pow_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
    have hYw : |Y ω| ≤ R := (Y.norm_coe_le_norm ω).trans hY
    have hdiff : |Y ω - m| ≤ 2 * R := by
      linarith [abs_sub (Y ω) m]
    nlinarith [sq_abs (Y ω - m), abs_nonneg (Y ω - m)]
  refine ⟨h1, ?_⟩
  rwa [show (m • (1 : Ω →ᵇ ℝ) - Y) ^ 2 = (Y - m • (1 : Ω →ᵇ ℝ)) ^ 2 by ext; simp; ring]

/-- **Sublinear Law of Large Numbers for scaled repeated-learning observables**: for any sequence
`X : ℕ → Ω →ᵇ ℝ` of sublinearly independent bounded trials with common Knightian mean interval
`[μLo, μHi]` (`lowerExpectation ε (X i) = μLo`, `ε (X i) = μHi`), uniform norm bound `‖X i‖ ≤ M`,
and nonnegative weight `c ≥ 0` (covering step size `Δt` for exploratory drift, `1` for squared
volatility increments, and `exp (-ρ * t) * Δt` for discounted rewards), the empirical average of
`c • X i` converges in sublinear mean-square distance to `[c * μLo, c * μHi]` at rate $O(1/N)$ and
its Lipschitz test expectations satisfy the asymptotic `[c * μLo, c * μHi]` sandwich. -/
theorem sublinear_empiricalMean_scaled_interval_law {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    {μLo μHi M c : ℝ} (hc : 0 ≤ c)
    (hlo : ∀ i, lowerExpectation ε (X i) = μLo) (hhi : ∀ i, ε (X i) = μHi)
    (hM : ∀ i, ‖X i‖ ≤ M) :
    c * μLo ≤ c * μHi ∧
    (∀ N : ℕ, 1 ≤ N →
      ε (bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean (fun i ↦ c • X i) N) ^ 2) ≤
        8 * (c * M) ^ 2 / (N : ℝ)) ∧
    Tendsto (fun N : ℕ ↦
      ε (bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean (fun i ↦ c • X i) N) ^ 2))
      atTop (𝓝 0) ∧
    ∀ {K : ℝ≥0} {φ : ℝ →ᵇ ℝ}, LipschitzWith K φ →
      sInf ((⇑φ) '' Set.Icc (c * μLo) (c * μHi)) ≤
        liminf (fun N : ℕ ↦ lowerExpectation ε
          (φ.compContinuous (bcfEmpiricalMean (fun i ↦ c • X i) N).toContinuousMap)) atTop ∧
      limsup (fun N : ℕ ↦ ε
        (φ.compContinuous (bcfEmpiricalMean (fun i ↦ c • X i) N).toContinuousMap)) atTop ≤
        sSup ((⇑φ) '' Set.Icc (c * μLo) (c * μHi)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (X 0)).trans (hM 0)
  have hμ_le : μLo ≤ μHi := hlo 0 ▸ hhi 0 ▸ hε.lowerExpectation_le (X 0)
  have hc_le : c * μLo ≤ c * μHi := mul_le_mul_of_nonneg_left hμ_le hc
  have hμHi_abs : |μHi| ≤ M := by
    rw [← hhi 0]
    exact hε.abs_apply_le_norm (fun z ω ↦ by simpa using z.apply_le_norm ω) (X 0) |>.trans (hM 0)
  have hμLo_abs : |μLo| ≤ M := by
    rw [← hlo 0, lowerExpectation_apply, abs_neg]
    exact (hε.abs_apply_le_norm (fun z ω ↦ by simpa using z.apply_le_norm ω) (-X 0)).trans
      (by simpa only [norm_neg] using hM 0)
  let Y : ℕ → Ω →ᵇ ℝ := fun i ↦ c • X i
  have hindY : IsSeqSublinearIndep ε Y := isSeqSublinearIndep_smul hind c
  have hY_lo : ∀ i, c * μLo ≤ lowerExpectation ε (Y i) := fun i ↦ by
    rw [hε.lowerExpectation_smul_of_nonneg hc, hlo i]
  have hY_hi : ∀ i, ε (Y i) ≤ c * μHi := fun i ↦ by
    rw [hε.map_smul_of_nonneg hc, hhi i]
  have hvar_pos : ∀ i, ε ((Y i - (c * μHi) • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ 4 * (c * M) ^ 2 := fun i ↦
    (centered_sq_le_four_mul_sq hε (mul_nonneg hc hM0)
      (by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hμHi_abs hc)
      (by rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hM i) hc)).1
  have hvar_neg : ∀ i, ε (((c * μLo) • (1 : Ω →ᵇ ℝ) - Y i) ^ 2) ≤ 4 * (c * M) ^ 2 := fun i ↦
    (centered_sq_le_four_mul_sq hε (mul_nonneg hc hM0)
      (by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hμLo_abs hc)
      (by rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hM i) hc)).2
  have hrate : ∀ N : ℕ, 1 ≤ N →
      ε (bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean Y N) ^ 2) ≤
        8 * (c * M) ^ 2 / (N : ℝ) := fun N hN ↦ by
    have h := hindY.map_sublinearDistIcc_sq_empiricalMean_le hε hc_le hY_lo hY_hi hvar_pos
      hvar_neg hN
    rwa [show 4 * (c * M) ^ 2 + 4 * (c * M) ^ 2 = 8 * (c * M) ^ 2 by ring] at h
  have htend : Tendsto (fun N : ℕ ↦
      ε (bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean Y N) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall fun N ↦ by
        have hnn : (0 : Ω →ᵇ ℝ) ≤ bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean Y N) ^ 2 :=
          fun ω ↦ sq_nonneg (bcfDistIcc (c * μLo) (c * μHi) (bcfEmpiricalMean Y N) ω)
        simpa only [hε.map_zero] using hε.monotone hnn)
      (eventually_atTop.mpr ⟨1, hrate⟩)
      (tendsto_const_div_atTop_nhds_zero_nat (8 * (c * M) ^ 2))
  refine ⟨hc_le, hrate, htend, fun hφ ↦ ⟨?_, ?_⟩⟩
  · exact (hindY.sInf_le_liminf_lowerExpectation_empiricalMean hε hc_le hY_lo hY_hi
      hvar_pos hvar_neg hφ).2.2
  · exact (hindY.limsup_apply_empiricalMean_le hε hc_le hY_lo hY_hi hvar_pos hvar_neg hφ).2.2

/-- **Repeated-learning state-increment interval law with zero-mean diffusion noise**: when each
trial increment decomposes as `ΔX i = Δt • B i + Z i` (`Δt ≥ 0`), where `B i` has Knightian drift
interval `[μLo, μHi]` and `Z i` has vanishing lower and upper expectation (`lowerExpectation ε (Z i)
= ε (Z i) = 0`), the diffusion noise leaves every trial's Knightian mean interval unchanged at
`[Δt * μLo, Δt * μHi]` and the empirical average `bcfEmpiricalMean ΔX N` converges to
`[Δt * μLo, Δt * μHi]` in sublinear mean-square distance and Lipschitz test expectations. -/
theorem sublinear_empiricalMean_drift_plus_zeroMean_interval_law {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    {B Z : ℕ → Ω →ᵇ ℝ} {μLo μHi M Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hB_lo : ∀ i, lowerExpectation ε (B i) = μLo) (hB_hi : ∀ i, ε (B i) = μHi)
    (hZ_lo : ∀ i, lowerExpectation ε (Z i) = 0) (hZ_hi : ∀ i, ε (Z i) = 0)
    (hind : IsSeqSublinearIndep ε (fun i ↦ Δt • B i + Z i))
    (hM : ∀ i, ‖Δt • B i + Z i‖ ≤ M) :
    (∀ i, lowerExpectation ε (Δt • B i + Z i) = Δt * μLo ∧
      ε (Δt • B i + Z i) = Δt * μHi) ∧
    Tendsto (fun N : ℕ ↦
      ε (bcfDistIcc (Δt * μLo) (Δt * μHi)
        (bcfEmpiricalMean (fun i ↦ Δt • B i + Z i) N) ^ 2)) atTop (𝓝 0) ∧
    ∀ {K : ℝ≥0} {φ : ℝ →ᵇ ℝ}, LipschitzWith K φ →
      sInf ((⇑φ) '' Set.Icc (Δt * μLo) (Δt * μHi)) ≤
        liminf (fun N : ℕ ↦ lowerExpectation ε
          (φ.compContinuous (bcfEmpiricalMean (fun i ↦ Δt • B i + Z i) N).toContinuousMap))
          atTop ∧
      limsup (fun N : ℕ ↦ ε
        (φ.compContinuous (bcfEmpiricalMean (fun i ↦ Δt • B i + Z i) N).toContinuousMap))
        atTop ≤ sSup ((⇑φ) '' Set.Icc (Δt * μLo) (Δt * μHi)) := by
  have hmean : ∀ i, lowerExpectation ε (Δt • B i + Z i) = Δt * μLo ∧
      ε (Δt • B i + Z i) = Δt * μHi := fun i ↦ by
    have hZ_neg : ε (-Z i) = -ε (Z i) :=
      (map_neg_eq_neg_iff_lowerExpectation_eq ε (Z i)).mpr ((hZ_lo i).trans (hZ_hi i).symm)
    refine ⟨?_, ?_⟩
    · have hl := hε.lowerExpectation_add_smul_of_map_neg hZ_neg (Δt • B i) 1
      rw [one_smul, one_mul, hZ_hi i, add_zero, hε.lowerExpectation_smul_of_nonneg hΔt,
        hB_lo i] at hl
      exact hl
    · rw [hε.map_add_of_map_neg hZ_neg, hZ_hi i, add_zero, hε.map_smul_of_nonneg hΔt, hB_hi i]
  have hlaw := sublinear_empiricalMean_scaled_interval_law hε hind (c := 1) zero_le_one
    (fun i ↦ (hmean i).1) (fun i ↦ (hmean i).2) hM
  simp only [one_mul, one_smul] at hlaw
  exact ⟨hmean, hlaw.2.2.1, fun hφ ↦ hlaw.2.2.2 hφ⟩

/-- **Singleton collapse in the absence of ambiguity**: when `lowerExpectation ε (X i) = ε (X i) =
μ` and `c ≥ 0`, both the lower and upper expectations of `φ ∘ bcfEmpiricalMean (fun i ↦ c • X i) N`
converge directly to `φ (c * μ)` for every Lipschitz `φ : ℝ →ᵇ ℝ`. -/
theorem sublinear_empiricalMean_scaled_no_ambiguity {Ω : Type*} [TopologicalSpace Ω]
    {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation (1 : Ω →ᵇ ℝ) ε)
    {X : ℕ → Ω →ᵇ ℝ} (hind : IsSeqSublinearIndep ε X)
    {μ M c : ℝ} (hc : 0 ≤ c)
    (hlo : ∀ i, lowerExpectation ε (X i) = μ) (hhi : ∀ i, ε (X i) = μ)
    (hM : ∀ i, ‖X i‖ ≤ M) {K : ℝ≥0} {φ : ℝ →ᵇ ℝ} (hφ : LipschitzWith K φ) :
    Tendsto (fun N : ℕ ↦ lowerExpectation ε
      (φ.compContinuous (bcfEmpiricalMean (fun i ↦ c • X i) N).toContinuousMap))
      atTop (𝓝 (φ (c * μ))) ∧
    Tendsto (fun N : ℕ ↦ ε
      (φ.compContinuous (bcfEmpiricalMean (fun i ↦ c • X i) N).toContinuousMap))
      atTop (𝓝 (φ (c * μ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg (X 0)).trans (hM 0)
  have hμ_abs : |μ| ≤ M := by
    rw [← hhi 0]
    exact (hε.abs_apply_le_norm (fun z ω ↦ by simpa using z.apply_le_norm ω) (X 0)).trans (hM 0)
  have hindY : IsSeqSublinearIndep ε (fun i ↦ c • X i) := isSeqSublinearIndep_smul hind c
  have hY_lo : ∀ i, lowerExpectation ε (c • X i) = c * μ := fun i ↦ by
    rw [hε.lowerExpectation_smul_of_nonneg hc, hlo i]
  have hY_hi : ∀ i, ε (c • X i) = c * μ := fun i ↦ by
    rw [hε.map_smul_of_nonneg hc, hhi i]
  have hvar : ∀ i, ε ((c • X i - (c * μ) • (1 : Ω →ᵇ ℝ)) ^ 2) ≤ 4 * (c * M) ^ 2 := fun i ↦
    (centered_sq_le_four_mul_sq hε (mul_nonneg hc hM0)
      (by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hμ_abs hc)
      (by rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hM i) hc)).1
  exact ⟨hindY.tendsto_lowerExpectation_empiricalMean_of_mean_certain hε hY_lo hY_hi hvar hφ,
    hindY.tendsto_empiricalMean_of_mean_certain hε hY_lo hY_hi hvar hφ⟩

end SublinearEmpiricalIntervals

end Papers.arxiv_2506_13207
