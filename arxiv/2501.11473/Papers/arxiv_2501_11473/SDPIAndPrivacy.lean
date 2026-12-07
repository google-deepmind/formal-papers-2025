module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias J.
   Oechtering, Mikael Skoglund, "Bounds on the privacy amplification of arbitrary channels via
   the contraction of $f_α$-divergence", arXiv:2501.11473 (v4),
   https://arxiv.org/abs/2501.11473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Contraction.FAlphaPinsker
public import PaperLib.InformationTheory.Divergence.Contraction.ReversePinsker
public import Papers.arxiv_2501_11473.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cross-Channel Strong Data Processing and RLDP Privacy Amplification

Formalizes the infinite-order Rényi limit for discrete mechanisms, the equivalence between finite
Rényi local differential privacy and pure local differential privacy, the cross-channel
$f_\alpha$-divergence strong data processing inequality via Pinsker and reverse Pinsker bounds,
and the Rényi local differential privacy post-processing amplification theory and uniform
block-channel cascade analysis of `arXiv:2501.11473v4` (Sections I, V, and VI).

## Main declarations

* **Infinite-order Rényi limit and finite-RLDP characterization**:
  `maxDiv_pmf_toReal_eq_max_log_ratio`, `tendsto_renyiDiv_row_atTop_eq_max_log_ratio`,
  `exists_finite_rldp_iff_exists_pureDP`, `exists_finite_rldp_iff_exists_pureDP_iff_all_pos`,
  `rldp_finite_subcritical_not_pureDP`, `rldp_pureDP_unreachable_col_counterexample`.
* **Cross-channel likelihood-ratio extrema and $f_\alpha$-SDPI**:
  `channelOutputSet`, `crossChannelRatioSet`, `crossChannelGammaMax`, `crossChannelGammaMin`,
  `crossChannelGammaMax_eq_probRatioMax`, `crossChannelGammaMin_eq_probRatioMin`,
  `crossChannel_fAlpha_sdpi_toReal`, `crossChannel_fAlpha_sdpi`,
  `crossChannel_fAlpha_sdpi_of_input_pos`.
* **RLDP post-processing amplification**:
  `mechInputSet`, `mechMaxFAlpha`, `rldpAmpBound`, `crossChannelGammaMax_mechInputSet_eq_max`,
  `crossChannelGammaMin_mechInputSet_eq_min`, `mechMaxFAlpha_le_of_isRLDP`,
  `fAlphaDiv_postProcess_le`, `rldpCost_postProcess_le_rldpAmpBound`,
  `rldpCost_postProcess_le_rldpAmpBound_simplex`, `rldpCost_postProcess_le_rldpAmpBound_one`.
* **Uniform block-channel cascade and asymptotic perfect privacy**:
  `rldpCascade`, `uniformBlockChannel_rldpCost_eq_top`, `toReal_rldpCascade_apply`,
  `crossChannelGammaMax_rldpCascade`, `crossChannelGammaMin_rldpCascade`,
  `tendsto_crossChannelGammaMax_rldpCascade_atTop`, `tendsto_rldpAmpBound_rldpCascade_atTop`,
  `tendsto_rldpCost_rldpCascade_atTop`, `rldpCascade_one_ne_formula`,
  `strict_privacy_amplification_fig2d`.

## Source correspondence

From `arXiv:2501.11473v4`:
* `sections/intro.tex` (lines 13–15) and `sections/privacyexample.tex` (Footnote 1, line 2):
  `maxDiv_pmf_toReal_eq_max_log_ratio`, `tendsto_renyiDiv_row_atTop_eq_max_log_ratio`,
  `exists_finite_rldp_iff_exists_pureDP`, `exists_finite_rldp_iff_exists_pureDP_iff_all_pos`,
  `rldp_finite_subcritical_not_pureDP`, `rldp_pureDP_unreachable_col_counterexample`.
* `sections/sdpiviapinsker.tex` (Section V, Corollary 11): `channelOutputSet`,
  `crossChannelRatioSet`, `crossChannelGammaMax`, `crossChannelGammaMin`,
  `crossChannelGammaMax_eq_probRatioMax`, `crossChannelGammaMin_eq_probRatioMin`,
  `crossChannel_fAlpha_sdpi_toReal`, `crossChannel_fAlpha_sdpi`,
  `crossChannel_fAlpha_sdpi_of_input_pos`.
* `sections/privacyexample.tex` (Section VI, lines 2–27):
  `mechInputSet`, `mechMaxFAlpha`, `rldpAmpBound`, `crossChannelGammaMax_mechInputSet_eq_max`,
  `crossChannelGammaMin_mechInputSet_eq_min`, `mechMaxFAlpha_le_of_isRLDP`,
  `mechMaxFAlpha_eq_of_rldpCost_eq`, `fAlphaDiv_postProcess_le`,
  `rldpCost_postProcess_le_rldpAmpBound`, `rldpCost_postProcess_le_rldpAmpBound_simplex`,
  `rldpCost_postProcess_le_rldpAmpBound_one`.
* `sections/privacyexample.tex` (Example 12, lines 75–105):
  `rldpCascade`, `uniformBlockChannel_rldpCost_eq_top`, `rldpCascade_pos`,
  `toReal_rldpCascade_apply`, `crossChannelGammaMax_rldpCascade`,
  `crossChannelGammaMin_rldpCascade`, `inv_crossChannelGammaMin_rldpCascade`,
  `crossChannelGammaMax_rldpCascade_one`, `crossChannelGammaMin_rldpCascade_one`,
  `rldpCascade_one_ne_formula`, `tendsto_crossChannelGammaMax_rldpCascade_atTop`,
  `tendsto_crossChannelGammaMin_rldpCascade_atTop`, `tendsto_rldpAmpBound_rldpCascade_atTop`,
  `tendsto_rldpCost_rldpCascade_atTop`, `strict_privacy_amplification_fig2d`.

## Formalization Notes

* `sections/privacyexample.tex` (Footnote 1, line 2): claims finite RLDP for *any* $\alpha$ is
  equivalent to finite LDP and implies strictly positive entries in the mechanism matrix. For
  $0 < \alpha < 1$, finite $(\varepsilon, \alpha)$-RLDP allows zero entries without finite LDP
  (`rldp_finite_subcritical_not_pureDP`); even for $\alpha \ge 1$, an unreachable output symbol
  allows $0$-RLDP and $0$-LDP with a zero column
  (`rldp_pureDP_unreachable_col_counterexample`).
* `sections/privacyexample.tex` (Example 12, line 93): the literal identity
  $\Gamma_{\max}(Y) = \Gamma_{\min}(Y)^{-1} = 1 + (e^\varepsilon - 1)/k$ requires `2 ≤ m` when
  $\varepsilon > 0$; at $m = 1$ (`crossChannelGammaMax_rldpCascade_one`,
  `crossChannelGammaMin_rldpCascade_one`, `rldpCascade_one_ne_formula`), both equal `1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_11473

open InformationTheory PaperLib.InformationTheory

/-! ### Infinite-order Rényi limit and finite-RLDP characterization -/

section IntroLimitAndFootnote

private lemma maxDiv_pmf_eq_ofReal_max_log_ratio {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P Q : PMF X}
    (hP : ∀ x : X, 0 < (P x).toReal) (hQ : ∀ x : X, 0 < (Q x).toReal) :
    let S := Finset.univ.image fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal)
    0 ≤ S.max' (Finset.univ_nonempty.image _) ∧
      maxDiv P.toMeasure Q.toMeasure = ENNReal.ofReal (S.max' (Finset.univ_nonempty.image _)) := by
  let S := Finset.univ.image fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal)
  have hS : S.Nonempty := Finset.univ_nonempty.image _; set L : ℝ := S.max' hS
  have hL0 : 0 ≤ L := by
    by_contra hlt; push Not at hlt
    have hall : ∀ x : X, (P x).toReal < (Q x).toReal := fun x ↦ by
      have hlog := (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))).trans_lt hlt
      exact (div_lt_one (hQ x)).mp ((Real.exp_log (div_pos (hP x) (hQ x))).symm.trans_lt
        (by simpa using Real.exp_lt_exp.mpr hlog))
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
    rw [P.sum_toReal_eq_one, Q.sum_toReal_eq_one] at hsum; exact lt_irrefl 1 hsum
  have hdom : P.toMeasure ≤ ENNReal.ofReal (Real.exp L) • Q.toMeasure := by
    rw [Measure.le_iff]; intro s hs
    rw [PMF.toMeasure_apply _ hs, _root_.smul_apply, smul_eq_mul, PMF.toMeasure_apply _ hs,
      ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        ← ENNReal.ofReal_mul (Real.exp_nonneg L)]
      have hx_le := Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hQ x)).mp
        ((Real.exp_log (div_pos (hP x) (hQ x))).symm.trans_le (Real.exp_le_exp.mpr hx_le)))
    · simp [hx]
  have hmax_le := (maxDiv_le_ofReal_iff (μ := P.toMeasure) hL0).mpr hdom
  have hmax_ne_top := (hmax_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hL0, le_antisymm hmax_le ?_⟩
  obtain ⟨x₀, _, hx₀L⟩ := Finset.mem_image.mp (S.max'_mem hS)
  have hdom' := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (show maxDiv P.toMeasure Q.toMeasure ≤ _ by rw [ENNReal.ofReal_toReal hmax_ne_top]) {x₀}
  rw [_root_.smul_apply, smul_eq_mul,
    PMF.toMeasure_apply_singleton P x₀ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton Q x₀ (measurableSet_singleton _)] at hdom'
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top x₀)) hdom'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr
  exact (ENNReal.ofReal_le_iff_le_toReal hmax_ne_top).mpr (hx₀L.symm.trans_le
    ((Real.log_le_log (div_pos (hP x₀) (hQ x₀)) ((div_le_iff₀ (hQ x₀)).mpr htr)).trans_eq
      (Real.log_exp _)))

/-- Real max-divergence between strictly positive finite-alphabet `PMF`s equals
$\max_{x \in X} \log(P(x) / Q(x))$. -/
theorem maxDiv_pmf_toReal_eq_max_log_ratio {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P Q : PMF X}
    (hP : ∀ x : X, 0 < (P x).toReal) (hQ : ∀ x : X, 0 < (Q x).toReal) :
    (maxDiv P.toMeasure Q.toMeasure).toReal =
      (Finset.univ.image fun x : X ↦ Real.log ((P x).toReal / (Q x).toReal)).max'
        (Finset.univ_nonempty.image _) := by
  obtain ⟨hL0, heq⟩ := maxDiv_pmf_eq_ofReal_max_log_ratio hP hQ; rw [heq, ENNReal.toReal_ofReal hL0]

/-- As $\alpha \to \infty$, pairwise Rényi divergence of a strictly positive finite-alphabet
mechanism `M : W → PMF X` converges to $\max_{x \in X} \log(M(x \mid w) / M(x \mid w'))$. -/
theorem tendsto_renyiDiv_row_atTop_eq_max_log_ratio {W X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {M : W → PMF X}
    (hpos : ∀ w : W, ∀ x : X, 0 < (M w x).toReal) (w w' : W) :
    Tendsto (fun α : ℝ ↦ (renyiDiv (ENNReal.ofReal α) (M w).toMeasure (M w').toMeasure).toReal)
      atTop (𝓝 ((Finset.univ.image fun x : X ↦
        Real.log ((M w x).toReal / (M w' x).toReal)).max' (Finset.univ_nonempty.image _))) := by
  obtain ⟨hL0, heq⟩ := maxDiv_pmf_eq_ofReal_max_log_ratio (hpos w) (hpos w')
  rw [← ENNReal.toReal_ofReal hL0, ← heq]
  exact (ENNReal.continuousAt_toReal (heq ▸ ENNReal.ofReal_ne_top)).tendsto.comp
    tendsto_renyiDiv_ofReal_atTop

/-- Equivalence between finite $(\varepsilon, \alpha)$-RLDP ($\alpha \ge 1$), finite
$\varepsilon'$-pure LDP, and uniform row support across finite input and output alphabets. -/
theorem exists_finite_rldp_iff_exists_pureDP {W X : Type*} [Finite W] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (M : W → PMF X) {α : ℝ≥0∞} (hα : 1 ≤ α) :
    ((∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε)) ↔
      (∃ ε' : ℝ, 0 ≤ ε' ∧ IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε')) ∧
    ((∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε)) ↔
      ∀ w w' : W, ∀ x : X, M w' x = 0 → M w x = 0) := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype X
  have hA_supp : (∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε)) →
      ∀ w w' : W, ∀ x : X, M w' x = 0 → M w x = 0 := by
    rintro ⟨ε, _, hRLDP⟩ w w' x hw'0
    have hkl : klDiv (M w).toMeasure (M w').toMeasure < ⊤ := by
      rw [← renyiDiv_one]
      exact ((renyiDiv_mono hα).trans ((isRLDP_iff α M _).mp hRLDP w w')).trans_lt
        ENNReal.ofReal_lt_top
    have hac : (M w).toMeasure ≪ (M w').toMeasure := by
      by_contra hnot; rw [klDiv_of_not_ac hnot] at hkl; exact lt_irrefl ⊤ hkl
    have hw0 := hac (by rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), hw'0])
    rwa [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)] at hw0
  have hsupp_B : (∀ w w' : W, ∀ x : X, M w' x = 0 → M w x = 0) →
      ∃ ε' : ℝ, 0 ≤ ε' ∧ IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε' := fun hsupp ↦ by
    let T : Finset (W × W × X) := Finset.univ.filter fun z ↦
      0 < (M z.1 z.2.2).toReal ∧ 0 < (M z.2.1 z.2.2).toReal
    let S : Finset ℝ := insert 0 (T.image fun z ↦
      Real.log ((M z.1 z.2.2).toReal / (M z.2.1 z.2.2).toReal))
    let ε' : ℝ := S.max' (Finset.insert_nonempty _ _)
    refine ⟨ε', Finset.le_max' S 0 (Finset.mem_insert_self 0 _),
      (isPureDP_iff_pointwise _ _ _).mpr fun w w' _ x ↦ ?_⟩
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := M w' x)) with hw'0 | hw'pos
    · have h0 := ((ENNReal.toReal_eq_zero_iff _).mp hw'0.symm).resolve_right ((M w').apply_ne_top x)
      rw [hsupp w w' x h0, ENNReal.toReal_zero, ← hw'0, mul_zero]
    · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := M w x)) with hw0 | hwpos
      · rw [← hw0]; exact mul_nonneg (Real.exp_nonneg ε') hw'pos.le
      · have hmemT : (w, w', x) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos, hw'pos⟩
        have hle := Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmemT))
        exact (div_le_iff₀ hw'pos).mp
          ((Real.exp_log (div_pos hwpos hw'pos)).symm.trans_le (Real.exp_le_exp.mpr hle))
  have hB_A : (∃ ε' : ℝ, 0 ≤ ε' ∧ IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε') →
      ∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε) := fun ⟨ε', hε', hDP⟩ ↦
    ⟨ε', hε', isRLDP_of_isPureDP hε' hDP α⟩
  exact ⟨⟨fun h ↦ hsupp_B (hA_supp h), hB_A⟩, ⟨hA_supp, fun h ↦ hB_A (hsupp_B h)⟩⟩

/-- Under output reachability (`∀ x, ∃ w, 0 < M w x`), finite $(\varepsilon, \alpha)$-RLDP
($\alpha \ge 1$), finite $\varepsilon'$-pure LDP, and strict entrywise positivity are equivalent. -/
theorem exists_finite_rldp_iff_exists_pureDP_iff_all_pos {W X : Type*} [Finite W] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {M : W → PMF X}
    (hcol : ∀ x : X, ∃ w : W, 0 < M w x) {α : ℝ≥0∞} (hα : 1 ≤ α) :
    ((∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε)) ↔
      (∃ ε' : ℝ, 0 ≤ ε' ∧ IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε')) ∧
    ((∃ ε : ℝ, 0 ≤ ε ∧ IsRLDP α M (ENNReal.ofReal ε)) ↔
      ∀ w : W, ∀ x : X, 0 < (M w x).toReal) := by
  obtain ⟨h1, h2⟩ := exists_finite_rldp_iff_exists_pureDP M hα
  refine ⟨h1, h2.trans ⟨fun hsupp w x ↦ ?_,
    fun hpos _ w' x hw'0 ↦ absurd (hpos w' x) (by simp [hw'0])⟩⟩
  obtain ⟨w₀, hw₀⟩ := hcol x
  exact ENNReal.toReal_pos (fun hw0 ↦ hw₀.ne' (hsupp w₀ w x hw0)) ((M w).apply_ne_top x)

/-- Subcritical counterexample (`α = 1 / 2`) to Footnote 1: `Bool → PMF Bool` sending
`false ↦ PMF.pure false` and `true ↦ Unif(Bool)` satisfies `(log 2, 1 / 2)`-RLDP,
yet has a zero entry and satisfies no finite pure LDP guarantee. -/
theorem rldp_finite_subcritical_not_pureDP :
    ∃ M : Bool → PMF Bool, IsRLDP (1 / 2 : ℝ≥0∞) M (ENNReal.ofReal (Real.log 2)) ∧
      M false true = 0 ∧ ¬ ∃ ε' : ℝ, 0 ≤ ε' ∧ IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε' := by
  let unif : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)
  let M : Bool → PMF Bool := fun w ↦ if w then unif else PMF.pure false
  have hM0 : M false true = 0 := by simp [M]
  have hM1 : M true true = (2 : ℝ≥0∞)⁻¹ := by simp [M, unif]
  have hha : hellingerIntegral (1 / 2 : ℝ) (M false).toMeasure (M true).toMeasure =
      (2 : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) := by
    rw [hellingerIntegral_fintype_of_pos_of_le_one (M false).toMeasure (by norm_num) (by norm_num),
      Finset.filter_true_of_mem fun x _ ↦ by
        rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
        simp [M, unif], Fintype.sum_bool]
    rw [PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton _ false (measurableSet_singleton false),
      PMF.toMeasure_apply_singleton _ false (measurableSet_singleton false)]
    have hMft : M false true = 0 := hM0
    have hMff : M false false = 1 := by simp [M]
    have hMtt : M true true = (2 : ℝ≥0∞)⁻¹ := hM1
    have hMtf : M true false = (2 : ℝ≥0∞)⁻¹ := by simp [M, unif]
    rw [hMft, hMff, hMtt, hMtf]
    simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul,
      ENNReal.one_rpow, one_mul]
    norm_num
  have hrldp : IsRLDP (1 / 2 : ℝ≥0∞) M (ENNReal.ofReal (Real.log 2)) := by
    rw [isRLDP_iff]; intro w w'
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, renyiDiv_ofReal (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hge : (2 : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) ≤
        hellingerIntegral (1 / 2 : ℝ) (M w).toMeasure (M w').toMeasure := by
      cases w <;> cases w'
      · rw [hellingerIntegral_self _ (by norm_num), measure_univ]
        exact ENNReal.rpow_le_one (ENNReal.inv_le_one.mpr (by norm_num)) (by norm_num)
      · exact hha.ge
      · rw [show (1 / 2 : ℝ) = 1 - (1 / 2 : ℝ) by norm_num]
        rw [hellingerIntegral_one_sub (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)]
        norm_num; exact hha.ge
      · rw [hellingerIntegral_self _ (by norm_num), measure_univ]
        exact ENNReal.rpow_le_one (ENNReal.inv_le_one.mpr (by norm_num)) (by norm_num)
    have hinv_le : ENNReal.log ((2 : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ)) ≤
        ENNReal.log (hellingerIntegral (1 / 2) (M w).toMeasure (M w').toMeasure) :=
      ENNReal.log_monotone hge
    have hlog2 : ENNReal.log ((2 : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ)) =
        ((-(1 / 2 : ℝ) * Real.log 2 : ℝ) : EReal) := by
      rw [ENNReal.log_rpow]
      have h2 : ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal]; norm_num
      rw [ENNReal.log_inv, h2, ← EReal.coe_neg, ← EReal.coe_mul, mul_neg, neg_mul]
    have hcoef : ((1 / 2 - 1 : ℝ)⁻¹ : ℝ) = -2 := by norm_num
    rw [hcoef]
    have hmul : ((-2 : ℝ) : EReal) *
        ENNReal.log (hellingerIntegral (1 / 2) (M w).toMeasure (M w').toMeasure) ≤
        ((Real.log 2 : ℝ) : EReal) := by
      have h1 : ((-2 : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral (1 / 2) (M w).toMeasure (M w').toMeasure) ≤
          ((-2 : ℝ) : EReal) * ENNReal.log ((2 : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ)) := by
        rw [show ((-2 : ℝ) : EReal) = -((2 : ℝ) : EReal) by norm_cast, neg_mul, neg_mul,
          EReal.neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hinv_le (EReal.coe_nonneg.2 (by norm_num))
      refine h1.trans_eq ?_
      rw [hlog2, ← EReal.coe_mul]
      congr 1; ring
    have hto := EReal.toENNReal_le_toENNReal hmul
    simpa [EReal.toENNReal_coe] using hto
  refine ⟨M, hrldp, hM0, ?_⟩
  rintro ⟨ε', _, hDP⟩
  have hpt := hDP.pointwise (by decide : true ≠ false) true
  rw [hM0, hM1, ENNReal.toReal_zero, mul_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hpt
  norm_num at hpt

/-- Unreachable output column counterexample to Footnote 1: for `Fin 2 → PMF (Fin 3)` sending
both inputs to `(1 / 2, 1 / 2, 0)`, the mechanism satisfies `0`-RLDP (all `α ≥ 1`) and
`0`-pure LDP yet vanishes identically on column `2`. -/
theorem rldp_pureDP_unreachable_col_counterexample :
    ∃ M : Fin 2 → PMF (Fin 3),
      (∀ α : ℝ≥0∞, IsRLDP α M 0) ∧
      IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) 0 ∧
      ∃ w : Fin 2, ∃ x : Fin 3, M w x = 0 := by
  let p : PMF (Fin 3) := PMF.ofFintype
    (fun x : Fin 3 ↦ if x.val < 2 then (2 : ℝ≥0∞)⁻¹ else 0) (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
        ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, lt_self_iff_false, add_zero]
      exact ENNReal.inv_two_add_inv_two)
  refine ⟨fun _ ↦ p, fun α ↦ ?_, ?_, 0, 2, by simp [p]⟩
  · rw [isRLDP_iff]; intro w w'; simp
  · rw [isPureDP_iff_pointwise]; intro w w' _ x; simp [Real.exp_zero]

end IntroLimitAndFootnote

/-! ### Cross-channel likelihood-ratio extrema and $f_\alpha$-divergence SDPI -/

section CrossChannelSDPI

/-- Output distribution family $\{P_{Y|X} \circ P_X : P_X \in \mathcal{P}\}$ of `W` on `Pset`. -/
@[nolint defsWithUnderscore]
noncomputable def channelOutputSet {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    Set (PMF Y) := channelOutputPMF W '' Pset

/-- Definitional unfolding of `channelOutputSet`. -/
theorem channelOutputSet_def {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    channelOutputSet W Pset = channelOutputPMF W '' Pset := by rfl

/-- Membership characterization for `channelOutputSet`. -/
@[simp, grind =]
theorem mem_channelOutputSet_iff {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) (R : PMF Y) :
    R ∈ channelOutputSet W Pset ↔ ∃ P ∈ Pset, channelOutputPMF W P = R := by rfl

/-- Set of cross-channel output likelihood ratios $Q_Y(y) / P_Y(y)$ with `0 < P_Y(y)`. -/
@[nolint defsWithUnderscore]
def crossChannelRatioSet {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) : Set ℝ :=
  {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ y : Y,
    0 < (channelOutputPMF W P y).toReal ∧
      r = (channelOutputPMF W Q y).toReal / (channelOutputPMF W P y).toReal}

/-- Definitional unfolding of `crossChannelRatioSet`. -/
theorem crossChannelRatioSet_def {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    crossChannelRatioSet W Pset = {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ y : Y,
      0 < (channelOutputPMF W P y).toReal ∧
        r = (channelOutputPMF W Q y).toReal / (channelOutputPMF W P y).toReal} := by rfl

/-- Membership characterization for `crossChannelRatioSet`. -/
@[simp, grind =]
theorem mem_crossChannelRatioSet_iff {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) (r : ℝ) :
    r ∈ crossChannelRatioSet W Pset ↔ ∃ P ∈ Pset, ∃ Q ∈ Pset, ∃ y : Y,
      0 < (channelOutputPMF W P y).toReal ∧
        r = (channelOutputPMF W Q y).toReal / (channelOutputPMF W P y).toReal := by rfl

private lemma crossChannelRatioSet_empty {X Y : Type*} (W : X → PMF Y) :
    crossChannelRatioSet W (∅ : Set (PMF X)) = ∅ := by ext; simp

/-- Cross-channel maximum output likelihood ratio $\Gamma_{\max}(Y)$ across `Pset`. -/
@[nolint defsWithUnderscore]
noncomputable def crossChannelGammaMax {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) : ℝ :=
  sSup (crossChannelRatioSet W Pset)

/-- Definitional unfolding of `crossChannelGammaMax`. -/
theorem crossChannelGammaMax_def {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    crossChannelGammaMax W Pset = sSup (crossChannelRatioSet W Pset) := by rfl

/-- Normalization of `crossChannelGammaMax` on the empty input family. -/
@[simp, grind =]
theorem crossChannelGammaMax_empty {X Y : Type*} (W : X → PMF Y) :
    crossChannelGammaMax W (∅ : Set (PMF X)) = 0 := by
  rw [crossChannelGammaMax_def, crossChannelRatioSet_empty, Real.sSup_empty]

/-- Cross-channel minimum output likelihood ratio $\Gamma_{\min}(Y)$ across `Pset`. -/
@[nolint defsWithUnderscore]
noncomputable def crossChannelGammaMin {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) : ℝ :=
  sInf (crossChannelRatioSet W Pset)

/-- Definitional unfolding of `crossChannelGammaMin`. -/
theorem crossChannelGammaMin_def {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    crossChannelGammaMin W Pset = sInf (crossChannelRatioSet W Pset) := by rfl

/-- Normalization of `crossChannelGammaMin` on the empty input family. -/
@[simp, grind =]
theorem crossChannelGammaMin_empty {X Y : Type*} (W : X → PMF Y) :
    crossChannelGammaMin W (∅ : Set (PMF X)) = 0 := by
  rw [crossChannelGammaMin_def, crossChannelRatioSet_empty, Real.sInf_empty]

private lemma bddBelow_crossChannelRatioSet {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    BddBelow (crossChannelRatioSet W Pset) := ⟨0, fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
  hr ▸ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩

private lemma one_mem_crossChannelRatioSet {X Y : Type*} (W : X → PMF Y) {Pset : Set (PMF X)}
    (hPset : Pset.Nonempty) : (1 : ℝ) ∈ crossChannelRatioSet W Pset := by
  obtain ⟨P, hP⟩ := hPset; obtain ⟨y₀, hy₀⟩ := (channelOutputPMF W P).support_nonempty
  have hpos := ENNReal.toReal_pos (((channelOutputPMF W P).mem_support_iff y₀).mp hy₀)
    ((channelOutputPMF W P).apply_ne_top y₀)
  exact ⟨P, hP, P, hP, y₀, hpos, (div_self hpos.ne').symm⟩

/-- Nonnegativity `0 ≤ crossChannelGammaMin W Pset` for any channel `W` and input set `Pset`. -/
theorem crossChannelGammaMin_nonneg {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X)) :
    0 ≤ crossChannelGammaMin W Pset := by
  rw [crossChannelGammaMin_def]
  rcases (crossChannelRatioSet W Pset).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
      hr ▸ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For any nonempty input family `Pset`, `crossChannelGammaMin W Pset ≤ 1`. -/
theorem crossChannelGammaMin_le_one {X Y : Type*} (W : X → PMF Y) {Pset : Set (PMF X)}
    (hPset : Pset.Nonempty) : crossChannelGammaMin W Pset ≤ 1 :=
  csInf_le (bddBelow_crossChannelRatioSet W Pset) (one_mem_crossChannelRatioSet W hPset)

/-- For nonempty `Pset` with bounded-above `crossChannelRatioSet`, `1 ≤ crossChannelGammaMax`. -/
theorem one_le_crossChannelGammaMax {X Y : Type*} (W : X → PMF Y) {Pset : Set (PMF X)}
    (hPset : Pset.Nonempty) (hbdd : BddAbove (crossChannelRatioSet W Pset)) :
    1 ≤ crossChannelGammaMax W Pset :=
  le_csSup hbdd (one_mem_crossChannelRatioSet W hPset)

/-- Reciprocal symmetry of positive cross-channel likelihood ratios. -/
theorem inv_mem_crossChannelRatioSet_iff {X Y : Type*} (W : X → PMF Y) (Pset : Set (PMF X))
    {r : ℝ} (hr : 0 < r) :
    r⁻¹ ∈ crossChannelRatioSet W Pset ↔ r ∈ crossChannelRatioSet W Pset := by
  have hrec : ∀ {s : ℝ}, 0 < s → s ∈ crossChannelRatioSet W Pset →
      s⁻¹ ∈ crossChannelRatioSet W Pset := fun hs ⟨P, hP, Q, hQ, y, _, hr'⟩ ↦ by
    subst hr'
    have hQy : 0 < (channelOutputPMF W Q y).toReal := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg, zero_div] at hs
      exact lt_irrefl 0 hs
    exact ⟨Q, hQ, P, hP, y, hQy, inv_div _ _⟩
  exact ⟨fun h ↦ inv_inv r ▸ hrec (inv_pos.mpr hr) h, hrec hr⟩

private lemma crossChannelRatioSet_eq_probRatioSet {X Y : Type*} (W : X → PMF Y)
    {Pset : Set (PMF X)} (hpos : ∀ P ∈ Pset, ∀ y : Y, 0 < (channelOutputPMF W P y).toReal) :
    crossChannelRatioSet W Pset = probRatioSet (channelOutputSet W Pset) := by
  ext r; simp only [mem_crossChannelRatioSet_iff, mem_probRatioSet_iff, mem_channelOutputSet_iff]
  exact ⟨fun ⟨P, hP, Q, hQ, y, _, hr⟩ ↦
      ⟨channelOutputPMF W Q, ⟨Q, hQ, rfl⟩, channelOutputPMF W P, ⟨P, hP, rfl⟩, y, hr⟩,
    fun ⟨_, ⟨Q, hQ, rfl⟩, _, ⟨P, hP, rfl⟩, y, hr⟩ ↦ ⟨P, hP, Q, hQ, y, hpos P hP y, hr⟩⟩

/-- Agreement `crossChannelGammaMax W Pset = probRatioMax (channelOutputSet W Pset)` under
strict output positivity. -/
theorem crossChannelGammaMax_eq_probRatioMax {X Y : Type*} (W : X → PMF Y) {Pset : Set (PMF X)}
    (hpos : ∀ P ∈ Pset, ∀ y : Y, 0 < (channelOutputPMF W P y).toReal) :
    crossChannelGammaMax W Pset = probRatioMax (channelOutputSet W Pset) := by
  rw [crossChannelGammaMax_def, probRatioMax_def, crossChannelRatioSet_eq_probRatioSet W hpos]

/-- Agreement `crossChannelGammaMin W Pset = probRatioMin (channelOutputSet W Pset)` under
strict output positivity. -/
theorem crossChannelGammaMin_eq_probRatioMin {X Y : Type*} (W : X → PMF Y) {Pset : Set (PMF X)}
    (hpos : ∀ P ∈ Pset, ∀ y : Y, 0 < (channelOutputPMF W P y).toReal) :
    crossChannelGammaMin W Pset = probRatioMin (channelOutputSet W Pset) := by
  rw [crossChannelGammaMin_def, probRatioMin_def, crossChannelRatioSet_eq_probRatioSet W hpos]

/-- Strict output positivity from strictly positive finite-alphabet input `P` and reachable `y`. -/
theorem channelOutputPMF_pos_of_input_pos {X Y : Type*} [Finite X] {W : X → PMF Y} {P : PMF X}
    (hP : ∀ x : X, 0 < (P x).toReal) {y : Y} (hW : ∃ x : X, 0 < W x y) :
    0 < (channelOutputPMF W P y).toReal := by
  cases nonempty_fintype X
  obtain ⟨x₀, hx₀⟩ := hW; rw [channelOutputPMF_apply]
  exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hx₀.ne' ((W x₀).apply_ne_top y)) (hP x₀))
    (Finset.single_le_sum (f := fun x : X ↦ (W x y).toReal * (P x).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₀))

private lemma crossChannel_ratio_bounds_of_zero_imp {X Y : Type*} {W : X → PMF Y}
    {Pset : Set (PMF X)} (hbdd : BddAbove (crossChannelRatioSet W Pset)) {P Q : PMF X}
    (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hsupp : ∀ y : Y, (channelOutputPMF W Q y).toReal = 0 → (channelOutputPMF W P y).toReal = 0) :
    (∀ y : Y, crossChannelGammaMin W Pset * (channelOutputPMF W Q y).toReal ≤
      (channelOutputPMF W P y).toReal) ∧
    (∀ y : Y, (channelOutputPMF W P y).toReal ≤
      crossChannelGammaMax W Pset * (channelOutputPMF W Q y).toReal) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩ <;>
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF W Q y)) with h0 | hQy
  · rw [← h0, mul_zero]; exact ENNReal.toReal_nonneg
  · exact (le_div_iff₀ hQy).mp
      (csInf_le (bddBelow_crossChannelRatioSet W Pset) ⟨Q, hQ, P, hP, y, hQy, rfl⟩)
  · rw [← h0, mul_zero, hsupp y h0.symm]
  · exact (div_le_iff₀ hQy).mp (le_csSup hbdd ⟨Q, hQ, P, hP, y, hQy, rfl⟩)

section CrossChannelBounds
variable {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma crossChannel_fAlpha_sdpi_of_zero_imp {W : X → PMF Y} {Pset : Set (PMF X)}
    (hbdd : BddAbove (crossChannelRatioSet W Pset)) {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hsupp : ∀ y : Y, (channelOutputPMF W Q y).toReal = 0 → (channelOutputPMF W P y).toReal = 0)
    {α : ℝ} (hα : 1 < α) :
    fAlphaDiv α (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure ≠ ⊤ ∧
    (fAlphaDiv α (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure).toReal ≤
      tvContractionCoeff (channelKernel W) (PMF.toMeasure '' Pset) *
        reversePinskerConst α (crossChannelGammaMax W Pset) (crossChannelGammaMin W Pset) *
        fAlphaPinskerInv α (fAlphaDiv α P.toMeasure Q.toMeasure) := by
  obtain ⟨hv_le, hu_le⟩ := crossChannel_ratio_bounds_of_zero_imp hbdd hP hQ hsupp
  have hv0 := crossChannelGammaMin_nonneg W Pset; have hv1 := crossChannelGammaMin_le_one W ⟨P, hP⟩
  have hu1 := one_le_crossChannelGammaMax W ⟨P, hP⟩ hbdd
  have hfin := fAlphaDiv_ne_top_of_le_mul hα (channelOutputPMF W P) (channelOutputPMF W Q) hu_le
  have hstep1 := fAlphaDiv_toReal_le_tv_mul_reversePinsker hα
    (channelOutputPMF W P) (channelOutputPMF W Q) hv0 hv1 hu1 hv_le hu_le
  have hstep2 : tvDist (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure / 2 ≤
      tvContractionCoeff (channelKernel W) (PMF.toMeasure '' Pset) *
        (tvDist P.toMeasure Q.toMeasure / 2) := by
    rw [← paperTV_def, ← paperTV_def,
      ← channelKernel_comp_toMeasure, ← channelKernel_comp_toMeasure]
    exact paperTV_comp_le_tvContractionCoeff_mul (channelKernel W)
      (by rintro _ ⟨R, _, rfl⟩; infer_instance) ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
  have hR_nn := reversePinskerConst_nonneg hα hv0 (hv1.trans hu1)
  refine ⟨hfin, hstep1.trans ((mul_le_mul_of_nonneg_right hstep2 hR_nn).trans ?_)⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (tvDist_div_two_le_fAlphaPinskerInv hα P.toMeasure Q.toMeasure)
    (mul_nonneg (tvContractionCoeff_nonneg _ _) hR_nn)

/-- Real-valued **cross-channel strong data processing inequality for $f_\alpha$-divergence**. -/
theorem crossChannel_fAlpha_sdpi_toReal {W : X → PMF Y} {Pset : Set (PMF X)}
    (hbdd : BddAbove (crossChannelRatioSet W Pset))
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hsupp : ∀ y : Y, (channelOutputPMF W Q y).toReal = 0 → (channelOutputPMF W P y).toReal = 0)
    {α : ℝ} (hα : 1 < α) :
    (fAlphaDiv α (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure).toReal ≤
      tvContractionCoeff (channelKernel W) (PMF.toMeasure '' Pset) *
        reversePinskerConst α (crossChannelGammaMax W Pset) (crossChannelGammaMin W Pset) *
        fAlphaPinskerInv α (fAlphaDiv α P.toMeasure Q.toMeasure) :=
  (crossChannel_fAlpha_sdpi_of_zero_imp hbdd hP hQ hsupp hα).2

/-- Extended-nonnegative **cross-channel strong data processing inequality for
$f_\alpha$-divergence**. -/
theorem crossChannel_fAlpha_sdpi {W : X → PMF Y} {Pset : Set (PMF X)}
    (hbdd : BddAbove (crossChannelRatioSet W Pset))
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    (hsupp : ∀ y : Y, (channelOutputPMF W Q y).toReal = 0 → (channelOutputPMF W P y).toReal = 0)
    {α : ℝ} (hα : 1 < α) :
    fAlphaDiv α (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure ≤
      ENNReal.ofReal (tvContractionCoeff (channelKernel W) (PMF.toMeasure '' Pset) *
        reversePinskerConst α (crossChannelGammaMax W Pset) (crossChannelGammaMin W Pset) *
        fAlphaPinskerInv α (fAlphaDiv α P.toMeasure Q.toMeasure)) := by
  obtain ⟨hfin, hle⟩ := crossChannel_fAlpha_sdpi_of_zero_imp hbdd hP hQ hsupp hα
  exact (ENNReal.ofReal_toReal hfin) ▸ ENNReal.ofReal_le_ofReal hle

/-- Cross-channel $f_\alpha$-divergence SDPI when all input distributions in `Pset` are strictly
positive on finite `X`. -/
theorem crossChannel_fAlpha_sdpi_of_input_pos [Finite X] {W : X → PMF Y} {Pset : Set (PMF X)}
    (hbdd : BddAbove (crossChannelRatioSet W Pset)) (hin : ∀ P ∈ Pset, ∀ x : X, 0 < (P x).toReal)
    {P Q : PMF X} (hP : P ∈ Pset) (hQ : Q ∈ Pset) {α : ℝ} (hα : 1 < α) :
    fAlphaDiv α (channelOutputPMF W P).toMeasure (channelOutputPMF W Q).toMeasure ≤
      ENNReal.ofReal (tvContractionCoeff (channelKernel W) (PMF.toMeasure '' Pset) *
        reversePinskerConst α (crossChannelGammaMax W Pset) (crossChannelGammaMin W Pset) *
        fAlphaPinskerInv α (fAlphaDiv α P.toMeasure Q.toMeasure)) := by
  cases nonempty_fintype X
  have hsupp : ∀ y : Y, (channelOutputPMF W Q y).toReal = 0 →
      (channelOutputPMF W P y).toReal = 0 := fun y hQy0 ↦ by
    rw [channelOutputPMF_apply] at hQy0 ⊢
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hQy0
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [(mul_eq_zero.mp (hall0 x hx)).resolve_right (hin Q hQ x).ne', zero_mul]
  obtain ⟨hfin, hle⟩ := crossChannel_fAlpha_sdpi_of_zero_imp hbdd hP hQ hsupp hα
  exact (ENNReal.ofReal_toReal hfin) ▸ ENNReal.ofReal_le_ofReal hle

end CrossChannelBounds
end CrossChannelSDPI

/-! ### RLDP post-processing amplification -/

section RLDPAmplification

/-- Family of input distributions $\{P_{X|W=w} : w \in \mathcal{W}\}$ induced by `M : U → PMF X`. -/
@[nolint defsWithUnderscore]
def mechInputSet {U X : Type*} (M : U → PMF X) : Set (PMF X) := Set.range M

/-- Definitional unfolding of `mechInputSet`. -/
theorem mechInputSet_def {U X : Type*} (M : U → PMF X) : mechInputSet M = Set.range M := by rfl

/-- Membership characterization for `mechInputSet`. -/
@[simp, grind =]
theorem mem_mechInputSet_iff {U X : Type*} (M : U → PMF X) (P : PMF X) :
    P ∈ mechInputSet M ↔ ∃ w : U, M w = P := by rfl

/-- Maximum pairwise $f_\alpha$-divergence
$\varepsilon_f = \sup_{w, w'} D_{f_\alpha}(M(w) \Vert M(w'))$. -/
@[nolint defsWithUnderscore]
noncomputable def mechMaxFAlpha {U X : Type*} [MeasurableSpace X] (α : ℝ) (M : U → PMF X) :
    ℝ≥0∞ := ⨆ w : U, ⨆ w' : U, fAlphaDiv α (M w).toMeasure (M w').toMeasure

/-- Definitional unfolding of `mechMaxFAlpha`. -/
theorem mechMaxFAlpha_def {U X : Type*} [MeasurableSpace X] (α : ℝ) (M : U → PMF X) :
    mechMaxFAlpha α M = ⨆ w : U, ⨆ w' : U, fAlphaDiv α (M w).toMeasure (M w').toMeasure := by rfl

/-- Every pairwise row $f_\alpha$-divergence of `M` is bounded by `mechMaxFAlpha α M`. -/
theorem fAlphaDiv_le_mechMaxFAlpha {U X : Type*} [MeasurableSpace X] (α : ℝ) (M : U → PMF X)
    (w w' : U) : fAlphaDiv α (M w).toMeasure (M w').toMeasure ≤ mechMaxFAlpha α M := by
  rw [mechMaxFAlpha_def]
  exact le_iSup_of_le w (le_iSup (fun u ↦ fAlphaDiv α (M w).toMeasure (M u).toMeasure) w')

/-- Upper-bound characterization of `mechMaxFAlpha α M`. -/
@[simp, grind =]
theorem mechMaxFAlpha_le_iff {U X : Type*} [MeasurableSpace X] (α : ℝ) (M : U → PMF X) (c : ℝ≥0∞) :
    mechMaxFAlpha α M ≤ c ↔ ∀ w w' : U, fAlphaDiv α (M w).toMeasure (M w').toMeasure ≤ c := by
  rw [mechMaxFAlpha_def]; simp only [iSup_le_iff]

/-- RLDP post-processing amplification upper-bound function
$\varphi(\varepsilon_f, \alpha) = (\alpha - 1)^{-1} \log(\eta R g_\alpha^{-1}(\varepsilon_f)+1)$. -/
@[nolint defsWithUnderscore]
noncomputable def rldpAmpBound (η R εf α : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (η * R * fAlphaPinskerInvReal α εf + 1)

/-- Definitional unfolding of `rldpAmpBound`. -/
theorem rldpAmpBound_def (η R εf α : ℝ) :
    rldpAmpBound η R εf α = (α - 1)⁻¹ * Real.log (η * R * fAlphaPinskerInvReal α εf + 1) := by rfl

/-- Vanishing of `rldpAmpBound` at zero input $f_\alpha$-divergence `εf = 0`. -/
@[simp, grind =]
theorem rldpAmpBound_zero_eps (η R α : ℝ) : rldpAmpBound η R 0 α = 0 := by
  rw [rldpAmpBound_def, fAlphaPinskerInvReal_zero, mul_zero, zero_add, Real.log_one, mul_zero]

private lemma bddAbove_crossChannelRatioSet_mechInputSet {U X Y : Type*} [Finite U] [Finite Y]
    (W : X → PMF Y) (M : U → PMF X) : BddAbove (crossChannelRatioSet W (mechInputSet M)) := by
  refine (Set.finite_range fun z : U × U × Y ↦ (channelOutputPMF W (M z.1) z.2.2).toReal /
      (channelOutputPMF W (M z.2.1) z.2.2).toReal).bddAbove.mono fun r hr ↦ ?_
  obtain ⟨_, ⟨w', rfl⟩, _, ⟨w, rfl⟩, y, _, rfl⟩ := hr; exact ⟨(w, w', y), rfl⟩

private lemma crossChannelRatioSet_mechInputSet_eq_coe_image {U X Y : Type*} [Fintype U]
    [Fintype Y] {W : X → PMF Y} {M : U → PMF X}
    (hpos : ∀ w : U, ∀ y : Y, 0 < (channelOutputPMF W (M w) y).toReal) :
    crossChannelRatioSet W (mechInputSet M) =
      (((Finset.univ : Finset (U × U × Y)).image fun z ↦
        (channelOutputPMF W (M z.1) z.2.2).toReal /
          (channelOutputPMF W (M z.2.1) z.2.2).toReal) : Set ℝ) := by
  ext r; simp only [mem_crossChannelRatioSet_iff, mem_mechInputSet_iff, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Set.mem_range]
  exact ⟨fun ⟨_, ⟨w', rfl⟩, _, ⟨w, rfl⟩, y, _, hr⟩ ↦ ⟨(w, w', y), hr.symm⟩,
    fun ⟨⟨w, w', y⟩, hr⟩ ↦ ⟨M w', ⟨w', rfl⟩, M w, ⟨w, rfl⟩, y, hpos w' y, hr.symm⟩⟩

/-- Finite row-ratio reduction of `crossChannelGammaMax W (mechInputSet M)` under strict output
positivity. -/
theorem crossChannelGammaMax_mechInputSet_eq_max {U X Y : Type*} [Fintype U] [Nonempty U]
    [Fintype Y] [Nonempty Y] {W : X → PMF Y} {M : U → PMF X}
    (hpos : ∀ w : U, ∀ y : Y, 0 < (channelOutputPMF W (M w) y).toReal) :
    crossChannelGammaMax W (mechInputSet M) =
      ((Finset.univ : Finset (U × U × Y)).image fun z ↦
        (channelOutputPMF W (M z.1) z.2.2).toReal /
          (channelOutputPMF W (M z.2.1) z.2.2).toReal).max' (Finset.univ_nonempty.image _) := by
  let S := (Finset.univ : Finset (U × U × Y)).image fun z ↦
    (channelOutputPMF W (M z.1) z.2.2).toReal / (channelOutputPMF W (M z.2.1) z.2.2).toReal
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  rw [crossChannelGammaMax_def, crossChannelRatioSet_mechInputSet_eq_coe_image hpos]
  exact le_antisymm (csSup_le (Finset.coe_nonempty.mpr hS) fun r hr ↦ Finset.le_max' S r hr)
    (le_csSup ⟨S.max' hS, fun r hr ↦ Finset.le_max' S r hr⟩ (S.max'_mem hS))

/-- Finite row-ratio reduction of `crossChannelGammaMin W (mechInputSet M)` under strict output
positivity. -/
theorem crossChannelGammaMin_mechInputSet_eq_min {U X Y : Type*} [Fintype U] [Nonempty U]
    [Fintype Y] [Nonempty Y] {W : X → PMF Y} {M : U → PMF X}
    (hpos : ∀ w : U, ∀ y : Y, 0 < (channelOutputPMF W (M w) y).toReal) :
    crossChannelGammaMin W (mechInputSet M) =
      ((Finset.univ : Finset (U × U × Y)).image fun z ↦
        (channelOutputPMF W (M z.1) z.2.2).toReal /
          (channelOutputPMF W (M z.2.1) z.2.2).toReal).min' (Finset.univ_nonempty.image _) := by
  let S := (Finset.univ : Finset (U × U × Y)).image fun z ↦
    (channelOutputPMF W (M z.1) z.2.2).toReal / (channelOutputPMF W (M z.2.1) z.2.2).toReal
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  rw [crossChannelGammaMin_def, crossChannelRatioSet_mechInputSet_eq_coe_image hpos]
  exact le_antisymm (csInf_le ⟨S.min' hS, fun r hr ↦ Finset.min'_le S r hr⟩ (S.min'_mem hS))
    (le_csInf (Finset.coe_nonempty.mpr hS) fun r hr ↦ Finset.min'_le S r hr)

/-- If `M : U → PMF X` satisfies `(ENNReal.ofReal ε, ENNReal.ofReal α)`-RLDP (`1 < α`, `0 ≤ ε`),
then `mechMaxFAlpha α M ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε) - 1)`. -/
theorem mechMaxFAlpha_le_of_isRLDP {U X : Type*} [MeasurableSpace X] {α ε : ℝ} (hα : 1 < α)
    (hε : 0 ≤ ε) {M : U → PMF X} (hM : IsRLDP (ENNReal.ofReal α) M (ENNReal.ofReal ε)) :
    mechMaxFAlpha α M ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε) - 1) := by
  rw [mechMaxFAlpha_le_iff]; intro w w'
  have hle := (isRLDP_iff _ _ _).mp hM w w'
  have hren_fin : renyiDiv (ENNReal.ofReal α) (M w).toMeasure (M w').toMeasure ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hf_fin : fAlphaDiv α (M w).toMeasure (M w').toMeasure ≠ ⊤ := fun htop ↦ by
    have hsum := fAlphaDiv_add_one_eq_hellingerIntegral hα (M w).toMeasure (M w').toMeasure
    have h0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
    have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα.ne' (by simpa [(zero_lt_one.trans hα).le] using congrArg ENNReal.toReal h)
    have hexp := exp_mul_renyiDiv (μ := (M w).toMeasure) (ν := (M w').toMeasure)
      h0 h1 ENNReal.ofReal_ne_top
    rw [htop, top_add] at hsum
    rw [ENNReal.toReal_ofReal (zero_lt_one.trans hα).le, ← ENNReal.ofReal_toReal hren_fin,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
      EReal.exp_coe, ← hsum] at hexp
    exact ENNReal.ofReal_ne_top hexp
  rw [← ENNReal.ofReal_toReal hf_fin,
    fAlphaDiv_eq_exp_sub_one_of_one_lt hα (M w).toMeasure (M w').toMeasure hren_fin]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hε hle) (sub_pos.mpr hα).le)) 1)

/-- Exact identity `mechMaxFAlpha α M = ENNReal.ofReal (Real.exp ((α - 1) * ε) - 1)` when
`rldpCost (ENNReal.ofReal α) M = ENNReal.ofReal ε` (`1 < α`, `0 ≤ ε`). -/
theorem mechMaxFAlpha_eq_of_rldpCost_eq {U X : Type*} [MeasurableSpace X] {α ε : ℝ} (hα : 1 < α)
    (hε : 0 ≤ ε) {M : U → PMF X} (hcost : rldpCost (ENNReal.ofReal α) M = ENNReal.ofReal ε) :
    mechMaxFAlpha α M = ENNReal.ofReal (Real.exp ((α - 1) * ε) - 1) := by
  have hle := mechMaxFAlpha_le_of_isRLDP hα hε ((isRLDP_iff_rldpCost_le _ M _).mpr hcost.le)
  refine le_antisymm hle ?_
  have hfin := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hcost_le : rldpCost (ENNReal.ofReal α) M ≤
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log ((mechMaxFAlpha α M).toReal + 1)) := by
    rw [rldpCost_le_iff]; intro w w'; have hww' := fAlphaDiv_le_mechMaxFAlpha α M w w'
    rw [renyiDiv_ofReal_eq_of_one_lt hα _ _ (hww'.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (add_le_add_left (ENNReal.toReal_mono hfin hww') 1))
      (inv_nonneg.mpr (sub_pos.mpr hα).le))
  rw [hcost] at hcost_le
  have hrhs_nn : 0 ≤ (α - 1)⁻¹ * Real.log ((mechMaxFAlpha α M).toReal + 1) :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le)
      (Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := mechMaxFAlpha α M)]))
  have hmul : (α - 1) * ε ≤ Real.log ((mechMaxFAlpha α M).toReal + 1) := by
    have h := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hcost_le)
      (sub_pos.mpr hα).le
    rwa [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hα).ne', one_mul] at h
  have hexp : Real.exp ((α - 1) * ε) ≤ (mechMaxFAlpha α M).toReal + 1 :=
    (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log
      (by linarith [ENNReal.toReal_nonneg (a := mechMaxFAlpha α M)]))
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_toReal hfin)

private lemma output_zero_imp_of_isRLDP {U X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {W : X → PMF Y} {M : U → PMF X} {α ε : ℝ} (hα : 1 < α)
    (hM : IsRLDP (ENNReal.ofReal α) M (ENNReal.ofReal ε)) (w w' : U) (y : Y)
    (h0 : (channelOutputPMF W (M w') y).toReal = 0) :
    (channelOutputPMF W (M w) y).toReal = 0 := by
  have hkl : klDiv (M w).toMeasure (M w').toMeasure < ⊤ := by
    rw [← renyiDiv_one]
    have h1a : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα.le
    exact ((renyiDiv_mono h1a).trans ((isRLDP_iff _ M _).mp hM w w')).trans_lt
      ENNReal.ofReal_lt_top
  have hac : (M w).toMeasure ≪ (M w').toMeasure := by
    by_contra hnot; rw [klDiv_of_not_ac hnot] at hkl; exact lt_irrefl ⊤ hkl
  have hout0 : channelOutputPMF W (M w') y = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right
      ((channelOutputPMF W (M w')).apply_ne_top y)
  rw [channelOutputPMF_apply_tsum, tsum_eq_zero_iff] at hout0
  have htsum0 : channelOutputPMF W (M w) y = 0 := by
    rw [channelOutputPMF_apply_tsum, tsum_eq_zero_iff]
    intro x
    rcases mul_eq_zero.mp (hout0 x) with hw'x | hWxy
    · have hwx : M w x = 0 := by
        have h := hac (by rwa [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)])
        rwa [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)] at h
      rw [hwx, zero_mul]
    · rw [hWxy, mul_zero]
  rw [htsum0, ENNReal.toReal_zero]

section PostProcess
variable {U X Y : Type*} [Finite U] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Pairwise $f_\alpha$-divergence post-processing bound for `W ∘ M` with both row-restricted and
full-simplex TV contraction coefficients. -/
theorem fAlphaDiv_postProcess_le {W : X → PMF Y} {M : U → PMF X} {w w' : U}
    (hsupp : ∀ y : Y, (channelOutputPMF W (M w') y).toReal = 0 →
      (channelOutputPMF W (M w) y).toReal = 0)
    {α : ℝ} (hα : 1 < α) :
    fAlphaDiv α (channelOutputPMF W (M w)).toMeasure (channelOutputPMF W (M w')).toMeasure ≤
      ENNReal.ofReal (tvContractionCoeff (channelKernel W) (PMF.toMeasure '' mechInputSet M) *
        reversePinskerConst α (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M)) *
        fAlphaPinskerInv α (fAlphaDiv α (M w).toMeasure (M w').toMeasure)) ∧
    fAlphaDiv α (channelOutputPMF W (M w)).toMeasure (channelOutputPMF W (M w')).toMeasure ≤
      ENNReal.ofReal (tvContractionCoeff (channelKernel W) (simplexMeasures X) *
        reversePinskerConst α (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M)) *
        fAlphaPinskerInv α (fAlphaDiv α (M w).toMeasure (M w').toMeasure)) := by
  have hbdd := bddAbove_crossChannelRatioSet_mechInputSet W M
  have h1 := crossChannel_fAlpha_sdpi hbdd ⟨w, rfl⟩ ⟨w', rfl⟩ hsupp hα
  refine ⟨h1, h1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hmono := tvContractionCoeff_mono (channelKernel W) (Pset₁ := PMF.toMeasure '' mechInputSet M)
    (by rintro _ ⟨P, _, rfl⟩; exact (mem_simplexMeasures_iff _).mpr inferInstance)
    (fun _ h ↦ (mem_simplexMeasures_iff _).mp h)
  have hR_nn := reversePinskerConst_nonneg hα (crossChannelGammaMin_nonneg W (mechInputSet M))
    ((crossChannelGammaMin_le_one W (Pset := mechInputSet M) ⟨M w, w, rfl⟩).trans
      (one_le_crossChannelGammaMax W (Pset := mechInputSet M) ⟨M w, w, rfl⟩ hbdd))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hR_nn)
    (fAlphaPinskerInv_nonneg hα _)

private lemma rldpCost_postProcess_le_of_mechMaxFAlpha_le {W : X → PMF Y} {M : U → PMF X}
    (hsupp : ∀ w w' : U, ∀ y : Y, (channelOutputPMF W (M w') y).toReal = 0 →
      (channelOutputPMF W (M w) y).toReal = 0)
    {α εf η : ℝ} (hα : 1 < α) (hεf0 : 0 ≤ εf) (hεf : mechMaxFAlpha α M ≤ ENNReal.ofReal εf)
    (hη : tvContractionCoeff (channelKernel W) (PMF.toMeasure '' mechInputSet M) ≤ η) :
    rldpCost (ENNReal.ofReal α) (fun w ↦ channelOutputPMF W (M w)) ≤
      ENNReal.ofReal (rldpAmpBound η (reversePinskerConst α
        (crossChannelGammaMax W (mechInputSet M))
        (crossChannelGammaMin W (mechInputSet M))) εf α) := by
  have hbdd := bddAbove_crossChannelRatioSet_mechInputSet W M
  rw [rldpCost_le_iff]; intro w w'
  let PY := channelOutputPMF W (M w); let QY := channelOutputPMF W (M w')
  obtain ⟨hv_le, hu_le⟩ := crossChannel_ratio_bounds_of_zero_imp hbdd
    (⟨w, rfl⟩ : M w ∈ mechInputSet M) ⟨w', rfl⟩ (hsupp w w')
  have hv0 := crossChannelGammaMin_nonneg W (mechInputSet M)
  have hv1 := crossChannelGammaMin_le_one W (Pset := mechInputSet M) ⟨M w, w, rfl⟩
  have hu1 := one_le_crossChannelGammaMax W (Pset := mechInputSet M) ⟨M w, w, rfl⟩ hbdd
  have hfin := fAlphaDiv_ne_top_of_le_mul hα PY QY hu_le
  have hstep1 := fAlphaDiv_toReal_le_tv_mul_reversePinsker hα PY QY hv0 hv1 hu1 hv_le hu_le
  have hstep2 : tvDist PY.toMeasure QY.toMeasure / 2 ≤
      η * (tvDist (M w).toMeasure (M w').toMeasure / 2) := by
    rw [← paperTV_def, ← paperTV_def,
      ← channelKernel_comp_toMeasure, ← channelKernel_comp_toMeasure]
    exact (paperTV_comp_le_tvContractionCoeff_mul (channelKernel W)
      (Pset := PMF.toMeasure '' mechInputSet M)
      (by rintro _ ⟨R, _, rfl⟩; infer_instance)
      (Set.mem_image_of_mem PMF.toMeasure ⟨w, rfl⟩)
      (Set.mem_image_of_mem PMF.toMeasure ⟨w', rfl⟩)).trans
      (mul_le_mul_of_nonneg_right hη (paperTV_nonneg _ _))
  have hstep3 : tvDist (M w).toMeasure (M w').toMeasure / 2 ≤ fAlphaPinskerInvReal α εf := by
    have hinv := tvDist_div_two_le_fAlphaPinskerInv_of_le hα
      ((fAlphaDiv_le_mechMaxFAlpha α M w w').trans hεf)
    rwa [fAlphaPinskerInv_of_ne_top α ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hεf0] at hinv
  have hR_nn := reversePinskerConst_nonneg hα hv0 (hv1.trans hu1)
  have hf_le : (fAlphaDiv α PY.toMeasure QY.toMeasure).toReal ≤
      η * reversePinskerConst α (crossChannelGammaMax W (mechInputSet M))
        (crossChannelGammaMin W (mechInputSet M)) * fAlphaPinskerInvReal α εf := by
    refine hstep1.trans ((mul_le_mul_of_nonneg_right hstep2 hR_nn).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hstep3
      (mul_nonneg ((tvContractionCoeff_nonneg _ _).trans hη) hR_nn)
  rw [renyiDiv_ofReal_eq_of_one_lt hα PY.toMeasure QY.toMeasure hfin, rldpAmpBound_def]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add_left hf_le 1))
    (inv_nonneg.mpr (sub_pos.mpr hα).le))

/-- **RLDP post-processing privacy amplification bound** (row-restricted TV contraction). -/
theorem rldpCost_postProcess_le_rldpAmpBound {W : X → PMF Y} {M : U → PMF X} {α ε : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε) (hM : IsRLDP (ENNReal.ofReal α) M (ENNReal.ofReal ε)) :
    rldpCost (ENNReal.ofReal α) (fun w ↦ channelOutputPMF W (M w)) ≤
      ENNReal.ofReal (rldpAmpBound
        (tvContractionCoeff (channelKernel W) (PMF.toMeasure '' mechInputSet M))
        (reversePinskerConst α (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M))) (mechMaxFAlpha α M).toReal α) := by
  have hfin := ((mechMaxFAlpha_le_of_isRLDP hα hε hM).trans_lt ENNReal.ofReal_lt_top).ne
  exact rldpCost_postProcess_le_of_mechMaxFAlpha_le (output_zero_imp_of_isRLDP hα hM) hα
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin]) le_rfl

/-- **RLDP post-processing privacy amplification bound** with full-simplex TV contraction. -/
theorem rldpCost_postProcess_le_rldpAmpBound_simplex {W : X → PMF Y} {M : U → PMF X} {α ε : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε) (hM : IsRLDP (ENNReal.ofReal α) M (ENNReal.ofReal ε)) :
    rldpCost (ENNReal.ofReal α) (fun w ↦ channelOutputPMF W (M w)) ≤
      ENNReal.ofReal (rldpAmpBound (tvContractionCoeff (channelKernel W) (simplexMeasures X))
        (reversePinskerConst α (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M))) (mechMaxFAlpha α M).toReal α) := by
  have hfin := ((mechMaxFAlpha_le_of_isRLDP hα hε hM).trans_lt ENNReal.ofReal_lt_top).ne
  exact rldpCost_postProcess_le_of_mechMaxFAlpha_le (output_zero_imp_of_isRLDP hα hM) hα
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin])
    (tvContractionCoeff_mono (channelKernel W)
      (by rintro _ ⟨P, _, rfl⟩; exact (mem_simplexMeasures_iff _).mpr inferInstance)
      (fun _ h ↦ (mem_simplexMeasures_iff _).mp h))

/-- **RLDP post-processing privacy amplification bound** at the universal TV upper bound `η = 1`. -/
theorem rldpCost_postProcess_le_rldpAmpBound_one {W : X → PMF Y} {M : U → PMF X} {α ε : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε) (hM : IsRLDP (ENNReal.ofReal α) M (ENNReal.ofReal ε)) :
    rldpCost (ENNReal.ofReal α) (fun w ↦ channelOutputPMF W (M w)) ≤
      ENNReal.ofReal (rldpAmpBound 1 (reversePinskerConst α
        (crossChannelGammaMax W (mechInputSet M)) (crossChannelGammaMin W (mechInputSet M)))
        (mechMaxFAlpha α M).toReal α) ∧
    rldpCost (ENNReal.ofReal α) (fun w ↦ channelOutputPMF W (M w)) ≤
      ENNReal.ofReal (rldpAmpBound 1 (reversePinskerConst α
        (crossChannelGammaMax W (mechInputSet M)) (crossChannelGammaMin W (mechInputSet M)))
        (Real.exp ((α - 1) * ε) - 1) α) := by
  have hle_exp := mechMaxFAlpha_le_of_isRLDP hα hε hM
  have hfin := (hle_exp.trans_lt ENNReal.ofReal_lt_top).ne
  have hη1 := tvContractionCoeff_le_one (channelKernel W)
    (Pset := PMF.toMeasure '' mechInputSet M) (by rintro _ ⟨_, _, rfl⟩; infer_instance)
  exact ⟨rldpCost_postProcess_le_of_mechMaxFAlpha_le (output_zero_imp_of_isRLDP hα hM) hα
      ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin]) hη1,
    rldpCost_postProcess_le_of_mechMaxFAlpha_le (output_zero_imp_of_isRLDP hα hM) hα
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sub_pos.mpr hα).le hε))) hle_exp hη1⟩

end PostProcess
end RLDPAmplification

/-! ### Uniform block-channel cascade and asymptotic perfect privacy -/

section UniformBlockCascade

private lemma cascadeDenom_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (ε : ℝ) :
    0 < (m : ℝ) * (k : ℝ) + Real.exp ε - 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [Real.exp_pos ε]

/-- Composed post-processing mechanism $Q^{(m,k)}_{Y|X} \circ P^{(m k)}_{X|W}$ cascading
$\varepsilon$-LDP randomized response on `Fin m × Fin k` with `uniformBlockChannel`. -/
@[nolint defsWithUnderscore]
noncomputable def rldpCascade (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (ε : ℝ)
    (w : Fin m × Fin k) : PMF (Fin m × Fin k) :=
  channelOutputPMF (uniformBlockChannel m k hm hk)
    (@randResp (Fin m × Fin k) _ _ ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩ ε w)

/-- Definitional unfolding of `rldpCascade`. -/
theorem rldpCascade_def (m k : ℕ) [NeZero m] [NeZero k] (hm : 0 < m) (hk : 0 < k) (ε : ℝ)
    (w : Fin m × Fin k) :
    rldpCascade m k hm hk ε w =
      channelOutputPMF (uniformBlockChannel m k hm hk) (randResp ε w) := by rfl

/-- For `2 ≤ m`, `0 < k`, and `1 ≤ α`, `uniformBlockChannel` has infinite RLDP cost (`⊤`). -/
theorem uniformBlockChannel_rldpCost_eq_top {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hm2 : 2 ≤ m)
    {α : ℝ≥0∞} (hα : 1 ≤ α) : rldpCost α (uniformBlockChannel m k hm hk) = ⊤ := by
  let W := uniformBlockChannel m k hm hk
  let x₀ : Fin m × Fin k := (⟨0, hm⟩, ⟨0, hk⟩); let x₁ : Fin m × Fin k := (⟨1, hm2⟩, ⟨0, hk⟩)
  have hnot_ac : ¬ (W x₀).toMeasure ≪ (W x₁).toMeasure := fun hac ↦ by
    have h0 := hac (show (W x₁).toMeasure {x₀} = 0 by
      rw [PMF.toMeasure_apply_singleton _ x₀ (measurableSet_singleton x₀)]
      exact uniformBlockChannel_apply_ne m k hm hk (by simp [Fin.ext_iff]) _ _)
    rw [PMF.toMeasure_apply_singleton _ x₀ (measurableSet_singleton x₀),
      uniformBlockChannel_apply_same] at h0
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k) h0
  refine top_le_iff.mp ((by rw [renyiDiv_one, klDiv_of_not_ac hnot_ac] :
    (⊤ : ℝ≥0∞) ≤ renyiDiv 1 (W x₀).toMeasure (W x₁).toMeasure).trans
    ((renyiDiv_mono hα).trans (renyiDiv_le_rldpCost α W x₀ x₁)))

/-- Closed-form block output probabilities of `rldpCascade m k hm hk ε`. -/
@[simp, grind =]
theorem toReal_rldpCascade_apply (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (ε : ℝ)
    (w y : Fin m × Fin k) :
    (rldpCascade m k hm hk ε w y).toReal =
      if y.1 = w.1 then
        (Real.exp ε + (k : ℝ) - 1) / ((k : ℝ) * ((m : ℝ) * (k : ℝ) + Real.exp ε - 1))
      else 1 / ((m : ℝ) * (k : ℝ) + Real.exp ε - 1) := by
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero k := ⟨hk.ne'⟩
  have hcard : (Fintype.card (Fin m × Fin k) : ℝ) = (m : ℝ) * (k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  change ((channelOutputPMF (uniformBlockChannel m k hm hk) (randResp ε w)) (y.1, y.2)).toReal = _
  rw [uniformBlockChannel_channelOutputPMF_apply]
  by_cases hyw : y.1 = w.1
  · rw [ite_eq_left hyw, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w.2)]
    have hself : (randResp ε w (y.1, w.2)).toReal =
        Real.exp ε / ((m : ℝ) * (k : ℝ) + Real.exp ε - 1) := by
      rw [hyw, Prod.mk.eta, toReal_randResp_apply_self, hcard]
    have herase : ∑ a ∈ Finset.univ.erase w.2, (randResp ε w (y.1, a)).toReal =
        ((k : ℝ) - 1) * (1 / ((m : ℝ) * (k : ℝ) + Real.exp ε - 1)) := by
      rw [Finset.sum_congr rfl fun a ha ↦ by
        have hne : (y.1, a) ≠ w := fun h ↦ (Finset.ne_of_mem_erase ha) (congrArg Prod.snd h)
        rw [toReal_randResp_apply_ne ε hne, hcard], Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ w.2), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub hk, Nat.cast_one]
    rw [hself, herase]; field_simp [hk_ne]; ring
  · have hne : ∀ a : Fin k, (y.1, a) ≠ w := fun _ h ↦ hyw (by simpa using congrArg Prod.fst h)
    rw [ite_eq_right hyw, Finset.sum_congr rfl fun a _ ↦ by
      rw [toReal_randResp_apply_ne ε (hne a), hcard],
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hk_ne]

/-- Every output probability of `rldpCascade m k hm hk ε` is strictly positive. -/
theorem rldpCascade_pos (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (ε : ℝ) (w y : Fin m × Fin k) :
    0 < (rldpCascade m k hm hk ε w y).toReal := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden := cascadeDenom_pos hm hk ε
  rw [toReal_rldpCascade_apply]; split_ifs
  · exact div_pos (by linarith [Real.exp_pos ε]) (mul_pos (by positivity) hden)
  · exact div_pos one_pos hden

private lemma rldpCascade_apply_div_denom {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (ε : ℝ)
    (u y : Fin m × Fin k) :
    (rldpCascade m k hm hk ε u y).toReal =
      (if y.1 = u.1 then 1 + (Real.exp ε - 1) / (k : ℝ) else 1) /
        ((m : ℝ) * (k : ℝ) + Real.exp ε - 1) := by
  let D : ℝ := (m : ℝ) * (k : ℝ) + Real.exp ε - 1
  have hD : D ≠ 0 := (cascadeDenom_pos hm hk ε).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [toReal_rldpCascade_apply]
  change (if y.1 = u.1 then (Real.exp ε + (k : ℝ) - 1) / ((k : ℝ) * D) else 1 / D) =
    (if y.1 = u.1 then 1 + (Real.exp ε - 1) / (k : ℝ) else 1) / D
  by_cases hyu : y.1 = u.1
  · rw [ite_eq_left hyu, ite_eq_left hyu]; field_simp [hk_ne, hD]; ring
  · rw [ite_eq_right hyu, ite_eq_right hyu]

private lemma rldpCascade_ratio_bounds {m k : ℕ} [NeZero m] [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    {r : ℝ} (hr : r ∈ crossChannelRatioSet
      (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k)) (mechInputSet (randResp ε))) :
    (1 + (Real.exp ε - 1) / (k : ℝ))⁻¹ ≤ r ∧ r ≤ 1 + (Real.exp ε - 1) / (k : ℝ) := by
  have hm := NeZero.pos m; have hk := NeZero.pos k
  obtain ⟨_, ⟨w', rfl⟩, _, ⟨w, rfl⟩, y, _, rfl⟩ := hr
  let c : ℝ := 1 + (Real.exp ε - 1) / (k : ℝ)
  have hc1 : 1 ≤ c := le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (Nat.cast_nonneg k))
  have hc0 : 0 < c := zero_lt_one.trans_le hc1; have hcinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  change _ ≤ (rldpCascade m k hm hk ε w y).toReal / (rldpCascade m k hm hk ε w' y).toReal ∧
    (rldpCascade m k hm hk ε w y).toReal / (rldpCascade m k hm hk ε w' y).toReal ≤ _
  rw [rldpCascade_apply_div_denom hm hk ε w y, rldpCascade_apply_div_denom hm hk ε w' y,
    div_div_div_cancel_right₀ (cascadeDenom_pos hm hk ε).ne']
  change c⁻¹ ≤ (if y.1 = w.1 then c else 1) / (if y.1 = w'.1 then c else 1) ∧
    (if y.1 = w.1 then c else 1) / (if y.1 = w'.1 then c else 1) ≤ c
  split_ifs <;> simp [hc0.ne', hc1, hcinv1, hcinv1.trans hc1]

private lemma rldpCascade_c_mem {m k : ℕ} [NeZero m] [NeZero k] (hm2 : 2 ≤ m) (ε : ℝ) :
    1 + (Real.exp ε - 1) / (k : ℝ) ∈ crossChannelRatioSet
      (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k)) (mechInputSet (randResp ε)) := by
  have hm := NeZero.pos m; have hk := NeZero.pos k
  let M := randResp (X := Fin m × Fin k) ε
  let w₀ : Fin m × Fin k := (⟨0, hm⟩, ⟨0, hk⟩); let w₁ : Fin m × Fin k := (⟨1, hm2⟩, ⟨0, hk⟩)
  refine ⟨M w₁, ⟨w₁, rfl⟩, M w₀, ⟨w₀, rfl⟩, w₀, rldpCascade_pos m k hm hk ε w₁ w₀, ?_⟩
  change _ = (rldpCascade m k hm hk ε w₀ w₀).toReal / (rldpCascade m k hm hk ε w₁ w₀).toReal
  rw [rldpCascade_apply_div_denom hm hk ε w₀ w₀, rldpCascade_apply_div_denom hm hk ε w₁ w₀,
    div_div_div_cancel_right₀ (cascadeDenom_pos hm hk ε).ne', ite_eq_left rfl,
    ite_eq_right (by simp [w₀, w₁, Fin.ext_iff]), div_one]

/-- Exact cross-channel maximum output likelihood ratio for `rldpCascade` (`2 ≤ m`, `0 ≤ ε`). -/
theorem crossChannelGammaMax_rldpCascade {m k : ℕ} [NeZero m] [NeZero k] (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    crossChannelGammaMax (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k))
      (mechInputSet (randResp ε)) = 1 + (Real.exp ε - 1) / (k : ℝ) ∧
    crossChannelGammaMax (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k))
      (mechInputSet (randResp ε)) = 1 + (m : ℝ) * (Real.exp ε - 1) / ((m * k : ℕ) : ℝ) := by
  have hmem := rldpCascade_c_mem (k := k) hm2 ε
  have heq := le_antisymm (csSup_le ⟨_, hmem⟩ fun _ hr ↦ (rldpCascade_ratio_bounds hε hr).2)
    (le_csSup (bddAbove_crossChannelRatioSet_mechInputSet _ _) hmem)
  refine ⟨heq, heq.trans ?_⟩
  rw [Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.pos m).ne')]

/-- Exact cross-channel minimum output likelihood ratio for `rldpCascade` (`2 ≤ m`, `0 ≤ ε`). -/
theorem crossChannelGammaMin_rldpCascade {m k : ℕ} [NeZero m] [NeZero k] (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    crossChannelGammaMin (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k))
      (mechInputSet (randResp ε)) = (1 + (Real.exp ε - 1) / (k : ℝ))⁻¹ := by
  have hc_pos : 0 < 1 + (Real.exp ε - 1) / (k : ℝ) := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (Nat.cast_nonneg k)))
  have hinv_mem := (inv_mem_crossChannelRatioSet_iff _ _ hc_pos).mpr (rldpCascade_c_mem hm2 ε)
  exact le_antisymm (csInf_le (bddBelow_crossChannelRatioSet _ _) hinv_mem)
    (le_csInf ⟨_, hinv_mem⟩ fun _ hr ↦ (rldpCascade_ratio_bounds hε hr).1)

/-- Reciprocal identity `(crossChannelGammaMin ...)⁻¹ = crossChannelGammaMax ...`
for `rldpCascade` (`2 ≤ m`, `0 ≤ ε`). -/
theorem inv_crossChannelGammaMin_rldpCascade {m k : ℕ} [NeZero m] [NeZero k] (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (crossChannelGammaMin (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k))
      (mechInputSet (randResp ε)))⁻¹ =
      crossChannelGammaMax (uniformBlockChannel m k (NeZero.pos m) (NeZero.pos k))
        (mechInputSet (randResp ε)) := by
  rw [crossChannelGammaMin_rldpCascade hm2 hε, (crossChannelGammaMax_rldpCascade hm2 hε).1, inv_inv]

private lemma rldpCascade_one_ratio_eq_one {k : ℕ} [NeZero k] (ε : ℝ) {r : ℝ}
    (hr : r ∈ crossChannelRatioSet (uniformBlockChannel 1 k zero_lt_one (NeZero.pos k))
      (mechInputSet (randResp ε))) : r = 1 := by
  obtain ⟨_, ⟨w', rfl⟩, _, ⟨w, rfl⟩, y, hpos, rfl⟩ := hr
  have heq : (channelOutputPMF (uniformBlockChannel 1 k zero_lt_one (NeZero.pos k))
      (randResp ε w) y).toReal = (channelOutputPMF
      (uniformBlockChannel 1 k zero_lt_one (NeZero.pos k)) (randResp ε w') y).toReal := by
    change (rldpCascade 1 k zero_lt_one (NeZero.pos k) ε w y).toReal =
      (rldpCascade 1 k zero_lt_one (NeZero.pos k) ε w' y).toReal
    rw [toReal_rldpCascade_apply, ite_eq_left (Subsingleton.elim y.1 w.1),
      toReal_rldpCascade_apply, ite_eq_left (Subsingleton.elim y.1 w'.1)]
  rw [heq, div_self hpos.ne']

/-- Single-block (`m = 1`) specialization: `crossChannelGammaMax` equals `1`. -/
theorem crossChannelGammaMax_rldpCascade_one {k : ℕ} [NeZero k] (ε : ℝ) :
    crossChannelGammaMax (uniformBlockChannel 1 k zero_lt_one (NeZero.pos k))
      (mechInputSet (randResp ε)) = 1 :=
  have hw0 : (mechInputSet (randResp (X := Fin 1 × Fin k) ε)).Nonempty :=
    ⟨randResp ε (0, ⟨0, NeZero.pos k⟩), _, rfl⟩
  le_antisymm
    (csSup_le ⟨1, one_mem_crossChannelRatioSet _ hw0⟩ fun _ hr ↦
      (rldpCascade_one_ratio_eq_one ε hr).le)
    (one_le_crossChannelGammaMax _ hw0 (bddAbove_crossChannelRatioSet_mechInputSet _ _))

/-- Single-block (`m = 1`) specialization: `crossChannelGammaMin` equals `1`. -/
theorem crossChannelGammaMin_rldpCascade_one {k : ℕ} [NeZero k] (ε : ℝ) :
    crossChannelGammaMin (uniformBlockChannel 1 k zero_lt_one (NeZero.pos k))
      (mechInputSet (randResp ε)) = 1 :=
  have hw0 : (mechInputSet (randResp (X := Fin 1 × Fin k) ε)).Nonempty :=
    ⟨randResp ε (0, ⟨0, NeZero.pos k⟩), _, rfl⟩
  le_antisymm (crossChannelGammaMin_le_one _ hw0)
    (le_csInf ⟨1, one_mem_crossChannelRatioSet _ hw0⟩ fun _ hr ↦
      (rldpCascade_one_ratio_eq_one ε hr).ge)

/-- Single-block (`m = 1`) counterexample to the literal `m > 0` formula of Example 12:
for any `0 < k` and `0 < ε`, `Γ_max = Γ_min = 1 ≠ 1 + (exp ε - 1) / k`. -/
theorem rldpCascade_one_ne_formula {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 < ε) :
    let W := uniformBlockChannel 1 k zero_lt_one (NeZero.pos k)
    let M := randResp (X := Fin 1 × Fin k) ε
    crossChannelGammaMax W (mechInputSet M) = 1 ∧
      crossChannelGammaMin W (mechInputSet M) = 1 ∧
      crossChannelGammaMax W (mechInputSet M) ≠ 1 + (Real.exp ε - 1) / (k : ℝ) ∧
      (crossChannelGammaMin W (mechInputSet M))⁻¹ ≠ 1 + (Real.exp ε - 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hlt : 1 < 1 + (Real.exp ε - 1) / (k : ℝ) :=
    lt_add_of_pos_right 1 (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) hk_pos)
  refine ⟨crossChannelGammaMax_rldpCascade_one ε, crossChannelGammaMin_rldpCascade_one ε, ?_, ?_⟩
  · rw [crossChannelGammaMax_rldpCascade_one]; exact hlt.ne
  · rw [crossChannelGammaMin_rldpCascade_one, inv_one]; exact hlt.ne

private lemma continuousAt_reversePinskerSlope_one (α : ℝ) :
    ContinuousAt (reversePinskerSlope α) 1 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, reversePinskerSlope_one]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ α) α 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α) (Or.inl one_ne_zero)
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field, Real.one_rpow,
    reversePinskerSlope_of_ne_one α (Set.mem_compl_singleton_iff.mp ht)]

/-- As `k → ∞` at fixed `m ≥ 2`, `crossChannelGammaMax` of `rldpCascade` converges to `1`. -/
theorem tendsto_crossChannelGammaMax_rldpCascade_atTop {m : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun k : ℕ ↦ crossChannelGammaMax
      (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
      (mechInputSet (randResp ε))) atTop (𝓝 1) := by
  simp_rw [(crossChannelGammaMax_rldpCascade hm2 hε).1]
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))

/-- As `k → ∞` at fixed `m ≥ 2`, `crossChannelGammaMin` of `rldpCascade` converges to `1`. -/
theorem tendsto_crossChannelGammaMin_rldpCascade_atTop {m : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun k : ℕ ↦ crossChannelGammaMin
      (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
      (mechInputSet (randResp ε))) atTop (𝓝 1) := by
  rw [show (1 : ℝ) = 1⁻¹ by norm_num]; simp_rw [crossChannelGammaMin_rldpCascade hm2 hε]
  have hmax := tendsto_crossChannelGammaMax_rldpCascade_atTop (m := m) hm2 hε
  simp_rw [(crossChannelGammaMax_rldpCascade hm2 hε).1] at hmax; exact hmax.inv₀ one_ne_zero

/-- As `k → ∞` at fixed `m ≥ 2`, `0 ≤ ε`, and `1 < α`, the SDPI privacy amplification upper bound
`rldpAmpBound 1 R_α(Γ_max, Γ_min) ε_f α` converges to `0` for any sequence of input bounds `εf`. -/
theorem tendsto_rldpAmpBound_rldpCascade_atTop {m : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 1 < α) (εf : ℕ → ℝ) :
    Tendsto (fun k : ℕ ↦ rldpAmpBound 1 (reversePinskerConst α
      (crossChannelGammaMax (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
        (mechInputSet (randResp ε)))
      (crossChannelGammaMin (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
        (mechInputSet (randResp ε)))) (εf k) α) atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun k ↦ reversePinskerConst α
    (crossChannelGammaMax (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
      (mechInputSet (randResp ε)))
    (crossChannelGammaMin (uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k))
      (mechInputSet (randResp ε)))
  have hcont := continuousAt_reversePinskerSlope_one α
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    simpa [R, reversePinskerConst_def] using
      (hcont.tendsto.comp (tendsto_crossChannelGammaMax_rldpCascade_atTop hm2 hε)).sub
        (hcont.tendsto.comp (tendsto_crossChannelGammaMin_rldpCascade_atTop hm2 hε))
  have hR_nn : ∀ k : ℕ, 0 ≤ R k := fun k ↦ by
    let W := uniformBlockChannel m (k + 1) (NeZero.pos m) (Nat.succ_pos k)
    let M := randResp (X := Fin m × Fin (k + 1)) ε
    have hw : (mechInputSet M).Nonempty := ⟨M (⟨0, NeZero.pos m⟩, 0), _, rfl⟩
    exact reversePinskerConst_nonneg hα (crossChannelGammaMin_nonneg W _)
      ((crossChannelGammaMin_le_one W hw).trans
        (one_le_crossChannelGammaMax W hw (bddAbove_crossChannelRatioSet_mechInputSet W M)))
  have htop : Tendsto (fun k : ℕ ↦ (α - 1)⁻¹ * Real.log (R k + 1)) atTop (𝓝 0) := by
    have hR1 : Tendsto (fun k : ℕ ↦ R k + 1) atTop (𝓝 1) := by
      simpa using hR_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hlog : Tendsto (fun k : ℕ ↦ Real.log (R k + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hR1
    simpa using (tendsto_const_nhds (x := (α - 1)⁻¹)).mul hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [rldpAmpBound_def]; exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le) (Real.log_nonneg
      (by nlinarith [hR_nn k, fAlphaPinskerInvReal_nonneg hα (εf k)]))
  · rw [rldpAmpBound_def]; exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (by nlinarith [hR_nn k, fAlphaPinskerInvReal_nonneg hα (εf k)])
      (by nlinarith [hR_nn k, fAlphaPinskerInvReal_le_one hα (εf k)]))
      (inv_nonneg.mpr (sub_pos.mpr hα).le)

/-- **Asymptotic perfect privacy of `rldpCascade`**: for any `0 < m`, `0 ≤ ε`, and `1 < α`, the
composed $\alpha$-RLDP cost converges to `0` as `k → ∞` (both in `ℝ≥0∞` and in `ℝ`). -/
theorem tendsto_rldpCost_rldpCascade_atTop {m : ℕ} (hm : 0 < m) {ε α : ℝ} (hε : 0 ≤ ε)
    (hα : 1 < α) :
    Tendsto (fun k : ℕ ↦
      if hk : 0 < k then rldpCost (ENNReal.ofReal α) (rldpCascade m k hm hk ε) else 0)
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦
      (rldpCost (ENNReal.ofReal α) (rldpCascade m (k + 1) hm (Nat.succ_pos k) ε)).toReal)
      atTop (𝓝 0) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hsucc : Tendsto (fun k : ℕ ↦
      rldpCost (ENNReal.ofReal α) (rldpCascade m (k + 1) hm (Nat.succ_pos k) ε)) atTop (𝓝 0) := by
    rcases lt_or_ge m 2 with hm1 | hm2
    · obtain rfl : m = 1 := by omega
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      symm; rw [← le_zero_iff]
      have hbound := (rldpCost_postProcess_le_rldpAmpBound_one
        (W := uniformBlockChannel 1 (k + 1) hm (Nat.succ_pos k))
        (M := randResp (X := Fin 1 × Fin (k + 1)) ε) hα hε (randResp_isRLDP hε _)).2
      rwa [crossChannelGammaMax_rldpCascade_one, crossChannelGammaMin_rldpCascade_one,
        reversePinskerConst_self, rldpAmpBound_def, mul_zero, zero_mul, zero_add, Real.log_one,
        mul_zero, ENNReal.ofReal_zero] at hbound
    · have hamp := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_rldpAmpBound_rldpCascade_atTop (m := m) hm2 hε hα
          (fun _ ↦ Real.exp ((α - 1) * ε) - 1))
      rw [ENNReal.ofReal_zero] at hamp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hamp (fun _ ↦ zero_le)
        fun k ↦ (rldpCost_postProcess_le_rldpAmpBound_one
          (W := uniformBlockChannel m (k + 1) hm (Nat.succ_pos k))
          (M := randResp (X := Fin m × Fin (k + 1)) ε) hα hε (randResp_isRLDP hε _)).2
  have hatTop : Tendsto (fun k : ℕ ↦
      if hk : 0 < k then rldpCost (ENNReal.ofReal α) (rldpCascade m k hm hk ε) else 0)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hsucc.congr fun k ↦ (dite_eq_left (Nat.succ_pos k)).symm
  have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsucc
  rw [ENNReal.toReal_zero] at htr; exact ⟨hatTop, htr⟩

private lemma randResp_fig2d_fAlphaDiv_two {w w' : Fin 2 × Fin 50} (hww' : w ≠ w') :
    fAlphaDiv 2 (randResp (Real.log 10) w).toMeasure (randResp (Real.log 10) w').toMeasure =
      ENNReal.ofReal (891 / 1090) := by
  let M := randResp (X := Fin 2 × Fin 50) (Real.log 10)
  have hcard : (Fintype.card (Fin 2 × Fin 50) : ℝ) + Real.exp (Real.log 10) - 1 = 109 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Real.exp_log (by norm_num)]; norm_num
  have hself : ∀ u : Fin 2 × Fin 50, (M u u).toReal = 10 / 109 := fun u ↦ by
    dsimp [M]; rw [toReal_randResp_apply_self, hcard, Real.exp_log (by norm_num)]
  have hne : ∀ {u x : Fin 2 × Fin 50}, x ≠ u → (M u x).toReal = 1 / 109 := fun hxu ↦ by
    dsimp [M]; rw [toReal_randResp_apply_ne _ hxu, hcard]
  have hac : ∀ x : Fin 2 × Fin 50, M w' x = 0 → M w x = 0 := fun x hx ↦
    absurd (by dsimp [M] at hx; rw [hx, ENNReal.toReal_zero]) (randResp_pos (Real.log 10) w' x).ne'
  rw [fAlphaDiv_fintype_of_one_lt_of_ac one_lt_two (M w) (M w') hac,
    Finset.filter_true_of_mem fun x _ ↦ randResp_pos (Real.log 10) w' x]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ ({w, w'} : Finset (Fin 2 × Fin 50))) fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hne hx.1, hne hx.2, div_self (by norm_num), Real.one_rpow, sub_self, mul_zero],
    Finset.sum_pair hww', Real.rpow_two, Real.rpow_two, hself w, hne hww', hne hww'.symm, hself w']
  norm_num

/-- **Intended-domain strict privacy-amplification witness** ($N = 100$, $m = 2$, $k = 50$,
$\varepsilon = \log 10$, $\alpha = 2$): `uniformBlockChannel 2 50` has `rldpCost 2 = ⊤` and
`renyiContractionCoeff 2 = 1`, yet the cross-channel $f_2$-SDPI bound strictly beats input RLDP. -/
theorem strict_privacy_amplification_fig2d :
    let W := uniformBlockChannel 2 50 (by decide) (by decide)
    let M := randResp (X := Fin 2 × Fin 50) (Real.log 10)
    rldpCost 2 W = ⊤ ∧
      renyiContractionCoeff 2 (channelKernel W) (simplexMeasures (Fin 2 × Fin 50)) = 1 ∧
      rldpCost 2 (rldpCascade 2 50 (by decide) (by decide) (Real.log 10)) ≤
        ENNReal.ofReal (rldpAmpBound 1 (reversePinskerConst 2
          (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M))) (mechMaxFAlpha 2 M).toReal 2) ∧
      ENNReal.ofReal (rldpAmpBound 1 (reversePinskerConst 2
          (crossChannelGammaMax W (mechInputSet M))
          (crossChannelGammaMin W (mechInputSet M))) (mechMaxFAlpha 2 M).toReal 2) <
        rldpCost 2 M := by
  let W := uniformBlockChannel 2 50 (by decide) (by decide)
  let M := randResp (X := Fin 2 × Fin 50) (Real.log 10)
  let R := reversePinskerConst 2 (crossChannelGammaMax W (mechInputSet M))
    (crossChannelGammaMin W (mechInputSet M))
  have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hof2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
  have htop := uniformBlockChannel_rldpCost_eq_top (m := 2) (k := 50) (by decide) (by decide)
    (by decide) (α := 2) one_le_two
  have heta1 : renyiContractionCoeff 2 (channelKernel W)
      (simplexMeasures (Fin 2 × Fin 50)) = 1 := by
    rw [channelKernel_def, simplexMeasures_def]
    exact renyiContractionCoeff_eq_one_of_disjoint_support (by norm_num) W
      (uniformBlockChannel_isBlockDiagonal 2 50 (by decide) (by decide)
        (by decide)).exists_disjoint_support
  have hpost : rldpCost 2 (rldpCascade 2 50 (by decide) (by decide) (Real.log 10)) ≤
      ENNReal.ofReal (rldpAmpBound 1 R (mechMaxFAlpha 2 M).toReal 2) := by
    rw [← hof2]
    exact (rldpCost_postProcess_le_rldpAmpBound_one (W := W) (M := M) one_lt_two hlog10
      (randResp_isRLDP hlog10 _)).1
  have hR : R = 981 / 2950 := by
    dsimp [R]; rw [(crossChannelGammaMax_rldpCascade (m := 2) (k := 50) (by decide) hlog10).1,
      crossChannelGammaMin_rldpCascade (m := 2) (k := 50) (by decide) hlog10,
      Real.exp_log (by norm_num)]
    norm_num [reversePinskerConst_def, reversePinskerSlope_def]
  have hamp_le : rldpAmpBound 1 R (mechMaxFAlpha 2 M).toReal 2 ≤ Real.log (3931 / 2950) := by
    rw [rldpAmpBound_def, hR]
    have h0 := fAlphaPinskerInvReal_nonneg one_lt_two (mechMaxFAlpha 2 M).toReal
    have h1 := fAlphaPinskerInvReal_le_one one_lt_two (mechMaxFAlpha 2 M).toReal
    linarith [Real.log_le_log (by linarith) (by linarith :
      1 * (981 / 2950) * fAlphaPinskerInvReal 2 (mechMaxFAlpha 2 M).toReal + 1 ≤ 3931 / 2950)]
  have hM_lower : ENNReal.ofReal (Real.log (1981 / 1090)) ≤ rldpCost 2 M := by
    refine le_trans ?_ (renyiDiv_le_rldpCost 2 M (0, 0) (1, 0))
    rw [← hof2, renyiDiv_ofReal_eq_of_one_lt one_lt_two _ _
      (by rw [randResp_fig2d_fAlphaDiv_two (by decide)]; exact ENNReal.ofReal_ne_top),
      randResp_fig2d_fAlphaDiv_two (by decide), ENNReal.toReal_ofReal (by norm_num)]
    exact le_of_eq (by congr 1; norm_num)
  exact ⟨htop, heta1, hpost, (ENNReal.ofReal_le_ofReal hamp_le).trans_lt (lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))) hM_lower)⟩

end UniformBlockCascade

end Papers.arxiv_2501_11473
