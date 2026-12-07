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

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Privacy Amplification via $f_\alpha$-Divergence Contraction

Foundational definitions, normalized divergence/channel bridges, and mechanism/channel families
for the formalization of `arXiv:2501.11473v4`, built over `Mathlib`, `TauCeti`, and
`PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Preliminaries**: `paperTV`, `simplexMeasures`,
  `channelOutputPMF`, `channelPostMatrix`, `channelKernel`, and
  `tvContractionCoeff_eq_sSup_paperTV`.
* **RLDP**: `rldpCost`, `IsRLDP`, `IsRLDP.dpi_postProcess`, and
  `isRLDP_of_isPureDP`.
* **$N$-ary randomized response**: `randResp`, `randResp_pos`,
  `randResp_isPureDP`, `randResp_eq_symChannel`, and `randResp_rldpCost_top_le`.
* **Channels (Examples 4 and 5)**:
  `uniformBlockChannel`, `uniformBlockChannel_channelOutputPMF_apply`, `IsBlockDiagonalChannel`,
  `uniformBlockChannel_isBlockDiagonal`, `IsKSingularChannel`, and
  `isKSingularChannel_support_card`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2501_11473

open InformationTheory PaperLib.InformationTheory

/-! ### Normalized total variation, probability simplex, and channel pushforwards -/

section Prelims

/-- Normalized total variation distance $\mathrm{TV}(\mu \Vert \nu) = \frac{1}{2}
\|\mu - \nu\|_{\mathrm{TV}}$ in $[0, 1]$, agreeing with `hockeyStickDivReal 1 μ ν`. -/
@[nolint defsWithUnderscore]
noncomputable def paperTV {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  tvDist μ ν / 2

/-- Definitional unfolding of `paperTV`. -/
theorem paperTV_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTV μ ν = tvDist μ ν / 2 := by rfl

/-- Normalized total variation `paperTV μ ν` is always nonnegative. -/
@[simp]
theorem paperTV_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ paperTV μ ν := by rw [paperTV_def]; exact div_nonneg tvDist_nonneg zero_le_two

/-- Normalized total variation of any measure with itself vanishes. -/
@[simp, grind =]
theorem paperTV_self {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    paperTV μ μ = 0 := by rw [paperTV_def, tvDist_self, zero_div]

/-- Symmetry of normalized total variation `paperTV`. -/
theorem paperTV_comm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTV μ ν = paperTV ν μ := by rw [paperTV_def, paperTV_def, tvDist_comm]

/-- Normalized total variation between two probability measures is at most `1`. -/
theorem paperTV_le_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : paperTV μ ν ≤ 1 := by
  rw [paperTV_def]
  have h : tvDist μ ν ≤ 2 :=
    tvDist_le_add.trans (by rw [probReal_univ, probReal_univ]; norm_num)
  linarith

/-- Identification `paperTV μ ν = E_1(μ ‖ ν)` with order-`1` Hockey-stick divergence. -/
theorem paperTV_eq_hockeyStickDivReal_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    paperTV μ ν = hockeyStickDivReal 1 μ ν := by
  rw [paperTV_def, hockeyStickDivReal_one_eq_tvDist_div_two]

/-- Finite-alphabet $\ell^1$ half-sum formula for `paperTV` between two `PMF`s. -/
theorem paperTV_pmf_eq_half_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) :
    paperTV P.toMeasure Q.toMeasure = (∑ x : X, |(P x).toReal - (Q x).toReal|) / 2 := by
  rw [paperTV_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]

/-- `tvContractionCoeff κ Pset` expressed via the normalized distance `paperTV`. -/
theorem tvContractionCoeff_eq_sSup_paperTV {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel X Y) (Pset : Set (Measure X)) :
    tvContractionCoeff κ Pset =
      sSup (insert 0 {r : ℝ | ∃ P ∈ Pset, ∃ Q ∈ Pset, paperTV P Q ≠ 0 ∧
        r = paperTV (κ ∘ₘ P) (κ ∘ₘ Q) / paperTV P Q}) := by
  rw [tvContractionCoeff_def]; congr 2; ext r
  simp only [Set.mem_ofPred_eq, paperTV_def]
  constructor
  · rintro ⟨P, hP, Q, hQ, hne, rfl⟩
    exact ⟨P, hP, Q, hQ, div_ne_zero hne two_ne_zero, by field_simp⟩
  · rintro ⟨P, hP, Q, hQ, hne, rfl⟩
    exact ⟨P, hP, Q, hQ, fun h ↦ hne (by rw [h, zero_div]), by field_simp⟩

/-- Paper total-variation contraction inequality for `tvContractionCoeff`. -/
theorem paperTV_comp_le_tvContractionCoeff_mul {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ] {Pset : Set (Measure X)}
    (hPset : ∀ P ∈ Pset, IsProbabilityMeasure P) {P Q : Measure X}
    (hP : P ∈ Pset) (hQ : Q ∈ Pset) :
    paperTV (κ ∘ₘ P) (κ ∘ₘ Q) ≤ tvContractionCoeff κ Pset * paperTV P Q := by
  rw [paperTV_def, paperTV_def, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (tvDist_comp_le_tvContractionCoeff_mul κ hPset hP hQ) zero_le_two

/-- The full probability simplex $\mathcal{P}_{\mathcal{X}}$ on a measurable space `X`. -/
@[nolint defsWithUnderscore]
def simplexMeasures (X : Type*) [MeasurableSpace X] : Set (Measure X) :=
  {P : Measure X | IsProbabilityMeasure P}

/-- Definitional unfolding of `simplexMeasures`. -/
theorem simplexMeasures_def (X : Type*) [MeasurableSpace X] :
    simplexMeasures X = {P : Measure X | IsProbabilityMeasure P} := by rfl

/-- Membership characterization for `simplexMeasures`. -/
@[simp, grind =]
theorem mem_simplexMeasures_iff {X : Type*} [MeasurableSpace X] (P : Measure X) :
    P ∈ simplexMeasures X ↔ IsProbabilityMeasure P := by rfl

/-- Output distribution $P_Y = P_{Y|X} \circ P_X$ induced by passing input distribution
`P : PMF X` through discrete channel `W : X → PMF Y`. -/
@[nolint defsWithUnderscore]
noncomputable def channelOutputPMF {X Y : Type*} (W : X → PMF Y) (P : PMF X) : PMF Y :=
  P.bind W

/-- Definitional unfolding of `channelOutputPMF`. -/
theorem channelOutputPMF_def {X Y : Type*} (W : X → PMF Y) (P : PMF X) :
    channelOutputPMF W P = P.bind W := by rfl

/-- General extended-real marginalization `channelOutputPMF W P y = ∑' x, P x * W x y`. -/
theorem channelOutputPMF_apply_tsum {X Y : Type*} (W : X → PMF Y) (P : PMF X) (y : Y) :
    channelOutputPMF W P y = ∑' x : X, P x * W x y := by
  rw [channelOutputPMF_def, PMF.bind_apply]

/-- Finite-alphabet real marginalization formula for `channelOutputPMF`. -/
@[simp, grind =]
theorem channelOutputPMF_apply {X Y : Type*} [Fintype X] (W : X → PMF Y) (P : PMF X) (y : Y) :
    ((channelOutputPMF W P) y).toReal = ∑ x : X, (W x y).toReal * (P x).toReal := by
  rw [channelOutputPMF_apply_tsum, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top x) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, mul_comm]

/-- Measure-theoretic identification
`(channelOutputPMF W P).toMeasure = discreteChannelToKernel W ∘ₘ P.toMeasure`. -/
theorem channelOutputPMF_toMeasure {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (W : X → PMF Y) (P : PMF X) :
    (channelOutputPMF W P).toMeasure = discreteChannelToKernel W ∘ₘ P.toMeasure := by
  ext s hs
  rw [channelOutputPMF_def, PMF.toMeasure_bind_apply P W s hs,
    Measure.bind_apply hs (discreteChannelToKernel W).aemeasurable]
  have hlint : ∫⁻ x, discreteChannelToKernel W x s ∂P.toMeasure =
      ∑' x : P.support, P (x : X) * (W (x : X)).toMeasure s := by
    conv_lhs => rw [← P.restrict_toMeasure_support]
    rw [lintegral_countable _ P.support_countable]
    exact tsum_congr fun x ↦ by
      rw [discreteChannelToKernel_apply,
        PMF.toMeasure_apply_singleton P (x : X) (measurableSet_singleton _), mul_comm]
  rw [hlint]; refine (tsum_subtype_eq_of_support_subset ?_).symm
  intro x hx; simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
  exact (P.mem_support_iff x).mpr hx.1

/-- Every `(channelOutputPMF W P).toMeasure` is a probability measure. -/
theorem isProbabilityMeasure_channelOutputPMF {X Y : Type*} [MeasurableSpace Y]
    (W : X → PMF Y) (P : PMF X) : IsProbabilityMeasure (channelOutputPMF W P).toMeasure :=
  inferInstance

/-- Real-valued transition matrix $P_{Y|X=x}(y) \in \mathbb{R}$ of `W : X → PMF Y`. -/
@[nolint defsWithUnderscore]
noncomputable def channelPostMatrix {X Y : Type*} (W : X → PMF Y) (x : X) (y : Y) : ℝ :=
  (W x y).toReal

/-- Definitional unfolding of `channelPostMatrix`. -/
theorem channelPostMatrix_def {X Y : Type*} (W : X → PMF Y) :
    channelPostMatrix W = fun x y ↦ (W x y).toReal := by rfl

/-- Pointwise evaluation of `channelPostMatrix`. -/
@[simp, grind =]
theorem channelPostMatrix_apply {X Y : Type*} (W : X → PMF Y) (x : X) (y : Y) :
    channelPostMatrix W x y = (W x y).toReal := by rfl

/-- Every discrete channel `W : X → PMF Y` into a finite output alphabet induces a discrete
Markov kernel `channelPostMatrix W`. -/
theorem isDiscreteMarkovKernel_channelPostMatrix {X Y : Type*} [Fintype Y] (W : X → PMF Y) :
    IsDiscreteMarkovKernel (channelPostMatrix W) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ by simp [channelPostMatrix_apply]⟩

/-- Matrix composition `compKernel (channelPostMatrix M) (channelPostMatrix W)` agrees with
`((channelOutputPMF W (M w)) y).toReal`. -/
theorem channelPostMatrix_comp_apply {U X Y : Type*} [Fintype X] (M : U → PMF X)
    (W : X → PMF Y) (w : U) (y : Y) :
    compKernel (channelPostMatrix M) (channelPostMatrix W) w y =
      ((channelOutputPMF W (M w)) y).toReal := by
  rw [compKernel_apply, channelOutputPMF_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [channelPostMatrix_apply, mul_comm]

/-- Real singleton masses of `discreteChannelToKernel W` equal `channelPostMatrix W`. -/
theorem discreteChannelToKernel_measureReal_singleton {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : X → PMF Y) (x : X) (y : Y) :
    (discreteChannelToKernel W x).real {y} = channelPostMatrix W x y := by
  rw [Measure.real, discreteChannelToKernel_apply_singleton, channelPostMatrix_apply]

/-- Markov kernel `Kernel X Y` associated with `W : X → PMF Y` via `discreteChannelToKernel`. -/
@[nolint defsWithUnderscore]
noncomputable def channelKernel {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (W : X → PMF Y) : Kernel X Y :=
  discreteChannelToKernel W

/-- Definitional unfolding of `channelKernel`. -/
theorem channelKernel_def {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (W : X → PMF Y) :
    channelKernel W = discreteChannelToKernel W := by rfl

/-- Pointwise evaluation of `channelKernel W` equals `(W x).toMeasure`. -/
@[simp, grind =]
theorem channelKernel_apply {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (W : X → PMF Y) (x : X) :
    channelKernel W x = (W x).toMeasure := by rfl

/-- Every `channelKernel W` is a Markov kernel. -/
instance instIsMarkovKernelChannelKernel {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] (W : X → PMF Y) :
    IsMarkovKernel (channelKernel W) := by rw [channelKernel_def]; infer_instance

/-- Pushing `P.toMeasure` through `channelKernel W` gives `(channelOutputPMF W P).toMeasure`. -/
theorem channelKernel_comp_toMeasure {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (W : X → PMF Y) (P : PMF X) :
    channelKernel W ∘ₘ P.toMeasure = (channelOutputPMF W P).toMeasure := by
  rw [channelKernel_def, channelOutputPMF_toMeasure]

end Prelims

/-! ### Rényi local differential privacy (RLDP) -/

section RLDP

/-- The $\alpha$-RLDP privacy cost $\mathrm{RLDP}^{(\alpha)}(M) = \sup_{w, w' \in \mathcal{W}}
D_\alpha(M(\cdot \mid w) \Vert M(\cdot \mid w')) \in [0, \infty]$ of `M : W → PMF X`. -/
@[nolint defsWithUnderscore]
noncomputable def rldpCost {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X) :
    ℝ≥0∞ := ⨆ w : W, ⨆ w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure

/-- Definitional unfolding of `rldpCost`. -/
theorem rldpCost_def {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X) :
    rldpCost α M = ⨆ w : W, ⨆ w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure := by rfl

/-- Every pairwise Rényi divergence between rows of `M` is at most `rldpCost α M`. -/
theorem renyiDiv_le_rldpCost {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X)
    (w w' : W) : renyiDiv α (M w).toMeasure (M w').toMeasure ≤ rldpCost α M := by
  rw [rldpCost_def]
  exact le_iSup_of_le w (le_iSup (fun u ↦ renyiDiv α (M w).toMeasure (M u).toMeasure) w')

/-- Upper-bound characterization of `rldpCost α M`. -/
theorem rldpCost_le_iff {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X)
    (ε : ℝ≥0∞) :
    rldpCost α M ≤ ε ↔ ∀ w w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure ≤ ε := by
  rw [rldpCost_def]; simp only [iSup_le_iff]

/-- Monotonicity of `rldpCost α M` in the Rényi order `α`. -/
theorem rldpCost_mono {W X : Type*} [MeasurableSpace X] (M : W → PMF X) :
    Monotone (fun α : ℝ≥0∞ ↦ rldpCost α M) := fun _ _ hαβ ↦
  (rldpCost_le_iff _ _ _).2 fun w w' ↦ (renyiDiv_mono hαβ).trans (renyiDiv_le_rldpCost _ M w w')

/-- Mechanism `M : W → PMF X` is $(\varepsilon, \alpha)$-RLDP if
$D_\alpha(M(\cdot \mid w) \Vert M(\cdot \mid w')) \le \varepsilon$ for all $w, w'$. -/
@[nolint defsWithUnderscore]
def IsRLDP {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X) (ε : ℝ≥0∞) : Prop :=
  ∀ w w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure ≤ ε

/-- Definitional unfolding of `IsRLDP`. -/
theorem isRLDP_def {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X) (ε : ℝ≥0∞) :
    IsRLDP α M ε = ∀ w w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure ≤ ε := by rfl

/-- Pointwise Rényi-divergence characterization of `IsRLDP`. -/
@[simp, grind =]
theorem isRLDP_iff {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X) (ε : ℝ≥0∞) :
    IsRLDP α M ε ↔ ∀ w w' : W, renyiDiv α (M w).toMeasure (M w').toMeasure ≤ ε := by rfl

/-- Equivalence between `IsRLDP α M ε` and `rldpCost α M ≤ ε`. -/
theorem isRLDP_iff_rldpCost_le {W X : Type*} [MeasurableSpace X] (α : ℝ≥0∞) (M : W → PMF X)
    (ε : ℝ≥0∞) : IsRLDP α M ε ↔ rldpCost α M ≤ ε := by rw [isRLDP_iff, rldpCost_le_iff]

/-- **Post-processing invariance of RLDP**: if `M : W → PMF X` satisfies
$(\varepsilon, \alpha)$-RLDP, then for any `Q : X → PMF Y`, `w ↦ channelOutputPMF Q (M w)`
satisfies $(\varepsilon, \alpha)$-RLDP. -/
theorem IsRLDP.dpi_postProcess {W X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] {α : ℝ≥0∞} {M : W → PMF X} {ε : ℝ≥0∞}
    (hM : IsRLDP α M ε) (Q : X → PMF Y) :
    IsRLDP α (fun w ↦ channelOutputPMF Q (M w)) ε := by
  rw [isRLDP_iff] at hM ⊢; intro w w'
  rw [channelOutputPMF_toMeasure, channelOutputPMF_toMeasure]
  exact (renyiDiv_comp_right_le α (discreteChannelToKernel Q)).trans (hM w w')

/-- Post-processing monotonicity for `rldpCost`. -/
theorem rldpCost_postProcess_le {W X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ≥0∞) (M : W → PMF X) (Q : X → PMF Y) :
    rldpCost α (fun w ↦ channelOutputPMF Q (M w)) ≤ rldpCost α M :=
  (isRLDP_iff_rldpCost_le α _ _).1
    (((isRLDP_iff_rldpCost_le α M (rldpCost α M)).2 le_rfl).dpi_postProcess Q)

/-- Every $\varepsilon$-pure LDP mechanism (`0 ≤ ε`) satisfies $(\varepsilon, \alpha)$-RLDP
for all extended orders $\alpha \in [0, \infty]$. -/
theorem isRLDP_of_isPureDP {W X : Type*} [MeasurableSpace X] {M : W → PMF X} {ε : ℝ}
    (hε : 0 ≤ ε) (hDP : IsPureDP (· ≠ ·) (fun w x ↦ (M w x).toReal) ε) (α : ℝ≥0∞) :
    IsRLDP α M (ENNReal.ofReal ε) := by
  rw [isRLDP_iff]; intro w w'
  refine (renyiDiv_le_renyiDiv (le_top : α ≤ ∞)).trans ?_
  by_cases hww' : w = w'
  · subst hww'; rw [renyiDiv_self]; exact zero_le
  · rw [renyiDiv_top, maxDiv_le_ofReal_iff hε, Measure.le_iff]
    intro s hs
    rw [PMF.toMeasure_apply _ hs, _root_.smul_apply, smul_eq_mul, PMF.toMeasure_apply _ hs,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top (M w) x),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top (M w') x),
        ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (hDP.pointwise hww' x)
    · simp [hx]

end RLDP

/-! ### $N$-ary randomized response mechanism -/

section RandomizedResponse

private lemma randResp_denom_pos {X : Type*} [Fintype X] [Nonempty X] (ε : ℝ) :
    0 < (Fintype.card X : ℝ) + Real.exp ε - 1 := by
  have : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  linarith [Real.exp_pos ε]

private lemma randResp_sum_eq_one {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) (w : X) :
    ∑ x : X, (if x = w
      then ENNReal.ofReal (Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1))
      else ENNReal.ofReal (1 / ((Fintype.card X : ℝ) + Real.exp ε - 1))) = 1 := by
  let denom : ℝ := (Fintype.card X : ℝ) + Real.exp ε - 1
  have hdenom : 0 < denom := randResp_denom_pos ε
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w), ite_eq_left rfl]
  have herase : ∑ x ∈ Finset.univ.erase w,
      (if x = w then ENNReal.ofReal (Real.exp ε / denom) else ENNReal.ofReal (1 / denom)) =
      ENNReal.ofReal (((Fintype.card X - 1 : ℕ) : ℝ) / denom) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div]
  have hcard1 : ((Fintype.card X - 1 : ℕ) : ℝ) = (Fintype.card X : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [herase, ← ENNReal.ofReal_add (div_nonneg (Real.exp_pos ε).le hdenom.le)
      (div_nonneg (Nat.cast_nonneg _) hdenom.le), ← add_div, hcard1,
    show Real.exp ε + ((Fintype.card X : ℝ) - 1) = denom by dsimp [denom]; ring,
    div_self hdenom.ne', ENNReal.ofReal_one]

/-- The $N$-ary $\varepsilon$-LDP **randomized response mechanism** on finite nonempty `X`
(with $N = |X|$): $P(x \mid w) = \frac{e^\varepsilon}{N + e^\varepsilon - 1}$ if $x = w$, and
$\frac{1}{N + e^\varepsilon - 1}$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def randResp {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (ε : ℝ) :
    X → PMF X := fun w ↦ PMF.ofFintype
  (fun x ↦ if x = w
    then ENNReal.ofReal (Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1))
    else ENNReal.ofReal (1 / ((Fintype.card X : ℝ) + Real.exp ε - 1)))
  (randResp_sum_eq_one ε w)

/-- Definitional unfolding of `randResp` as a `PMF` weight function. -/
theorem randResp_def {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (ε : ℝ) (w : X) :
    (randResp ε w : X → ℝ≥0∞) = fun x ↦
      if x = w then ENNReal.ofReal (Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1))
      else ENNReal.ofReal (1 / ((Fintype.card X : ℝ) + Real.exp ε - 1)) := by rfl

/-- Pointwise evaluation of `randResp`. -/
theorem randResp_apply {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (ε : ℝ) (w x : X) :
    randResp ε w x =
      if x = w then ENNReal.ofReal (Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1))
      else ENNReal.ofReal (1 / ((Fintype.card X : ℝ) + Real.exp ε - 1)) := by rfl

/-- Diagonal output mass of `randResp`. -/
@[simp, grind =]
theorem randResp_apply_self {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) (w : X) : randResp ε w w =
      ENNReal.ofReal (Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1)) := by
  rw [randResp_apply, ite_eq_left rfl]

/-- Off-diagonal output mass of `randResp` for `x ≠ w`. -/
theorem randResp_apply_ne {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) {w x : X} (hxw : x ≠ w) :
    randResp ε w x = ENNReal.ofReal (1 / ((Fintype.card X : ℝ) + Real.exp ε - 1)) := by
  rw [randResp_apply, ite_eq_right hxw]

/-- Real diagonal transition probability of `randResp`. -/
theorem toReal_randResp_apply_self {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) (w : X) :
    (randResp ε w w).toReal = Real.exp ε / ((Fintype.card X : ℝ) + Real.exp ε - 1) := by
  rw [randResp_apply_self,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos ε).le (randResp_denom_pos ε).le)]

/-- Real off-diagonal transition probability of `randResp` for `x ≠ w`. -/
theorem toReal_randResp_apply_ne {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) {w x : X} (hxw : x ≠ w) :
    (randResp ε w x).toReal = 1 / ((Fintype.card X : ℝ) + Real.exp ε - 1) := by
  rw [randResp_apply_ne ε hxw,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (randResp_denom_pos ε).le)]

/-- Every transition probability of `randResp ε` is strictly positive. -/
theorem randResp_pos {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (ε : ℝ) (w x : X) :
    0 < (randResp ε w x).toReal := by
  have hdenom : 0 < (Fintype.card X : ℝ) + Real.exp ε - 1 := randResp_denom_pos ε
  by_cases hxw : x = w
  · subst hxw; rw [toReal_randResp_apply_self]; exact div_pos (Real.exp_pos ε) hdenom
  · rw [toReal_randResp_apply_ne ε hxw]; exact div_pos zero_lt_one hdenom

/-- For `0 ≤ ε`, `randResp ε` satisfies $\varepsilon$-pure local differential privacy. -/
theorem randResp_isPureDP {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {ε : ℝ}
    (hε : 0 ≤ ε) : IsPureDP (· ≠ ·) (fun w x ↦ (randResp (X := X) ε w x).toReal) ε := by
  rw [isPureDP_iff_pointwise]; intro w w' hww' x
  have hdenom : 0 < (Fintype.card X : ℝ) + Real.exp ε - 1 := randResp_denom_pos ε
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  by_cases hxw : x = w
  · subst hxw; rw [toReal_randResp_apply_self, toReal_randResp_apply_ne ε hww']
    exact le_of_eq (by ring)
  · rw [toReal_randResp_apply_ne ε hxw]
    by_cases hxw' : x = w'
    · rw [hxw', toReal_randResp_apply_self, mul_div_assoc', div_le_div_iff_of_pos_right hdenom]
      nlinarith
    · rw [toReal_randResp_apply_ne ε hxw', mul_div_assoc', mul_one,
        div_le_div_iff_of_pos_right hdenom]
      exact hexp1

/-- Crossover parameter `(N - 1) / (N + exp ε - 1)` of `randResp` lies in `[0, 1]`. -/
theorem randResp_symChannel_param_mem_Icc {X : Type*} [Fintype X] [Nonempty X] (ε : ℝ) :
    let p : ℝ := ((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X : ℝ) + Real.exp ε - 1)
    0 ≤ p ∧ p ≤ 1 := by
  have hdenom : 0 < (Fintype.card X : ℝ) + Real.exp ε - 1 := randResp_denom_pos ε
  refine ⟨div_nonneg (Nat.cast_nonneg _) hdenom.le, ?_⟩
  rw [div_le_one hdenom, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  linarith [Real.exp_pos ε]

/-- Identification of `randResp ε` with `symChannel` when `2 ≤ Fintype.card X`. -/
theorem randResp_eq_symChannel {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hcard : 2 ≤ Fintype.card X) (ε : ℝ)
    (hp0 : 0 ≤ ((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X : ℝ) + Real.exp ε - 1))
    (hp1 : ((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X : ℝ) + Real.exp ε - 1) ≤ 1) :
    randResp ε = symChannel X hcard
      (((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X : ℝ) + Real.exp ε - 1)) hp0 hp1 := by
  funext w; ext x
  have hdenom : 0 < (Fintype.card X : ℝ) + Real.exp ε - 1 := randResp_denom_pos ε
  have hcard1_pos : (0 : ℝ) < ((Fintype.card X - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card X - 1)
  have hcard1 : ((Fintype.card X - 1 : ℕ) : ℝ) = (Fintype.card X : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [randResp_apply, symChannel_apply]
  by_cases hxw : x = w
  · rw [ite_eq_left hxw, ite_eq_left hxw]; congr 1
    rw [hcard1]; field_simp [hdenom.ne']; ring
  · rw [ite_eq_right hxw, ite_eq_right hxw]; congr 1
    field_simp [hdenom.ne', hcard1_pos.ne']

/-- For `0 ≤ ε`, `randResp ε` satisfies `(ENNReal.ofReal ε, α)`-RLDP for every `α : ℝ≥0∞`. -/
theorem randResp_isRLDP {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ≥0∞) :
    IsRLDP α (randResp (X := X) ε) (ENNReal.ofReal ε) :=
  isRLDP_of_isPureDP hε (randResp_isPureDP hε) α

/-- For `0 ≤ ε`, the order-`∞` RLDP cost of `randResp ε` is at most `ENNReal.ofReal ε`. -/
theorem randResp_rldpCost_top_le {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] {ε : ℝ} (hε : 0 ≤ ε) :
    rldpCost ⊤ (randResp (X := X) ε) ≤ ENNReal.ofReal ε :=
  (isRLDP_iff_rldpCost_le ⊤ _ _).1 (randResp_isRLDP hε ⊤)

end RandomizedResponse

/-! ### Uniform block-diagonal and $k$-singular channels -/

section Channels

private lemma uniformBlockChannel_sum_eq_one (m k : ℕ) (hk : 0 < k) (x : Fin m × Fin k) :
    ∑ y : Fin m × Fin k, (if y.1 = x.1 then (k : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin m,
      ∑ _b : Fin k, (if j = x.1 then (k : ℝ≥0∞)⁻¹ else 0) = if j = x.1 then 1 else 0 := by
    intro j; by_cases hj : j = x.1
    · subst hj
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)]
    · simp [hj]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The uniform $m$-block $k$-block-diagonal channel
$Q^{(m,k)}_{Y|X} = \mathrm{diag}(U^{(k)}, \dots, U^{(k)})$ on `Fin m × Fin k`, sending `(i, a)`
uniformly to `{i} × Fin k`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformBlockChannel (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (Fin m × Fin k) → PMF (Fin m × Fin k) :=
  let _ := hm
  fun x ↦ PMF.ofFintype (fun y ↦ if y.1 = x.1 then (k : ℝ≥0∞)⁻¹ else 0)
    (uniformBlockChannel_sum_eq_one m k hk x)

/-- Definitional unfolding of `uniformBlockChannel`. -/
theorem uniformBlockChannel_def (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (x : Fin m × Fin k) :
    (uniformBlockChannel m k hm hk x : Fin m × Fin k → ℝ≥0∞) =
      fun y ↦ if y.1 = x.1 then (k : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `uniformBlockChannel`. -/
theorem uniformBlockChannel_apply (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (x y : Fin m × Fin k) :
    uniformBlockChannel m k hm hk x y = if y.1 = x.1 then (k : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Within-block transition probability of `uniformBlockChannel` equals `(k : ℝ≥0∞)⁻¹`. -/
@[simp, grind =]
theorem uniformBlockChannel_apply_same (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (i : Fin m)
    (a b : Fin k) : uniformBlockChannel m k hm hk (i, a) (i, b) = (k : ℝ≥0∞)⁻¹ := by
  rw [uniformBlockChannel_apply, ite_eq_left rfl]

/-- Cross-block transition probability of `uniformBlockChannel` vanishes. -/
theorem uniformBlockChannel_apply_ne (m k : ℕ) (hm : 0 < m) (hk : 0 < k) {i j : Fin m}
    (hij : j ≠ i) (a b : Fin k) : uniformBlockChannel m k hm hk (i, a) (j, b) = 0 := by
  rw [uniformBlockChannel_apply, ite_eq_right hij]

/-- Real within-block transition probability of `uniformBlockChannel` equals `(k : ℝ)⁻¹`. -/
theorem toReal_uniformBlockChannel_apply_same (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (i : Fin m)
    (a b : Fin k) : (uniformBlockChannel m k hm hk (i, a) (i, b)).toReal = (k : ℝ)⁻¹ := by
  rw [uniformBlockChannel_apply_same, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real cross-block transition probability of `uniformBlockChannel` vanishes. -/
theorem toReal_uniformBlockChannel_apply_ne (m k : ℕ) (hm : 0 < m) (hk : 0 < k) {i j : Fin m}
    (hij : j ≠ i) (a b : Fin k) :
    (uniformBlockChannel m k hm hk (i, a) (j, b)).toReal = 0 := by
  rw [uniformBlockChannel_apply_ne m k hm hk hij, ENNReal.toReal_zero]

/-- Output marginalization formula for `uniformBlockChannel`: the pushed-forward mass at `(i, b)`
equals the block average `(∑ a : Fin k, (P (i, a)).toReal) / k`. -/
theorem uniformBlockChannel_channelOutputPMF_apply (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (P : PMF (Fin m × Fin k)) (i : Fin m) (b : Fin k) :
    ((channelOutputPMF (uniformBlockChannel m k hm hk) P) (i, b)).toReal =
      (∑ a : Fin k, (P (i, a)).toReal) / (k : ℝ) := by
  rw [channelOutputPMF_apply, Fintype.sum_prod_type]
  have hrow : ∀ j : Fin m,
      (∑ a : Fin k, (uniformBlockChannel m k hm hk (j, a) (i, b)).toReal * (P (j, a)).toReal) =
        if j = i then (∑ a : Fin k, (P (i, a)).toReal) / (k : ℝ) else 0 := by
    intro j; by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl]
      simp_rw [toReal_uniformBlockChannel_apply_same]; rw [← Finset.mul_sum, div_eq_inv_mul]
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [toReal_uniformBlockChannel_apply_ne m k hm hk (Ne.symm hj), zero_mul]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A discrete channel `W : X → PMF Y` is **block-diagonal** with respect to block maps
`inBlock : X → ι` and `outBlock : Y → ι` if there exist at least two distinct nonempty input
blocks and every positive transition `0 < W x y` satisfies `outBlock y = inBlock x`. -/
@[nolint defsWithUnderscore]
def IsBlockDiagonalChannel {X Y ι : Type*} (W : X → PMF Y) (inBlock : X → ι)
    (outBlock : Y → ι) : Prop :=
  (∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ (∃ x₁ : X, inBlock x₁ = i₁) ∧ (∃ x₂ : X, inBlock x₂ = i₂)) ∧
    ∀ x : X, ∀ y : Y, 0 < W x y → outBlock y = inBlock x

/-- Definitional unfolding of `IsBlockDiagonalChannel`. -/
theorem isBlockDiagonalChannel_def {X Y ι : Type*} (W : X → PMF Y) (inBlock : X → ι)
    (outBlock : Y → ι) :
    IsBlockDiagonalChannel W inBlock outBlock =
      ((∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ (∃ x₁ : X, inBlock x₁ = i₁) ∧ (∃ x₂ : X, inBlock x₂ = i₂)) ∧
        ∀ x : X, ∀ y : Y, 0 < W x y → outBlock y = inBlock x) := by rfl

/-- Characterization of `IsBlockDiagonalChannel`. -/
@[simp, grind =]
theorem isBlockDiagonalChannel_iff {X Y ι : Type*} (W : X → PMF Y) (inBlock : X → ι)
    (outBlock : Y → ι) :
    IsBlockDiagonalChannel W inBlock outBlock ↔
      (∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ (∃ x₁ : X, inBlock x₁ = i₁) ∧ (∃ x₂ : X, inBlock x₂ = i₂)) ∧
        ∀ x : X, ∀ y : Y, 0 < W x y → outBlock y = inBlock x := by rfl

/-- Every block-diagonal channel has two input symbols with disjoint output supports. -/
theorem IsBlockDiagonalChannel.exists_disjoint_support {X Y ι : Type*} {W : X → PMF Y}
    {inBlock : X → ι} {outBlock : Y → ι} (hW : IsBlockDiagonalChannel W inBlock outBlock) :
    ∃ x₁ x₂ : X, Disjoint (W x₁).support (W x₂).support := by
  obtain ⟨⟨i₁, i₂, hi, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, hdiag⟩ := (isBlockDiagonalChannel_iff _ _ _).1 hW
  refine ⟨x₁, x₂, Set.disjoint_left.2 fun y hy₁ hy₂ ↦ hi (hx₁.symm.trans ?_)⟩
  have h1 := hdiag x₁ y (pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x₁) y).1 hy₁))
  have h2 := hdiag x₂ y (pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x₂) y).1 hy₂))
  exact h1.symm.trans (h2.trans hx₂)

/-- For `2 ≤ m`, `uniformBlockChannel m k hm hk` is block-diagonal with respect to `Prod.fst`. -/
theorem uniformBlockChannel_isBlockDiagonal (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hm2 : 2 ≤ m) :
    IsBlockDiagonalChannel (uniformBlockChannel m k hm hk) Prod.fst Prod.fst := by
  rw [isBlockDiagonalChannel_iff]
  refine ⟨⟨⟨0, hm⟩, ⟨1, hm2⟩, by simp [Fin.ext_iff], ⟨(⟨0, hm⟩, ⟨0, hk⟩), rfl⟩,
    ⟨(⟨1, hm2⟩, ⟨0, hk⟩), rfl⟩⟩, fun x y hy ↦ ?_⟩
  rw [uniformBlockChannel_apply] at hy
  by_contra hne; rw [ite_eq_right hne] at hy; exact lt_irrefl 0 hy

/-- A square $N \times N$ discrete channel `W : Fin N → PMF (Fin N)` is **$k$-singular** if every
entry `W x y` equals either `(k : ℝ≥0∞)⁻¹` or `0`. -/
@[nolint defsWithUnderscore]
def IsKSingularChannel {N : ℕ} (k : ℕ) (W : Fin N → PMF (Fin N)) : Prop :=
  ∀ x y : Fin N, W x y = (k : ℝ≥0∞)⁻¹ ∨ W x y = 0

/-- Definitional unfolding of `IsKSingularChannel`. -/
theorem isKSingularChannel_def {N : ℕ} (k : ℕ) (W : Fin N → PMF (Fin N)) :
    IsKSingularChannel k W = ∀ x y : Fin N, W x y = (k : ℝ≥0∞)⁻¹ ∨ W x y = 0 := by rfl

/-- Characterization of `IsKSingularChannel`. -/
@[simp, grind =]
theorem isKSingularChannel_iff {N : ℕ} (k : ℕ) (W : Fin N → PMF (Fin N)) :
    IsKSingularChannel k W ↔ ∀ x y : Fin N, W x y = (k : ℝ≥0∞)⁻¹ ∨ W x y = 0 := by rfl

/-- Every row of a $k$-singular channel (`0 < k`) has support cardinality exactly `k`. -/
theorem isKSingularChannel_support_card {N k : ℕ} (hk : 0 < k) {W : Fin N → PMF (Fin N)}
    (hW : IsKSingularChannel k W) (x : Fin N) :
    (Finset.univ.filter (fun y : Fin N ↦ W x y ≠ 0)).card = k := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun y : Fin N ↦ W x y ≠ 0)
  have hsum_one : ∑ y : Fin N, W x y = 1 :=
    (tsum_fintype (fun y : Fin N ↦ W x y)).symm.trans (W x).tsum_coe
  have hsplit : ∑ y ∈ S, W x y + ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ W x y ≠ 0), W x y = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ W x y ≠ 0), hsum_one]
  have hzero : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ W x y ≠ 0), W x y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hy
  have hS : ∑ y ∈ S, W x y = (S.card : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun y hy ↦ ((isKSingularChannel_iff k W).1 hW x y).resolve_right
      (Finset.mem_filter.mp hy).2, Finset.sum_const, nsmul_eq_mul]
  have hprod : (S.card : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ = 1 := by rwa [hzero, add_zero, hS] at hsplit
  have hmul := congrArg (· * (k : ℝ≥0∞)) hprod
  rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
    mul_one, one_mul] at hmul
  exact_mod_cast hmul

end Channels

end Papers.arxiv_2501_11473
