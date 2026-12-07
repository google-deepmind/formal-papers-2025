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

public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.Divergence.Contraction.FAlpha
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import Papers.arxiv_2501_11473.Defs

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditions for Unit Rényi Contraction, Maximal Correlation, and Confusion Graphs

Formalization of preliminary divergence and data-processing bridges, the disjoint-support
no-contraction criterion for discrete channels (via Hirschfeld–Gebelein–Rényi maximal correlation,
Pearson $\chi^2$ contraction, and the constructive full-support perturbation limit on `Fin N`),
the confusion-graph characterization, and block-diagonal / $k$-singular channel examples from
`arXiv:2501.11473v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `paper_hockeyStick_pmf_eq`, `hockeyStickDivReal_one_eq_paperTV`, `fDiv_channelKernel_le`,
  `fAlphaDiv_channelKernel_le`, `renyiDiv_channelKernel_le`, `renyiDiv_one_eq_fAlphaDiv_one`,
  `renyiContractionCoeff_channelKernel_le_one`, `tvContractionCoeff_channelKernel_le_one`,
  `renyiDiv_toReal_eq_fAlphaDiv_of_one_lt`, `renyiDiv_toReal_eq_fAlphaDiv_of_lt_one`,
  `fAlpha_to_renyi_subcritical_counterexample`.
* `eta_alpha_eq_one_of_disjoint_support`, `maximalCorrelation`, `channelMaxCorrSq`,
  `maximalCorrelation_le_one`, `channelMaxCorrSq_le_one`,
  `exists_pair_pmf_maximalCorrelation_eq_one`, `channelMaxCorrSq_eq_one_of_disjoint_support`,
  `chiSqContractionCoeff_eq_one_of_disjoint_support`.
* `perturbedSinglePMF`, `perturbedPairPMF`, `tendsto_renyiDiv_ratio_perturbedPMF`,
  `eta_alpha_eq_one_of_perturbed_limit`.
* `eta_alpha_eq_one_of_incomplete_confusionGraph`, `exampleChannelP`, `exampleChannelQ`,
  `IsBlockDiagonalChannel.renyiContractionCoeff_eq_one`, `starKSingular4`, `fanoKSingular7`,
  `uniformBlockChannel_renyiContractionCoeff_eq_one`, `fanoKSingular7_complete_confusionGraph`,
  `fanoKSingular7_col_sum`, `kSingular_partitioned_renyiContractionCoeff_eq_one`,
  `kSingular_contraction_lt_one_counterexample`.

## Source correspondence

From `arXiv:2501.11473v4`:
* `sections/prelim.tex`: divergence formulas, DPI bounds, Rényi–$f_\alpha$ bridges.
* `sections/generalcondition.tex`: disjoint-support no-contraction,
  maximal correlation, confusion graph equivalence, block-diagonal and $k$-singular examples.
* `sections/appendix.tex`: full-support perturbation limit on `Fin N`.

## Formalization Notes

1. `sections/prelim.tex` (Definition 1, lines 10–24, Eq. (4)): for $0 < \alpha < 1$,
   $H_\alpha(P \Vert Q) = 1 - D_{f_\alpha}(P \Vert Q)$ (`renyiDiv_toReal_eq_fAlphaDiv_of_lt_one`),
   whereas `+ 1` inside `log` is negative (`fAlpha_to_renyi_subcritical_counterexample`).
2. `sections/generalcondition.tex` (Example 5, lines 48–71): $k$-singular channels with
   $k \le N / 2$ satisfy $\eta_\alpha = 1$ when block-diagonal
   (`IsBlockDiagonalChannel.renyiContractionCoeff_eq_one`) or doubly stochastic with
   equal-or-disjoint supports (`kSingular_partitioned_renyiContractionCoeff_eq_one`), whereas
   `starKSingular4` has $\eta_\alpha \le 1 / 2 < 1$ ($\alpha \le 1$) and `fanoKSingular7` is
   doubly stochastic (`fanoKSingular7_col_sum`) with complete confusion graph.
-/

public section

namespace Papers.arxiv_2501_11473

open Filter InformationTheory PaperLib.InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Preliminary divergence identities, data processing, and Rényi–$f_\alpha$ bridges -/

section Preliminaries

/-- Finite-alphabet $\ell^1$ representation of the $E_\gamma$-divergence (`0 < γ`) on `PMF X`. -/
theorem paper_hockeyStick_pmf_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) {γ : ℝ} (hγ : 0 < γ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure =
      (1 / 2 : ℝ) * (∑ x : X, |(P x).toReal - γ * (Q x).toReal|) - (1 / 2 : ℝ) * |1 - γ| :=
  hockeyStickDivReal_pmf P Q hγ.le

/-- At parameter `γ = 1`, the $E_\gamma$-divergence equals normalized total variation `paperTV`. -/
theorem hockeyStickDivReal_one_eq_paperTV {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    hockeyStickDivReal 1 μ ν = paperTV μ ν := (paperTV_eq_hockeyStickDivReal_one μ ν).symm

section KernelDPI

variable {X Y : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]

/-- Data processing inequality for Csiszár $f$-divergences through `channelKernel W`. -/
theorem fDiv_channelKernel_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (W : X → PMF Y) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv f (channelKernel W ∘ₘ μ) (channelKernel W ∘ₘ ν) ≤ fDiv f μ ν :=
  fDiv_comp_right_le hf hf1 μ ν (channelKernel W)

/-- Data processing inequality for $f_\alpha$-divergences (`0 < α`) through `channelKernel W`. -/
theorem fAlphaDiv_channelKernel_le {α : ℝ} (hα : 0 < α) (W : X → PMF Y) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fAlphaDiv α (channelKernel W ∘ₘ μ) (channelKernel W ∘ₘ ν) ≤ fAlphaDiv α μ ν := by
  rw [fAlphaDiv_def, fAlphaDiv_def]
  exact fDiv_channelKernel_le (convexOn_fAlphaGen hα) (fAlphaGen_one hα) W μ ν

/-- Data processing inequality for extended-order Rényi divergences through `channelKernel W`. -/
theorem renyiDiv_channelKernel_le (α : ℝ≥0∞) (W : X → PMF Y) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv α (channelKernel W ∘ₘ μ) (channelKernel W ∘ₘ ν) ≤ renyiDiv α μ ν :=
  renyiDiv_comp_right_le α (channelKernel W)

/-- Unconstrained Rényi contraction coefficient upper bound `≤ 1` on `simplexMeasures X`. -/
theorem renyiContractionCoeff_channelKernel_le_one (α : ℝ≥0∞) (W : X → PMF Y) :
    renyiContractionCoeff α (channelKernel W) (simplexMeasures X) ≤ 1 :=
  renyiContractionCoeff_le_one α (channelKernel W) fun _ hP ↦ (mem_simplexMeasures_iff _).1 hP

/-- Unconstrained TV contraction coefficient upper bound `≤ 1` on `simplexMeasures X`. -/
theorem tvContractionCoeff_channelKernel_le_one (W : X → PMF Y) :
    tvContractionCoeff (channelKernel W) (simplexMeasures X) ≤ 1 :=
  tvContractionCoeff_le_one (channelKernel W) fun _ hP ↦ (mem_simplexMeasures_iff _).1 hP

end KernelDPI

/-- Supercritical (`1 < α`) real-valued monotone transform expressing `renyiDiv` via `fAlphaDiv`. -/
theorem renyiDiv_toReal_eq_fAlphaDiv_of_one_lt {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 1 < α) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : fAlphaDiv α μ ν ≠ ⊤) : (renyiDiv (ENNReal.ofReal α) μ ν).toReal =
      (α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1) := by
  rw [renyiDiv_ofReal_eq_of_one_lt hα μ ν hfin]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα.le))
    (Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)])))

/-- At critical order `α = 1`, `renyiDiv 1 μ ν` and `fAlphaDiv 1 μ ν` both equal `klDiv μ ν`. -/
theorem renyiDiv_one_eq_fAlphaDiv_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv 1 μ ν = fAlphaDiv 1 μ ν ∧ fAlphaDiv 1 μ ν = klDiv μ ν :=
  ⟨(renyiDiv_one μ ν).trans (fAlphaDiv_one_eq_klDiv μ ν).symm, fAlphaDiv_one_eq_klDiv μ ν⟩

/-- Subcritical (`0 < α < 1`) real-valued monotone transform expressing `renyiDiv` via
`1 - (fAlphaDiv α μ ν).toReal` for probability measures `μ ≪ ν`. -/
theorem renyiDiv_toReal_eq_fAlphaDiv_of_lt_one {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) : (renyiDiv (ENNReal.ofReal α) μ ν).toReal =
      (α - 1)⁻¹ * Real.log (1 - (fAlphaDiv α μ ν).toReal) := by
  rw [renyiDiv_ofReal_eq_of_lt_one hα₀ hα₁ μ ν hμν]
  have hsum := fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one hα₀ hα₁ μ ν hμν
  have hf_top : fAlphaDiv α μ ν ≠ ⊤ := ((hsum ▸ le_self_add).trans_lt ENNReal.one_lt_top).ne
  have hH_top : hellingerIntegral α μ ν ≠ ⊤ := ((hsum ▸ le_add_self).trans_lt ENNReal.one_lt_top).ne
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hf_top hH_top, ENNReal.toReal_one] at htr
  have hH_ne0 : hellingerIntegral α μ ν ≠ 0 := fun h0 ↦ by
    obtain ⟨S, _, hμS, hνSc⟩ := (hellingerIntegral_eq_zero_iff hα₀.le hα₁.le).1 h0
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (union_compl_self S ▸ measure_union_null hμS (hμν hνSc)))
  have hpos : 0 < 1 - (fAlphaDiv α μ ν).toReal := by linarith [ENNReal.toReal_pos hH_ne0 hH_top]
  exact ENNReal.toReal_ofReal (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hα₁.le))
    (Real.log_nonpos hpos.le (by linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)])))

/-- Subcritical counterexample on `Bool` (`α = 1 / 2`): for strictly positive Bernoulli `PMF`s
`P = Bernoulli(3 / 4)` and `Q = Bernoulli(1 / 2)`, `(α - 1)⁻¹ * log (D_{f_α}(P ‖ Q) + 1) < 0`
whereas `renyiDiv` is strictly positive and equals `(α - 1)⁻¹ * log (1 - D_{f_α}(P ‖ Q))`. -/
theorem fAlpha_to_renyi_subcritical_counterexample :
    ∃ (α : ℝ) (P Q : PMF Bool), α = 1 / 2 ∧ 0 < α ∧ α < 1 ∧ (∀ b : Bool, 0 < P b ∧ 0 < Q b) ∧
      (α - 1)⁻¹ * Real.log ((fAlphaDiv α P.toMeasure Q.toMeasure).toReal + 1) < 0 ∧
      0 < (renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure).toReal ∧
      (renyiDiv (ENNReal.ofReal α) P.toMeasure Q.toMeasure).toReal =
        (α - 1)⁻¹ * Real.log (1 - (fAlphaDiv α P.toMeasure Q.toMeasure).toReal) := by
  have hP_sum : ∑ b : Bool, (if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) = 1 := by
    rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hQ_sum : ∑ _ : Bool, ENNReal.ofReal (1 / 2) = 1 := by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let P : PMF Bool := PMF.ofFintype
    (fun b ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) hP_sum
  let Q : PMF Bool := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) hQ_sum
  have hPpos : ∀ b : Bool, 0 < P b := fun b ↦ by
    change 0 < if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)
    cases b <;> exact ENNReal.ofReal_pos.2 (by norm_num)
  have hQpos : ∀ b : Bool, 0 < Q b := fun _ ↦ ENNReal.ofReal_pos.2 (by norm_num)
  have hPQ_ac : P.toMeasure ≪ Q.toMeasure :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
      rw [PMF.toMeasure_apply_singleton Q b (measurableSet_singleton b)]; exact (hQpos b).ne'
  have hPQ_ne : P.toMeasure ≠ Q.toMeasure := fun heq ↦ by
    have h := congrArg (fun μ : Measure Bool ↦ μ {true}) heq
    rw [PMF.toMeasure_apply_singleton P true (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton Q true (measurableSet_singleton true)] at h
    have hr := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h; norm_num at hr
  have hfin : renyiDiv (ENNReal.ofReal (1 / 2 : ℝ)) P.toMeasure Q.toMeasure ≠ ⊤ := by
    rw [renyiDiv_ofReal_eq_of_lt_one (by norm_num) (by norm_num) P.toMeasure Q.toMeasure hPQ_ac]
    exact ENNReal.ofReal_ne_top
  have hdiv_pos : 0 < (renyiDiv (ENNReal.ofReal (1 / 2 : ℝ)) P.toMeasure Q.toMeasure).toReal :=
    ENNReal.toReal_pos (mt (renyiDiv_eq_zero_iff (by norm_num)).1 hPQ_ne) hfin
  have hbridge := renyiDiv_toReal_eq_fAlphaDiv_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) P.toMeasure Q.toMeasure hPQ_ac
  have hf_pos : 0 < (fAlphaDiv (1 / 2) P.toMeasure Q.toMeasure).toReal := by
    by_contra hle; linarith [show (renyiDiv (ENNReal.ofReal (1 / 2)) P.toMeasure
      Q.toMeasure).toReal = 0 by rw [hbridge, le_antisymm (not_lt.1 hle) ENNReal.toReal_nonneg,
        sub_zero, Real.log_one, mul_zero]]
  exact ⟨1 / 2, P, Q, rfl, by norm_num, by norm_num, fun b ↦ ⟨hPpos b, hQpos b⟩,
    mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by linarith)), hdiv_pos, hbridge⟩

end Preliminaries

/-! ### Disjoint-support no-contraction and Hirschfeld–Gebelein–Rényi maximal correlation -/

section MaximalCorrelation

/-- Whenever `W : X → PMF Y` admits two input symbols with disjoint output supports, its
unconstrained Rényi contraction coefficient equals `1` for every `0 < α`. -/
theorem eta_alpha_eq_one_of_disjoint_support {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] {α : ℝ≥0∞}
    (hα : 0 < α) (W : X → PMF Y) (hdisj : ∃ x x' : X, Disjoint (W x).support (W x').support) :
    renyiContractionCoeff α (channelKernel W) (simplexMeasures X) = 1 := by
  rw [channelKernel_def, simplexMeasures_def]
  exact renyiContractionCoeff_eq_one_of_disjoint_support hα W hdisj

section FiniteMaxCorr

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Hirschfeld–Gebelein–Rényi maximal correlation $\rho_m(X; Y)$ of `P : PMF X` and `W : X → PMF Y`
as the supremum of $\mathbb{E}[f(X)g(Y)]$ over standardized `f, g` (guarded by `insert 0`). -/
@[nolint defsWithUnderscore]
noncomputable def maximalCorrelation (W : X → PMF Y) (P : PMF X) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ (f : X → ℝ) (g : Y → ℝ),
    (∑ x : X, (P x).toReal * f x = 0) ∧ (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y = 0) ∧
    (∑ x : X, (P x).toReal * f x ^ 2 = 1) ∧
    (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y ^ 2 = 1) ∧
    r = ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * f x * g y})

/-- Definitional unfolding of `maximalCorrelation`. -/
theorem maximalCorrelation_def (W : X → PMF Y) (P : PMF X) :
    maximalCorrelation W P = sSup (insert 0 {r : ℝ | ∃ (f : X → ℝ) (g : Y → ℝ),
      (∑ x : X, (P x).toReal * f x = 0) ∧ (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y = 0) ∧
      (∑ x : X, (P x).toReal * f x ^ 2 = 1) ∧
      (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y ^ 2 = 1) ∧
      r = ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * f x * g y}) := by rfl

/-- Squared channel maximal correlation $s(P_{Y|X}) = \sup_{P_X} \rho_m^2(X; Y)$. -/
@[nolint defsWithUnderscore]
noncomputable def channelMaxCorrSq (W : X → PMF Y) : ℝ :=
  sSup (Set.range fun P : PMF X ↦ maximalCorrelation W P ^ 2)

/-- Definitional unfolding of `channelMaxCorrSq`. -/
theorem channelMaxCorrSq_def (W : X → PMF Y) :
    channelMaxCorrSq W = sSup (Set.range fun P : PMF X ↦ maximalCorrelation W P ^ 2) := by rfl

private def corrSet (W : X → PMF Y) (P : PMF X) : Set ℝ :=
  insert 0 {r : ℝ | ∃ (f : X → ℝ) (g : Y → ℝ),
    (∑ x : X, (P x).toReal * f x = 0) ∧ (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y = 0) ∧
    (∑ x : X, (P x).toReal * f x ^ 2 = 1) ∧
    (∑ y : Y, ((channelOutputPMF W P) y).toReal * g y ^ 2 = 1) ∧
    r = ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * f x * g y}

private lemma corrSet_le_one (W : X → PMF Y) (P : PMF X) : ∀ r ∈ corrSet W P, r ≤ 1 := by
  rintro r (rfl | ⟨f, g, _, _, hf2, hg2, rfl⟩)
  · norm_num
  · have hpt : ∀ (x : X) (y : Y), (P x).toReal * (W x y).toReal * f x * g y ≤ (1 / 2 : ℝ) *
        ((P x).toReal * f x ^ 2 * (W x y).toReal + (W x y).toReal * (P x).toReal * g y ^ 2) :=
      fun x y ↦ by
        have hw : 0 ≤ (P x).toReal * (W x y).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have hfg : f x * g y ≤ (f x ^ 2 + g y ^ 2) / 2 := by nlinarith [sq_nonneg (f x - g y)]
        linarith [mul_le_mul_of_nonneg_left hfg hw]
    have hsum1 : ∑ x : X, ∑ y : Y, (P x).toReal * f x ^ 2 * (W x y).toReal = 1 := by
      simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, hf2]
    have hsum2 : ∑ x : X, ∑ y : Y, (W x y).toReal * (P x).toReal * g y ^ 2 = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ← channelOutputPMF_apply, hg2]
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y).trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; linarith

@[simp]
theorem maximalCorrelation_nonneg (W : X → PMF Y) (P : PMF X) : 0 ≤ maximalCorrelation W P := by
  rw [maximalCorrelation_def]; exact le_csSup ⟨1, corrSet_le_one W P⟩ (Set.mem_insert 0 _)

@[simp, grind =]
theorem maximalCorrelation_pure (W : X → PMF Y) (x₀ : X) :
    maximalCorrelation W (PMF.pure x₀) = 0 := by
  classical
  have hp : ∀ h : X → ℝ, ∑ x : X, (PMF.pure x₀ x).toReal * h x = h x₀ := fun h ↦ by
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
      (fun hc ↦ absurd (Finset.mem_univ x₀) hc)]; simp
  refine le_antisymm ?_ (maximalCorrelation_nonneg W (PMF.pure x₀))
  rw [maximalCorrelation_def]; refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨f, _, hf1, _, hf2, _, _⟩)
  · rfl
  · rw [hp] at hf1 hf2; rw [hf1] at hf2; norm_num at hf2

/-- Cauchy–Schwarz bounds `0 ≤ maximalCorrelation W P` and `maximalCorrelation W P ≤ 1`. -/
theorem maximalCorrelation_le_one (W : X → PMF Y) (P : PMF X) :
    0 ≤ maximalCorrelation W P ∧ maximalCorrelation W P ≤ 1 :=
  ⟨maximalCorrelation_nonneg W P, by
    rw [maximalCorrelation_def]; exact csSup_le (Set.insert_nonempty 0 _) (corrSet_le_one W P)⟩

@[simp]
theorem channelMaxCorrSq_nonneg (W : X → PMF Y) : 0 ≤ channelMaxCorrSq W := by
  rw [channelMaxCorrSq_def]
  exact Real.sSup_nonneg fun r ⟨P, hP⟩ ↦ hP ▸ sq_nonneg (maximalCorrelation W P)

/-- Squared channel maximal correlation `channelMaxCorrSq W` is bounded above by `1`. -/
theorem channelMaxCorrSq_le_one (W : X → PMF Y) : channelMaxCorrSq W ≤ 1 := by
  rw [channelMaxCorrSq_def]; exact Real.sSup_le (fun r ⟨P, hP⟩ ↦ by
    subst hP; have ⟨h0, h1⟩ := maximalCorrelation_le_one W P; nlinarith) zero_le_one

/-- If `W x₁` and `W x₂` have disjoint supports, the uniform pair distribution
$P = \frac{1}{2}\delta_{x_1} + \frac{1}{2}\delta_{x_2}$ achieves `maximalCorrelation W P = 1`. -/
theorem exists_pair_pmf_maximalCorrelation_eq_one [MeasurableSpace X] [MeasurableSingletonClass X]
    (W : X → PMF Y) {x₁ x₂ : X} (hdisj : Disjoint (W x₁).support (W x₂).support) :
    ∃ P : PMF X, P.toMeasure =
        ENNReal.ofReal (1 / 2) • Measure.dirac x₁ + ENNReal.ofReal (1 / 2) • Measure.dirac x₂ ∧
      maximalCorrelation W P = 1 := by
  classical
  have hne : x₁ ≠ x₂ := fun h ↦
    (W x₁).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj))
  have hsum : ∑ x : X, (if x = x₁ then (2 : ℝ≥0∞)⁻¹ else if x = x₂ then 2⁻¹ else 0) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁), ite_eq_left rfl,
      ← Finset.add_sum_erase (Finset.univ.erase x₁) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ x₂⟩), ite_eq_right hne.symm, ite_eq_left rfl,
      Finset.sum_eq_zero fun x hx ↦ by
        rw [ite_eq_right (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
          ite_eq_right (Finset.mem_erase.1 hx).1], add_zero, ENNReal.inv_two_add_inv_two]
  let P : PMF X := PMF.ofFintype
    (fun x ↦ if x = x₁ then (2 : ℝ≥0∞)⁻¹ else if x = x₂ then 2⁻¹ else 0) hsum
  have hP_real : ∀ x : X, (P x).toReal = if x = x₁ then 1 / 2 else if x = x₂ then 1 / 2 else 0 := by
    intro x; change (if x = x₁ then (2 : ℝ≥0∞)⁻¹ else if x = x₂ then 2⁻¹ else 0).toReal = _
    split_ifs <;> norm_num
  have hsum_pair : ∀ φ : X → ℝ, ∑ x : X, (P x).toReal * φ x = (1 / 2) * φ x₁ + (1 / 2) * φ x₂ := by
    intro φ; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁),
      ← Finset.add_sum_erase (Finset.univ.erase x₁) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ x₂⟩),
      Finset.sum_eq_zero fun x hx ↦ by
        rw [hP_real, ite_eq_right (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
          ite_eq_right (Finset.mem_erase.1 hx).1, zero_mul],
      add_zero, hP_real, ite_eq_left rfl, hP_real, ite_eq_right hne.symm, ite_eq_left rfl]
  have hP_meas : P.toMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac x₁ + ENNReal.ofReal (1 / 2) • Measure.dirac x₂ := by
    ext s _; rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
      ← sum_measure_singleton]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton P x (measurableSet_singleton x), _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x),
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    change (if x = x₁ then (2 : ℝ≥0∞)⁻¹ else if x = x₂ then 2⁻¹ else 0) = _
    rcases eq_or_ne x x₁ with rfl | hx1
    · simp [hne.symm]
    · rcases eq_or_ne x x₂ with rfl | hx2
      · simp [hx1, hne]
      · simp [hx1, hx2, Ne.symm hx1, Ne.symm hx2]
  refine ⟨P, hP_meas, le_antisymm (maximalCorrelation_le_one W P).2 ?_⟩
  let f : X → ℝ := fun x ↦ if x = x₁ then 1 else if x = x₂ then -1 else 0
  let g : Y → ℝ := fun y ↦ if y ∈ (W x₁).support then 1 else -1
  have hW1_g : ∀ y : Y, (W x₁ y).toReal * g y = (W x₁ y).toReal := fun y ↦ by
    dsimp [g]; by_cases hy : y ∈ (W x₁).support
    · rw [ite_eq_left hy, mul_one]
    · simp [not_ne_iff.1 ((PMF.mem_support_iff (W x₁) y).not.1 hy)]
  have hW2_g : ∀ y : Y, (W x₂ y).toReal * g y = -(W x₂ y).toReal := fun y ↦ by
    dsimp [g]; by_cases hy : y ∈ (W x₁).support
    · simp [not_ne_iff.1 ((PMF.mem_support_iff (W x₂) y).not.1 (Set.disjoint_left.1 hdisj hy))]
    · rw [ite_eq_right hy, mul_neg_one]
  have hf1 : ∑ x : X, (P x).toReal * f x = 0 := by rw [hsum_pair]; simp [f, hne.symm]
  have hf2 : ∑ x : X, (P x).toReal * f x ^ 2 = 1 := by
    rw [hsum_pair]; dsimp [f]
    rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]; norm_num
  have hg1 : ∑ y : Y, ((channelOutputPMF W P) y).toReal * g y = 0 := by
    have hpt : ∀ y : Y, ((channelOutputPMF W P) y).toReal * g y =
        (1 / 2 : ℝ) * (W x₁ y).toReal - (1 / 2 : ℝ) * (W x₂ y).toReal := fun y ↦ by
      rw [channelOutputPMF_apply]; have hpy := hsum_pair (fun x ↦ (W x y).toReal)
      simp_rw [mul_comm ((W _ y).toReal)]; rw [hpy, add_mul, mul_assoc, hW1_g, mul_assoc, hW2_g]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, (W _).sum_toReal_eq_one]; norm_num
  have hg2 : ∑ y : Y, ((channelOutputPMF W P) y).toReal * g y ^ 2 = 1 := by
    have hgsq : ∀ y : Y, g y ^ 2 = 1 := fun y ↦ by dsimp [g]; split_ifs <;> norm_num
    simp_rw [hgsq, mul_one, (channelOutputPMF W P).sum_toReal_eq_one]
  have hcorr : ∑ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * f x * g y = 1 := by
    have hpt : ∀ x : X, ∑ y : Y, (P x).toReal * (W x y).toReal * f x * g y =
        (P x).toReal * (f x * ∑ y : Y, (W x y).toReal * g y) := fun x ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hpt]; rw [hsum_pair]
    simp only [f, ite_true, ite_eq_right hne.symm, one_mul, neg_one_mul, hW1_g, hW2_g,
      Finset.sum_neg_distrib, (W _).sum_toReal_eq_one]; norm_num
  rw [maximalCorrelation_def]
  exact le_csSup ⟨1, corrSet_le_one W P⟩
    (Set.mem_insert_of_mem 0 ⟨f, g, hf1, hg1, hf2, hg2, hcorr.symm⟩)

/-- Whenever `W` admits two input symbols with disjoint output supports, its squared maximal
correlation `channelMaxCorrSq W` equals `1`. -/
theorem channelMaxCorrSq_eq_one_of_disjoint_support (W : X → PMF Y)
    (hdisj : ∃ x₁ x₂ : X, Disjoint (W x₁).support (W x₂).support) : channelMaxCorrSq W = 1 := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₁, x₂, h⟩ := hdisj; obtain ⟨P, _, hP1⟩ := exists_pair_pmf_maximalCorrelation_eq_one W h
  refine le_antisymm (channelMaxCorrSq_le_one W) ?_; rw [channelMaxCorrSq_def]
  have hbdd : BddAbove (Set.range fun Q : PMF X ↦ maximalCorrelation W Q ^ 2) :=
    ⟨1, by rintro r ⟨Q, rfl⟩; have ⟨h0, h1⟩ := maximalCorrelation_le_one W Q; nlinarith⟩
  calc (1 : ℝ) = maximalCorrelation W P ^ 2 := by rw [hP1]; norm_num
    _ ≤ sSup (Set.range fun Q : PMF X ↦ maximalCorrelation W Q ^ 2) := le_csSup hbdd ⟨P, rfl⟩

end FiniteMaxCorr

/-- Whenever `W` admits two input symbols with disjoint output supports, its Pearson $\chi^2$
contraction coefficient `fDivContractionCoeff (fun t ↦ (t - 1) ^ 2)` on `simplexMeasures X`
equals `1`. -/
theorem chiSqContractionCoeff_eq_one_of_disjoint_support {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : X → PMF Y) (hdisj : ∃ x₁ x₂ : X, Disjoint (W x₁).support (W x₂).support) :
    fDivContractionCoeff (fun t : ℝ ↦ (t - 1) ^ 2) (channelKernel W) (simplexMeasures X) = 1 := by
  obtain ⟨x₁, x₂, hdisj⟩ := hdisj
  have hx_ne : x₁ ≠ x₂ := fun h ↦
    (W x₁).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj))
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  refine le_antisymm (fDivContractionCoeff_le_one hcvx (by simp) (channelKernel W)
    fun _ hP ↦ (mem_simplexMeasures_iff _).1 hP) ?_
  let P₀ : Measure X := Measure.dirac x₁
  let Q₀ : Measure X :=
    ENNReal.ofReal (1 / 2) • Measure.dirac x₁ + ENNReal.ofReal (1 / 2) • Measure.dirac x₂
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  have hQ₀ : IsProbabilityMeasure Q₀ := ⟨by
    simp only [Q₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hne_PQ : P₀ ≠ Q₀ := fun heq ↦ by
    have hval := congrArg (fun μ : Measure X ↦ μ {x₁}) heq
    simp only [P₀, Q₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x₁)] at hval
    rw [Set.indicator_of_mem (Set.mem_singleton x₁),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hx_ne.symm),
      Pi.one_apply, mul_one, mul_zero, add_zero, ← ENNReal.ofReal_one] at hval
    have hr := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).1 hval; norm_num at hr
  have hf_ne0 : fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P₀ Q₀ ≠ 0 := by
    rw [fDiv_sub_one_sq P₀ Q₀]; exact mt chiSqDiv_eq_zero_iff.1 hne_PQ
  have hP₀_le : P₀ ≤ ENNReal.ofReal (Real.exp (Real.log 2)) • Q₀ := by
    rw [Real.exp_log (by norm_num)]; refine Measure.le_iff.2 fun s _ ↦ ?_
    simp only [P₀, Q₀, _root_.smul_apply, _root_.add_apply, smul_eq_mul, mul_add, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hf_ne_top : fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P₀ Q₀ ≠ ⊤ := by
    rw [fDiv_sub_one_sq P₀ Q₀]; intro htop
    have h2 : renyiDiv 2 P₀ Q₀ = ⊤ := by
      rw [renyiDiv_two, htop, top_add, ENNReal.log_top, EReal.toENNReal_top]
    exact (((renyiDiv_mono le_top).trans ((renyiDiv_top _ _).trans_le
      ((maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num))).2 hP₀_le))).trans_lt
      (ENNReal.ofReal_lt_top (r := Real.log 2))).ne h2
  classical
  let g : Y → X := (W x₁).support.piecewise (fun _ ↦ x₁) (fun _ ↦ x₂)
  have hg : Measurable g := Measurable.piecewise
    (Set.Countable.measurableSet (W x₁).support_countable) measurable_const measurable_const
  have hmap_pmf : ∀ (p : PMF Y) (x : X), (∀ y ∈ p.support, g y = x) →
      p.toMeasure.map g = Measure.dirac x := fun p x hsupp ↦ by
    ext s hs; rw [Measure.map_apply hg hs, PMF.toMeasure_apply p (hg hs), Measure.dirac_apply' _ hs]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Pi.one_apply, show (fun y ↦ (g ⁻¹' s).indicator p y) = p from
        funext fun y ↦ if hy : y ∈ p.support then Set.indicator_of_mem (by simpa [hsupp y hy]) p
          else by have hp0 := not_ne_iff.1 ((PMF.mem_support_iff p y).not.1 hy); simp [hp0],
        p.tsum_coe]
    · rw [Set.indicator_of_notMem hxs,
        show (fun y ↦ (g ⁻¹' s).indicator p y) = fun _ ↦ 0 from funext fun y ↦
          if hy : y ∈ p.support then Set.indicator_of_notMem (by simpa [hsupp y hy]) p
          else by have hp0 := not_ne_iff.1 ((PMF.mem_support_iff p y).not.1 hy); simp [hp0],
        tsum_zero]
  have hmap₁ : (W x₁).toMeasure.map g = Measure.dirac x₁ :=
    hmap_pmf (W x₁) x₁ fun _ hy ↦ Set.piecewise_eq_of_mem _ _ _ hy
  have hmap₂ : (W x₂).toMeasure.map g = Measure.dirac x₂ :=
    hmap_pmf (W x₂) x₂ fun _ hy ↦ Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.1 hdisj hy)
  have hmap_P₀ : (channelKernel W ∘ₘ P₀).map g = P₀ := by
    simp [P₀, Measure.dirac_bind (channelKernel W).measurable, hmap₁]
  have hmap_Q₀ : (channelKernel W ∘ₘ Q₀).map g = Q₀ := by
    simp [Q₀, Measure.comp_add, Measure.comp_smul, Measure.dirac_bind (channelKernel W).measurable,
      Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable, hmap₁, hmap₂]
  have hf_eq : fDiv (fun t : ℝ ↦ (t - 1) ^ 2) (channelKernel W ∘ₘ P₀) (channelKernel W ∘ₘ Q₀) =
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P₀ Q₀ := by
    refine le_antisymm (fDiv_channelKernel_le hcvx (by simp) W P₀ Q₀) ?_
    calc fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P₀ Q₀
        = fDiv (fun t : ℝ ↦ (t - 1) ^ 2) ((channelKernel W ∘ₘ P₀).map g)
            ((channelKernel W ∘ₘ Q₀).map g) := by rw [hmap_P₀, hmap_Q₀]
      _ ≤ fDiv (fun t : ℝ ↦ (t - 1) ^ 2) (channelKernel W ∘ₘ P₀) (channelKernel W ∘ₘ Q₀) :=
        fDiv_map_le hcvx (by simp) _ _ hg
  rw [fDivContractionCoeff_def]
  refine le_iSup_of_le ⟨P₀, (mem_simplexMeasures_iff P₀).2 hP₀⟩
    (le_iSup_of_le ⟨Q₀, (mem_simplexMeasures_iff Q₀).2 hQ₀, hf_ne0⟩ ?_)
  rw [hf_eq, ENNReal.div_self hf_ne0 hf_ne_top]

end MaximalCorrelation

/-! ### Constructive full-support boundary perturbation limit on `Fin N` -/

section PerturbationLimit

private lemma perturbedSingle_sum_eq_one (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (γ : ℝ) :
    let c := max 0 (min γ 1)
    ∑ x : Fin N, (if x = i then ENNReal.ofReal (1 - c)
      else ENNReal.ofReal (c / ((N : ℝ) - 1))) = 1 := by
  intro c; have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_right γ 1)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  rw [Finset.sum_ite, Finset.filter_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i),
    Finset.sum_singleton, Finset.sum_const, Finset.filter_ne' Finset.univ i,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, mul_div_cancel₀ _ hN1.ne',
    ← ENNReal.ofReal_add (sub_nonneg.2 hc1) hc0, sub_add_cancel, ENNReal.ofReal_one]

/-- Uniformly perturbed single point-mass input distribution $P_X^\gamma$ on `Fin N` (`2 ≤ N`). -/
@[nolint defsWithUnderscore]
noncomputable def perturbedSinglePMF (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (γ : ℝ) : PMF (Fin N) :=
  PMF.ofFintype (fun x ↦
    let c := max 0 (min γ 1)
    if x = i then ENNReal.ofReal (1 - c) else ENNReal.ofReal (c / ((N : ℝ) - 1)))
    (perturbedSingle_sum_eq_one N hN i γ)

/-- Definitional unfolding of `perturbedSinglePMF`. -/
theorem perturbedSinglePMF_def (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (γ : ℝ) :
    (perturbedSinglePMF N hN i γ : Fin N → ℝ≥0∞) = fun x ↦
      if x = i then ENNReal.ofReal (1 - max 0 (min γ 1))
      else ENNReal.ofReal (max 0 (min γ 1) / ((N : ℝ) - 1)) := by rfl

theorem perturbedSinglePMF_apply (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (γ : ℝ) (x : Fin N) :
    perturbedSinglePMF N hN i γ x = if x = i then ENNReal.ofReal (1 - max 0 (min γ 1))
      else ENNReal.ofReal (max 0 (min γ 1) / ((N : ℝ) - 1)) := by rfl

@[simp, grind =]
theorem perturbedSinglePMF_apply_self (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (γ : ℝ) :
    perturbedSinglePMF N hN i γ i = ENNReal.ofReal (1 - max 0 (min γ 1)) := by
  rw [perturbedSinglePMF_apply, ite_eq_left rfl]

theorem perturbedSinglePMF_apply_ne (N : ℕ) (hN : 2 ≤ N) {i x : Fin N} (hxi : x ≠ i) (γ : ℝ) :
    perturbedSinglePMF N hN i γ x = ENNReal.ofReal (max 0 (min γ 1) / ((N : ℝ) - 1)) := by
  rw [perturbedSinglePMF_apply, ite_eq_right hxi]

/-- Full-support strict positivity of `perturbedSinglePMF` for `0 < γ < 1`. -/
theorem perturbedSinglePMF_pos (N : ℕ) (hN : 2 ≤ N) (i : Fin N) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (x : Fin N) : 0 < perturbedSinglePMF N hN i γ x := by
  have hc : max 0 (min γ 1) = γ := by rw [min_eq_left hγ1.le, max_eq_right hγ0.le]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  rw [perturbedSinglePMF_apply, hc]; split_ifs
  · exact ENNReal.ofReal_pos.2 (sub_pos.2 hγ1)
  · exact ENNReal.ofReal_pos.2 (div_pos hγ0 hN1)

private lemma card_erase_pair {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = N - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

private lemma perturbedPair_sum_eq_one (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ) :
    let c := max 0 (min γ 1)
    ∑ x : Fin N, (if 3 ≤ N then if x = i ∨ x = j then ENNReal.ofReal ((1 - c) / 2)
      else ENNReal.ofReal (c / ((N : ℝ) - 2))
      else if x = i ∨ x = j then ENNReal.ofReal (1 / 2) else 0) = 1 := by
  intro c; have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_right γ 1)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.2 ⟨hij.symm,
      Finset.mem_univ j⟩)]
  by_cases hN3 : 3 ≤ N
  · have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
    simp only [ite_eq_left hN3, true_or, or_true, ite_true]
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (not_or.2
        ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, (Finset.mem_erase.1 hx).1⟩),
      Finset.sum_const, card_erase_pair i j hij, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat,
      mul_div_cancel₀ _ hN2.ne', ← ENNReal.ofReal_add (div_nonneg (sub_nonneg.2 hc1) zero_le_two)
        hc0, ← ENNReal.ofReal_add (div_nonneg (sub_nonneg.2 hc1) zero_le_two)
        (add_nonneg (div_nonneg (sub_nonneg.2 hc1) zero_le_two) hc0),
      show (1 - c) / 2 + ((1 - c) / 2 + c) = 1 by ring, ENNReal.ofReal_one]
  · simp only [ite_eq_right hN3, true_or, or_true, ite_true]
    have hcard0 : ((Finset.univ.erase i).erase j).card = 0 := by rw [card_erase_pair i j hij]; omega
    rw [Finset.card_eq_zero.1 hcard0, Finset.sum_empty, add_zero,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Uniformly perturbed two-point input distribution $Q_X^\gamma$ on `Fin N` (`2 ≤ N`, `i ≠ j`). -/
@[nolint defsWithUnderscore]
noncomputable def perturbedPairPMF (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ) :
    PMF (Fin N) :=
  PMF.ofFintype (fun x ↦
    let c := max 0 (min γ 1)
    if 3 ≤ N then if x = i ∨ x = j then ENNReal.ofReal ((1 - c) / 2)
      else ENNReal.ofReal (c / ((N : ℝ) - 2))
    else if x = i ∨ x = j then ENNReal.ofReal (1 / 2) else 0)
    (perturbedPair_sum_eq_one N hN i j hij γ)

/-- Definitional unfolding of `perturbedPairPMF`. -/
theorem perturbedPairPMF_def (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ) :
    (perturbedPairPMF N hN i j hij γ : Fin N → ℝ≥0∞) = fun x ↦
      let c := max 0 (min γ 1)
      if 3 ≤ N then if x = i ∨ x = j then ENNReal.ofReal ((1 - c) / 2)
        else ENNReal.ofReal (c / ((N : ℝ) - 2))
      else if x = i ∨ x = j then ENNReal.ofReal (1 / 2) else 0 := by rfl

theorem perturbedPairPMF_apply (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ)
    (x : Fin N) : perturbedPairPMF N hN i j hij γ x =
      if 3 ≤ N then if x = i ∨ x = j then ENNReal.ofReal ((1 - max 0 (min γ 1)) / 2)
        else ENNReal.ofReal (max 0 (min γ 1) / ((N : ℝ) - 2))
      else if x = i ∨ x = j then ENNReal.ofReal (1 / 2) else 0 := by rfl

@[simp, grind =]
theorem perturbedPairPMF_apply_left (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ) :
    perturbedPairPMF N hN i j hij γ i =
      if 3 ≤ N then ENNReal.ofReal ((1 - max 0 (min γ 1)) / 2) else ENNReal.ofReal (1 / 2) := by
  rw [perturbedPairPMF_apply]; split_ifs <;> simp_all

@[simp, grind =]
theorem perturbedPairPMF_apply_right (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) (γ : ℝ) :
    perturbedPairPMF N hN i j hij γ j =
      if 3 ≤ N then ENNReal.ofReal ((1 - max 0 (min γ 1)) / 2) else ENNReal.ofReal (1 / 2) := by
  rw [perturbedPairPMF_apply]; split_ifs <;> simp_all

/-- Full-support strict positivity of `perturbedPairPMF` for `0 < γ < 1`. -/
theorem perturbedPairPMF_pos (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (x : Fin N) : 0 < perturbedPairPMF N hN i j hij γ x := by
  have hc : max 0 (min γ 1) = γ := by rw [min_eq_left hγ1.le, max_eq_right hγ0.le]
  rw [perturbedPairPMF_apply, hc]; by_cases hN3 : 3 ≤ N
  · rw [ite_eq_left hN3]
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
    split_ifs
    · exact ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hγ1) zero_lt_two)
    · exact ENNReal.ofReal_pos.2 (div_pos hγ0 hN2)
  · rw [ite_eq_right hN3]
    have hmem : x = i ∨ x = j := by
      by_contra h; obtain ⟨h1, h2⟩ := not_or.1 h
      have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega
    rw [ite_eq_left hmem]; norm_num

private lemma tendsto_affine_rpow_mul {α a b c d : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 < c ∨ 0 < d) (hac : 0 < a → c = a / 2) :
    Tendsto (fun γ : ℝ ↦ ((1 - γ) * a + γ * b) ^ α * ((1 - γ) * c + γ * d) ^ (1 - α))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α) * a)) := by
  have hp : Tendsto (fun γ : ℝ ↦ (1 - γ) * a + γ * b) (𝓝[>] 0) (𝓝 a) := by
    have hcont : Continuous (fun γ : ℝ ↦ (1 - γ) * a + γ * b) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun γ : ℝ ↦ (1 - γ) * c + γ * d) (𝓝[>] 0) (𝓝 c) := by
    have hcont : Continuous (fun γ : ℝ ↦ (1 - γ) * c + γ * d) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [mul_zero]; rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hd_pos : 0 < d := hd.resolve_left (lt_irrefl 0)
      have hev : (fun γ : ℝ ↦ γ * (b ^ α * d ^ (1 - α))) =ᶠ[𝓝[>] 0]
          fun γ : ℝ ↦ ((1 - γ) * 0 + γ * b) ^ α * ((1 - γ) * 0 + γ * d) ^ (1 - α) := by
        filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ); simp only [mul_zero, zero_add]
        rw [Real.mul_rpow hγ.le hb, Real.mul_rpow hγ.le hd_pos.le,
          show γ ^ α * b ^ α * (γ ^ (1 - α) * d ^ (1 - α)) =
            (γ ^ α * γ ^ (1 - α)) * (b ^ α * d ^ (1 - α)) by ring,
          ← Real.rpow_add hγ, add_sub_cancel, Real.rpow_one]
      have hc0 : Continuous (fun γ : ℝ ↦ γ * (b ^ α * d ^ (1 - α))) := by fun_prop
      exact Tendsto.congr' hev
        (by simpa using (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    · simpa using (hp.rpow_const_nhds_zero hα).mul (hq.rpow_const (Or.inl hc_pos.ne'))
  · have hc_eq := hac ha_pos
    have hlim : a ^ α * c ^ (1 - α) = (1 / 2 : ℝ) ^ (1 - α) * a := by
      rw [hc_eq, show a / 2 = (1 / 2 : ℝ) * a by ring, Real.mul_rpow (by norm_num) ha_pos.le,
        show a ^ α * ((1 / 2 : ℝ) ^ (1 - α) * a ^ (1 - α)) =
          (1 / 2 : ℝ) ^ (1 - α) * (a ^ α * a ^ (1 - α)) by ring,
        ← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]
    rw [← hlim]; exact (hp.rpow_const (Or.inl ha_pos.ne')).mul
      (hq.rpow_const (Or.inl (hc_eq ▸ half_pos ha_pos).ne'))

private lemma tendsto_hellinger_toReal_perturbed_output {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (N : ℕ) (hN : 2 ≤ N) (W : Fin N → PMF Y) {i j : Fin N}
    (hij : i ≠ j) (hdisj : Disjoint (W i).support (W j).support) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ (hellingerIntegral α
        (channelOutputPMF W (perturbedSinglePMF N hN i γ)).toMeasure
        (channelOutputPMF W (perturbedPairPMF N hN i j hij γ)).toMeasure).toReal)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α))) := by
  cases nonempty_fintype Y
  let Supp : Finset Y := Finset.univ.filter (fun y : Y ↦ ∃ x : Fin N, 0 < W x y)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  let b : Y → ℝ := fun y ↦ (∑ x ∈ Finset.univ.erase i, (W x y).toReal) / ((N : ℝ) - 1)
  let c : Y → ℝ := fun y ↦ ((W i y).toReal + (W j y).toReal) / 2
  let d : Y → ℝ := fun y ↦ if 3 ≤ N
    then (∑ x ∈ (Finset.univ.erase i).erase j, (W x y).toReal) / ((N : ℝ) - 2) else c y
  have hev : (fun γ : ℝ ↦ ∑ y ∈ Supp,
        (((1 - γ) * (W i y).toReal + γ * b y) ^ α * ((1 - γ) * c y + γ * d y) ^ (1 - α))) =ᶠ[𝓝[>] 0]
      fun γ : ℝ ↦ (hellingerIntegral α
        (channelOutputPMF W (perturbedSinglePMF N hN i γ)).toMeasure
        (channelOutputPMF W (perturbedPairPMF N hN i j hij γ)).toMeasure).toReal := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with γ ⟨hγ0, hγ1⟩
    let PY := channelOutputPMF W (perturbedSinglePMF N hN i γ)
    let QY := channelOutputPMF W (perturbedPairPMF N hN i j hij γ)
    have hQY_iff : ∀ y : Y, 0 < QY.toMeasure {y} ↔ y ∈ Supp := fun y ↦ by
      rw [PMF.toMeasure_apply_singleton QY y (measurableSet_singleton y),
        channelOutputPMF_apply_tsum, tsum_fintype]
      simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and, pos_iff_ne_zero, ne_eq,
        Finset.sum_eq_zero_iff, forall_const, not_forall, mul_eq_zero, not_or]
      exact ⟨fun ⟨x, _, hWx⟩ ↦ ⟨x, hWx⟩, fun ⟨x, hWx⟩ ↦
        ⟨x, (perturbedPairPMF_pos N hN i j hij hγ0 hγ1 x).ne', hWx⟩⟩
    have hac : PY.toMeasure ≪ QY.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton] at hQs ⊢
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hQy0 := (Finset.sum_eq_zero_iff.1 hQs) y hy
      have hy_not : ¬ ∃ x : Fin N, 0 < W x y := by
        simpa [Supp, hQy0] using (hQY_iff y).not.1 (by simp [hQy0])
      rw [PMF.toMeasure_apply_singleton PY y (measurableSet_singleton y),
        channelOutputPMF_apply_tsum, tsum_fintype]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [le_antisymm (not_lt.1 fun hp ↦ hy_not ⟨x, hp⟩) zero_le, mul_zero]
    rw [hellingerIntegral_fintype_of_ac hα hac,
      show Finset.univ.filter (fun y : Y ↦ 0 < QY.toMeasure {y}) = Supp by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hQY_iff y,
      ENNReal.toReal_sum fun y hy ↦ by
        have hp := (hQY_iff y).2 hy
        rw [PMF.toMeasure_apply_singleton QY y (measurableSet_singleton y), pos_iff_ne_zero] at hp
        rw [PMF.toMeasure_apply_singleton PY y (measurableSet_singleton y),
          PMF.toMeasure_apply_singleton QY y (measurableSet_singleton y)]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα.le (PY.apply_ne_top y))
          (ENNReal.rpow_ne_top_of_ne_zero hp (QY.apply_ne_top y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      PMF.toMeasure_apply_singleton PY y (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton QY y (measurableSet_singleton y)]
    have hPY_eq : (PY y).toReal = (1 - γ) * (W i y).toReal + γ * b y := by
      rw [channelOutputPMF_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        perturbedSinglePMF_apply_self, min_eq_left hγ1.le, max_eq_right hγ0.le,
        ENNReal.toReal_ofReal (sub_nonneg.2 hγ1.le),
        Finset.sum_congr rfl fun x hx ↦ by
          rw [perturbedSinglePMF_apply_ne N hN (Finset.ne_of_mem_erase hx), min_eq_left hγ1.le,
            max_eq_right hγ0.le, ENNReal.toReal_ofReal (div_nonneg hγ0.le hN1.le)],
        ← Finset.sum_mul]; dsimp [b]; ring
    have hQY_eq : (QY y).toReal = (1 - γ) * c y + γ * d y := by
      rw [channelOutputPMF_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      by_cases hN3 : 3 ≤ N
      · have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
        rw [perturbedPairPMF_apply_left, perturbedPairPMF_apply_right, ite_eq_left hN3,
          min_eq_left hγ1.le, max_eq_right hγ0.le,
          ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 hγ1.le) zero_le_two),
          Finset.sum_congr rfl fun x hx ↦ by
            rw [perturbedPairPMF_apply, ite_eq_left hN3, ite_eq_right (not_or.2
                ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, (Finset.mem_erase.1 hx).1⟩),
              min_eq_left hγ1.le, max_eq_right hγ0.le,
              ENNReal.toReal_ofReal (div_nonneg hγ0.le hN2.le)],
          ← Finset.sum_mul]; dsimp [c, d]; rw [ite_eq_left hN3]; ring
      · have hcard0 : ((Finset.univ.erase i).erase j).card = 0 := by
          rw [card_erase_pair i j hij]; omega
        rw [perturbedPairPMF_apply_left, perturbedPairPMF_apply_right, ite_eq_right hN3,
          ENNReal.toReal_ofReal (by norm_num), Finset.card_eq_zero.1 hcard0, Finset.sum_empty,
          add_zero]; dsimp [c, d]; rw [ite_eq_right hN3]; ring
    rw [hPY_eq, hQY_eq]
  refine Tendsto.congr' hev ?_
  have hsum_eq : ∑ y ∈ Supp, (1 / 2 : ℝ) ^ (1 - α) * (W i y).toReal = (1 / 2 : ℝ) ^ (1 - α) := by
    rw [← Finset.mul_sum, Finset.sum_subset (Finset.subset_univ Supp) fun y _ hy ↦ by
      simp [le_antisymm (not_lt.1 fun hp ↦ hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, i, hp⟩))
        zero_le], (W i).sum_toReal_eq_one, mul_one]
  rw [← hsum_eq]
  have ht_sum : ∀ (S : Finset Y), (∀ y ∈ S, Tendsto (fun γ : ℝ ↦
        ((1 - γ) * (W i y).toReal + γ * b y) ^ α * ((1 - γ) * c y + γ * d y) ^ (1 - α))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α) * (W i y).toReal))) →
      Tendsto (fun γ : ℝ ↦ ∑ y ∈ S,
        ((1 - γ) * (W i y).toReal + γ * b y) ^ α * ((1 - γ) * c y + γ * d y) ^ (1 - α))
      (𝓝[>] 0) (𝓝 (∑ y ∈ S, (1 / 2 : ℝ) ^ (1 - α) * (W i y).toReal)) := fun S ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact fun _ ↦ tendsto_const_nhds
    | @insert z T hzT ih =>
      intro hS; simp_rw [Finset.sum_insert hzT]
      exact (hS z (Finset.mem_insert_self z T)).add
        (ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
  refine ht_sum Supp fun y hy ↦ tendsto_affine_rpow_mul hα ENNReal.toReal_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hN1.le)
    (div_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) zero_le_two) ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.1 hy).2
    have hx₀_real : 0 < (W x₀ y).toReal := ENNReal.toReal_pos hx₀.ne' ((W x₀).apply_ne_top y)
    by_cases hxij : x₀ = i ∨ x₀ = j
    · left; dsimp [c]; rcases hxij with h1 | h2
      · rw [← h1]; linarith [ENNReal.toReal_nonneg (a := W j y)]
      · rw [← h2]; linarith [ENNReal.toReal_nonneg (a := W i y)]
    · right; obtain ⟨hxi, hxj⟩ := not_or.1 hxij
      have hN3 : 3 ≤ N := by
        have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hxi; have := Fin.val_ne_of_ne hxj
        omega
      have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
      dsimp [d]; rw [ite_eq_left hN3]
      exact div_pos (Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg)
        ⟨x₀, Finset.mem_erase.2 ⟨hxj, Finset.mem_erase.2 ⟨hxi, Finset.mem_univ x₀⟩⟩, hx₀_real⟩) hN2
  · intro hWi_real
    have hWi : W i y ≠ 0 := fun h0 ↦ by simp [h0] at hWi_real
    have hnot : y ∉ (W j).support :=
      Set.disjoint_left.1 hdisj ((PMF.mem_support_iff (W i) y).2 hWi)
    dsimp [c]; simp [not_ne_iff.1 ((PMF.mem_support_iff (W j) y).not.1 hnot)]

private lemma tendsto_hellinger_toReal_perturbed_input (N : ℕ) (hN : 2 ≤ N) {i j : Fin N}
    (hij : i ≠ j) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ (hellingerIntegral α (perturbedSinglePMF N hN i γ).toMeasure
        (perturbedPairPMF N hN i j hij γ).toMeasure).toReal)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α))) := by
  have hdisj : Disjoint (PMF.pure i).support (PMF.pure j).support := by simp [hij]
  simpa [channelOutputPMF_def] using
    tendsto_hellinger_toReal_perturbed_output N hN PMF.pure hij hdisj hα

private lemma tendsto_renyi_toReal_of_hellinger {X : Type*} [MeasurableSpace X]
    (P Q : ℝ → Measure X) (hprobP : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (P γ))
    (hprobQ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (Q γ)) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (htend : Tendsto (fun γ : ℝ ↦ (hellingerIntegral α (P γ) (Q γ)).toReal)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α)))) :
    Tendsto (fun γ : ℝ ↦ (renyiDiv (ENNReal.ofReal α) (P γ) (Q γ)).toReal)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hL_pos : 0 < (1 / 2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) (1 - α)
  have hlog_eq : (α - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ (1 - α)) = Real.log 2 := by
    rw [Real.log_rpow (by norm_num), one_div, Real.log_inv, mul_neg, ← neg_mul,
      show -(1 - α) = α - 1 by ring, inv_mul_cancel_left₀ (sub_ne_zero.2 hα₁) (Real.log 2)]
  have hfun : Tendsto (fun γ : ℝ ↦ (α - 1)⁻¹ * Real.log ((hellingerIntegral α (P γ) (Q γ)).toReal))
      (𝓝[>] 0) (𝓝 (Real.log 2)) :=
    hlog_eq ▸ tendsto_const_nhds.mul ((Real.continuousAt_log hL_pos.ne').tendsto.comp htend)
  refine hfun.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    htend.eventually (Ioo_mem_nhds (half_lt_self hL_pos) (lt_add_of_pos_right _ zero_lt_one))]
    with γ hγ hH_bd
  have _ : IsProbabilityMeasure (P γ) := hprobP γ hγ
  have _ : IsProbabilityMeasure (Q γ) := hprobQ γ hγ
  have hH_pos : 0 < (hellingerIntegral α (P γ) (Q γ)).toReal := (half_pos hL_pos).trans hH_bd.1
  have hH_ne0 : hellingerIntegral α (P γ) (Q γ) ≠ 0 := fun h0 ↦ by simp [h0] at hH_pos
  have hH_top : hellingerIntegral α (P γ) (Q γ) ≠ ⊤ := fun htop ↦ by simp [htop] at hH_pos
  have hnn : 0 ≤ (α - 1)⁻¹ * Real.log ((hellingerIntegral α (P γ) (Q γ)).toReal) := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hlt.le))
        (Real.log_nonpos hH_pos.le
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hlt.le)))
    · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le))
        (Real.log_nonneg (by simpa using ENNReal.toReal_mono hH_top (one_le_hellingerIntegral hgt)))
  rw [renyiDiv_ofReal hα₀ hα₁, ENNReal.log_pos_real hH_ne0 hH_top, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnn]

/-- Constructive perturbation limit on `Fin N`: when `W i` and `W j` have disjoint supports and
`0 < α`, `α ≠ 1`, the Rényi divergence ratio between `perturbedSinglePMF` and `perturbedPairPMF`
converges to `1` as `γ → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_renyiDiv_ratio_perturbedPMF {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (N : ℕ) (hN : 2 ≤ N) (W : Fin N → PMF Y) {i j : Fin N}
    (hdisj : Disjoint (W i).support (W j).support) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    Tendsto (fun γ : ℝ ↦
      (renyiDiv (ENNReal.ofReal α) (channelOutputPMF W (perturbedSinglePMF N hN i γ)).toMeasure
        (channelOutputPMF W (perturbedPairPMF N hN i j
          (fun h ↦ (W i).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj)))
          γ)).toMeasure).toReal /
      (renyiDiv (ENNReal.ofReal α) (perturbedSinglePMF N hN i γ).toMeasure
        (perturbedPairPMF N hN i j
          (fun h ↦ (W i).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj)))
          γ).toMeasure).toReal) (𝓝[>] 0) (𝓝 1) := by
  let hij : i ≠ j := fun h ↦ (W i).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj))
  have hnum := tendsto_renyi_toReal_of_hellinger _ _ (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) hα₀ hα₁
    (tendsto_hellinger_toReal_perturbed_output N hN W hij hdisj hα₀)
  have hden := tendsto_renyi_toReal_of_hellinger _ _ (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) hα₀ hα₁ (tendsto_hellinger_toReal_perturbed_input N hN hij hα₀)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiv := Filter.Tendsto.div hnum hden hlog2; rwa [div_self hlog2] at hdiv

/-- Direct deduction of `renyiContractionCoeff (ENNReal.ofReal α) (channelKernel W)
(simplexMeasures (Fin N)) = 1` (`0 < α`, `α ≠ 1`) from the `γ → 0⁺` perturbation limit. -/
theorem eta_alpha_eq_one_of_perturbed_limit {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (N : ℕ) (hN : 2 ≤ N) (W : Fin N → PMF Y) {i j : Fin N}
    (hdisj : Disjoint (W i).support (W j).support) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    renyiContractionCoeff (ENNReal.ofReal α) (channelKernel W) (simplexMeasures (Fin N)) = 1 := by
  let hij : i ≠ j := fun h ↦ (W i).support_nonempty.ne_empty (_root_.disjoint_self.1 (h ▸ hdisj))
  have hub := renyiContractionCoeff_channelKernel_le_one (ENNReal.ofReal α) W
  refine le_antisymm hub ?_
  have htop : renyiContractionCoeff (ENNReal.ofReal α) (channelKernel W)
      (simplexMeasures (Fin N)) ≠ ⊤ := (hub.trans_lt ENNReal.one_lt_top).ne
  have hden := tendsto_renyi_toReal_of_hellinger _ _ (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) hα₀ hα₁ (tendsto_hellinger_toReal_perturbed_input N hN hij hα₀)
  have h1_le : 1 ≤ (renyiContractionCoeff (ENNReal.ofReal α) (channelKernel W)
      (simplexMeasures (Fin N))).toReal := by
    refine le_of_tendsto (tendsto_renyiDiv_ratio_perturbedPMF N hN W hdisj hα₀ hα₁) ?_
    filter_upwards [hden.eventually (Ioi_mem_nhds (half_lt_self (Real.log_pos (by norm_num))))]
      with γ hγ_pos
    let Pγ := (perturbedSinglePMF N hN i γ).toMeasure
    let Qγ := (perturbedPairPMF N hN i j hij γ).toMeasure
    have hpos : 0 < (renyiDiv (ENNReal.ofReal α) Pγ Qγ).toReal :=
      (half_pos (Real.log_pos (by norm_num))).trans hγ_pos
    have hle := div_le_renyiContractionCoeff (ENNReal.ofReal α) (channelKernel W)
      ((mem_simplexMeasures_iff Pγ).2 inferInstance)
      ((mem_simplexMeasures_iff Qγ).2 inferInstance) (fun h0 ↦ by simp [h0] at hpos)
    rw [channelKernel_comp_toMeasure, channelKernel_comp_toMeasure] at hle
    simpa [ENNReal.toReal_div] using ENNReal.toReal_mono htop hle
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le

end PerturbationLimit

/-! ### Channel confusion graph, block-diagonal channels, and $k$-singular channel examples -/

section ConfusionGraphAndExamples

/-- If `confusionGraph W` is not complete, `renyiContractionCoeff α (channelKernel W)
(simplexMeasures X) = 1` for every `0 < α`. -/
theorem eta_alpha_eq_one_of_incomplete_confusionGraph {X Y : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ≥0∞} (hα : 0 < α) (W : X → PMF Y)
    (hincomp : ¬ ∀ x₁ x₂ : X, x₁ ≠ x₂ → (confusionGraph W).Adj x₁ x₂) :
    renyiContractionCoeff α (channelKernel W) (simplexMeasures X) = 1 := by
  rw [channelKernel_def, simplexMeasures_def]
  exact renyiContractionCoeff_eq_one_of_incomplete_confusionGraph hα W hincomp

/-- Every block-diagonal discrete channel has Rényi contraction coefficient `1` for `0 < α`. -/
theorem IsBlockDiagonalChannel.renyiContractionCoeff_eq_one {X Y ι : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {W : X → PMF Y} {inBlock : X → ι} {outBlock : Y → ι}
    (hW : IsBlockDiagonalChannel W inBlock outBlock) {α : ℝ≥0∞} (hα : 0 < α) :
    renyiContractionCoeff α (channelKernel W) (simplexMeasures X) = 1 :=
  eta_alpha_eq_one_of_disjoint_support hα W hW.exists_disjoint_support

/-- For `2 ≤ m`, `0 < k`, and `0 < α`, `uniformBlockChannel m k hm hk` has Rényi contraction
coefficient `1` on `simplexMeasures (Fin m × Fin k)`. -/
theorem uniformBlockChannel_renyiContractionCoeff_eq_one (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hm2 : 2 ≤ m) {α : ℝ≥0∞} (hα : 0 < α) :
    renyiContractionCoeff α (channelKernel (uniformBlockChannel m k hm hk))
      (simplexMeasures (Fin m × Fin k)) = 1 :=
  (uniformBlockChannel_isBlockDiagonal m k hm hk hm2).renyiContractionCoeff_eq_one hα

private lemma sum_ite_inv_eq_one {N k : ℕ} (hk : 0 < k) (p : Fin N → Prop) [DecidablePred p]
    (hcard : (Finset.univ.filter p).card = k) :
    ∑ y : Fin N, (if p y then (k : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)]

/-- Concrete $4 \times 4$ $3$-singular channel `P` vanishing along `x.val + y.val = 3`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleChannelP : Fin 4 → PMF (Fin 4) := fun x ↦
  PMF.ofFintype (fun y ↦ if x.val + y.val ≠ 3 then 3⁻¹ else 0)
    (sum_ite_inv_eq_one (by decide) _ (by fin_cases x <;> decide))

/-- Definitional unfolding of `exampleChannelP`. -/
theorem exampleChannelP_def (x : Fin 4) :
    (exampleChannelP x : Fin 4 → ℝ≥0∞) = fun y ↦ if x.val + y.val ≠ 3 then 3⁻¹ else 0 := by rfl

@[simp, grind =]
theorem exampleChannelP_apply (x y : Fin 4) :
    exampleChannelP x y = if x.val + y.val ≠ 3 then 3⁻¹ else 0 := by rfl

/-- `exampleChannelP` is a $3$-singular channel on `Fin 4`. -/
theorem exampleChannelP_isKSingular : IsKSingularChannel 3 exampleChannelP := by
  rw [isKSingularChannel_iff]; intro x y; rw [exampleChannelP_apply]; split_ifs <;> simp

/-- `exampleChannelP` is not strictly positive (`exampleChannelP 0 3 = 0`). -/
theorem exampleChannelP_has_zero_entry : ∃ x y : Fin 4, exampleChannelP x y = 0 := ⟨0, 3, by simp⟩

/-- Despite zero entries, `exampleChannelP` has a complete confusion graph and no disjoint-support
input pair. -/
theorem exampleChannelP_confusionGraph_complete :
    (∀ x₁ x₂ : Fin 4, x₁ ≠ x₂ → (confusionGraph exampleChannelP).Adj x₁ x₂) ∧
      ¬ ∃ x₁ x₂ : Fin 4, Disjoint (exampleChannelP x₁).support (exampleChannelP x₂).support := by
  have hcomp : ∀ x₁ x₂ : Fin 4, x₁ ≠ x₂ → (confusionGraph exampleChannelP).Adj x₁ x₂ := by
    intro x₁ x₂ hne; rw [confusionGraph_adj_iff]
    obtain ⟨y, hy1, hy2⟩ : ∃ y : Fin 4, x₁.val + y.val ≠ 3 ∧ x₂.val + y.val ≠ 3 := by
      fin_cases x₁ <;> fin_cases x₂ <;> decide
    exact ⟨hne, y, by simp [hy1], by simp [hy2]⟩
  exact ⟨hcomp, fun hdisj ↦
    (not_isComplete_confusionGraph_iff_exists_disjoint_support exampleChannelP).2 hdisj hcomp⟩

/-- Concrete $4 \times 4$ block-diagonal $2$-singular channel `Q` on `Fin 4` with blocks `{0, 1}`
and `{2, 3}`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleChannelQ : Fin 4 → PMF (Fin 4) := fun x ↦
  PMF.ofFintype (fun y ↦ if x.val / 2 = y.val / 2 then 2⁻¹ else 0)
    (sum_ite_inv_eq_one (by decide) _ (by fin_cases x <;> decide))

/-- Definitional unfolding of `exampleChannelQ`. -/
theorem exampleChannelQ_def (x : Fin 4) :
    (exampleChannelQ x : Fin 4 → ℝ≥0∞) = fun y ↦ if x.val / 2 = y.val / 2 then 2⁻¹ else 0 := by rfl

@[simp, grind =]
theorem exampleChannelQ_apply (x y : Fin 4) :
    exampleChannelQ x y = if x.val / 2 = y.val / 2 then 2⁻¹ else 0 := by rfl

/-- `exampleChannelQ` is a $2$-singular channel on `Fin 4`. -/
theorem exampleChannelQ_isKSingular : IsKSingularChannel 2 exampleChannelQ := by
  rw [isKSingularChannel_iff]; intro x y; rw [exampleChannelQ_apply]; split_ifs <;> simp

/-- Input symbols `0` and `2` of `exampleChannelQ` have disjoint output supports. -/
theorem exampleChannelQ_disjoint_support :
    ∃ x₁ x₂ : Fin 4, Disjoint (exampleChannelQ x₁).support (exampleChannelQ x₂).support := by
  refine ⟨0, 2, Set.disjoint_left.2 fun y hy1 hy2 ↦ ?_⟩
  have h1 := (PMF.mem_support_iff (exampleChannelQ 0) y).1 hy1
  have h2 := (PMF.mem_support_iff (exampleChannelQ 2) y).1 hy2
  fin_cases y <;> simp at h1 h2

/-- For every `0 < α`, `exampleChannelQ` has unconstrained Rényi contraction coefficient `1`. -/
theorem exampleChannelQ_renyiContractionCoeff_eq_one {α : ℝ≥0∞} (hα : 0 < α) :
    renyiContractionCoeff α (channelKernel exampleChannelQ) (simplexMeasures (Fin 4)) = 1 :=
  eta_alpha_eq_one_of_disjoint_support hα exampleChannelQ exampleChannelQ_disjoint_support

/-- Repaired $k$-singular no-contraction theorem: if `W : Fin N → PMF (Fin N)` is doubly stochastic
and $k$-singular (`0 < k`, `k ≤ N / 2`) with pairwise equal-or-disjoint row supports, then
`renyiContractionCoeff α (channelKernel W) (simplexMeasures (Fin N)) = 1` for `0 < α`. -/
theorem kSingular_partitioned_renyiContractionCoeff_eq_one {N k : ℕ} (hk : 0 < k)
    (hkN : k ≤ N / 2) {W : Fin N → PMF (Fin N)} (hW : IsKSingularChannel k W)
    (hcol : ∀ y : Fin N, ∑ x : Fin N, W x y = 1)
    (hpart : ∀ x₁ x₂ : Fin N,
      (W x₁).support = (W x₂).support ∨ Disjoint (W x₁).support (W x₂).support)
    {α : ℝ≥0∞} (hα : 0 < α) :
    renyiContractionCoeff α (channelKernel W) (simplexMeasures (Fin N)) = 1 := by
  obtain ⟨y₀, hy₀⟩ := (W ⟨0, by omega⟩).support_nonempty
  refine eta_alpha_eq_one_of_disjoint_support hα W (by
    by_contra hno; push Not at hno
    have hall : ∀ x : Fin N, W x y₀ = (k : ℝ≥0∞)⁻¹ := fun x ↦
      ((isKSingularChannel_iff k W).1 hW x y₀).resolve_right
        ((PMF.mem_support_iff (W x) y₀).1 ((hpart ⟨0, by omega⟩ x).resolve_right (hno _ x) ▸ hy₀))
    have hsum := hcol y₀
    simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := congrArg (· * (k : ℝ≥0∞)) hsum
    rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne')
      (ENNReal.natCast_ne_top k), mul_one, one_mul] at hmul
    have hNk : N = k := by exact_mod_cast hmul
    omega)

/-- Non-block-diagonal $2$-singular channel on `Fin 4` (`2 ≤ 4 / 2`) sending `0 ↦ {0, 1}`,
`1 ↦ {0, 2}`, `2 ↦ {0, 3}`, and `3 ↦ {0, 1}` with weight `2⁻¹` each. -/
@[nolint defsWithUnderscore]
noncomputable def starKSingular4 : Fin 4 → PMF (Fin 4) := fun x ↦
  PMF.ofFintype (fun y ↦ if y = 0 ∨ y = (if x = 3 then 1 else x + 1) then 2⁻¹ else 0)
    (sum_ite_inv_eq_one (by decide) _ (by fin_cases x <;> decide))

/-- Definitional unfolding of `starKSingular4`. -/
theorem starKSingular4_def (x : Fin 4) :
    (starKSingular4 x : Fin 4 → ℝ≥0∞) =
      fun y ↦ if y = 0 ∨ y = (if x = 3 then 1 else x + 1) then 2⁻¹ else 0 := by rfl

@[simp, grind =]
theorem starKSingular4_apply (x y : Fin 4) :
    starKSingular4 x y = if y = 0 ∨ y = (if x = 3 then 1 else x + 1) then 2⁻¹ else 0 := by rfl

private lemma channelKernel_starKSingular4_comp (μ : Measure (Fin 4)) [IsProbabilityMeasure μ] :
    channelKernel starKSingular4 ∘ₘ μ = ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 2) • μ.map (fun x : Fin 4 ↦ if x = 3 then (1 : Fin 4) else x + 1) := by
  let proj : Fin 4 → Fin 4 := fun x ↦ if x = 3 then 1 else x + 1
  have hproj : Measurable proj := measurable_of_finite proj
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  ext s _; rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (channelKernel starKSingular4).aemeasurable,
    lintegral_fintype, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, hhalf, Measure.dirac_apply' _ (measurableSet_singleton y),
    Measure.map_apply hproj (measurableSet_singleton y)]
  have hpre : μ (proj ⁻¹' {y}) = ∑ x : Fin 4, (if proj x = y then (1 : ℝ≥0∞) else 0) * μ {x} := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite (proj ⁻¹' {y})), ← sum_measure_singleton,
      show (Set.toFinite (proj ⁻¹' {y})).toFinset = Finset.univ.filter (proj · = y) by ext; simp]
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hpre, Finset.mul_sum]; by_cases hy0 : y = 0
  · subst hy0; rw [Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one]
    have hproj0 : ∀ x : Fin 4, proj x ≠ 0 := fun x ↦ by fin_cases x <;> decide
    have hz : ∑ x : Fin 4, (2 : ℝ≥0∞)⁻¹ * ((if proj x = 0 then 1 else 0) * μ {x}) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [ite_eq_right (hproj0 x), zero_mul, mul_zero]
    have hcongr : ∑ x : Fin 4, channelKernel starKSingular4 x {0} * μ {x} =
        ∑ x : Fin 4, (2 : ℝ≥0∞)⁻¹ * μ {x} := Finset.sum_congr rfl fun x _ ↦ by
      rw [channelKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
        starKSingular4_apply]; simp
    have hsum1 : ∑ x : Fin 4, μ {x} = 1 := by
      simp [sum_measure_singleton (μ := μ) (s := Finset.univ)]
    rw [hz, add_zero, hcongr, ← Finset.mul_sum, hsum1, mul_one]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (Ne.symm hy0)), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [channelKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      starKSingular4_apply]
    change (if y = 0 ∨ y = proj x then (2 : ℝ≥0∞)⁻¹ else 0) * μ {x} =
      2⁻¹ * ((if proj x = y then 1 else 0) * μ {x})
    by_cases hxy : proj x = y
    · subst hxy; simp [hy0]
    · rw [ite_eq_right (not_or.2 ⟨hy0, Ne.symm hxy⟩), ite_eq_right hxy, zero_mul, mul_zero]

/-- Non-block-diagonal $k$-singular counterexample on `Fin 4`: `starKSingular4` is $2$-singular
(`2 ≤ 4 / 2`), non-constant, output-surjective, has a complete confusion graph, and satisfies
`renyiContractionCoeff α (channelKernel starKSingular4) (simplexMeasures (Fin 4)) ≤ 1 / 2 < 1`
for every `α ≤ 1`. -/
theorem kSingular_contraction_lt_one_counterexample :
    IsKSingularChannel 2 starKSingular4 ∧ (2 : ℕ) ≤ 4 / 2 ∧ starKSingular4 0 ≠ starKSingular4 1 ∧
      (∀ y : Fin 4, ∃ x : Fin 4, 0 < starKSingular4 x y) ∧
      (∀ x₁ x₂ : Fin 4, x₁ ≠ x₂ → (confusionGraph starKSingular4).Adj x₁ x₂) ∧
      ∀ α : ℝ≥0∞, α ≤ 1 →
        renyiContractionCoeff α (channelKernel starKSingular4) (simplexMeasures (Fin 4)) ≤ 1 / 2 ∧
        renyiContractionCoeff α (channelKernel starKSingular4) (simplexMeasures (Fin 4)) < 1 := by
  refine ⟨?_, by decide, ?_, ?_, ?_, ?_⟩
  · rw [isKSingularChannel_iff]; intro x y; rw [starKSingular4_apply]; split_ifs <;> simp
  · intro heq; have h := congrArg (fun p : PMF (Fin 4) ↦ p 1) heq; simp at h
  · intro y; fin_cases y
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
  · intro x₁ x₂ hne; rw [confusionGraph_adj_iff]; exact ⟨hne, 0, by simp, by simp⟩
  · intro α hα1
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hle : renyiContractionCoeff α (channelKernel starKSingular4)
        (simplexMeasures (Fin 4)) ≤ 1 / 2 := by
      rw [renyiContractionCoeff_def]; refine iSup_le fun P ↦ ?_
      rw [renyiContractionCoeffAt_def]; refine iSup_le fun Q ↦ ?_
      have _ : IsProbabilityMeasure P.1 := (mem_simplexMeasures_iff P.1).1 P.2
      have _ : IsProbabilityMeasure Q.1 := (mem_simplexMeasures_iff Q.1).1 Q.2.1
      let proj : Fin 4 → Fin 4 := fun x ↦ if x = 3 then 1 else x + 1
      have hproj : Measurable proj := measurable_of_finite proj
      have _ : IsProbabilityMeasure (P.1.map proj) :=
        ⟨by rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have _ : IsProbabilityMeasure (Q.1.map proj) :=
        ⟨by rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine ENNReal.div_le_of_le_mul ?_
      rw [channelKernel_starKSingular4_comp P.1, channelKernel_starKSingular4_comp Q.1]
      exact (renyiDiv_smul_add_smul_le (by norm_num) (by norm_num) (by norm_num) hα1).trans
        (by rw [renyiDiv_self, mul_zero, zero_add, hhalf]
            exact mul_le_mul_right (renyiDiv_map_le α hproj) _)
    exact ⟨hle, hle.trans_lt (by norm_num)⟩

/-- Doubly-stochastic $3$-singular Fano-plane incidence channel on `Fin 7` (`3 ≤ 7 / 2`). -/
@[nolint defsWithUnderscore]
noncomputable def fanoKSingular7 : Fin 7 → PMF (Fin 7) := fun x ↦
  PMF.ofFintype (fun y ↦ if y = x ∨ y = x + 1 ∨ y = x + 3 then 3⁻¹ else 0)
    (sum_ite_inv_eq_one (by decide) _ (by fin_cases x <;> decide))

/-- Definitional unfolding of `fanoKSingular7`. -/
theorem fanoKSingular7_def (x : Fin 7) :
    (fanoKSingular7 x : Fin 7 → ℝ≥0∞) =
      fun y ↦ if y = x ∨ y = x + 1 ∨ y = x + 3 then 3⁻¹ else 0 := by rfl

@[simp, grind =]
theorem fanoKSingular7_apply (x y : Fin 7) :
    fanoKSingular7 x y = if y = x ∨ y = x + 1 ∨ y = x + 3 then 3⁻¹ else 0 := by rfl

/-- `fanoKSingular7` is $3$-singular (`3 ≤ 7 / 2`), column-regular of degree `3` (hence doubly
stochastic), and has a complete confusion graph with no disjoint-support input pair. -/
theorem fanoKSingular7_complete_confusionGraph :
    IsKSingularChannel 3 fanoKSingular7 ∧ (3 : ℕ) ≤ 7 / 2 ∧
      (∀ y : Fin 7, (Finset.univ.filter (fun x : Fin 7 ↦ fanoKSingular7 x y ≠ 0)).card = 3) ∧
      (∀ x₁ x₂ : Fin 7, x₁ ≠ x₂ → (confusionGraph fanoKSingular7).Adj x₁ x₂) ∧
      ¬ ∃ x₁ x₂ : Fin 7, Disjoint (fanoKSingular7 x₁).support (fanoKSingular7 x₂).support := by
  have hcomp : ∀ x₁ x₂ : Fin 7, x₁ ≠ x₂ → (confusionGraph fanoKSingular7).Adj x₁ x₂ := by
    intro x₁ x₂ hne; rw [confusionGraph_adj_iff]
    obtain ⟨y, hy1, hy2⟩ : ∃ y : Fin 7,
        (y = x₁ ∨ y = x₁ + 1 ∨ y = x₁ + 3) ∧ (y = x₂ ∨ y = x₂ + 1 ∨ y = x₂ + 3) := by
      fin_cases x₁ <;> fin_cases x₂ <;> decide
    exact ⟨hne, y, by simp [hy1], by simp [hy2]⟩
  refine ⟨?_, by decide, ?_, hcomp, fun hdisj ↦
    (not_isComplete_confusionGraph_iff_exists_disjoint_support fanoKSingular7).2 hdisj hcomp⟩
  · rw [isKSingularChannel_iff]; intro x y; rw [fanoKSingular7_apply]; split_ifs <;> simp
  · intro y
    have hfilt : Finset.univ.filter (fun x : Fin 7 ↦ fanoKSingular7 x y ≠ 0) =
        Finset.univ.filter (fun x : Fin 7 ↦ y = x ∨ y = x + 1 ∨ y = x + 3) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fanoKSingular7_apply]
      split_ifs with h <;> simp [h]
    rw [hfilt]; fin_cases y <;> decide

/-- `fanoKSingular7` is doubly stochastic (`∑ x, fanoKSingular7 x y = 1` for every `y`). -/
theorem fanoKSingular7_col_sum (y : Fin 7) : ∑ x : Fin 7, fanoKSingular7 x y = 1 := by
  have hmem : ∀ x : Fin 7, fanoKSingular7 x y ≠ 0 ↔ y = x ∨ y = x + 1 ∨ y = x + 3 := fun x ↦ by
    rw [fanoKSingular7_apply]; split_ifs with h <;> simp [h]
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun x hx ↦ by
    rw [fanoKSingular7_apply, ite_eq_left ((hmem x).1 (Finset.mem_filter.1 hx).2)],
    Finset.sum_const, (fanoKSingular7_complete_confusionGraph.2.2.1 y), nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

end ConfusionGraphAndExamples

end Papers.arxiv_2501_11473
