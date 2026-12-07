module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onrina Chandra, Min-ge Xie, "Finite-Sample
   Valid Rank Confidence Sets for a Broad Class of Statistical and Machine Learning Models",
   arXiv:2512.00316 (v2), https://arxiv.org/abs/2512.00316. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00316.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Coverage and Discordance Bounds

Formalization of the finite-sample coverage guarantees and discordance bounds for rank
confidence sets under standard Lean axioms (`arXiv:2512.00316v2`, Section 2 and Appendix).

## Source correspondence

- `\label{thm_rank_confidence_jrssb}` and `\label{alg:construction}` (`arXiv:2512.00316v2`,
  Section 2.1): `satisfiesRankBrackets_of_rankVector_eq`, `event_borel_subset_rankConfidenceSet`,
  `coverage_algoRankConfidenceSet`, `coverage_rankConfidenceSet`,
  `coverage_algoRankConfidenceSet_approx`, `coverage_rankConfidenceSet_approx`,
  `coverage_rankConfidenceSetFixed`, `coverage_rankConfidenceSetFixed_approx`.
- `\label{thm:disc-markov-ordered}` and `\label{eq:disc-basic-ordered}` (`arXiv:2512.00316v2`,
  Section 2.2): `sign_flip_imp_gap_le`, `prob_discordanceCount_ge_le`,
  `prob_discordanceCount_lt_ge_of_markov`, `prob_pair_gap_le_of_variance`,
  `prob_discordanceCount_ge_le_of_variance`, `prob_discordanceCount_lt_ge_of_variance`,
  `prob_pair_gap_le_of_second_moment`, `prob_discordanceCount_ge_le_of_second_moment`,
  `prob_pair_gap_le_of_subgaussian`, `prob_discordanceCount_ge_le_of_subgaussian`,
  `prob_discordanceCount_lt_ge_of_subgaussian`,
  `prob_discordanceCount_ge_le_of_subgaussian_uniform`,
  `prob_discordanceCount_lt_ge_of_subgaussian_uniform`.
- `\label{coverage-disc}` (`arXiv:2512.00316v2`, Section 2.2):
  `prob_not_mem_candidateRankSet_le_of_rank_eq`, `prob_not_mem_candidateRankSet_le`,
  `prob_not_mem_candidateRankSet_exp_le`.
- `\label{subsec:refinedset}` and `\label{alg:candidate}` (`arXiv:2512.00316v2`, Section 2.2):
  `coverage_refinedRankConfidenceSet_pow`, `coverage_refinedRankConfidenceSet`,
  `coverage_refinedRankConfidenceSet_approx_pow`, `coverage_refinedRankConfidenceSet_approx`,
  `coverage_refinedRankConfidenceSetFixed_pow`, `coverage_refinedRankConfidenceSetFixed`,
  `coverage_refinedRankConfidenceSetFixed_approx_pow`,
  `coverage_refinedRankConfidenceSetFixed_approx`.

## Formalization Notes

In `arXiv:2512.00316v2`, `\label{thm:disc-markov-ordered}`(a) omits zero-mean pairwise contrasts
`E[δ_{ij}] = 0` before applying Chebyshev's inequality, and `\label{coverage-disc}` (and
Corollary 1) applies a reversed convex Jensen step under unconditional `(A1)` (see
`README.md#formalization-notes` and `Counterexamples.lean`). We formalize both centered-variance and
uncentered
second-moment bounds, and prove uniform exponential decay `∃ c₀ > 0, ∀ V, ...` under the
`μU`-almost-sure conditional neighborhood mass bound `c_n ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2512_00316

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma nullMeasurableSet_signFlip_of_aestronglyMeasurable {Ω D : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} {θhat : D → Fin K → ℝ} {d : Ω → D}
    {θ₀ : Fin K → ℝ} {i j : Fin K}
    (h : AEStronglyMeasurable (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P) :
    NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P := by
  have hfn : (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j)) =
      fun ω ↦ (((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) + (θ₀ i - θ₀ j)) *
        (θ₀ i - θ₀ j) := by
    ext ω; ring
  have ham : AEMeasurable (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j)) P := by
    rw [hfn]
    exact (h.aemeasurable.add_const _).mul_const _
  exact ham.nullMeasurable measurableSet_Iio

/-! ### Exact and approximate coverage of base rank confidence sets -/

section BaseCoverage

variable {Ω D U_space Θ Τ : Type*} {K : ℕ}

/-- Any score vector `θ` having the same full rank vector as `H d u` satisfies the rank
bracket inequalities induced by `H d u` on every subset `J`. -/
lemma satisfiesRankBrackets_of_rankVector_eq {H : D → U_space → Fin K → ℝ} {d : D} {u : U_space}
    {θ : Fin K → ℝ} (hEq : rankVector (H d u) = rankVector θ) (J : Finset (Fin K)) :
    SatisfiesRankBrackets H d u J (rankSubset (rankVector θ) J) := by
  rw [satisfiesRankBrackets_iff]
  intro k
  rw [rankSubset_apply, rankVector_apply]
  exact ⟨card_lowerNeighborSet_add_one_le_of_rankVector_eq hEq.symm k.1,
    rankValue_le_card_sub_card_upperNeighborSet_of_rankVector_eq hEq.symm k.1⟩

/-- Pointwise membership in `algoRankConfidenceSet` when the model and Borel conditions hold. -/
lemma mem_algoRankConfidenceSet_of_model {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : D} {u : U_space} {θ₀ : Θ}
    (hEq : rankVector (H d u) = rankVector (S_param θ₀)) (hT : T u θ₀ ∈ B θ₀) :
    rankSubset (rankVector (S_param θ₀)) I ∈ algoRankConfidenceSet H S_param T B I d := by
  rw [mem_algoRankConfidenceSet_iff]
  exact ⟨θ₀, rfl, u, hT, satisfiesRankBrackets_of_rankVector_eq hEq Finset.univ⟩

/-- Pointwise membership in `rankConfidenceSet` when the model and Borel conditions hold. -/
lemma mem_rankConfidenceSet_of_model {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : D} {u : U_space} {θ₀ : Θ}
    (hEq : rankVector (H d u) = rankVector (S_param θ₀)) (hT : T u θ₀ ∈ B θ₀) :
    rankSubset (rankVector (S_param θ₀)) I ∈ rankConfidenceSet H S_param T B I d :=
  algoRankConfidenceSet_subset_rankConfidenceSet H S_param T B I d
    (mem_algoRankConfidenceSet_of_model hEq hT)

/-- Pointwise membership in `rankConfidenceSetFixed` when the model and Borel conditions
hold. -/
lemma mem_rankConfidenceSetFixed_of_model {H : D → U_space → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {I : Finset (Fin K)} {d : D} {u : U_space} {θ₀ : Θ} {R₀ : Fin K → ℕ}
    (hEq : rankVector (H d u) = R₀) (hT : T u θ₀ ∈ B θ₀) :
    rankSubset R₀ I ∈ rankConfidenceSetFixed H T B θ₀ I d := by
  simp_rw [mem_rankConfidenceSetFixed_iff, satisfiesRankBrackets_iff]
  refine ⟨u, hT, fun k ↦ ?_⟩
  have hval : R₀ k.1 = rankValue (H d u) k.1 := by
    simpa [rankVector_apply] using congrFun hEq.symm k.1
  rw [rankSubset_apply, hval]
  exact ⟨card_lowerNeighborSet_add_one_le_rankValue H d u k.1,
    rankValue_le_card_sub_card_upperNeighborSet H d u k.1⟩

/-- Event inclusion showing that the Borel event (intersected with the model rank identity)
is contained in the rank confidence set coverage event. -/
theorem event_borel_subset_rankConfidenceSet (H : D → U_space → Fin K → ℝ)
    (S_param : Θ → Fin K → ℝ) (T : U_space → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K))
    (d : Ω → D) (U : Ω → U_space) (θ₀ : Θ) :
    {ω | rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀)} ∩
        {ω | T (U ω) θ₀ ∈ B θ₀} ⊆
      {ω | rankSubset (rankVector (S_param θ₀)) I ∈ rankConfidenceSet H S_param T B I (d ω)} :=
  fun _ ⟨hEq, hT⟩ ↦ mem_rankConfidenceSet_of_model hEq hT

/-- Event inclusion for the full-bracket rank confidence set `algoRankConfidenceSet`. -/
theorem event_borel_subset_algoRankConfidenceSet (H : D → U_space → Fin K → ℝ)
    (S_param : Θ → Fin K → ℝ) (T : U_space → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K))
    (d : Ω → D) (U : Ω → U_space) (θ₀ : Θ) :
    {ω | rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀)} ∩
        {ω | T (U ω) θ₀ ∈ B θ₀} ⊆
      {ω | rankSubset (rankVector (S_param θ₀)) I ∈
        algoRankConfidenceSet H S_param T B I (d ω)} :=
  fun _ ⟨hEq, hT⟩ ↦ mem_algoRankConfidenceSet_of_model hEq hT

/-- Event inclusion for the fixed-parameter rank confidence set. -/
theorem event_borel_subset_rankConfidenceSetFixed (H : D → U_space → Fin K → ℝ)
    (T : U_space → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : Ω → D) (U : Ω → U_space)
    (θ₀ : Θ) (R₀ : Fin K → ℕ) :
    {ω | rankVector (H (d ω) (U ω)) = R₀} ∩ {ω | T (U ω) θ₀ ∈ B θ₀} ⊆
      {ω | rankSubset R₀ I ∈ rankConfidenceSetFixed H T B θ₀ I (d ω)} :=
  fun _ ⟨hEq, hT⟩ ↦ mem_rankConfidenceSetFixed_of_model hEq hT

/-- Exact finite-sample coverage guarantee for the full-bracket rank confidence set. -/
theorem coverage_algoRankConfidenceSet [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D}
    {U : Ω → U_space} {θ₀ : Θ} {α : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀))
    (hBorel : 1 - α ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    1 - α ≤ P.real {ω | rankSubset (rankVector (S_param θ₀)) I ∈
      algoRankConfidenceSet H S_param T B I (d ω)} := by
  refine hBorel.trans (measureReal_mono_ae ?_)
  filter_upwards [hModel] with ω hEq hT
  exact mem_algoRankConfidenceSet_of_model hEq hT

/-- Exact finite-sample coverage guarantee for the rank confidence set. -/
theorem coverage_rankConfidenceSet [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D} {U : Ω → U_space} {θ₀ : Θ} {α : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀))
    (hBorel : 1 - α ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    1 - α ≤ P.real {ω | rankSubset (rankVector (S_param θ₀)) I ∈
      rankConfidenceSet H S_param T B I (d ω)} :=
  (coverage_algoRankConfidenceSet (I := I) hModel hBorel).trans
    (measureReal_mono fun ω hω ↦ algoRankConfidenceSet_subset_rankConfidenceSet _ _ _ _ _ _ hω)

/-- Approximate finite-sample coverage guarantee for the full-bracket rank confidence set. -/
theorem coverage_algoRankConfidenceSet_approx [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D}
    {U : Ω → U_space} {θ₀ : Θ} {α δ : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀))
    (hBorel : (1 - α) * (1 + δ) ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    (1 - α) * (1 + δ) ≤ P.real {ω | rankSubset (rankVector (S_param θ₀)) I ∈
      algoRankConfidenceSet H S_param T B I (d ω)} := by
  refine hBorel.trans (measureReal_mono_ae ?_)
  filter_upwards [hModel] with ω hEq hT
  exact mem_algoRankConfidenceSet_of_model hEq hT

/-- Approximate finite-sample coverage guarantee for the rank confidence set. -/
theorem coverage_rankConfidenceSet_approx [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D}
    {U : Ω → U_space} {θ₀ : Θ} {α δ : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = rankVector (S_param θ₀))
    (hBorel : (1 - α) * (1 + δ) ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    (1 - α) * (1 + δ) ≤ P.real {ω | rankSubset (rankVector (S_param θ₀)) I ∈
      rankConfidenceSet H S_param T B I (d ω)} :=
  (coverage_algoRankConfidenceSet_approx (I := I) hModel hBorel).trans
    (measureReal_mono fun ω hω ↦ algoRankConfidenceSet_subset_rankConfidenceSet _ _ _ _ _ _ hω)

/-- Exact finite-sample coverage guarantee for the fixed-parameter rank confidence set. -/
theorem coverage_rankConfidenceSetFixed [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : D → U_space → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D} {U : Ω → U_space} {θ₀ : Θ}
    {R₀ : Fin K → ℕ} {α : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = R₀)
    (hBorel : 1 - α ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    1 - α ≤ P.real {ω | rankSubset R₀ I ∈ rankConfidenceSetFixed H T B θ₀ I (d ω)} := by
  refine hBorel.trans (measureReal_mono_ae ?_)
  filter_upwards [hModel] with ω hEq hT
  exact mem_rankConfidenceSetFixed_of_model hEq hT

/-- Approximate finite-sample coverage guarantee for the fixed-parameter rank confidence set. -/
theorem coverage_rankConfidenceSetFixed_approx [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : D → U_space → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {I : Finset (Fin K)} {d : Ω → D} {U : Ω → U_space} {θ₀ : Θ}
    {R₀ : Fin K → ℕ} {α δ : ℝ}
    (hModel : ∀ᵐ ω ∂P, rankVector (H (d ω) (U ω)) = R₀)
    (hBorel : (1 - α) * (1 + δ) ≤ P.real {ω | T (U ω) θ₀ ∈ B θ₀}) :
    (1 - α) * (1 + δ) ≤
      P.real {ω | rankSubset R₀ I ∈ rankConfidenceSetFixed H T B θ₀ I (d ω)} := by
  refine hBorel.trans (measureReal_mono_ae ?_)
  filter_upwards [hModel] with ω hEq hT
  exact mem_rankConfidenceSetFixed_of_model hEq hT

end BaseCoverage

/-! ### Discordance Markov, Chebyshev, and sub-Gaussian concentration bounds -/

section DiscordanceBounds

variable {Ω D : Type*} {K : ℕ}

/-- Sign-reversal inclusion: whenever `(a - b) * (x - y) < 0`, the estimation error
`|(a - b) - (x - y)|` is at least the true gap `|x - y|`. -/
lemma sign_flip_imp_gap_le {a b x y : ℝ} (h : (a - b) * (x - y) < 0) :
    |x - y| ≤ |(a - b) - (x - y)| := by
  rcases lt_trichotomy (x - y) 0 with hxy | hxy | hxy
  · have hab : 0 < a - b := by nlinarith
    rw [abs_of_neg hxy, abs_of_pos (by linarith)]; linarith
  · simp [hxy] at h
  · have hab : a - b < 0 := by nlinarith
    rw [abs_of_pos hxy, abs_of_neg (by linarith)]; linarith

/-- Integrability of the real-valued discordance count under null-measurability of the pairwise
sign-flip events. -/
lemma integrable_discordanceCount [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    (hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P) :
    Integrable (fun ω ↦ (discordanceCount θhat (d ω) θ₀ : ℝ)) P := by
  classical
  have hsum : (fun ω ↦ (discordanceCount θhat (d ω) θ₀ : ℝ)) =
      fun ω ↦ ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        {ω' | (θhat (d ω') p.1 - θhat (d ω') p.2) * (θ₀ p.1 - θ₀ p.2) < 0}.indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [discordanceCount_eq_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by simp [Set.indicator_apply]
  rw [hsum]
  refine integrable_finsetSum _ fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (hnull p.1 p.2 hp.2)

/-- Null-measurability of `{ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c}` under
null-measurability of the pairwise sign-flip events. -/
lemma nullMeasurableSet_discordanceCount_lt [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} (c : ℝ)
    (hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P) :
    NullMeasurableSet {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} P :=
  nullMeasurableSet_lt (integrable_discordanceCount hnull).aemeasurable aemeasurable_const

/-- Base Markov bound for the pairwise discordance count. -/
theorem prob_discordanceCount_ge_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P) :
    P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        P.real {ω | |θ₀ p.1 - θ₀ p.2| ≤
          |(θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2)|}) / c := by
  classical
  let S := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)
  let A : Fin K × Fin K → Set Ω :=
    fun p ↦ {ω | (θhat (d ω) p.1 - θhat (d ω) p.2) * (θ₀ p.1 - θ₀ p.2) < 0}
  have hf_int := integrable_discordanceCount hnull
  have hmarkov : c * P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      ∫ ω, (discordanceCount θhat (d ω) θ₀ : ℝ) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      hf_int c
  have hint_eq : ∫ ω, (discordanceCount θhat (d ω) θ₀ : ℝ) ∂P = ∑ p ∈ S, P.real (A p) := by
    have hcongr : (fun ω ↦ (discordanceCount θhat (d ω) θ₀ : ℝ)) =
        fun ω ↦ ∑ p ∈ S, (A p).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      rw [discordanceCount_eq_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [A, Set.indicator_apply]
    rw [hcongr, integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      rw [integral_indicator₀ (hnull p.1 p.2 hp.2), setIntegral_const, smul_eq_mul, mul_one]
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (hnull p.1 p.2 hp.2)
  have hsum_le : ∑ p ∈ S, P.real (A p) ≤
      ∑ p ∈ S, P.real {ω | |θ₀ p.1 - θ₀ p.2| ≤
        |(θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2)|} :=
    Finset.sum_le_sum fun p _ ↦ measureReal_mono fun _ hω ↦ sign_flip_imp_gap_le hω
  rw [le_div_iff₀' hc]
  exact hmarkov.trans (hint_eq.le.trans hsum_le)

/-- Complement probability lower bound derived from any upper tail bound on `discordanceCount`. -/
lemma prob_discordanceCount_lt_ge [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} {c bound : ℝ}
    (hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P)
    (hbound : P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤ bound) :
    1 - bound ≤ P.real {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} := by
  have hcompl : {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} =
      {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)}ᶜ := by
    ext ω; simp [not_le]
  have hnull_ge : NullMeasurableSet {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} P :=
    nullMeasurableSet_le aemeasurable_const (integrable_discordanceCount hnull).aemeasurable
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull_ge]
  linarith

/-- Lower tail bound for `discordanceCount < c` via Markov's inequality. -/
theorem prob_discordanceCount_lt_ge_of_markov [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P) :
    1 - (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        P.real {ω | |θ₀ p.1 - θ₀ p.2| ≤
          |(θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2)|}) / c ≤
      P.real {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} :=
  prob_discordanceCount_lt_ge hnull (prob_discordanceCount_ge_le hc hnull)

/-- Pairwise Chebyshev bound for an unbiased estimator contrast. -/
theorem prob_pair_gap_le_of_variance [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} {i j : Fin K} {m : ℝ}
    (hMemLp : MemLp (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) 2 P)
    (hMean : ∫ ω, ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ∂P = 0)
    (hVar : variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P ≤ m ^ 2)
    (hgap : θ₀ i ≠ θ₀ j) :
    P.real {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} ≤
      m ^ 2 / (θ₀ i - θ₀ j) ^ 2 := by
  have hpos : 0 < |θ₀ i - θ₀ j| := abs_pos.mpr (sub_ne_zero.mpr hgap)
  have hcheb := meas_ge_le_variance_div_sq hMemLp hpos
  have heq_set : {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} =
      {ω | |θ₀ i - θ₀ j| ≤
        |((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) -
          P[(fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j))]|} := by
    ext ω; simp [hMean]
  rw [heq_set]
  have hreal : P.real {ω | |θ₀ i - θ₀ j| ≤
        |((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) -
          P[(fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j))]|} ≤
      variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P /
        |θ₀ i - θ₀ j| ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  rw [sq_abs] at hreal
  exact hreal.trans (div_le_div_of_nonneg_right hVar (sq_nonneg _))

/-- Pairwise second-moment bound without a mean-zero assumption. -/
theorem prob_pair_gap_le_of_second_moment [MeasurableSpace Ω] {P : Measure Ω}
    {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ} {i j : Fin K} {m : ℝ}
    (hInt : Integrable (fun ω ↦ ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ^ 2) P)
    (hMom : ∫ ω, ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ^ 2 ∂P ≤ m ^ 2)
    (hgap : θ₀ i ≠ θ₀ j) :
    P.real {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} ≤
      m ^ 2 / (θ₀ i - θ₀ j) ^ 2 := by
  have hsq_pos : 0 < (θ₀ i - θ₀ j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hgap)
  have hset : {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} =
      {ω | (θ₀ i - θ₀ j) ^ 2 ≤ ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ^ 2} := by
    ext ω; simp [← sq_abs, sq_le_sq]
  rw [hset, le_div_iff₀' hsq_pos]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hInt _).trans hMom

/-- Finite-variance Chebyshev discordance bound for unbiased pairwise contrasts. -/
theorem prob_discordanceCount_ge_le_of_variance [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {m : Fin K → Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : Fin K, i ≠ j → θ₀ i ≠ θ₀ j)
    (hMemLp : ∀ i j : Fin K, i ≠ j →
      MemLp (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) 2 P)
    (hMean : ∀ i j : Fin K, i ≠ j →
      ∫ ω, ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ∂P = 0)
    (hVar : ∀ i j : Fin K, i ≠ j →
      variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P ≤ (m i j) ^ 2) :
    P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        (m p.1 p.2) ^ 2 / (θ₀ p.1 - θ₀ p.2) ^ 2) / c := by
  have hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P :=
    fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hMemLp i j hij).aestronglyMeasurable
  refine (prob_discordanceCount_ge_le hc hnull).trans ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) hc.le
  rw [Finset.mem_filter] at hp
  exact prob_pair_gap_le_of_variance (hMemLp p.1 p.2 hp.2) (hMean p.1 p.2 hp.2)
    (hVar p.1 p.2 hp.2) (hsep p.1 p.2 hp.2)

/-- Lower tail bound for `discordanceCount < c` under finite variance and unbiased contrasts. -/
theorem prob_discordanceCount_lt_ge_of_variance [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {m : Fin K → Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : Fin K, i ≠ j → θ₀ i ≠ θ₀ j)
    (hMemLp : ∀ i j : Fin K, i ≠ j →
      MemLp (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) 2 P)
    (hMean : ∀ i j : Fin K, i ≠ j →
      ∫ ω, ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ∂P = 0)
    (hVar : ∀ i j : Fin K, i ≠ j →
      variance (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P ≤ (m i j) ^ 2) :
    1 - (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        (m p.1 p.2) ^ 2 / (θ₀ p.1 - θ₀ p.2) ^ 2) / c ≤
      P.real {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} :=
  prob_discordanceCount_lt_ge
    (fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hMemLp i j hij).aestronglyMeasurable)
    (prob_discordanceCount_ge_le_of_variance hc hsep hMemLp hMean hVar)

/-- Second-moment Chebyshev discordance bound without mean-zero assumptions. -/
theorem prob_discordanceCount_ge_le_of_second_moment [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {m : Fin K → Fin K → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : Fin K, i ≠ j → θ₀ i ≠ θ₀ j)
    (hInt : ∀ i j : Fin K, i ≠ j →
      Integrable (fun ω ↦ ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ^ 2) P)
    (hAsm : ∀ i j : Fin K, i ≠ j →
      AEStronglyMeasurable (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) P)
    (hMom : ∀ i j : Fin K, i ≠ j →
      ∫ ω, ((θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) ^ 2 ∂P ≤ (m i j) ^ 2) :
    P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        (m p.1 p.2) ^ 2 / (θ₀ p.1 - θ₀ p.2) ^ 2) / c := by
  have hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P :=
    fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable (hAsm i j hij)
  refine (prob_discordanceCount_ge_le hc hnull).trans ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) hc.le
  rw [Finset.mem_filter] at hp
  exact prob_pair_gap_le_of_second_moment (hInt p.1 p.2 hp.2) (hMom p.1 p.2 hp.2)
    (hsep p.1 p.2 hp.2)

/-- Pairwise two-sided sub-Gaussian tail bound on the estimation error against the true gap. -/
theorem prob_pair_gap_le_of_subgaussian [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {i j : Fin K} {τSq : ℝ≥0}
    (hSubG : HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) τSq P) :
    P.real {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} ≤
      2 * Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) := by
  let δ : Ω → ℝ := fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)
  have hsub : {ω | |θ₀ i - θ₀ j| ≤ |δ ω|} ⊆
      {ω | |θ₀ i - θ₀ j| ≤ δ ω} ∪ {ω | |θ₀ i - θ₀ j| ≤ -δ ω} := by
    intro ω hω
    change |θ₀ i - θ₀ j| ≤ |δ ω| at hω
    rcases le_abs.mp hω with h | h <;> [exact Or.inl h; exact Or.inr h]
  have h1 : P.real {ω | |θ₀ i - θ₀ j| ≤ δ ω} ≤
      Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) := by
    have h := hSubG.measure_ge_le (abs_nonneg (θ₀ i - θ₀ j))
    rwa [sq_abs] at h
  have h2 : P.real {ω | |θ₀ i - θ₀ j| ≤ -δ ω} ≤
      Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) := by
    have h := hSubG.neg.measure_ge_le (abs_nonneg (θ₀ i - θ₀ j))
    rwa [sq_abs] at h
  calc P.real {ω | |θ₀ i - θ₀ j| ≤ |δ ω|}
      ≤ P.real {ω | |θ₀ i - θ₀ j| ≤ δ ω} + P.real {ω | |θ₀ i - θ₀ j| ≤ -δ ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) +
          Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) := add_le_add h1 h2
    _ = 2 * Real.exp (-(θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ))) := by ring

/-- Uniform pairwise sub-Gaussian bound safely handling zero sub-Gaussian parameter. -/
theorem prob_pair_gap_le_of_subgaussian_uniform [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {i j : Fin K} {τSq τMaxSq : ℝ≥0} {Δmin : ℝ}
    (hSubG : HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) τSq P)
    (hτ : τSq ≤ τMaxSq) (hΔ_pos : 0 < Δmin) (hΔ : Δmin ≤ |θ₀ i - θ₀ j|) :
    P.real {ω | |θ₀ i - θ₀ j| ≤ |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} ≤
      2 * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) := by
  by_cases hzero : τSq = 0
  · subst hzero
    have hae := hSubG.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull_ev : P.real {ω | |θ₀ i - θ₀ j| ≤
        |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc P.real {ω | |θ₀ i - θ₀ j| ≤
              |(θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)|}
          ≤ P.real (∅ : Set Ω) := by
            refine measureReal_mono_ae ?_
            filter_upwards [hae] with ω hω hle
            rw [hω, Pi.zero_apply, abs_zero] at hle
            linarith
        _ = 0 := measureReal_empty
    rw [hnull_ev]
    positivity
  · have hτ_pos : (0 : ℝ) < (τSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hzero)
    have hτMax_pos : (0 : ℝ) < (τMaxSq : ℝ) := lt_of_lt_of_le hτ_pos (NNReal.coe_le_coe.mpr hτ)
    refine (prob_pair_gap_le_of_subgaussian hSubG).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq : Δmin ^ 2 ≤ (θ₀ i - θ₀ j) ^ 2 := by
      rw [← sq_abs (θ₀ i - θ₀ j)]
      exact pow_le_pow_left₀ hΔ_pos.le hΔ 2
    have hdiv : Δmin ^ 2 / (2 * (τMaxSq : ℝ)) ≤ (θ₀ i - θ₀ j) ^ 2 / (2 * (τSq : ℝ)) :=
      div_le_div₀ (sq_nonneg _) hsq (by positivity) (by linarith [NNReal.coe_le_coe.mpr hτ])
    rw [neg_div, neg_div]
    linarith

/-- Sub-Gaussian discordance tail bound summed over ordered pairs `i ≠ j`. -/
theorem prob_discordanceCount_ge_le_of_subgaussian [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {τSq : Fin K → Fin K → ℝ≥0} {c : ℝ} (hc : 0 < c)
    (hSubG : ∀ i j : Fin K, i ≠ j →
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) (τSq i j) P) :
    P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        2 * Real.exp (-(θ₀ p.1 - θ₀ p.2) ^ 2 / (2 * (τSq p.1 p.2 : ℝ)))) / c := by
  have hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P :=
    fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hSubG i j hij).aestronglyMeasurable
  refine (prob_discordanceCount_ge_le hc hnull).trans ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) hc.le
  rw [Finset.mem_filter] at hp
  exact prob_pair_gap_le_of_subgaussian (hSubG p.1 p.2 hp.2)

/-- Lower tail bound for `discordanceCount < c` under pairwise sub-Gaussianity. -/
theorem prob_discordanceCount_lt_ge_of_subgaussian [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {τSq : Fin K → Fin K → ℝ≥0} {c : ℝ} (hc : 0 < c)
    (hSubG : ∀ i j : Fin K, i ≠ j →
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) (τSq i j) P) :
    1 - (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        2 * Real.exp (-(θ₀ p.1 - θ₀ p.2) ^ 2 / (2 * (τSq p.1 p.2 : ℝ)))) / c ≤
      P.real {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} :=
  prob_discordanceCount_lt_ge
    (fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hSubG i j hij).aestronglyMeasurable)
    (prob_discordanceCount_ge_le_of_subgaussian hc hSubG)

private lemma card_offdiag_cast_eq (K : ℕ) :
    (#(Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)) : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) := by
  have hcard : #(Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)) = K * K - K := by
    have hpart : Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin K × Fin K)) \ Finset.univ.image (fun k : Fin K ↦ (k, k)) := by
      ext ⟨i, j⟩; simp [eq_comm]
    rw [hpart, Finset.card_sdiff]
    have himg : Finset.univ.image (fun k : Fin K ↦ (k, k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr himg, Finset.card_image_of_injective _ (fun a b h ↦ by
      simpa using congrArg Prod.fst h), Finset.card_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [hcard, Nat.cast_sub (Nat.le_mul_self K), Nat.cast_mul]
  ring

/-- Uniform exponential decay bound for `discordanceCount ≥ c` with minimum gap `Δmin > 0`
and uniform sub-Gaussian parameter `τMaxSq`. -/
theorem prob_discordanceCount_ge_le_of_subgaussian_uniform [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {τSq : Fin K → Fin K → ℝ≥0} {τMaxSq : ℝ≥0} {Δmin c : ℝ} (hc : 0 < c)
    (hΔ_pos : 0 < Δmin) (hΔ : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (hτ : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τMaxSq)
    (hSubG : ∀ i j : Fin K, i ≠ j →
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) (τSq i j) P) :
    P.real {ω | c ≤ (discordanceCount θhat (d ω) θ₀ : ℝ)} ≤
      (2 * (K : ℝ) * ((K : ℝ) - 1) / c) * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) := by
  have hnull : ∀ i j : Fin K, i ≠ j →
      NullMeasurableSet {ω | (θhat (d ω) i - θhat (d ω) j) * (θ₀ i - θ₀ j) < 0} P :=
    fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hSubG i j hij).aestronglyMeasurable
  refine (prob_discordanceCount_ge_le hc hnull).trans ?_
  have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        P.real {ω | |θ₀ p.1 - θ₀ p.2| ≤
          |(θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2)|} ≤
      ∑ _p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        2 * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact prob_pair_gap_le_of_subgaussian_uniform (hSubG p.1 p.2 hp.2)
      (hτ p.1 p.2 hp.2) hΔ_pos (hΔ p.1 p.2 hp.2)
  have hconst : (∑ _p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        2 * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ)))) =
      2 * (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_offdiag_cast_eq]; ring
  calc (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
          P.real {ω | |θ₀ p.1 - θ₀ p.2| ≤
            |(θhat (d ω) p.1 - θhat (d ω) p.2) - (θ₀ p.1 - θ₀ p.2)|}) / c
      ≤ (2 * (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ)))) / c :=
        div_le_div_of_nonneg_right (hsum.trans_eq hconst) hc.le
    _ = (2 * (K : ℝ) * ((K : ℝ) - 1) / c) * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) := by
        ring

/-- Uniform exponential lower tail bound for `discordanceCount < c`. -/
theorem prob_discordanceCount_lt_ge_of_subgaussian_uniform [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θhat : D → Fin K → ℝ} {d : Ω → D} {θ₀ : Fin K → ℝ}
    {τSq : Fin K → Fin K → ℝ≥0} {τMaxSq : ℝ≥0} {Δmin c : ℝ} (hc : 0 < c)
    (hΔ_pos : 0 < Δmin) (hΔ : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (hτ : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τMaxSq)
    (hSubG : ∀ i j : Fin K, i ≠ j →
      HasSubgaussianMGF (fun ω ↦ (θhat (d ω) i - θhat (d ω) j) - (θ₀ i - θ₀ j)) (τSq i j) P) :
    1 - (2 * (K : ℝ) * ((K : ℝ) - 1) / c) * Real.exp (-Δmin ^ 2 / (2 * (τMaxSq : ℝ))) ≤
      P.real {ω | (discordanceCount θhat (d ω) θ₀ : ℝ) < c} :=
  prob_discordanceCount_lt_ge
    (fun i j hij ↦ nullMeasurableSet_signFlip_of_aestronglyMeasurable
      (hSubG i j hij).aestronglyMeasurable)
    (prob_discordanceCount_ge_le_of_subgaussian_uniform hc hΔ_pos hΔ hτ hSubG)

end DiscordanceBounds

/-! ### Candidate rank set coverage under conditional neighborhood mass -/

section CandidateCoverage

variable {ΩU ΩV D U_space : Type*} {K V : ℕ}

private lemma prod_miss_neighborhood_le [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {U : ΩU → U_space} {v : ΩV → Fin V → U_space} {Q : U_space → Set U_space} {c_n : ℝ}
    (hU_meas : Measurable U) (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) :
    (μU.prod μV).real (⋂ b : Fin V, {p : ΩU × ΩV | v p.2 b ∉ Q (U p.1)}) ≤
      (1 - c_n) ^ V := by
  let G : Set (ΩU × ΩV) := ⋂ b : Fin V, {p : ΩU × ΩV | v p.2 b ∉ Q (U p.1)}
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun b ↦
    (((hU_meas.comp measurable_fst).prodMk ((hv_meas b).comp measurable_snd)) hQ_meas).compl
  have hQ_sec : ∀ u : U_space, MeasurableSet (Q u) := fun _ ↦ measurable_prodMk_left hQ_meas
  have hprod := Measure.prod_apply (μ := μU) (ν := μV) hG_meas
  have hae_sec : ∀ᵐ ωU ∂μU, μV (Prod.mk ωU ⁻¹' G) ≤ ENNReal.ofReal ((1 - c_n) ^ V) := by
    filter_upwards [hA1] with ωU hωU
    have hpre : Prod.mk ωU ⁻¹' G =
        ⋂ b ∈ (Finset.univ : Finset (Fin V)), (fun ωV ↦ v ωV b) ⁻¹' (Q (U ωU))ᶜ := by
      ext ωV; simp [G]
    rw [hpre, hv_indep.measure_inter_preimage_eq_mul Finset.univ
      (fun _ _ ↦ (hQ_sec (U ωU)).compl)]
    have hfactor : ∀ b : Fin V,
        μV ((fun ωV ↦ v ωV b) ⁻¹' (Q (U ωU))ᶜ) ≤ ENNReal.ofReal (1 - c_n) := by
      intro b
      have hm : MeasurableSet {ωV | v ωV b ∈ Q (U ωU)} := hv_meas b (hQ_sec (U ωU))
      have hcompl : (fun ωV ↦ v ωV b) ⁻¹' (Q (U ωU))ᶜ = {ωV | v ωV b ∈ Q (U ωU)}ᶜ := rfl
      rw [hcompl, measure_compl hm (measure_ne_top μV _), measure_univ]
      have hle_meas : ENNReal.ofReal c_n ≤ μV {ωV | v ωV b ∈ Q (U ωU)} := by
        rw [← ofReal_measureReal (measure_ne_top μV _)]
        exact ENNReal.ofReal_le_ofReal (hωU b)
      refine (tsub_le_tsub_left hle_meas 1).trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hc_pos.le]
    calc ∏ b : Fin V, μV ((fun ωV ↦ v ωV b) ⁻¹' (Q (U ωU))ᶜ)
        ≤ ∏ _b : Fin V, ENNReal.ofReal (1 - c_n) := Finset.prod_le_prod fun b _ ↦ hfactor b
      _ = (ENNReal.ofReal (1 - c_n)) ^ V := by simp
      _ = ENNReal.ofReal ((1 - c_n) ^ V) :=
          (ENNReal.ofReal_pow (sub_nonneg.mpr hc_le) V).symm
  have hlint : (μU.prod μV) G ≤ ENNReal.ofReal ((1 - c_n) ^ V) := by
    calc (μU.prod μV) G = ∫⁻ ωU, μV (Prod.mk ωU ⁻¹' G) ∂μU := hprod
      _ ≤ ∫⁻ _ωU, ENNReal.ofReal ((1 - c_n) ^ V) ∂μU := lintegral_mono_ae hae_sec
      _ = ENNReal.ofReal ((1 - c_n) ^ V) := by simp
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (sub_nonneg.mpr hc_le) V) hlint

private lemma pow_one_sub_le_exp {c_n : ℝ} (hc_le : c_n ≤ 1) (V : ℕ) :
    (1 - c_n) ^ V ≤ Real.exp (-c_n * (V : ℝ)) := by
  calc (1 - c_n) ^ V ≤ (Real.exp (-c_n)) ^ V :=
        pow_le_pow_left₀ (sub_nonneg.mpr hc_le) (Real.one_sub_le_exp_neg c_n) V
    _ = Real.exp ((V : ℝ) * (-c_n)) := (Real.exp_nat_mul (-c_n) V).symm
    _ = Real.exp (-c_n * (V : ℝ)) := by ring_nf

/-- Candidate rank set failure bound when `hQ_rank` directly equates candidate ranks on the
neighborhood `Q (U)` to `R₀`. -/
theorem prob_not_mem_candidateRankSet_le_of_rank_eq [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {H : D → U_space → Fin K → ℝ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Fin K → ℝ} {R₀ : Fin K → ℕ} {c_n : ℝ}
    (hU_meas : Measurable U) (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU, ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = R₀)
    (hR₀ : rankVector θ₀ = R₀) (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) :
    (μU.prod μV).real {p : ΩU × ΩV | R₀ ∉ candidateRankSet H θhat c (d p.1) (v p.2)} ≤
      (1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c}) + (1 - c_n) ^ V := by
  let B : Set ΩU := {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c}
  let G : Set (ΩU × ΩV) := ⋂ b : Fin V, {p : ΩU × ΩV | v p.2 b ∉ Q (U p.1)}
  have hae_sub : {p : ΩU × ΩV | R₀ ∉ candidateRankSet H θhat c (d p.1) (v p.2)} ≤ᵐ[μU.prod μV]
      (Bᶜ ×ˢ Set.univ) ∪ G := by
    have hQ_prod :=
      (measurePreserving_fst (μ := μU) (ν := μV)).quasiMeasurePreserving.ae hQ_rank
    filter_upwards [hQ_prod] with p hp_rank hp_notmem
    by_cases hB : p.1 ∈ B
    · refine Or.inr (Set.mem_iInter.mpr fun b hbQ ↦ hp_notmem ?_)
      rw [mem_candidateRankSet_iff]
      refine ⟨b, hp_rank (v p.2 b) hbQ, ?_⟩
      rw [discordanceCount_eq_of_rankVector_eq ((hp_rank (v p.2 b) hbQ).trans hR₀.symm)]
      exact hB
    · exact Or.inl ⟨hB, Set.mem_univ p.2⟩
  have hB_prod : (μU.prod μV).real (Bᶜ ×ˢ Set.univ) = 1 - μU.real B := by
    rw [measureReal_prod_prod, probReal_univ, mul_one, probReal_compl_eq_one_sub₀ hB_null]
  have hG_le := prod_miss_neighborhood_le hU_meas hv_meas hv_indep hQ_meas hc_pos hc_le hA1
  calc (μU.prod μV).real {p : ΩU × ΩV | R₀ ∉ candidateRankSet H θhat c (d p.1) (v p.2)}
      ≤ (μU.prod μV).real ((Bᶜ ×ˢ Set.univ) ∪ G) := measureReal_mono_ae hae_sub
    _ ≤ (μU.prod μV).real (Bᶜ ×ˢ Set.univ) + (μU.prod μV).real G := measureReal_union_le _ _
    _ ≤ (1 - μU.real B) + (1 - c_n) ^ V := by linarith

/-- Candidate rank set non-coverage bound under the almost-sure conditional neighborhood lower
bound. -/
theorem prob_not_mem_candidateRankSet_le [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {θhat : D → Fin K → ℝ} {c : ℝ} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Fin K → ℝ} {R₀ : Fin K → ℕ} {c_n : ℝ}
    (hU_meas : Measurable U) (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c} μU)
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = R₀)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hR₀ : rankVector θ₀ = R₀) (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) :
    (μU.prod μV).real {p : ΩU × ΩV | R₀ ∉ candidateRankSet H θhat c (d p.1) (v p.2)} ≤
      (1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c}) + (1 - c_n) ^ V := by
  have hQ_rank' : ∀ᵐ ωU ∂μU, ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = R₀ := by
    filter_upwards [hModel, hQ_rank] with ωU hM hQ ustar hu
    exact (hQ ustar hu).trans hM
  exact prob_not_mem_candidateRankSet_le_of_rank_eq hU_meas hv_meas hv_indep hQ_meas hB_null
    hQ_rank' hR₀ hc_pos hc_le hA1

/-- Uniform exponential-decay form of the candidate rank set non-coverage bound: a single
rate constant `c₀ > 0` (independent of the Monte Carlo budget `V`) holds across all `V : ℕ`
and all independent repro sample spaces `(ΩV, μV, v)`. -/
theorem prob_not_mem_candidateRankSet_exp_le [MeasurableSpace ΩU]
    [MeasurableSpace U_space] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {H : D → U_space → Fin K → ℝ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {d : ΩU → D} {U : ΩU → U_space} {Q : U_space → Set U_space}
    {θ₀ : Fin K → ℝ} {R₀ : Fin K → ℕ} {c_n : ℝ}
    (hU_meas : Measurable U)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c} μU)
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = R₀)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hR₀ : rankVector θ₀ = R₀) (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1) :
    ∃ c₀ > 0, ∀ {V : ℕ} {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
      [IsProbabilityMeasure μV] {v : ΩV → Fin V → U_space},
      (∀ b : Fin V, Measurable (fun ωV ↦ v ωV b)) →
      iIndepFun (fun b ωV ↦ v ωV b) μV →
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) →
      (μU.prod μV).real {p : ΩU × ΩV | R₀ ∉ candidateRankSet H θhat c (d p.1) (v p.2)} ≤
        (1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ₀ : ℝ) < c}) +
          Real.exp (-c₀ * (V : ℝ)) := by
  refine ⟨c_n, hc_pos, fun {V ΩV _ μV _ v} hv_meas hv_indep hA1 ↦ ?_⟩
  have hpow := pow_one_sub_le_exp hc_le V
  exact (prob_not_mem_candidateRankSet_le hU_meas hv_meas hv_indep hQ_meas hB_null hModel
    hQ_rank hR₀ hc_pos hc_le hA1).trans (by linarith)

end CandidateCoverage

/-! ### Refined rank confidence set coverage -/

section RefinedCoverage

variable {ΩU ΩV D U_space Θ Τ : Type*} {K V : ℕ}

private lemma coverage_refined_inter_bound [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    {μU : Measure ΩU} {μV : Measure ΩV} [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {E₁ : Set ΩU} {E₂ E : Set (ΩU × ΩV)} {p₁ ζ err : ℝ}
    (hbase : p₁ ≤ μU.real E₁) (hcand : (μU.prod μV).real E₂ᶜ ≤ ζ + err)
    (hsub : (E₁ ×ˢ Set.univ) ∩ E₂ ⊆ E) :
    p₁ - ζ - err ≤ (μU.prod μV).real E := by
  have hcov : E₁ ×ˢ Set.univ ⊆ E ∪ E₂ᶜ := by
    classical
    intro p hp
    by_cases h2 : p ∈ E₂
    · exact Or.inl (hsub ⟨hp, h2⟩)
    · exact Or.inr h2
  have hle : (μU.prod μV).real (E₁ ×ˢ Set.univ) ≤
      (μU.prod μV).real E + (μU.prod μV).real E₂ᶜ :=
    (measureReal_mono hcov).trans (measureReal_union_le E E₂ᶜ)
  rw [measureReal_prod_prod, probReal_univ, mul_one] at hle
  linarith

private lemma coverage_refined_pow_aux [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ}
    {c : ℝ} {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {p₁ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector (S_param θ₀))
    (hbase : p₁ ≤ μU.real {ωU | rankSubset (rankVector (S_param θ₀)) I ∈
      rankConfidenceSet H S_param T B I (d ωU)}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} ≤ ζ) :
    p₁ - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector (S_param θ₀)) I ∈
        refinedRankConfidenceSet H S_param T B θhat c I (d p.1) (v p.2)} := by
  have hcand : (μU.prod μV).real {p : ΩU × ΩV |
        rankVector (S_param θ₀) ∈ candidateRankSet H θhat c (d p.1) (v p.2)}ᶜ ≤
      ζ + (1 - c_n) ^ V :=
    (prob_not_mem_candidateRankSet_le hU_meas hv_meas hv_indep hQ_meas hB_null
      hModel hQ_rank rfl hc_pos hc_le hA1).trans (by linarith)
  refine coverage_refined_inter_bound hbase hcand ?_
  rintro ⟨ωU, ωV⟩ ⟨⟨hconf, _⟩, hmem⟩
  exact mem_refinedRankConfidenceSet_iff.mpr ⟨hconf, rankVector (S_param θ₀), hmem, rfl⟩

private lemma coverage_refined_fixed_pow_aux [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {θ_score : Fin K → ℝ} {p₁ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector θ_score)
    (hbase : p₁ ≤ μU.real {ωU | rankSubset (rankVector θ_score) I ∈
      rankConfidenceSetFixed H T B θ₀ I (d ωU)}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} ≤ ζ) :
    p₁ - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector θ_score) I ∈
        refinedRankConfidenceSetFixed H T B θ₀ θhat c I (d p.1) (v p.2)} := by
  have hcand : (μU.prod μV).real {p : ΩU × ΩV |
        rankVector θ_score ∈ candidateRankSet H θhat c (d p.1) (v p.2)}ᶜ ≤
      ζ + (1 - c_n) ^ V :=
    (prob_not_mem_candidateRankSet_le hU_meas hv_meas hv_indep hQ_meas hB_null
      hModel hQ_rank rfl hc_pos hc_le hA1).trans (by linarith)
  refine coverage_refined_inter_bound hbase hcand ?_
  rintro ⟨ωU, ωV⟩ ⟨⟨hconf, _⟩, hmem⟩
  exact mem_refinedRankConfidenceSetFixed_iff.mpr ⟨hconf, rankVector θ_score, hmem, rfl⟩

/-- Finite-sample coverage guarantee for the candidate-refined rank confidence set (power
form). -/
theorem coverage_refinedRankConfidenceSet_pow [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ}
    {c : ℝ} {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {α ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector (S_param θ₀))
    (hBorel : 1 - α ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} ≤ ζ) :
    1 - α - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector (S_param θ₀)) I ∈
        refinedRankConfidenceSet H S_param T B θhat c I (d p.1) (v p.2)} :=
  coverage_refined_pow_aux hModel (coverage_rankConfidenceSet hModel hBorel)
    hU_meas hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ

/-- Uniform finite-sample coverage guarantee for the candidate-refined rank confidence set
(exponential decay form, with rate `c₀ > 0` independent of `V`). -/
theorem coverage_refinedRankConfidenceSet [MeasurableSpace ΩU]
    [MeasurableSpace U_space] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ} {I : Finset (Fin K)}
    {d : ΩU → D} {U : ΩU → U_space} {Q : U_space → Set U_space} {θ₀ : Θ} {α ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector (S_param θ₀))
    (hBorel : 1 - α ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} ≤ ζ) :
    ∃ c₀ > 0, ∀ {V : ℕ} {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
      [IsProbabilityMeasure μV] {v : ΩV → Fin V → U_space},
      (∀ b : Fin V, Measurable (fun ωV ↦ v ωV b)) →
      iIndepFun (fun b ωV ↦ v ωV b) μV →
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) →
      1 - α - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
        (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector (S_param θ₀)) I ∈
          refinedRankConfidenceSet H S_param T B θhat c I (d p.1) (v p.2)} := by
  refine ⟨c_n, hc_pos, fun {V ΩV _ μV _ v} hv_meas hv_indep hA1 ↦ ?_⟩
  have hpow := pow_one_sub_le_exp hc_le V
  have hmain := coverage_refinedRankConfidenceSet_pow (I := I) hModel hBorel hU_meas hv_meas
    hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ
  linarith

/-- Approximate finite-sample coverage guarantee for the candidate-refined rank confidence set
(power form). -/
theorem coverage_refinedRankConfidenceSet_approx_pow [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ}
    {c : ℝ} {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {α δ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector (S_param θ₀))
    (hBorel : (1 - α) * (1 + δ) ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} ≤ ζ) :
    (1 - α) * (1 + δ) - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector (S_param θ₀)) I ∈
        refinedRankConfidenceSet H S_param T B θhat c I (d p.1) (v p.2)} :=
  coverage_refined_pow_aux hModel (coverage_rankConfidenceSet_approx hModel hBorel)
    hU_meas hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ

/-- Uniform approximate finite-sample coverage guarantee for the candidate-refined rank
confidence set (exponential decay form, with rate `c₀ > 0` independent of `V`). -/
theorem coverage_refinedRankConfidenceSet_approx [MeasurableSpace ΩU]
    [MeasurableSpace U_space] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {H : D → U_space → Fin K → ℝ} {S_param : Θ → Fin K → ℝ} {T : U_space → Θ → Τ}
    {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ} {I : Finset (Fin K)}
    {d : ΩU → D} {U : ΩU → U_space} {Q : U_space → Set U_space} {θ₀ : Θ} {α δ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector (S_param θ₀))
    (hBorel : (1 - α) * (1 + δ) ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) (S_param θ₀) : ℝ) < c} ≤ ζ) :
    ∃ c₀ > 0, ∀ {V : ℕ} {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
      [IsProbabilityMeasure μV] {v : ΩV → Fin V → U_space},
      (∀ b : Fin V, Measurable (fun ωV ↦ v ωV b)) →
      iIndepFun (fun b ωV ↦ v ωV b) μV →
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) →
      (1 - α) * (1 + δ) - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
        (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector (S_param θ₀)) I ∈
          refinedRankConfidenceSet H S_param T B θhat c I (d p.1) (v p.2)} := by
  refine ⟨c_n, hc_pos, fun {V ΩV _ μV _ v} hv_meas hv_indep hA1 ↦ ?_⟩
  have hpow := pow_one_sub_le_exp hc_le V
  have hmain := coverage_refinedRankConfidenceSet_approx_pow (I := I) hModel hBorel hU_meas
    hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ
  linarith

/-- Finite-sample coverage guarantee for the fixed-parameter refined rank confidence set (power
form). -/
theorem coverage_refinedRankConfidenceSetFixed_pow [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {θ_score : Fin K → ℝ} {α ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector θ_score)
    (hBorel : 1 - α ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} ≤ ζ) :
    1 - α - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector θ_score) I ∈
        refinedRankConfidenceSetFixed H T B θ₀ θhat c I (d p.1) (v p.2)} :=
  coverage_refined_fixed_pow_aux hModel (coverage_rankConfidenceSetFixed hModel hBorel)
    hU_meas hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ

/-- Uniform finite-sample coverage guarantee for the fixed-parameter refined rank confidence set
(exponential decay form, with rate `c₀ > 0` independent of `V`). -/
theorem coverage_refinedRankConfidenceSetFixed [MeasurableSpace ΩU]
    [MeasurableSpace U_space] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {H : D → U_space → Fin K → ℝ} {T : U_space → Θ → Τ} {B : Θ → Set Τ}
    {θhat : D → Fin K → ℝ} {c : ℝ} {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {θ_score : Fin K → ℝ} {α ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector θ_score)
    (hBorel : 1 - α ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} ≤ ζ) :
    ∃ c₀ > 0, ∀ {V : ℕ} {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
      [IsProbabilityMeasure μV] {v : ΩV → Fin V → U_space},
      (∀ b : Fin V, Measurable (fun ωV ↦ v ωV b)) →
      iIndepFun (fun b ωV ↦ v ωV b) μV →
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) →
      1 - α - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
        (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector θ_score) I ∈
          refinedRankConfidenceSetFixed H T B θ₀ θhat c I (d p.1) (v p.2)} := by
  refine ⟨c_n, hc_pos, fun {V ΩV _ μV _ v} hv_meas hv_indep hA1 ↦ ?_⟩
  have hpow := pow_one_sub_le_exp hc_le V
  have hmain := coverage_refinedRankConfidenceSetFixed_pow (I := I) hModel hBorel hU_meas
    hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ
  linarith

/-- Approximate finite-sample coverage guarantee for the fixed-parameter refined rank confidence
set (power form). -/
theorem coverage_refinedRankConfidenceSetFixed_approx_pow [MeasurableSpace ΩU]
    [MeasurableSpace ΩV] [MeasurableSpace U_space] {μU : Measure ΩU} {μV : Measure ΩV}
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] {H : D → U_space → Fin K → ℝ}
    {T : U_space → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space} {v : ΩV → Fin V → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {θ_score : Fin K → ℝ} {α δ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector θ_score)
    (hBorel : (1 - α) * (1 + δ) ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hv_meas : ∀ b : Fin V, Measurable (fun ωV ↦ v ωV b))
    (hv_indep : iIndepFun (fun b ωV ↦ v ωV b) μV)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hA1 : ∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)})
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} ≤ ζ) :
    (1 - α) * (1 + δ) - ζ - (1 - c_n) ^ V ≤
      (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector θ_score) I ∈
        refinedRankConfidenceSetFixed H T B θ₀ θhat c I (d p.1) (v p.2)} :=
  coverage_refined_fixed_pow_aux hModel (coverage_rankConfidenceSetFixed_approx hModel hBorel)
    hU_meas hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ

/-- Uniform approximate finite-sample coverage guarantee for the fixed-parameter refined rank
confidence set (exponential decay form, with rate `c₀ > 0` independent of `V`). -/
theorem coverage_refinedRankConfidenceSetFixed_approx [MeasurableSpace ΩU]
    [MeasurableSpace U_space] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {H : D → U_space → Fin K → ℝ} {T : U_space → Θ → Τ} {B : Θ → Set Τ}
    {θhat : D → Fin K → ℝ} {c : ℝ} {I : Finset (Fin K)} {d : ΩU → D} {U : ΩU → U_space}
    {Q : U_space → Set U_space} {θ₀ : Θ} {θ_score : Fin K → ℝ} {α δ ζ c_n : ℝ}
    (hModel : ∀ᵐ ωU ∂μU, rankVector (H (d ωU) (U ωU)) = rankVector θ_score)
    (hBorel : (1 - α) * (1 + δ) ≤ μU.real {ωU | T (U ωU) θ₀ ∈ B θ₀}) (hU_meas : Measurable U)
    (hQ_meas : MeasurableSet {q : U_space × U_space | q.2 ∈ Q q.1})
    (hB_null : NullMeasurableSet {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} μU)
    (hQ_rank : ∀ᵐ ωU ∂μU,
      ∀ ustar ∈ Q (U ωU), rankVector (H (d ωU) ustar) = rankVector (H (d ωU) (U ωU)))
    (hc_pos : 0 < c_n) (hc_le : c_n ≤ 1)
    (hζ : 1 - μU.real {ωU | (discordanceCount θhat (d ωU) θ_score : ℝ) < c} ≤ ζ) :
    ∃ c₀ > 0, ∀ {V : ℕ} {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
      [IsProbabilityMeasure μV] {v : ΩV → Fin V → U_space},
      (∀ b : Fin V, Measurable (fun ωV ↦ v ωV b)) →
      iIndepFun (fun b ωV ↦ v ωV b) μV →
      (∀ᵐ ωU ∂μU, ∀ b : Fin V, c_n ≤ μV.real {ωV | v ωV b ∈ Q (U ωU)}) →
      (1 - α) * (1 + δ) - ζ - Real.exp (-c₀ * (V : ℝ)) ≤
        (μU.prod μV).real {p : ΩU × ΩV | rankSubset (rankVector θ_score) I ∈
          refinedRankConfidenceSetFixed H T B θ₀ θhat c I (d p.1) (v p.2)} := by
  refine ⟨c_n, hc_pos, fun {V ΩV _ μV _ v} hv_meas hv_indep hA1 ↦ ?_⟩
  have hpow := pow_one_sub_le_exp hc_le V
  have hmain := coverage_refinedRankConfidenceSetFixed_approx_pow (I := I) hModel hBorel
    hU_meas hv_meas hv_indep hQ_meas hB_null hQ_rank hc_pos hc_le hA1 hζ
  linarith

end RefinedCoverage

end Papers.arxiv_2512_00316
