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
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case Studies: Finite-Sample Valid Rank Confidence Sets

Formalization of the four statistical ranking models and finite-sample rank coverage arguments
from Chandra and Xie (`arXiv:2512.00316v2`, Example 2.1 and Section 3) under standard Lean axioms.

## Source correspondence

- `\label{subsec:Example 2.1}` (`arXiv:2512.00316v2`): `gaussianSampleMean`, `gaussianScoreH`,
  `gaussianPivotDiff`, `gaussianPivotT`, `gaussianBorelSet`, `gaussianLowerSet`,
  `gaussianUpperSet`, `gaussian_brackets_valid`, `coverage_gaussianRankConfidenceSet`,
  `coverage_gaussianObservableBrackets`, `gaussianCandidateRankSet`.
- `\label{quanteg}` (`arXiv:2512.00316v2`, Section 3.1): `quantileBelowCount`,
  `quantileOrderBracketLower`, `quantileOrderBracketUpper`, `quantile_oracle_bracket`,
  `quantileLowerNeighborSet`, `quantileUpperNeighborSet`, `quantile_brackets_valid`,
  `quantileBorelSet`, `quantileRankConfidenceSet`, `binomialIntervalMass`,
  `coverage_quantileRankConfidenceSet`, `coverage_quantileRankConfidenceSet_of_binomial`,
  `quantileEmpiricalCDF`, `quantileSampleEstimate`, `quantileSampleEstimate_eq_sInf`.
- `\label{football}` (`arXiv:2512.00316v2`, Section 3.2): `regressionScoreH`,
  `ols_oracle_identity`, `regressionLowerNeighborSet`, `regressionUpperNeighborSet`,
  `regression_brackets_valid`, `regressionBorelSet`, `regressionRankConfidenceSet`,
  `coverage_regressionRankConfidenceSet`, `coverage_regressionRankConfidenceSet_fixedScale`.
- `\label{PL}` (`arXiv:2512.00316v2`, Section 3.3): `plSubsetSum`, `plPrefixSum`,
  `plChoiceInterval`, `pl_topChoice_uniformMeasure_prob`, `plConstraintRowLower`,
  `plConstraintRowUpper`, `pl_constraint_matrix_iff`, `PlTripleRealization`,
  `pl_ratio_j1_j2_lower`, `pl_ratio_j1_j2_upper`, `pl_ratio_j1_j3_lower`, `pl_ratio_j1_j3_upper`,
  `pl_ratio_j2_j3_lower`, `pl_ratio_j2_j3_upper`, `plIndicatorLt`, `plIndicatorGt`,
  `plLowerNeighborSet`, `plUpperNeighborSet`, `pl_brackets_valid`, `plOrderStatBorelSet`,
  `coverage_plOrderStatBorelSet`, `plRankConfidenceSet`, `coverage_plRankConfidenceSet`.

## Formalization Notes

None (Example 2.1 uses sign-consistent `cL k < pivot < cU k` with `y_i - y_k < cL k` and
`cU k < y_i - y_k`, and Section 3.3 guards order-statistic ratio denominators explicitly).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix

public section

namespace Papers.arxiv_2512_00316

/-! ### Shared helpers -/

private lemma finset_filter_dec_congr {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    @Finset.filter α P d₁ Finset.univ = @Finset.filter α P d₂ Finset.univ :=
  congrArg (fun inst ↦ @Finset.filter α P inst Finset.univ) (funext fun _ ↦ Subsingleton.elim _ _)

private lemma measureReal_mono_ae' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω} (hst : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae hst)

private lemma probReal_iInter_mem_box_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℕ} {β : Fin K → Type*} [∀ k, MeasurableSpace (β k)]
    (X : ∀ k, Ω → β k) (hInd : iIndepFun X P) (S : ∀ k, Set (β k))
    (hS : ∀ k, MeasurableSet (S k)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hMarg : ∀ k : Fin K, (1 - α) ^ ((K : ℝ)⁻¹) ≤ P.real {ω | X k ω ∈ S k}) :
    1 - α ≤ P.real {ω | ∀ k : Fin K, X k ω ∈ S k} := by
  by_cases hK : K = 0
  · subst hK
    have huniv : {ω : Ω | ∀ k : Fin 0, X k ω ∈ S k} = Set.univ := by ext ω; simp
    rw [huniv, measureReal_def, measure_univ]; simp only [ENNReal.toReal_one]; linarith
  · have hev : {ω : Ω | ∀ k : Fin K, X k ω ∈ S k} = ⋂ k : Fin K, X k ⁻¹' S k := by ext ω; simp
    have hmeas : ∀ k : Fin K,
        MeasurableSet[(inferInstance : MeasurableSpace (β k)).comap (X k)] (X k ⁻¹' S k) :=
      fun k ↦ ⟨S k, hS k, rfl⟩
    have hreal : P.real {ω | ∀ k : Fin K, X k ω ∈ S k} =
        ∏ k : Fin K, P.real {ω | X k ω ∈ S k} := by
      rw [hev, measureReal_def, hInd.meas_iInter hmeas, ENNReal.toReal_prod]; rfl
    rw [hreal]
    have hpow : 0 ≤ (1 - α) ^ ((K : ℝ)⁻¹) := Real.rpow_nonneg (sub_nonneg.mpr hα1) _
    calc
      1 - α = ((1 - α) ^ ((K : ℝ)⁻¹)) ^ K :=
        (Real.rpow_inv_natCast_pow (sub_nonneg.mpr hα1) hK).symm
      _ = ∏ _k : Fin K, (1 - α) ^ ((K : ℝ)⁻¹) := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ k : Fin K, P.real {ω | X k ω ∈ S k} :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hpow) (fun k _ ↦ hMarg k)

private lemma div_lt_div_of_nonneg_lt_le {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 < c) (hcd : c ≤ d) : a / d < b / c := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  rw [div_lt_div_iff₀ hd hc]
  exact (mul_le_mul_of_nonneg_left hcd ha).trans_lt (mul_lt_mul_of_pos_right hab hd)

private lemma orderStatistic_mono_idx {n : ℕ} (x : Fin n → ℝ) {k₁ k₂ : Fin n}
    (hk : (k₁ : ℕ) ≤ (k₂ : ℕ)) :
    TauCeti.orderStatistic k₁ x ≤ TauCeti.orderStatistic k₂ x := by
  rw [TauCeti.orderStatistic_le_iff]
  exact lt_of_le_of_lt hk
    ((TauCeti.orderStatistic_le_iff k₂ x (TauCeti.orderStatistic k₂ x)).mp le_rfl)

/-! ### Example 2.1: Independent Gaussian Populations -/

section Example21

variable {K V : ℕ}

/-- Sample mean `y_k = (1 / n_k) ∑_{i=1}^{n_k} y_{ik}` for Gaussian population `k`. -/
noncomputable def gaussianSampleMean (n : Fin K → ℕ) (yObs : ∀ k : Fin K, Fin (n k) → ℝ)
    (k : Fin K) : ℝ :=
  (∑ i : Fin (n k), yObs k i) / (n k : ℝ)

/-- Definitional expansion of `gaussianSampleMean`. -/
lemma gaussianSampleMean_def (n : Fin K → ℕ) (yObs : ∀ k : Fin K, Fin (n k) → ℝ) :
    gaussianSampleMean n yObs = fun k ↦ (∑ i : Fin (n k), yObs k i) / (n k : ℝ) := by rfl

/-- Pointwise evaluation of `gaussianSampleMean`. -/
@[simp, grind =]
lemma gaussianSampleMean_apply (n : Fin K → ℕ) (yObs : ∀ k : Fin K, Fin (n k) → ℝ)
    (k : Fin K) : gaussianSampleMean n yObs k = (∑ i : Fin (n k), yObs k i) / (n k : ℝ) := by rfl

/-- Gaussian location-scale score map `H(y, u)_k = y_k - (σ_k / √n_k) u_k`. -/
noncomputable def gaussianScoreH (σ : Fin K → ℝ) (n : Fin K → ℕ) (y u : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  y k - (σ k / Real.sqrt (n k)) * u k

/-- Definitional expansion of `gaussianScoreH`. -/
lemma gaussianScoreH_def (σ : Fin K → ℝ) (n : Fin K → ℕ) (y u : Fin K → ℝ) :
    gaussianScoreH σ n y u = fun k ↦ y k - (σ k / Real.sqrt (n k)) * u k := by rfl

/-- Pointwise evaluation of `gaussianScoreH`. -/
@[simp, grind =]
lemma gaussianScoreH_apply (σ : Fin K → ℝ) (n : Fin K → ℕ) (y u : Fin K → ℝ) (k : Fin K) :
    gaussianScoreH σ n y u k = y k - (σ k / Real.sqrt (n k)) * u k := by rfl

/-- Pairwise pivot difference `(σ_i / √n_i) u_i - (σ_k / √n_k) u_k`. -/
noncomputable def gaussianPivotDiff (σ : Fin K → ℝ) (n : Fin K → ℕ) (u : Fin K → ℝ)
    (k i : Fin K) : ℝ :=
  (σ i / Real.sqrt (n i)) * u i - (σ k / Real.sqrt (n k)) * u k

/-- Definitional expansion of `gaussianPivotDiff`. -/
lemma gaussianPivotDiff_def (σ : Fin K → ℝ) (n : Fin K → ℕ) (u : Fin K → ℝ) (k : Fin K) :
    gaussianPivotDiff σ n u k =
      fun i ↦ (σ i / Real.sqrt (n i)) * u i - (σ k / Real.sqrt (n k)) * u k := by rfl

/-- Pointwise evaluation of `gaussianPivotDiff`. -/
@[simp, grind =]
lemma gaussianPivotDiff_apply (σ : Fin K → ℝ) (n : Fin K → ℕ) (u : Fin K → ℝ) (k i : Fin K) :
    gaussianPivotDiff σ n u k i =
      (σ i / Real.sqrt (n i)) * u i - (σ k / Real.sqrt (n k)) * u k := by rfl

/-- Score difference decomposes into the observed mean gap minus `gaussianPivotDiff`. -/
lemma gaussianScoreH_sub (σ : Fin K → ℝ) (n : Fin K → ℕ) (y u : Fin K → ℝ) (i k : Fin K) :
    gaussianScoreH σ n y u i - gaussianScoreH σ n y u k =
      (y i - y k) - gaussianPivotDiff σ n u k i := by
  simp only [gaussianScoreH_apply, gaussianPivotDiff_apply]; ring

/-- Extremal pairwise pivot map `T(u, θ)_k = (min_i diff(k, i), max_i diff(k, i))`. -/
noncomputable def gaussianPivotT (σ : Fin K → ℝ) (n : Fin K → ℕ) (u _θ : Fin K → ℝ)
    (k : Fin K) : ℝ × ℝ :=
  (Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k),
   Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k))

/-- Definitional expansion of `gaussianPivotT`. -/
lemma gaussianPivotT_def (σ : Fin K → ℝ) (n : Fin K → ℕ) (u θ : Fin K → ℝ) :
    gaussianPivotT σ n u θ = fun k ↦
      (Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k),
       Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k)) := by rfl

/-- Pointwise evaluation of `gaussianPivotT`. -/
@[simp, grind =]
lemma gaussianPivotT_apply (σ : Fin K → ℝ) (n : Fin K → ℕ) (u θ : Fin K → ℝ) (k : Fin K) :
    gaussianPivotT σ n u θ k =
      (Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k),
       Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ (gaussianPivotDiff σ n u k)) := by rfl

/-- Borel box `B_α` requiring `cL k < min_i diff(k, i)` and `max_i diff(k, i) < cU k`. -/
def gaussianBorelSet (cL cU : Fin K → ℝ) : Set (Fin K → ℝ × ℝ) :=
  {t | ∀ k : Fin K, cL k < (t k).1 ∧ (t k).2 < cU k}

/-- Definitional expansion of `gaussianBorelSet`. -/
lemma gaussianBorelSet_def (cL cU : Fin K → ℝ) :
    gaussianBorelSet cL cU = {t | ∀ k : Fin K, cL k < (t k).1 ∧ (t k).2 < cU k} := by rfl

/-- Membership characterization for `gaussianBorelSet`. -/
@[simp, grind =]
lemma mem_gaussianBorelSet_iff {cL cU : Fin K → ℝ} {t : Fin K → ℝ × ℝ} :
    t ∈ gaussianBorelSet cL cU ↔ ∀ k : Fin K, cL k < (t k).1 ∧ (t k).2 < cU k := by rfl

/-- Observable Gaussian lower neighborhood `{i ≠ k | y_i - y_k < cL k}`. -/
noncomputable def gaussianLowerSet (y cL : Fin K → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun i : Fin K ↦ i ≠ k ∧ y i - y k < cL k)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `gaussianLowerSet`. -/
lemma gaussianLowerSet_def (y cL : Fin K → ℝ) (k : Fin K)
    [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧ y i - y k < cL k] :
    gaussianLowerSet y cL k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ y i - y k < cL k :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `gaussianLowerSet`. -/
@[simp, grind =]
lemma mem_gaussianLowerSet_iff {y cL : Fin K → ℝ} {k i : Fin K} :
    i ∈ gaussianLowerSet y cL k ↔ i ≠ k ∧ y i - y k < cL k := by
  classical
  simp [gaussianLowerSet_def]

/-- Observable Gaussian upper neighborhood `{i ≠ k | cU k < y_i - y_k}`. -/
noncomputable def gaussianUpperSet (y cU : Fin K → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun i : Fin K ↦ i ≠ k ∧ cU k < y i - y k)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `gaussianUpperSet`. -/
lemma gaussianUpperSet_def (y cU : Fin K → ℝ) (k : Fin K)
    [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧ cU k < y i - y k] :
    gaussianUpperSet y cU k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ cU k < y i - y k :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `gaussianUpperSet`. -/
@[simp, grind =]
lemma mem_gaussianUpperSet_iff {y cU : Fin K → ℝ} {k i : Fin K} :
    i ∈ gaussianUpperSet y cU k ↔ i ≠ k ∧ cU k < y i - y k := by
  classical
  simp [gaussianUpperSet_def]

/-- Every pairwise pivot difference lies inside `(cL k, cU k)` when `gaussianPivotT` falls in
`gaussianBorelSet cL cU`. -/
lemma gaussianPivotDiff_mem_Ioo_of_mem_gaussianBorelSet {σ : Fin K → ℝ} {n : Fin K → ℕ}
    {u θ : Fin K → ℝ} {cL cU : Fin K → ℝ}
    (hB : gaussianPivotT σ n u θ ∈ gaussianBorelSet cL cU) (k i : Fin K) :
    cL k < gaussianPivotDiff σ n u k i ∧ gaussianPivotDiff σ n u k i < cU k := by
  have hk := (mem_gaussianBorelSet_iff.mp hB) k
  simp only [gaussianPivotT_apply] at hk
  exact ⟨lt_of_lt_of_le hk.1 (Finset.inf'_le _ (Finset.mem_univ i)),
    lt_of_le_of_lt (Finset.le_sup' _ (Finset.mem_univ i)) hk.2⟩

/-- `gaussianLowerSet` is contained in `lowerNeighborSet (gaussianScoreH σ n)` on
`gaussianBorelSet cL cU`. -/
lemma gaussianLowerSet_subset_lowerNeighborSet {σ : Fin K → ℝ} {n : Fin K → ℕ}
    {y u θ : Fin K → ℝ} {cL cU : Fin K → ℝ}
    (hB : gaussianPivotT σ n u θ ∈ gaussianBorelSet cL cU) (k : Fin K) :
    gaussianLowerSet y cL k ⊆ lowerNeighborSet (gaussianScoreH σ n) y u k := by
  intro i hi; rw [mem_gaussianLowerSet_iff] at hi; rw [mem_lowerNeighborSet_iff]
  have hp := (gaussianPivotDiff_mem_Ioo_of_mem_gaussianBorelSet hB k i).1
  have hsub := gaussianScoreH_sub σ n y u i k; exact ⟨hi.1, by linarith⟩

/-- `gaussianUpperSet` is contained in `upperNeighborSet (gaussianScoreH σ n)` on
`gaussianBorelSet cL cU`. -/
lemma gaussianUpperSet_subset_upperNeighborSet {σ : Fin K → ℝ} {n : Fin K → ℕ}
    {y u θ : Fin K → ℝ} {cL cU : Fin K → ℝ}
    (hB : gaussianPivotT σ n u θ ∈ gaussianBorelSet cL cU) (k : Fin K) :
    gaussianUpperSet y cU k ⊆ upperNeighborSet (gaussianScoreH σ n) y u k := by
  intro i hi; rw [mem_gaussianUpperSet_iff] at hi; rw [mem_upperNeighborSet_iff]
  have hp := (gaussianPivotDiff_mem_Ioo_of_mem_gaussianBorelSet hB k i).2
  have hsub := gaussianScoreH_sub σ n y u i k; exact ⟨hi.1, by linarith⟩

/-- Validity of the Gaussian neighborhood sets and rank brackets on `gaussianBorelSet cL cU`. -/
theorem gaussian_brackets_valid {σ : Fin K → ℝ} {n : Fin K → ℕ} {y u θ₀ : Fin K → ℝ}
    {cL cU : Fin K → ℝ} (hθ : θ₀ = gaussianScoreH σ n y u)
    (hB : gaussianPivotT σ n u θ₀ ∈ gaussianBorelSet cL cU) :
    (∀ k i : Fin K, i ∈ gaussianLowerSet y cL k → θ₀ i < θ₀ k) ∧
    (∀ k i : Fin K, i ∈ gaussianUpperSet y cU k → θ₀ k < θ₀ i) ∧
    (∀ k : Fin K, #(gaussianLowerSet y cL k) + 1 ≤ rankValue θ₀ k ∧
      rankValue θ₀ k ≤ K - #(gaussianUpperSet y cU k)) := by
  have hlt : ∀ k i : Fin K, i ∈ gaussianLowerSet y cL k → θ₀ i < θ₀ k := fun k i hi ↦ by
    simpa [hθ] using ((mem_lowerNeighborSet_iff).mp
      (gaussianLowerSet_subset_lowerNeighborSet hB k hi)).2
  have hgt : ∀ k i : Fin K, i ∈ gaussianUpperSet y cU k → θ₀ k < θ₀ i := fun k i hi ↦ by
    simpa [hθ] using ((mem_upperNeighborSet_iff).mp
      (gaussianUpperSet_subset_upperNeighborSet hB k hi)).2
  refine ⟨hlt, hgt, fun k ↦ ⟨?_, ?_⟩⟩
  · exact card_add_one_le_rankValue_of_subset fun i hi ↦
      ⟨((mem_gaussianLowerSet_iff).mp hi).1, hlt k i hi⟩
  · exact rankValue_le_card_sub_of_subset fun i hi ↦
      ⟨((mem_gaussianUpperSet_iff).mp hi).1, hgt k i hi⟩

/-- Finite-sample `1 - α` validity for the Gaussian `rankConfidenceSet`. -/
theorem coverage_gaussianRankConfidenceSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σ : Fin K → ℝ) (n : Fin K → ℕ)
    (y U : Ω → Fin K → ℝ) (θ₀ cL cU : Fin K → ℝ) (I : Finset (Fin K)) {α : ℝ}
    (hModel : ∀ᵐ ω ∂P, θ₀ = gaussianScoreH σ n (y ω) (U ω))
    (hBorel : 1 - α ≤
      P.real {ω | gaussianPivotT σ n (U ω) θ₀ ∈ gaussianBorelSet cL cU}) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈
      rankConfidenceSet (gaussianScoreH σ n) id (gaussianPivotT σ n)
        (fun _ ↦ gaussianBorelSet cL cU) I (y ω)} := by
  refine hBorel.trans (measureReal_mono_ae' ?_)
  filter_upwards [hModel] with ω hω hT
  rw [mem_rankConfidenceSet_iff]
  have hEq : rankVector (id θ₀) = rankVector (gaussianScoreH σ n (y ω) (U ω)) :=
    congrArg rankVector hω
  exact ⟨θ₀, rfl, U ω, hT, fun k ↦ ⟨card_lowerNeighborSet_add_one_le_of_rankVector_eq hEq k.1,
    rankValue_le_card_sub_card_upperNeighborSet_of_rankVector_eq hEq k.1⟩⟩

/-- Finite-sample `1 - α` validity for the observable Gaussian rank brackets. -/
theorem coverage_gaussianObservableBrackets {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σ : Fin K → ℝ) (n : Fin K → ℕ)
    (y U : Ω → Fin K → ℝ) (θ₀ cL cU : Fin K → ℝ) (I : Finset (Fin K)) {α : ℝ}
    (hModel : ∀ᵐ ω ∂P, θ₀ = gaussianScoreH σ n (y ω) (U ω))
    (hBorel : 1 - α ≤
      P.real {ω | gaussianPivotT σ n (U ω) θ₀ ∈ gaussianBorelSet cL cU}) :
    1 - α ≤ P.real {ω | ∀ k : I, #(gaussianLowerSet (y ω) cL k.1) + 1 ≤ rankValue θ₀ k.1 ∧
      rankValue θ₀ k.1 ≤ K - #(gaussianUpperSet (y ω) cU k.1)} := by
  refine hBorel.trans (measureReal_mono_ae' ?_)
  filter_upwards [hModel] with ω hω hT k; exact (gaussian_brackets_valid hω hT).2.2 k.1

/-- Monte Carlo candidate rank set for the Gaussian location-scale model. -/
noncomputable def gaussianCandidateRankSet (σ : Fin K → ℝ) (n : Fin K → ℕ) (c : ℝ)
    (y : Fin K → ℝ) (v : Fin V → Fin K → ℝ) : Finset (Fin K → ℕ) :=
  candidateRankSet (gaussianScoreH σ n) id c y v

/-- Definitional expansion of `gaussianCandidateRankSet`. -/
lemma gaussianCandidateRankSet_def (σ : Fin K → ℝ) (n : Fin K → ℕ) (c : ℝ) (y : Fin K → ℝ)
    (v : Fin V → Fin K → ℝ) :
    gaussianCandidateRankSet σ n c y v = candidateRankSet (gaussianScoreH σ n) id c y v := by rfl

/-- Membership characterization for `gaussianCandidateRankSet`. -/
@[simp, grind =]
lemma mem_gaussianCandidateRankSet_iff {σ : Fin K → ℝ} {n : Fin K → ℕ} {c : ℝ}
    {y : Fin K → ℝ} {v : Fin V → Fin K → ℝ} {R : Fin K → ℕ} :
    R ∈ gaussianCandidateRankSet σ n c y v ↔
      ∃ b : Fin V, rankVector (gaussianScoreH σ n y (v b)) = R ∧
        (discordanceCount id y (gaussianScoreH σ n y (v b)) : ℝ) < c := by
  rw [gaussianCandidateRankSet_def, mem_candidateRankSet_iff]

end Example21

/-! ### Section 3.1: Ranking Quantiles of Completely Unknown Distributions -/

section QuantileRanking

variable {K n : ℕ}

/-- Count `#{i : Fin n | y i < θ}` of observations strictly below `θ`. -/
noncomputable def quantileBelowCount (y : Fin n → ℝ) (θ : ℝ) : ℕ :=
  #(@Finset.filter (Fin n) (fun i : Fin n ↦ y i < θ) (Classical.decPred _) Finset.univ)

/-- Definitional expansion of `quantileBelowCount`. -/
lemma quantileBelowCount_def (y : Fin n → ℝ) (θ : ℝ)
    [d : DecidablePred fun i : Fin n ↦ y i < θ] :
    quantileBelowCount y θ = #(Finset.univ.filter fun i : Fin n ↦ y i < θ) :=
  congrArg Finset.card (finset_filter_dec_congr _ (Classical.decPred _) d)

/-- Lower order-statistic bracket `y_{(r)}` in `EReal` (`⊥` at `r = 0`, `⊤` if `n < r`). -/
noncomputable def quantileOrderBracketLower (y : Fin n → ℝ) (r : ℕ) : EReal :=
  if h0 : r = 0 then ⊥
  else if hr : r ≤ n then ((TauCeti.orderStatistic ⟨r - 1, by omega⟩ y : ℝ) : EReal)
  else ⊤

/-- Definitional expansion of `quantileOrderBracketLower`. -/
lemma quantileOrderBracketLower_def (y : Fin n → ℝ) (r : ℕ) :
    quantileOrderBracketLower y r = if h0 : r = 0 then ⊥
      else if hr : r ≤ n then ((TauCeti.orderStatistic ⟨r - 1, by omega⟩ y : ℝ) : EReal)
      else ⊤ := by rfl

/-- Boundary value of `quantileOrderBracketLower` at count `0`. -/
@[simp, grind =]
lemma quantileOrderBracketLower_zero (y : Fin n → ℝ) :
    quantileOrderBracketLower y 0 = ⊥ := by rw [quantileOrderBracketLower_def]; simp

/-- Value of `quantileOrderBracketLower` when `0 < r ≤ n`. -/
lemma quantileOrderBracketLower_of_pos_le (y : Fin n → ℝ) {r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) :
    quantileOrderBracketLower y r =
      ((TauCeti.orderStatistic ⟨r - 1, by omega⟩ y : ℝ) : EReal) := by
  rw [quantileOrderBracketLower_def, dite_eq_right hr0.ne', dite_eq_left hrn]

/-- Upper order-statistic bracket `y_{(r+1)}` in `EReal` (`⊤` if `n ≤ r`). -/
noncomputable def quantileOrderBracketUpper (y : Fin n → ℝ) (r : ℕ) : EReal :=
  if hr : r < n then ((TauCeti.orderStatistic ⟨r, hr⟩ y : ℝ) : EReal) else ⊤

/-- Definitional expansion of `quantileOrderBracketUpper`. -/
lemma quantileOrderBracketUpper_def (y : Fin n → ℝ) (r : ℕ) :
    quantileOrderBracketUpper y r =
      if hr : r < n then ((TauCeti.orderStatistic ⟨r, hr⟩ y : ℝ) : EReal) else ⊤ := by rfl

/-- Value of `quantileOrderBracketUpper` when `r < n`. -/
lemma quantileOrderBracketUpper_of_lt (y : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    quantileOrderBracketUpper y r = ((TauCeti.orderStatistic ⟨r, hr⟩ y : ℝ) : EReal) := by
  rw [quantileOrderBracketUpper_def, dite_eq_left hr]

/-- Boundary value of `quantileOrderBracketUpper` when `n ≤ r`. -/
lemma quantileOrderBracketUpper_of_le (y : Fin n → ℝ) {r : ℕ} (hr : n ≤ r) :
    quantileOrderBracketUpper y r = ⊤ := by
  rw [quantileOrderBracketUpper_def, dite_eq_right (not_lt.mpr hr)]

/-- Oracle quantile bracketing: whenever `r = #{i | y i < θ}`, `θ` lies in
`[quantileOrderBracketLower y r, quantileOrderBracketUpper y r]`. -/
theorem quantile_oracle_bracket (y : Fin n → ℝ) (θ : ℝ) {r : ℕ}
    (hr : r = quantileBelowCount y θ) :
    quantileOrderBracketLower y r ≤ (θ : EReal) ∧
      (θ : EReal) ≤ quantileOrderBracketUpper y r := by
  classical
  rw [quantileBelowCount_def] at hr
  have hr_le : r ≤ n := by
    rw [hr]; simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  constructor
  · by_cases h0 : r = 0
    · simp [h0]
    · rw [quantileOrderBracketLower_of_pos_le y (Nat.pos_of_ne_zero h0) hr_le,
        EReal.coe_le_coe_iff]
      exact ((TauCeti.orderStatistic_lt_iff ⟨r - 1, by omega⟩ y θ).mpr (by
        change r - 1 < #(Finset.univ.filter fun i : Fin n ↦ y i < θ); rw [← hr]; omega)).le
  · by_cases hlt : r < n
    · rw [quantileOrderBracketUpper_of_lt y hlt, EReal.coe_le_coe_iff]
      by_contra hnot
      have hlt' := (TauCeti.orderStatistic_lt_iff ⟨r, hlt⟩ y θ).mp (lt_of_not_ge hnot)
      change r < #(Finset.univ.filter fun i : Fin n ↦ y i < θ) at hlt'; omega
    · rw [quantileOrderBracketUpper_of_le y (le_of_not_gt hlt)]; exact le_top

/-- Quantile lower neighborhood `{i ≠ k | y_{(T_i + 1)}^i < y_{(T_k)}^k}` in `EReal`. -/
noncomputable def quantileLowerNeighborSet {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ)
    (T : Fin K → ℕ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y i) (T i) < quantileOrderBracketLower (y k) (T k))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `quantileLowerNeighborSet`. -/
lemma quantileLowerNeighborSet_def {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ) (T : Fin K → ℕ)
    (k : Fin K) [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y i) (T i) < quantileOrderBracketLower (y k) (T k)] :
    quantileLowerNeighborSet y T k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y i) (T i) < quantileOrderBracketLower (y k) (T k) :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `quantileLowerNeighborSet`. -/
@[simp, grind =]
lemma mem_quantileLowerNeighborSet_iff {n : Fin K → ℕ} {y : ∀ k, Fin (n k) → ℝ}
    {T : Fin K → ℕ} {k i : Fin K} :
    i ∈ quantileLowerNeighborSet y T k ↔
      i ≠ k ∧ quantileOrderBracketUpper (y i) (T i) < quantileOrderBracketLower (y k) (T k) := by
  classical
  simp [quantileLowerNeighborSet_def]

/-- Quantile upper neighborhood `{i ≠ k | y_{(T_k + 1)}^k < y_{(T_i)}^i}` in `EReal`. -/
noncomputable def quantileUpperNeighborSet {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ)
    (T : Fin K → ℕ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y k) (T k) < quantileOrderBracketLower (y i) (T i))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `quantileUpperNeighborSet`. -/
lemma quantileUpperNeighborSet_def {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ) (T : Fin K → ℕ)
    (k : Fin K) [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y k) (T k) < quantileOrderBracketLower (y i) (T i)] :
    quantileUpperNeighborSet y T k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧
      quantileOrderBracketUpper (y k) (T k) < quantileOrderBracketLower (y i) (T i) :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `quantileUpperNeighborSet`. -/
@[simp, grind =]
lemma mem_quantileUpperNeighborSet_iff {n : Fin K → ℕ} {y : ∀ k, Fin (n k) → ℝ}
    {T : Fin K → ℕ} {k i : Fin K} :
    i ∈ quantileUpperNeighborSet y T k ↔
      i ≠ k ∧ quantileOrderBracketUpper (y k) (T k) < quantileOrderBracketLower (y i) (T i) := by
  classical
  simp [quantileUpperNeighborSet_def]

/-- Under the oracle quantile count condition, `quantileLowerNeighborSet` and
`quantileUpperNeighborSet` imply strict parameter inequalities and valid rank brackets. -/
theorem quantile_brackets_valid {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ) (T : Fin K → ℕ)
    (θ₀ : Fin K → ℝ) (hT : ∀ k : Fin K, T k = quantileBelowCount (y k) (θ₀ k)) :
    (∀ k i : Fin K, i ∈ quantileLowerNeighborSet y T k → θ₀ i < θ₀ k) ∧
    (∀ k i : Fin K, i ∈ quantileUpperNeighborSet y T k → θ₀ k < θ₀ i) ∧
    (∀ k : Fin K, #(quantileLowerNeighborSet y T k) + 1 ≤ rankValue θ₀ k ∧
      rankValue θ₀ k ≤ K - #(quantileUpperNeighborSet y T k)) := by
  have hbr : ∀ k : Fin K, quantileOrderBracketLower (y k) (T k) ≤ (θ₀ k : EReal) ∧
      (θ₀ k : EReal) ≤ quantileOrderBracketUpper (y k) (T k) :=
    fun k ↦ quantile_oracle_bracket (y k) (θ₀ k) (hT k)
  have hlt : ∀ k i : Fin K, i ∈ quantileLowerNeighborSet y T k → θ₀ i < θ₀ k := by
    intro k i hi; rw [mem_quantileLowerNeighborSet_iff] at hi; rw [← EReal.coe_lt_coe_iff]
    exact lt_of_le_of_lt (hbr i).2 (lt_of_lt_of_le hi.2 (hbr k).1)
  have hgt : ∀ k i : Fin K, i ∈ quantileUpperNeighborSet y T k → θ₀ k < θ₀ i := by
    intro k i hi; rw [mem_quantileUpperNeighborSet_iff] at hi; rw [← EReal.coe_lt_coe_iff]
    exact lt_of_le_of_lt (hbr k).2 (lt_of_lt_of_le hi.2 (hbr i).1)
  refine ⟨hlt, hgt, fun k ↦ ⟨?_, ?_⟩⟩
  · exact card_add_one_le_rankValue_of_subset fun i hi ↦
      ⟨((mem_quantileLowerNeighborSet_iff).mp hi).1, hlt k i hi⟩
  · exact rankValue_le_card_sub_of_subset fun i hi ↦
      ⟨((mem_quantileUpperNeighborSet_iff).mp hi).1, hgt k i hi⟩

/-- Product Borel box `B_α = {t | ∀ k, cL k ≤ t k ≤ cU k}` for quantile Binomial counts. -/
def quantileBorelSet (cL cU : Fin K → ℕ) : Set (Fin K → ℕ) :=
  {t | ∀ k : Fin K, cL k ≤ t k ∧ t k ≤ cU k}

/-- Definitional expansion of `quantileBorelSet`. -/
lemma quantileBorelSet_def (cL cU : Fin K → ℕ) :
    quantileBorelSet cL cU = {t | ∀ k : Fin K, cL k ≤ t k ∧ t k ≤ cU k} := by rfl

/-- Membership characterization for `quantileBorelSet`. -/
@[simp, grind =]
lemma mem_quantileBorelSet_iff {cL cU t : Fin K → ℕ} :
    t ∈ quantileBorelSet cL cU ↔ ∀ k : Fin K, cL k ≤ t k ∧ t k ≤ cU k := by rfl

/-- Quantile rank confidence set: subset rank vectors admitting `ustar` with `T ustar ∈ B`
and compatible quantile neighborhood brackets on `I`. -/
def quantileRankConfidenceSet {U : Type*} {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ)
    (T : U → Fin K → ℕ) (B : Set (Fin K → ℕ)) (I : Finset (Fin K)) : Set (I → ℕ) :=
  {r | ∃ ustar : U, T ustar ∈ B ∧
    ∀ k : I, #(quantileLowerNeighborSet y (T ustar) k.1) + 1 ≤ r k ∧
      r k ≤ K - #(quantileUpperNeighborSet y (T ustar) k.1)}

/-- Definitional expansion of `quantileRankConfidenceSet`. -/
lemma quantileRankConfidenceSet_def {U : Type*} {n : Fin K → ℕ} (y : ∀ k, Fin (n k) → ℝ)
    (T : U → Fin K → ℕ) (B : Set (Fin K → ℕ)) (I : Finset (Fin K)) :
    quantileRankConfidenceSet y T B I = {r | ∃ ustar : U, T ustar ∈ B ∧
      ∀ k : I, #(quantileLowerNeighborSet y (T ustar) k.1) + 1 ≤ r k ∧
        r k ≤ K - #(quantileUpperNeighborSet y (T ustar) k.1)} := by rfl

/-- Membership characterization for `quantileRankConfidenceSet`. -/
@[simp, grind =]
lemma mem_quantileRankConfidenceSet_iff {U : Type*} {n : Fin K → ℕ}
    {y : ∀ k, Fin (n k) → ℝ} {T : U → Fin K → ℕ} {B : Set (Fin K → ℕ)}
    {I : Finset (Fin K)} {r : I → ℕ} :
    r ∈ quantileRankConfidenceSet y T B I ↔ ∃ ustar : U, T ustar ∈ B ∧
      ∀ k : I, #(quantileLowerNeighborSet y (T ustar) k.1) + 1 ≤ r k ∧
        r k ≤ K - #(quantileUpperNeighborSet y (T ustar) k.1) := by rfl

/-- Binomial interval probability `∑_{r = cL}^{cU} C(n, r) ζ^r (1 - ζ)^{n - r}`. -/
def binomialIntervalMass (n : ℕ) (ζ : ℝ) (cL cU : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc cL cU, (n.choose r : ℝ) * ζ ^ r * (1 - ζ) ^ (n - r)

/-- Definitional expansion of `binomialIntervalMass`. -/
lemma binomialIntervalMass_def (n : ℕ) (ζ : ℝ) (cL cU : ℕ) :
    binomialIntervalMass n ζ cL cU =
      ∑ r ∈ Finset.Icc cL cU, (n.choose r : ℝ) * ζ ^ r * (1 - ζ) ^ (n - r) := by rfl

/-- Exact interval probability of a Binomial-PMF random variable via `binomialIntervalMass`. -/
lemma probReal_Icc_eq_binomialIntervalMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℕ) (hX : Measurable X) (n : ℕ) (ζ : ℝ) (cL cU : ℕ)
    (hpmf : ∀ r : ℕ, P.real {ω | X ω = r} = (n.choose r : ℝ) * ζ ^ r * (1 - ζ) ^ (n - r)) :
    P.real {ω | cL ≤ X ω ∧ X ω ≤ cU} = binomialIntervalMass n ζ cL cU := by
  have heq : {ω | cL ≤ X ω ∧ X ω ≤ cU} = ⋃ r ∈ Finset.Icc cL cU, {ω | X ω = r} := by
    ext ω; simp [Finset.mem_Icc]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc cL cU)) fun r : ℕ ↦ {ω | X ω = r} := by
    intro r₁ _ r₂ _ hne
    change Disjoint {ω | X ω = r₁} {ω | X ω = r₂}
    rw [Set.disjoint_left]; intro ω h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [heq, measureReal_biUnion_finset hdisj (fun r _ ↦ hX (measurableSet_singleton r)),
    binomialIntervalMass_def]
  exact Finset.sum_congr rfl fun r _ ↦ hpmf r

/-- Finite-sample `1 - α` joint rank confidence set validity for quantile ranking under
independent marginal `(1 - α)^(1/K)` count intervals. -/
theorem coverage_quantileRankConfidenceSet {Ω U : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : Fin K → ℕ} (y : Ω → ∀ k, Fin (n k) → ℝ)
    (T : U → Fin K → ℕ) (u : Ω → U) (θ₀ : Fin K → ℝ) (cL cU : Fin K → ℕ)
    (I : Finset (Fin K)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hInd : iIndepFun (fun k ω ↦ T (u ω) k) P)
    (hMarg : ∀ k : Fin K,
      (1 - α) ^ ((K : ℝ)⁻¹) ≤ P.real {ω | cL k ≤ T (u ω) k ∧ T (u ω) k ≤ cU k})
    (hOracle : ∀ᵐ ω ∂P, ∀ k : Fin K, T (u ω) k = quantileBelowCount (y ω k) (θ₀ k)) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈
      quantileRankConfidenceSet (y ω) T (quantileBorelSet cL cU) I} := by
  have hBox : 1 - α ≤ P.real {ω | ∀ k : Fin K, T (u ω) k ∈ Set.Icc (cL k) (cU k)} :=
    probReal_iInter_mem_box_ge P (fun k ω ↦ T (u ω) k) hInd
      (fun k ↦ Set.Icc (cL k) (cU k)) (fun _ ↦ MeasurableSet.of_discrete) hα0 hα1 hMarg
  refine hBox.trans (measureReal_mono_ae' ?_)
  filter_upwards [hOracle] with ω hω hT
  rw [mem_quantileRankConfidenceSet_iff]
  exact ⟨u ω, mem_quantileBorelSet_iff.mpr hT,
    fun k ↦ (quantile_brackets_valid (y ω) (T (u ω)) θ₀ hω).2.2 k.1⟩

/-- Binomial-mass corollary for quantile rank confidence set coverage. -/
theorem coverage_quantileRankConfidenceSet_of_binomial {Ω U : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : Fin K → ℕ} (y : Ω → ∀ k, Fin (n k) → ℝ)
    (T : U → Fin K → ℕ) (u : Ω → U) (θ₀ : Fin K → ℝ) (cL cU : Fin K → ℕ)
    (I : Finset (Fin K)) {α ζ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hInd : iIndepFun (fun k ω ↦ T (u ω) k) P)
    (hMeas : ∀ k : Fin K, Measurable fun ω ↦ T (u ω) k)
    (hBinom : ∀ k : Fin K, ∀ r : ℕ,
      P.real {ω | T (u ω) k = r} = ((n k).choose r : ℝ) * ζ ^ r * (1 - ζ) ^ (n k - r))
    (hMass : ∀ k : Fin K, (1 - α) ^ ((K : ℝ)⁻¹) ≤ binomialIntervalMass (n k) ζ (cL k) (cU k))
    (hOracle : ∀ᵐ ω ∂P, ∀ k : Fin K, T (u ω) k = quantileBelowCount (y ω k) (θ₀ k)) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈
      quantileRankConfidenceSet (y ω) T (quantileBorelSet cL cU) I} := by
  refine coverage_quantileRankConfidenceSet P y T u θ₀ cL cU I hα0 hα1 hInd (fun k ↦ ?_) hOracle
  rw [probReal_Icc_eq_binomialIntervalMass P (fun ω ↦ T (u ω) k) (hMeas k) (n k) ζ (cL k)
    (cU k) (hBinom k)]
  exact hMass k

/-- Empirical CDF `\widehat F_k^{\mathrm{obs}}(θ) = (1 / n) ∑_{i=1}^n I(y_i ≤ θ)`. -/
noncomputable def quantileEmpiricalCDF (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (#(@Finset.filter (Fin n) (fun i : Fin n ↦ y i ≤ θ) (Classical.decPred _) Finset.univ) : ℝ) /
    (n : ℝ)

/-- Definitional expansion of `quantileEmpiricalCDF`. -/
lemma quantileEmpiricalCDF_def (y : Fin n → ℝ) (θ : ℝ)
    [d : DecidablePred fun i : Fin n ↦ y i ≤ θ] :
    quantileEmpiricalCDF y θ =
      (#(Finset.univ.filter fun i : Fin n ↦ y i ≤ θ) : ℝ) / (n : ℝ) :=
  congrArg (fun s : Finset (Fin n) ↦ (#s : ℝ) / (n : ℝ))
    (finset_filter_dec_congr _ (Classical.decPred _) d)

/-- Sample `ζ`-quantile `y_{(\lceil n \zeta \rceil)}` (`0 < n`, `0 < ζ ≤ 1`). -/
noncomputable def quantileSampleEstimate (y : Fin n → ℝ) (ζ : ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < ζ ∧ ζ ≤ 1 then
    TauCeti.orderStatistic ⟨Nat.ceil ((n : ℝ) * ζ) - 1, by
      have h1 : (n : ℝ) * ζ ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) h.2.2
      have h2 := (Nat.ceil_le_ceil h1).trans_eq (Nat.ceil_natCast n)
      have h3 := Nat.one_le_ceil_iff.mpr (mul_pos (Nat.cast_pos.mpr h.1) h.2.1)
      omega⟩ y
  else 0

/-- Equivalence between `ζ ≤ quantileEmpiricalCDF y θ` and `quantileSampleEstimate y ζ ≤ θ`. -/
lemma le_quantileEmpiricalCDF_iff_sampleEstimate_le {y : Fin n → ℝ} {ζ θ : ℝ}
    (hn : 0 < n) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ζ ≤ quantileEmpiricalCDF y θ ↔ quantileSampleEstimate y ζ ≤ θ := by
  classical
  have hdom : 0 < n ∧ 0 < ζ ∧ ζ ≤ 1 := ⟨hn, hζ0, hζ1⟩
  have h1 : (n : ℝ) * ζ ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) hζ1
  have h2 := (Nat.ceil_le_ceil h1).trans_eq (Nat.ceil_natCast n)
  have h3 := Nat.one_le_ceil_iff.mpr (mul_pos (Nat.cast_pos.mpr hn) hζ0)
  have hsam : quantileSampleEstimate y ζ =
      TauCeti.orderStatistic ⟨Nat.ceil ((n : ℝ) * ζ) - 1, by omega⟩ y := by
    rw [quantileSampleEstimate, dite_eq_left hdom]
  rw [hsam, TauCeti.orderStatistic_le_iff, quantileEmpiricalCDF_def,
    le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  set c := #(Finset.univ.filter fun i : Fin n ↦ y i ≤ θ)
  change (n : ℝ) * ζ ≤ (c : ℝ) ↔ Nat.ceil ((n : ℝ) * ζ) - 1 < c
  exact ⟨fun hle ↦ by have hc := (Nat.ceil_le_ceil hle).trans_eq (Nat.ceil_natCast c); omega,
    fun hlt ↦ (Nat.le_ceil ((n : ℝ) * ζ)).trans (Nat.cast_le.mpr (by omega))⟩

/-- Sample quantile identity:
`y_{(\lceil n \zeta \rceil)} = \inf \{\theta : \widehat F(\theta) \ge \zeta\}`. -/
theorem quantileSampleEstimate_eq_sInf (y : Fin n → ℝ) {ζ : ℝ}
    (hn : 0 < n) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    quantileSampleEstimate y ζ = sInf {θ : ℝ | ζ ≤ quantileEmpiricalCDF y θ} := by
  have hset : {θ : ℝ | ζ ≤ quantileEmpiricalCDF y θ} = Set.Ici (quantileSampleEstimate y ζ) := by
    ext θ; exact le_quantileEmpiricalCDF_iff_sampleEstimate_le hn hζ0 hζ1
  rw [hset, csInf_Ici]

end QuantileRanking

/-! ### Section 3.2: Ranking in Competitive Sports via Linear Regression -/

section RegressionRanking

variable {n K : ℕ}

/-- Linear-regression score map `H_σ(y, u) = (Xᵀ X)⁻¹ Xᵀ (y - σ u)`. -/
noncomputable def regressionScoreH (X : Matrix (Fin n) (Fin K) ℝ) (σ : ℝ)
    (y u : Fin n → ℝ) : Fin K → ℝ :=
  ProbabilityTheory.multipleOlsEstimate X (y - σ • u)

/-- Definitional expansion of `regressionScoreH`. -/
lemma regressionScoreH_def (X : Matrix (Fin n) (Fin K) ℝ) (σ : ℝ) (y u : Fin n → ℝ) :
    regressionScoreH X σ y u = ProbabilityTheory.multipleOlsEstimate X (y - σ • u) := by rfl

/-- Pointwise evaluation of `regressionScoreH`. -/
@[simp, grind =]
lemma regressionScoreH_apply (X : Matrix (Fin n) (Fin K) ℝ) (σ : ℝ) (y u : Fin n → ℝ)
    (k : Fin K) :
    regressionScoreH X σ y u k = ProbabilityTheory.multipleOlsEstimate X (y - σ • u) k := by rfl

/-- Oracle linear-regression ordinary least squares identities. -/
theorem ols_oracle_identity {X : Matrix (Fin n) (Fin K) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (θ₀ : Fin K → ℝ) (σ : ℝ)
    {y u : Fin n → ℝ} (hy : y = X *ᵥ θ₀ + σ • u) :
    ProbabilityTheory.multipleOlsEstimate X y =
        θ₀ + σ • ProbabilityTheory.multipleOlsEstimate X u ∧
      (∀ k : Fin K, θ₀ k = ProbabilityTheory.multipleOlsEstimate X y k -
        σ * ProbabilityTheory.multipleOlsEstimate X u k) ∧
      regressionScoreH X σ y u = θ₀ := by
  have h1 : ProbabilityTheory.multipleOlsEstimate X y =
      θ₀ + σ • ProbabilityTheory.multipleOlsEstimate X u := by
    rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec_add hX,
      ProbabilityTheory.multipleOlsEstimate_smul]
  refine ⟨h1, fun k ↦ ?_, ?_⟩
  · have hk := congrFun h1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  · rw [regressionScoreH_def, hy, add_sub_cancel_right,
      ProbabilityTheory.multipleOlsEstimate_mulVec hX]

/-- Scale-free regression lower neighborhood `{i ≠ k | A_k u < A_i u ∧ θhat_i < θhat_k}`. -/
noncomputable def regressionLowerNeighborSet (X : Matrix (Fin n) (Fin K) ℝ)
    (y u : Fin n → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u k < ProbabilityTheory.multipleOlsEstimate X u i ∧
      ProbabilityTheory.multipleOlsEstimate X y i < ProbabilityTheory.multipleOlsEstimate X y k)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `regressionLowerNeighborSet`. -/
lemma regressionLowerNeighborSet_def (X : Matrix (Fin n) (Fin K) ℝ) (y u : Fin n → ℝ)
    (k : Fin K) [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u k < ProbabilityTheory.multipleOlsEstimate X u i ∧
      ProbabilityTheory.multipleOlsEstimate X y i < ProbabilityTheory.multipleOlsEstimate X y k] :
    regressionLowerNeighborSet X y u k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u k < ProbabilityTheory.multipleOlsEstimate X u i ∧
      ProbabilityTheory.multipleOlsEstimate X y i < ProbabilityTheory.multipleOlsEstimate X y k :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `regressionLowerNeighborSet`. -/
@[simp, grind =]
lemma mem_regressionLowerNeighborSet_iff {X : Matrix (Fin n) (Fin K) ℝ}
    {y u : Fin n → ℝ} {k i : Fin K} :
    i ∈ regressionLowerNeighborSet X y u k ↔ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u k < ProbabilityTheory.multipleOlsEstimate X u i ∧
      ProbabilityTheory.multipleOlsEstimate X y i <
        ProbabilityTheory.multipleOlsEstimate X y k := by
  classical
  simp [regressionLowerNeighborSet_def]

/-- Scale-free regression upper neighborhood `{i ≠ k | A_i u < A_k u ∧ θhat_k < θhat_i}`. -/
noncomputable def regressionUpperNeighborSet (X : Matrix (Fin n) (Fin K) ℝ)
    (y u : Fin n → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u i < ProbabilityTheory.multipleOlsEstimate X u k ∧
      ProbabilityTheory.multipleOlsEstimate X y k < ProbabilityTheory.multipleOlsEstimate X y i)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `regressionUpperNeighborSet`. -/
lemma regressionUpperNeighborSet_def (X : Matrix (Fin n) (Fin K) ℝ) (y u : Fin n → ℝ)
    (k : Fin K) [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u i < ProbabilityTheory.multipleOlsEstimate X u k ∧
      ProbabilityTheory.multipleOlsEstimate X y k < ProbabilityTheory.multipleOlsEstimate X y i] :
    regressionUpperNeighborSet X y u k = Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u i < ProbabilityTheory.multipleOlsEstimate X u k ∧
      ProbabilityTheory.multipleOlsEstimate X y k < ProbabilityTheory.multipleOlsEstimate X y i :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `regressionUpperNeighborSet`. -/
@[simp, grind =]
lemma mem_regressionUpperNeighborSet_iff {X : Matrix (Fin n) (Fin K) ℝ}
    {y u : Fin n → ℝ} {k i : Fin K} :
    i ∈ regressionUpperNeighborSet X y u k ↔ i ≠ k ∧
      ProbabilityTheory.multipleOlsEstimate X u i < ProbabilityTheory.multipleOlsEstimate X u k ∧
      ProbabilityTheory.multipleOlsEstimate X y k <
        ProbabilityTheory.multipleOlsEstimate X y i := by
  classical
  simp [regressionUpperNeighborSet_def]

/-- Linearity decomposition `regressionScoreH X σ y u k = A_k y - σ A_k u`. -/
lemma regressionScoreH_eq_sub (X : Matrix (Fin n) (Fin K) ℝ) (σ : ℝ) (y u : Fin n → ℝ)
    (k : Fin K) :
    regressionScoreH X σ y u k =
      ProbabilityTheory.multipleOlsEstimate X y k -
        σ * ProbabilityTheory.multipleOlsEstimate X u k := by
  rw [regressionScoreH_apply, sub_eq_add_neg, ProbabilityTheory.multipleOlsEstimate_add,
    ← neg_smul, ProbabilityTheory.multipleOlsEstimate_smul]
  simp [sub_eq_add_neg]

/-- `regressionLowerNeighborSet` is contained in `lowerNeighborSet (regressionScoreH X σ)`
whenever `0 < σ`. -/
lemma regressionLowerNeighborSet_subset_lowerNeighborSet (X : Matrix (Fin n) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (y u : Fin n → ℝ) (k : Fin K) :
    regressionLowerNeighborSet X y u k ⊆ lowerNeighborSet (regressionScoreH X σ) y u k := by
  intro i hi
  rw [mem_regressionLowerNeighborSet_iff] at hi
  rw [mem_lowerNeighborSet_iff, regressionScoreH_eq_sub, regressionScoreH_eq_sub]
  exact ⟨hi.1, by linarith [mul_lt_mul_of_pos_left hi.2.1 hσ, hi.2.2]⟩

/-- `regressionUpperNeighborSet` is contained in `upperNeighborSet (regressionScoreH X σ)`
whenever `0 < σ`. -/
lemma regressionUpperNeighborSet_subset_upperNeighborSet (X : Matrix (Fin n) (Fin K) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (y u : Fin n → ℝ) (k : Fin K) :
    regressionUpperNeighborSet X y u k ⊆ upperNeighborSet (regressionScoreH X σ) y u k := by
  intro i hi
  rw [mem_regressionUpperNeighborSet_iff] at hi
  rw [mem_upperNeighborSet_iff, regressionScoreH_eq_sub, regressionScoreH_eq_sub]
  exact ⟨hi.1, by linarith [mul_lt_mul_of_pos_left hi.2.1 hσ, hi.2.2]⟩

/-- Strict parameter inequalities and valid rank brackets from `regressionLowerNeighborSet` and
`regressionUpperNeighborSet` for arbitrary unknown scale `σ > 0`. -/
theorem regression_brackets_valid {X : Matrix (Fin n) (Fin K) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) {σ : ℝ} (hσ : 0 < σ)
    (θ₀ : Fin K → ℝ) {y u : Fin n → ℝ} (hy : y = X *ᵥ θ₀ + σ • u) :
    (∀ k i : Fin K, i ∈ regressionLowerNeighborSet X y u k → θ₀ i < θ₀ k) ∧
    (∀ k i : Fin K, i ∈ regressionUpperNeighborSet X y u k → θ₀ k < θ₀ i) ∧
    (∀ k : Fin K, #(regressionLowerNeighborSet X y u k) + 1 ≤ rankValue θ₀ k ∧
      rankValue θ₀ k ≤ K - #(regressionUpperNeighborSet X y u k)) := by
  have hH := (ols_oracle_identity hX θ₀ σ hy).2.2
  have hlt : ∀ k i : Fin K, i ∈ regressionLowerNeighborSet X y u k → θ₀ i < θ₀ k := by
    intro k i hi
    have hsub : regressionScoreH X σ y u i < regressionScoreH X σ y u k :=
      ((mem_lowerNeighborSet_iff).mp
        (regressionLowerNeighborSet_subset_lowerNeighborSet X hσ y u k hi)).2
    rw [← congrFun hH i, ← congrFun hH k]; exact hsub
  have hgt : ∀ k i : Fin K, i ∈ regressionUpperNeighborSet X y u k → θ₀ k < θ₀ i := by
    intro k i hi
    have hsub : regressionScoreH X σ y u k < regressionScoreH X σ y u i :=
      ((mem_upperNeighborSet_iff).mp
        (regressionUpperNeighborSet_subset_upperNeighborSet X hσ y u k hi)).2
    rw [← congrFun hH k, ← congrFun hH i]; exact hsub
  refine ⟨hlt, hgt, fun k ↦ ⟨card_add_one_le_rankValue_of_subset fun i hi ↦
      ⟨((mem_regressionLowerNeighborSet_iff).mp hi).1, hlt k i hi⟩,
    rankValue_le_card_sub_of_subset fun i hi ↦
      ⟨((mem_regressionUpperNeighborSet_iff).mp hi).1, hgt k i hi⟩⟩⟩

/-- Coordinatewise Borel box `B_α = {u | ∀ i, cL i ≤ u i ≤ cU i}` for regression errors. -/
def regressionBorelSet (cL cU : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u | ∀ i : Fin n, cL i ≤ u i ∧ u i ≤ cU i}

/-- Definitional expansion of `regressionBorelSet`. -/
lemma regressionBorelSet_def (cL cU : Fin n → ℝ) :
    regressionBorelSet cL cU = {u | ∀ i : Fin n, cL i ≤ u i ∧ u i ≤ cU i} := by rfl

/-- Membership characterization for `regressionBorelSet`. -/
@[simp, grind =]
lemma mem_regressionBorelSet_iff {cL cU u : Fin n → ℝ} :
    u ∈ regressionBorelSet cL cU ↔ ∀ i : Fin n, cL i ≤ u i ∧ u i ≤ cU i := by rfl

/-- Scale-free regression rank confidence set. -/
def regressionRankConfidenceSet (X : Matrix (Fin n) (Fin K) ℝ) (B : Set (Fin n → ℝ))
    (I : Finset (Fin K)) (y : Fin n → ℝ) : Set (I → ℕ) :=
  {r | ∃ ustar ∈ B, ∀ k : I,
    #(regressionLowerNeighborSet X y ustar k.1) + 1 ≤ r k ∧
      r k ≤ K - #(regressionUpperNeighborSet X y ustar k.1)}

/-- Definitional expansion of `regressionRankConfidenceSet`. -/
lemma regressionRankConfidenceSet_def (X : Matrix (Fin n) (Fin K) ℝ) (B : Set (Fin n → ℝ))
    (I : Finset (Fin K)) (y : Fin n → ℝ) :
    regressionRankConfidenceSet X B I y = {r | ∃ ustar ∈ B, ∀ k : I,
      #(regressionLowerNeighborSet X y ustar k.1) + 1 ≤ r k ∧
        r k ≤ K - #(regressionUpperNeighborSet X y ustar k.1)} := by rfl

/-- Membership characterization for `regressionRankConfidenceSet`. -/
@[simp, grind =]
lemma mem_regressionRankConfidenceSet_iff {X : Matrix (Fin n) (Fin K) ℝ}
    {B : Set (Fin n → ℝ)} {I : Finset (Fin K)} {y : Fin n → ℝ} {r : I → ℕ} :
    r ∈ regressionRankConfidenceSet X B I y ↔ ∃ ustar ∈ B, ∀ k : I,
      #(regressionLowerNeighborSet X y ustar k.1) + 1 ≤ r k ∧
        r k ≤ K - #(regressionUpperNeighborSet X y ustar k.1) := by rfl

/-- Finite-sample `1 - α` joint rank confidence set validity for regression ranking (unknown scale
`σ > 0`) under independent marginal `(1 - α)^(1/n)` noise intervals. -/
theorem coverage_regressionRankConfidenceSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) {σ : ℝ} (hσ : 0 < σ)
    (y U : Ω → Fin n → ℝ) (θ₀ : Fin K → ℝ) (cL cU : Fin n → ℝ)
    (I : Finset (Fin K)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hInd : iIndepFun (fun i ω ↦ U ω i) P)
    (hMarg : ∀ i : Fin n, (1 - α) ^ ((n : ℝ)⁻¹) ≤ P.real {ω | cL i ≤ U ω i ∧ U ω i ≤ cU i})
    (hModel : ∀ᵐ ω ∂P, y ω = X *ᵥ θ₀ + σ • U ω) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈
      regressionRankConfidenceSet X (regressionBorelSet cL cU) I (y ω)} := by
  have hBox : 1 - α ≤ P.real {ω | ∀ i : Fin n, U ω i ∈ Set.Icc (cL i) (cU i)} :=
    probReal_iInter_mem_box_ge P (fun i ω ↦ U ω i) hInd
      (fun i ↦ Set.Icc (cL i) (cU i)) (fun _ ↦ measurableSet_Icc) hα0 hα1 hMarg
  refine hBox.trans (measureReal_mono_ae' ?_)
  filter_upwards [hModel] with ω hω hU
  rw [mem_regressionRankConfidenceSet_iff]
  exact ⟨U ω, mem_regressionBorelSet_iff.mpr hU,
    fun k ↦ (regression_brackets_valid hX hσ θ₀ hω).2.2 k.1⟩

/-- Corresponding `1 - α` validity for the `rankConfidenceSet` form at scale `σ`. -/
theorem coverage_regressionRankConfidenceSet_fixedScale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (σ : ℝ)
    (y U : Ω → Fin n → ℝ) (θ₀ : Fin K → ℝ) (cL cU : Fin n → ℝ)
    (I : Finset (Fin K)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hInd : iIndepFun (fun i ω ↦ U ω i) P)
    (hMarg : ∀ i : Fin n, (1 - α) ^ ((n : ℝ)⁻¹) ≤ P.real {ω | cL i ≤ U ω i ∧ U ω i ≤ cU i})
    (hModel : ∀ᵐ ω ∂P, y ω = X *ᵥ θ₀ + σ • U ω) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈
      rankConfidenceSet (regressionScoreH X σ) id (fun u _ ↦ u)
        (fun _ ↦ regressionBorelSet cL cU) I (y ω)} := by
  have hBox : 1 - α ≤ P.real {ω | ∀ i : Fin n, U ω i ∈ Set.Icc (cL i) (cU i)} :=
    probReal_iInter_mem_box_ge P (fun i ω ↦ U ω i) hInd
      (fun i ↦ Set.Icc (cL i) (cU i)) (fun _ ↦ measurableSet_Icc) hα0 hα1 hMarg
  refine hBox.trans (measureReal_mono_ae' ?_)
  filter_upwards [hModel] with ω hω hU
  rw [mem_rankConfidenceSet_iff]
  refine ⟨θ₀, rfl, U ω, mem_regressionBorelSet_iff.mpr hU, fun k ↦ ?_⟩
  have hEq : rankVector (id θ₀) = rankVector (regressionScoreH X σ (y ω) (U ω)) :=
    congrArg rankVector (ols_oracle_identity hX θ₀ σ hω).2.2.symm
  exact ⟨card_lowerNeighborSet_add_one_le_of_rankVector_eq hEq k.1,
    rankValue_le_card_sub_card_upperNeighborSet_of_rankVector_eq hEq k.1⟩

end RegressionRanking

/-! ### Section 3.3: Plackett-Luce Parameters for Top-Choice Data -/

section PlackettLuce

variable {K M L : ℕ}

/-- Total worth `∑_{r} θ_{j_r}` of the items in subset `j : Fin M → Fin K`. -/
def plSubsetSum (θ : Fin K → ℝ) (j : Fin M → Fin K) : ℝ :=
  ∑ r : Fin M, θ (j r)

/-- Definitional expansion of `plSubsetSum`. -/
lemma plSubsetSum_def (θ : Fin K → ℝ) (j : Fin M → Fin K) :
    plSubsetSum θ j = ∑ r : Fin M, θ (j r) := by rfl

/-- Prefix sum `∑_{r < m} θ_{j_r}` inside subset `j : Fin M → Fin K`. -/
def plPrefixSum (θ : Fin K → ℝ) (j : Fin M → Fin K) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ (r : ℕ) < m), θ (j r)

/-- Definitional expansion of `plPrefixSum`. -/
lemma plPrefixSum_def (θ : Fin K → ℝ) (j : Fin M → Fin K) (m : ℕ) :
    plPrefixSum θ j m =
      ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ (r : ℕ) < m), θ (j r) := by rfl

/-- Empty prefix sum `plPrefixSum θ j 0 = 0`. -/
@[simp, grind =]
lemma plPrefixSum_zero (θ : Fin K → ℝ) (j : Fin M → Fin K) :
    plPrefixSum θ j 0 = 0 := by rw [plPrefixSum_def]; simp

/-- Step recurrence `plPrefixSum θ j (m + 1) = plPrefixSum θ j m + θ (j m)`. -/
lemma plPrefixSum_succ (θ : Fin K → ℝ) (j : Fin M → Fin K) (m : Fin M) :
    plPrefixSum θ j (m.1 + 1) = plPrefixSum θ j m.1 + θ (j m) := by
  rw [plPrefixSum_def, plPrefixSum_def]
  have hins : Finset.univ.filter (fun r : Fin M ↦ (r : ℕ) < m.1 + 1) =
      insert m (Finset.univ.filter (fun r : Fin M ↦ (r : ℕ) < m.1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

/-- Nonnegativity of `plPrefixSum` when all worth parameters are nonnegative. -/
lemma plPrefixSum_nonneg {θ : Fin K → ℝ} (hθ : ∀ k, 0 ≤ θ k) (j : Fin M → Fin K) (m : ℕ) :
    0 ≤ plPrefixSum θ j m := by rw [plPrefixSum_def]; exact Finset.sum_nonneg fun r _ ↦ hθ (j r)

/-- Every prefix sum is bounded above by the full subset sum `plSubsetSum`. -/
lemma plPrefixSum_le_plSubsetSum {θ : Fin K → ℝ} (hθ : ∀ k, 0 ≤ θ k)
    (j : Fin M → Fin K) (m : ℕ) : plPrefixSum θ j m ≤ plSubsetSum θ j := by
  rw [plPrefixSum_def, plSubsetSum_def, Finset.sum_filter]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact hθ (j r)]

/-- Top-choice interval `(∑_{r < m} θ_{j_r} / S, ∑_{r ≤ m} θ_{j_r} / S]` in `(0, 1]`. -/
noncomputable def plChoiceInterval (θ : Fin K → ℝ) (j : Fin M → Fin K) (m : Fin M) : Set ℝ :=
  Set.Ioc (plPrefixSum θ j m.1 / plSubsetSum θ j)
    (plPrefixSum θ j (m.1 + 1) / plSubsetSum θ j)

/-- Definitional expansion of `plChoiceInterval`. -/
lemma plChoiceInterval_def (θ : Fin K → ℝ) (j : Fin M → Fin K) (m : Fin M) :
    plChoiceInterval θ j m = Set.Ioc (plPrefixSum θ j m.1 / plSubsetSum θ j)
      (plPrefixSum θ j (m.1 + 1) / plSubsetSum θ j) := by rfl

/-- Under `TauCeti.Probability.uniformMeasure 0 1`, choosing item `j m` from `j` has exact
Plackett-Luce probability `θ (j m) / ∑_r θ (j r)`. -/
theorem pl_topChoice_uniformMeasure_prob {θ : Fin K → ℝ} (hθ : ∀ k, 0 < θ k)
    (j : Fin M → Fin K) (m : Fin M) :
    TauCeti.Probability.uniformMeasure 0 1 (plChoiceInterval θ j m) =
      ENNReal.ofReal (θ (j m) / plSubsetSum θ j) := by
  have hSpos : 0 < plSubsetSum θ j := by
    rw [plSubsetSum_def]; exact Finset.sum_pos (fun r _ ↦ hθ (j r)) ⟨m, Finset.mem_univ m⟩
  have ha0 : 0 ≤ plPrefixSum θ j m.1 / plSubsetSum θ j :=
    div_nonneg (plPrefixSum_nonneg (fun k ↦ (hθ k).le) j m.1) hSpos.le
  have hb1 : plPrefixSum θ j (m.1 + 1) / plSubsetSum θ j ≤ 1 :=
    (div_le_one hSpos).mpr (plPrefixSum_le_plSubsetSum (fun k ↦ (hθ k).le) j (m.1 + 1))
  have hinter : plChoiceInterval θ j m ∩ Set.Ioc 0 1 = plChoiceInterval θ j m := by
    rw [plChoiceInterval_def]; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt ha0 h.1, h.2.trans hb1⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, plChoiceInterval_def, Real.volume_Ioc]
  have hsub : plPrefixSum θ j (m.1 + 1) / plSubsetSum θ j -
      plPrefixSum θ j m.1 / plSubsetSum θ j = θ (j m) / plSubsetSum θ j := by
    rw [plPrefixSum_succ]; ring
  rw [hsub]; simp

/-- Lower constraint row `G_{2t-1, k}` for PL trial. -/
def plConstraintRowLower (j : Fin M → Fin K) (m : Fin M) (u : ℝ) (k : Fin K) : ℝ :=
  if k ∈ Finset.univ.image j then
    if ∃ r : Fin M, (r : ℕ) < (m : ℕ) ∧ j r = k then 1 - u else -u
  else 0

/-- Definitional expansion of `plConstraintRowLower`. -/
lemma plConstraintRowLower_def (j : Fin M → Fin K) (m : Fin M) (u : ℝ) (k : Fin K) :
    plConstraintRowLower j m u k = if k ∈ Finset.univ.image j then
      if ∃ r : Fin M, (r : ℕ) < (m : ℕ) ∧ j r = k then 1 - u else -u else 0 := by rfl

/-- Upper constraint row `G_{2t, k}` for PL trial. -/
def plConstraintRowUpper (j : Fin M → Fin K) (m : Fin M) (u : ℝ) (k : Fin K) : ℝ :=
  if k ∈ Finset.univ.image j then
    if ∃ r : Fin M, (r : ℕ) ≤ (m : ℕ) ∧ j r = k then u - 1 else u
  else 0

/-- Definitional expansion of `plConstraintRowUpper`. -/
lemma plConstraintRowUpper_def (j : Fin M → Fin K) (m : Fin M) (u : ℝ) (k : Fin K) :
    plConstraintRowUpper j m u k = if k ∈ Finset.univ.image j then
      if ∃ r : Fin M, (r : ℕ) ≤ (m : ℕ) ∧ j r = k then u - 1 else u else 0 := by rfl

/-- Equivalence between linear matrix constraints `G_{2t-1} · θ ≤ 0`, `G_{2t} · θ ≤ 0` and
the Plackett-Luce prefix-sum interval inequalities (using `≤` at the lower endpoint to match the
non-strict matrix constraint). -/
theorem pl_constraint_matrix_iff {j : Fin M → Fin K} (hj : Function.Injective j)
    (m : Fin M) (u : ℝ) (θ : Fin K → ℝ) :
    ((∑ k : Fin K, plConstraintRowLower j m u k * θ k) ≤ 0 ↔
        plPrefixSum θ j m.1 ≤ u * plSubsetSum θ j) ∧
      ((∑ k : Fin K, plConstraintRowUpper j m u k * θ k) ≤ 0 ↔
        u * plSubsetSum θ j ≤ plPrefixSum θ j (m.1 + 1)) := by
  have hsubL : (∑ k : Fin K, plConstraintRowLower j m u k * θ k) =
      ∑ k ∈ Finset.univ.image j, plConstraintRowLower j m u k * θ k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    rw [plConstraintRowLower_def, ite_eq_right hk, zero_mul]
  have hsubU : (∑ k : Fin K, plConstraintRowUpper j m u k * θ k) =
      ∑ k ∈ Finset.univ.image j, plConstraintRowUpper j m u k * θ k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    rw [plConstraintRowUpper_def, ite_eq_right hk, zero_mul]
  have himgL : ∑ k ∈ Finset.univ.image j, plConstraintRowLower j m u k * θ k =
      ∑ r : Fin M, (if (r : ℕ) < (m : ℕ) then (1 - u) * θ (j r) else (-u) * θ (j r)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hj h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmem : j r ∈ Finset.univ.image j := Finset.mem_image_of_mem j (Finset.mem_univ r)
    have hex : (∃ r' : Fin M, (r' : ℕ) < (m : ℕ) ∧ j r' = j r) ↔ (r : ℕ) < (m : ℕ) :=
      ⟨fun ⟨r', hr', heq⟩ ↦ by rwa [← hj heq], fun hr ↦ ⟨r, hr, rfl⟩⟩
    rw [plConstraintRowLower_def, ite_eq_left hmem, if_congr hex rfl rfl]; split_ifs <;> rfl
  have himgU : ∑ k ∈ Finset.univ.image j, plConstraintRowUpper j m u k * θ k =
      ∑ r : Fin M, (if (r : ℕ) ≤ (m : ℕ) then (u - 1) * θ (j r) else u * θ (j r)) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hj h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmem : j r ∈ Finset.univ.image j := Finset.mem_image_of_mem j (Finset.mem_univ r)
    have hex : (∃ r' : Fin M, (r' : ℕ) ≤ (m : ℕ) ∧ j r' = j r) ↔ (r : ℕ) ≤ (m : ℕ) :=
      ⟨fun ⟨r', hr', heq⟩ ↦ by rwa [← hj heq], fun hr ↦ ⟨r, hr, rfl⟩⟩
    rw [plConstraintRowUpper_def, ite_eq_left hmem, if_congr hex rfl rfl]; split_ifs <;> rfl
  have hdotL : (∑ k : Fin K, plConstraintRowLower j m u k * θ k) =
      plPrefixSum θ j m.1 - u * plSubsetSum θ j := by
    rw [hsubL, himgL, plPrefixSum_def, plSubsetSum_def, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  have hdotU : (∑ k : Fin K, plConstraintRowUpper j m u k * θ k) =
      u * plSubsetSum θ j - plPrefixSum θ j (m.1 + 1) := by
    rw [hsubU, himgU, plPrefixSum_def, plSubsetSum_def, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [Nat.lt_succ_iff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  rw [hdotL, hdotU, sub_nonpos, sub_nonpos]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- Count condition connecting latent uniform draws `u : Fin L → ℝ` on a 3-item subset
`j : Fin 3 → Fin K` to the observed top-choice counts `y : Fin 3 → ℕ` and worth vector `θ`. -/
def PlTripleRealization (θ : Fin K → ℝ) (j : Fin 3 → Fin K) (y : Fin 3 → ℕ)
    (u : Fin L → ℝ) : Prop :=
  (∀ k : Fin K, 0 < θ k) ∧ (∀ t : Fin L, 0 < u t ∧ u t ≤ 1) ∧ y 0 + y 1 + y 2 = L ∧
  @Finset.card (Fin L) (@Finset.filter (Fin L)
    (fun t : Fin L ↦ u t ≤ θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2)))
    (Classical.decPred _) Finset.univ) = y 0 ∧
  @Finset.card (Fin L) (@Finset.filter (Fin L)
    (fun t : Fin L ↦ u t ≤ (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2)))
    (Classical.decPred _) Finset.univ) = y 0 + y 1

/-- Definitional expansion of `PlTripleRealization` with an explicit decidable instance. -/
lemma plTripleRealization_iff (θ : Fin K → ℝ) (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ)
    [d1 : DecidablePred fun t : Fin L ↦ u t ≤ θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2))]
    [d2 : DecidablePred fun t : Fin L ↦
      u t ≤ (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2))] :
    PlTripleRealization θ j y u ↔
      (∀ k : Fin K, 0 < θ k) ∧ (∀ t : Fin L, 0 < u t ∧ u t ≤ 1) ∧ y 0 + y 1 + y 2 = L ∧
      #(Finset.univ.filter fun t : Fin L ↦
        u t ≤ θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2))) = y 0 ∧
      #(Finset.univ.filter fun t : Fin L ↦
        u t ≤ (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2))) = y 0 + y 1 := by
  rw [PlTripleRealization,
    congrArg Finset.card (finset_filter_dec_congr _ (Classical.decPred _) d1),
    congrArg Finset.card (finset_filter_dec_congr _ (Classical.decPred _) d2)]

private lemma pl_three_orderStat_y1_le {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h0 : 1 ≤ y 0) :
    TauCeti.orderStatistic ⟨y 0 - 1, by have := hP.2.2.1; omega⟩ u ≤
      θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2)) := by
  classical
  have h' := (plTripleRealization_iff θ j y u).mp hP; rw [TauCeti.orderStatistic_le_iff]
  change y 0 - 1 < #(Finset.univ.filter fun t : Fin L ↦
    u t ≤ θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2)))
  rw [h'.2.2.2.1]; omega

private lemma pl_three_lt_orderStat_y1_succ {θ : Fin K → ℝ} {j : Fin 3 → Fin K}
    {y : Fin 3 → ℕ} {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h1 : y 0 < L) :
    θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2)) < TauCeti.orderStatistic ⟨y 0, h1⟩ u := by
  classical
  have h' := (plTripleRealization_iff θ j y u).mp hP; by_contra hnot
  have hle := (TauCeti.orderStatistic_le_iff ⟨y 0, h1⟩ u _).mp (le_of_not_gt hnot)
  change y 0 < #(Finset.univ.filter fun t : Fin L ↦
    u t ≤ θ (j 0) / (θ (j 0) + θ (j 1) + θ (j 2))) at hle; omega

private lemma pl_three_orderStat_y12_le {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h2a : 1 ≤ y 0 + y 1)
    (h2b : y 0 + y 1 ≤ L) :
    TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u ≤
      (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2)) := by
  classical
  have h' := (plTripleRealization_iff θ j y u).mp hP; rw [TauCeti.orderStatistic_le_iff]
  change y 0 + y 1 - 1 < #(Finset.univ.filter fun t : Fin L ↦
    u t ≤ (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2)))
  rw [h'.2.2.2.2]; omega

private lemma pl_three_lt_orderStat_y12_succ {θ : Fin K → ℝ} {j : Fin 3 → Fin K}
    {y : Fin 3 → ℕ} {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h3 : y 0 + y 1 < L) :
    (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2)) <
      TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u := by
  classical
  have h' := (plTripleRealization_iff θ j y u).mp hP; by_contra hnot
  have hle := (TauCeti.orderStatistic_le_iff ⟨y 0 + y 1, h3⟩ u _).mp (le_of_not_gt hnot)
  change y 0 + y 1 < #(Finset.univ.filter fun t : Fin L ↦
    u t ≤ (θ (j 0) + θ (j 1)) / (θ (j 0) + θ (j 1) + θ (j 2))) at hle; omega

private lemma pl_three_zero_lt_orderStat_zero {θ : Fin K → ℝ} {j : Fin 3 → Fin K}
    {y : Fin 3 → ℕ} {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (hL : 0 < L) :
    0 < TauCeti.orderStatistic ⟨0, hL⟩ u := by
  have : NeZero L := ⟨hL.ne'⟩
  change 0 < TauCeti.orderStatistic 0 u; rw [TauCeti.orderStatistic_zero, Finset.lt_inf'_iff]
  exact fun t _ ↦ (hP.2.1 t).1

private lemma pl_three_orderStat_last_le_one {θ : Fin K → ℝ} {j : Fin 3 → Fin K}
    {y : Fin 3 → ℕ} {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (hL : 0 < L) :
    TauCeti.orderStatistic ⟨L - 1, by omega⟩ u ≤ 1 := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  change TauCeti.orderStatistic (Fin.last L') u ≤ 1
  rw [TauCeti.orderStatistic_last, Finset.sup'_le_iff]; exact fun t _ ↦ (hP.2.1 t).2

private lemma pl_three_sum_pos {θ : Fin K → ℝ} (hθ : ∀ k, 0 < θ k) (j : Fin 3 → Fin K) :
    0 < θ (j 0) + θ (j 1) + θ (j 2) := by linarith [hθ (j 0), hθ (j 1), hθ (j 2)]

private lemma pl_three_w2_sub_w1 (a b c : ℝ) :
    (a + b) / (a + b + c) - a / (a + b + c) = b / (a + b + c) := by ring

private lemma pl_three_one_sub_w2 {a b c : ℝ} (hS : a + b + c ≠ 0) :
    1 - (a + b) / (a + b + c) = c / (a + b + c) := by field_simp [hS]; ring

private lemma pl_three_div_div (x y : ℝ) {S : ℝ} (hS : S ≠ 0) :
    (x / S) / (y / S) = x / y := by field_simp [hS]

/-- Lower bound on `θ (j 0) / θ (j 1)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j1_j2_lower {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h0 : 1 ≤ y 0) (h3 : y 0 + y 1 < L) :
    (TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨0, by omega⟩ u) /
        (TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u -
          TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u) < θ (j 0) / θ (j 1) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_orderStat_y1_le hP h0
  have hw2 := pl_three_lt_orderStat_y12_succ hP h3
  have hu0 := pl_three_zero_lt_orderStat_zero hP (by omega)
  have hm := orderStatistic_mono_idx u (k₁ := ⟨0, by omega⟩) (k₂ := ⟨y 0 - 1, by omega⟩)
    (Nat.zero_le _)
  have hsplit := pl_three_w2_sub_w1 (θ (j 0)) (θ (j 1)) (θ (j 2))
  rw [← pl_three_div_div (θ (j 0)) (θ (j 1)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (by linarith) (by linarith)
    (div_pos (hP.1 (j 1)) hS) (by linarith)

/-- Upper bound on `θ (j 0) / θ (j 1)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j1_j2_upper {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h1 : y 0 < L) (h2a : 1 ≤ y 0 + y 1)
    (h2b : y 0 + y 1 ≤ L) (hden : 0 < TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u -
      TauCeti.orderStatistic ⟨y 0, h1⟩ u) :
    θ (j 0) / θ (j 1) < TauCeti.orderStatistic ⟨y 0, h1⟩ u /
      (TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u -
        TauCeti.orderStatistic ⟨y 0, h1⟩ u) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_lt_orderStat_y1_succ hP h1
  have hw2 := pl_three_orderStat_y12_le hP h2a h2b
  have hsplit := pl_three_w2_sub_w1 (θ (j 0)) (θ (j 1)) (θ (j 2))
  rw [← pl_three_div_div (θ (j 0)) (θ (j 1)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (div_pos (hP.1 (j 0)) hS).le hw1 hden (by linarith)

/-- Lower bound on `θ (j 0) / θ (j 2)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j1_j3_lower {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h0 : 1 ≤ y 0) (h2b : y 0 + y 1 ≤ L) :
    (TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨0, by omega⟩ u) /
        (1 - TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u) < θ (j 0) / θ (j 2) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_orderStat_y1_le hP h0
  have hw2 := pl_three_orderStat_y12_le hP (by omega) h2b
  have hu0 := pl_three_zero_lt_orderStat_zero hP (by omega)
  have hm := orderStatistic_mono_idx u (k₁ := ⟨0, by omega⟩) (k₂ := ⟨y 0 - 1, by omega⟩)
    (Nat.zero_le _)
  have hsplit := pl_three_one_sub_w2 hS.ne'
  rw [← pl_three_div_div (θ (j 0)) (θ (j 2)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (by linarith) (by linarith)
    (div_pos (hP.1 (j 2)) hS) (by linarith)

/-- Upper bound on `θ (j 0) / θ (j 2)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j1_j3_upper {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h1 : y 0 < L) (h3 : y 0 + y 1 < L)
    (hden : 0 < TauCeti.orderStatistic ⟨L - 1, by omega⟩ u -
      TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u) :
    θ (j 0) / θ (j 2) < TauCeti.orderStatistic ⟨y 0, h1⟩ u /
      (TauCeti.orderStatistic ⟨L - 1, by omega⟩ u -
        TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_lt_orderStat_y1_succ hP h1
  have hw2 := pl_three_lt_orderStat_y12_succ hP h3
  have hlast := pl_three_orderStat_last_le_one hP (by omega)
  have hsplit := pl_three_one_sub_w2 hS.ne'
  rw [← pl_three_div_div (θ (j 0)) (θ (j 2)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (div_pos (hP.1 (j 0)) hS).le hw1 hden (by linarith)

/-- Lower bound on `θ (j 1) / θ (j 2)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j2_j3_lower {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h1 : y 0 < L)
    (h2a : 1 ≤ y 1) (h2b : y 0 + y 1 ≤ L) :
    (TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨y 0, h1⟩ u) /
        (1 - TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u) < θ (j 1) / θ (j 2) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_lt_orderStat_y1_succ hP h1
  have hw2 := pl_three_orderStat_y12_le hP (by omega) h2b
  have hm := orderStatistic_mono_idx u (k₁ := ⟨y 0, h1⟩) (k₂ := ⟨y 0 + y 1 - 1, by omega⟩)
    (by dsimp; omega)
  have hsplit1 := pl_three_w2_sub_w1 (θ (j 0)) (θ (j 1)) (θ (j 2))
  have hsplit2 := pl_three_one_sub_w2 hS.ne'
  rw [← pl_three_div_div (θ (j 1)) (θ (j 2)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (by linarith) (by linarith)
    (div_pos (hP.1 (j 2)) hS) (by linarith)

/-- Upper bound on `θ (j 1) / θ (j 2)` from 3-item Plackett-Luce order statistics. -/
theorem pl_ratio_j2_j3_upper {θ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ j y u) (h0 : 1 ≤ y 0) (h3 : y 0 + y 1 < L)
    (hden : 0 < TauCeti.orderStatistic ⟨L - 1, by omega⟩ u -
      TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u) :
    θ (j 1) / θ (j 2) <
      (TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u - TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u) /
        (TauCeti.orderStatistic ⟨L - 1, by omega⟩ u -
          TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u) := by
  have hS := pl_three_sum_pos hP.1 j; have hw1 := pl_three_orderStat_y1_le hP h0
  have hw2 := pl_three_lt_orderStat_y12_succ hP h3
  have hlast := pl_three_orderStat_last_le_one hP (by omega)
  have hsplit1 := pl_three_w2_sub_w1 (θ (j 0)) (θ (j 1)) (θ (j 2))
  have hsplit2 := pl_three_one_sub_w2 hS.ne'
  rw [← pl_three_div_div (θ (j 1)) (θ (j 2)) hS.ne']
  exact div_lt_div_of_nonneg_lt_le (div_pos (hP.1 (j 1)) hS).le (by linarith) hden (by linarith)

/-- Condition under which the PL ratio upper bound certifies `θ_k < θ_i` on triple `j`. -/
def PlLtCond (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ) (k i : Fin K) : Prop :=
  (k = j 0 ∧ i = j 1 ∧ ∃ (h1 : y 0 < L) (_h2a : 1 ≤ y 0 + y 1) (h2b : y 0 + y 1 ≤ L),
    let num := TauCeti.orderStatistic ⟨y 0, h1⟩ u
    let den := TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u - num
    0 < den ∧ num / den < 1) ∨
  (k = j 0 ∧ i = j 2 ∧ ∃ (h1 : y 0 < L) (h3 : y 0 + y 1 < L),
    let num := TauCeti.orderStatistic ⟨y 0, h1⟩ u
    let den :=
      TauCeti.orderStatistic ⟨L - 1, by omega⟩ u - TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u
    0 < den ∧ num / den < 1) ∨
  (k = j 1 ∧ i = j 2 ∧ ∃ (h0 : 1 ≤ y 0) (h3 : y 0 + y 1 < L),
    let num :=
      TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u - TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u
    let den :=
      TauCeti.orderStatistic ⟨L - 1, by omega⟩ u - TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u
    0 < den ∧ num / den < 1)

/-- Condition under which the PL ratio lower bound certifies `θ_i < θ_k` on triple `j`. -/
def PlGtCond (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ) (k i : Fin K) : Prop :=
  (k = j 0 ∧ i = j 1 ∧ ∃ (h0 : 1 ≤ y 0) (h3 : y 0 + y 1 < L),
    let num :=
      TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨0, by omega⟩ u
    let den :=
      TauCeti.orderStatistic ⟨y 0 + y 1, h3⟩ u - TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u
    0 < den ∧ 1 < num / den) ∨
  (k = j 0 ∧ i = j 2 ∧ ∃ (h0 : 1 ≤ y 0) (h2b : y 0 + y 1 ≤ L),
    let num :=
      TauCeti.orderStatistic ⟨y 0 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨0, by omega⟩ u
    let den := 1 - TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u
    0 < den ∧ 1 < num / den) ∨
  (k = j 1 ∧ i = j 2 ∧ ∃ (h1 : y 0 < L) (_h2a : 1 ≤ y 1) (h2b : y 0 + y 1 ≤ L),
    let num :=
      TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u - TauCeti.orderStatistic ⟨y 0, h1⟩ u
    let den := 1 - TauCeti.orderStatistic ⟨y 0 + y 1 - 1, by omega⟩ u
    0 < den ∧ 1 < num / den)

/-- Guarded PL ordering indicator `I_S^{k<i}(u) ∈ {0, 1}`. -/
noncomputable def plIndicatorLt (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ)
    (k i : Fin K) : ℕ :=
  @ite ℕ (PlLtCond j y u k i) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `plIndicatorLt`. -/
lemma plIndicatorLt_def (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ) (k i : Fin K)
    [Decidable (PlLtCond j y u k i)] :
    plIndicatorLt j y u k i = if PlLtCond j y u k i then 1 else 0 :=
  congrArg (fun inst ↦ @ite ℕ (PlLtCond j y u k i) inst 1 0) (Subsingleton.elim _ _)

/-- Equivalence `plIndicatorLt j y u k i = 1 ↔ PlLtCond j y u k i`. -/
@[simp, grind =]
lemma plIndicatorLt_eq_one_iff {j : Fin 3 → Fin K} {y : Fin 3 → ℕ} {u : Fin L → ℝ}
    {k i : Fin K} : plIndicatorLt j y u k i = 1 ↔ PlLtCond j y u k i := by
  classical
  rw [plIndicatorLt_def]; simp

/-- Guarded PL ordering indicator `I_S^{k>i}(u) ∈ {0, 1}`. -/
noncomputable def plIndicatorGt (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ)
    (k i : Fin K) : ℕ :=
  @ite ℕ (PlGtCond j y u k i) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `plIndicatorGt`. -/
lemma plIndicatorGt_def (j : Fin 3 → Fin K) (y : Fin 3 → ℕ) (u : Fin L → ℝ) (k i : Fin K)
    [Decidable (PlGtCond j y u k i)] :
    plIndicatorGt j y u k i = if PlGtCond j y u k i then 1 else 0 :=
  congrArg (fun inst ↦ @ite ℕ (PlGtCond j y u k i) inst 1 0) (Subsingleton.elim _ _)

/-- Equivalence `plIndicatorGt j y u k i = 1 ↔ PlGtCond j y u k i`. -/
@[simp, grind =]
lemma plIndicatorGt_eq_one_iff {j : Fin 3 → Fin K} {y : Fin 3 → ℕ} {u : Fin L → ℝ}
    {k i : Fin K} : plIndicatorGt j y u k i = 1 ↔ PlGtCond j y u k i := by
  classical
  rw [plIndicatorGt_def]; simp

/-- Soundness of `I_S^{k<i}(u) = 1`: implies `θ₀ k < θ₀ i` under `PlTripleRealization`. -/
theorem plIndicatorLt_eq_one_imp_lt {θ₀ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ₀ j y u) {k i : Fin K}
    (hInd : plIndicatorLt j y u k i = 1) : θ₀ k < θ₀ i := by
  rw [plIndicatorLt_eq_one_iff] at hInd
  rcases hInd with ⟨rfl, rfl, h1, h2a, h2b, hden, hlt⟩ |
    ⟨rfl, rfl, h1, h3, hden, hlt⟩ | ⟨rfl, rfl, h0, h3, hden, hlt⟩
  · exact (div_lt_one (hP.1 (j 1))).mp ((pl_ratio_j1_j2_upper hP h1 h2a h2b hden).trans hlt)
  · exact (div_lt_one (hP.1 (j 2))).mp ((pl_ratio_j1_j3_upper hP h1 h3 hden).trans hlt)
  · exact (div_lt_one (hP.1 (j 2))).mp ((pl_ratio_j2_j3_upper hP h0 h3 hden).trans hlt)

/-- Soundness of `I_S^{k>i}(u) = 1`: implies `θ₀ i < θ₀ k` under `PlTripleRealization`. -/
theorem plIndicatorGt_eq_one_imp_gt {θ₀ : Fin K → ℝ} {j : Fin 3 → Fin K} {y : Fin 3 → ℕ}
    {u : Fin L → ℝ} (hP : PlTripleRealization θ₀ j y u) {k i : Fin K}
    (hInd : plIndicatorGt j y u k i = 1) : θ₀ i < θ₀ k := by
  rw [plIndicatorGt_eq_one_iff] at hInd
  rcases hInd with ⟨rfl, rfl, h0, h3, _, hgt⟩ |
    ⟨rfl, rfl, h0, h2b, _, hgt⟩ | ⟨rfl, rfl, h1, h2a, h2b, _, hgt⟩
  · exact (one_lt_div (hP.1 (j 1))).mp (hgt.trans (pl_ratio_j1_j2_lower hP h0 h3))
  · exact (one_lt_div (hP.1 (j 2))).mp (hgt.trans (pl_ratio_j1_j3_lower hP h0 h2b))
  · exact (one_lt_div (hP.1 (j 2))).mp (hgt.trans (pl_ratio_j2_j3_lower hP h1 h2a h2b))

/-- PL lower neighborhood set `N_k^-(D, u) = {i ≠ k | ∃ s, I_{S_s}^{k>i}(u_s) = 1}`. -/
noncomputable def plLowerNeighborSet {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (u : ∀ s : ι, Fin (L s) → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧ ∃ s : ι, plIndicatorGt (j s) (y s) (u s) k i = 1)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `plLowerNeighborSet`. -/
lemma plLowerNeighborSet_def {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (u : ∀ s : ι, Fin (L s) → ℝ) (k : Fin K)
    [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧ ∃ s : ι, plIndicatorGt (j s) (y s) (u s) k i = 1] :
    plLowerNeighborSet j y u k = Finset.univ.filter fun i : Fin K ↦
      i ≠ k ∧ ∃ s : ι, plIndicatorGt (j s) (y s) (u s) k i = 1 :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `plLowerNeighborSet`. -/
@[simp, grind =]
lemma mem_plLowerNeighborSet_iff {ι : Type*} {L : ι → ℕ} {j : ι → Fin 3 → Fin K}
    {y : ι → Fin 3 → ℕ} {u : ∀ s : ι, Fin (L s) → ℝ} {k i : Fin K} :
    i ∈ plLowerNeighborSet j y u k ↔
      i ≠ k ∧ ∃ s : ι, plIndicatorGt (j s) (y s) (u s) k i = 1 := by
  classical
  simp [plLowerNeighborSet_def]

/-- PL upper neighborhood set `N_k^+(D, u) = {i ≠ k | ∃ s, I_{S_s}^{k<i}(u_s) = 1}`. -/
noncomputable def plUpperNeighborSet {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (u : ∀ s : ι, Fin (L s) → ℝ) (k : Fin K) : Finset (Fin K) :=
  @Finset.filter (Fin K)
    (fun i : Fin K ↦ i ≠ k ∧ ∃ s : ι, plIndicatorLt (j s) (y s) (u s) k i = 1)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `plUpperNeighborSet`. -/
lemma plUpperNeighborSet_def {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (u : ∀ s : ι, Fin (L s) → ℝ) (k : Fin K)
    [d : DecidablePred fun i : Fin K ↦ i ≠ k ∧ ∃ s : ι, plIndicatorLt (j s) (y s) (u s) k i = 1] :
    plUpperNeighborSet j y u k = Finset.univ.filter fun i : Fin K ↦
      i ≠ k ∧ ∃ s : ι, plIndicatorLt (j s) (y s) (u s) k i = 1 :=
  finset_filter_dec_congr _ (Classical.decPred _) d

/-- Membership characterization for `plUpperNeighborSet`. -/
@[simp, grind =]
lemma mem_plUpperNeighborSet_iff {ι : Type*} {L : ι → ℕ} {j : ι → Fin 3 → Fin K}
    {y : ι → Fin 3 → ℕ} {u : ∀ s : ι, Fin (L s) → ℝ} {k i : Fin K} :
    i ∈ plUpperNeighborSet j y u k ↔
      i ≠ k ∧ ∃ s : ι, plIndicatorLt (j s) (y s) (u s) k i = 1 := by
  classical
  simp [plUpperNeighborSet_def]

/-- Validity of the PL neighborhood sets and rank brackets under `PlTripleRealization`. -/
theorem pl_brackets_valid {ι : Type*} {L : ι → ℕ} (θ₀ : Fin K → ℝ)
    (j : ι → Fin 3 → Fin K) (y : ι → Fin 3 → ℕ) (u : ∀ s : ι, Fin (L s) → ℝ)
    (hP : ∀ s : ι, PlTripleRealization θ₀ (j s) (y s) (u s)) :
    (∀ k i : Fin K, i ∈ plLowerNeighborSet j y u k → θ₀ i < θ₀ k) ∧
    (∀ k i : Fin K, i ∈ plUpperNeighborSet j y u k → θ₀ k < θ₀ i) ∧
    (∀ k : Fin K, #(plLowerNeighborSet j y u k) + 1 ≤ rankValue θ₀ k ∧
      rankValue θ₀ k ≤ K - #(plUpperNeighborSet j y u k)) := by
  have hlt : ∀ k i : Fin K, i ∈ plLowerNeighborSet j y u k → θ₀ i < θ₀ k := fun k i hi ↦ by
    obtain ⟨_, s, hs⟩ := mem_plLowerNeighborSet_iff.mp hi
    exact plIndicatorGt_eq_one_imp_gt (hP s) hs
  have hgt : ∀ k i : Fin K, i ∈ plUpperNeighborSet j y u k → θ₀ k < θ₀ i := fun k i hi ↦ by
    obtain ⟨_, s, hs⟩ := mem_plUpperNeighborSet_iff.mp hi
    exact plIndicatorLt_eq_one_imp_lt (hP s) hs
  refine ⟨hlt, hgt, fun k ↦ ⟨?_, ?_⟩⟩
  · exact card_add_one_le_rankValue_of_subset fun i hi ↦
      ⟨(mem_plLowerNeighborSet_iff.mp hi).1, hlt k i hi⟩
  · exact rankValue_le_card_sub_of_subset fun i hi ↦
      ⟨(mem_plUpperNeighborSet_iff.mp hi).1, hgt k i hi⟩

/-- Order-statistic Borel region `B_α = {u ∈ (0, 1]^T | ∀ t, cL t < u_{(t)} < cR t}`. -/
def plOrderStatBorelSet {T : ℕ} (cL cR : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {u | (∀ t : Fin T, 0 < u t ∧ u t ≤ 1) ∧
    ∀ t : Fin T, cL t < TauCeti.orderStatistic t u ∧ TauCeti.orderStatistic t u < cR t}

/-- Definitional expansion of `plOrderStatBorelSet`. -/
lemma plOrderStatBorelSet_def {T : ℕ} (cL cR : Fin T → ℝ) :
    plOrderStatBorelSet cL cR = {u | (∀ t : Fin T, 0 < u t ∧ u t ≤ 1) ∧
      ∀ t : Fin T, cL t < TauCeti.orderStatistic t u ∧
        TauCeti.orderStatistic t u < cR t} := by rfl

/-- Membership characterization for `plOrderStatBorelSet`. -/
@[simp, grind =]
lemma mem_plOrderStatBorelSet_iff {T : ℕ} {cL cR u : Fin T → ℝ} :
    u ∈ plOrderStatBorelSet cL cR ↔ (∀ t : Fin T, 0 < u t ∧ u t ≤ 1) ∧
      ∀ t : Fin T, cL t < TauCeti.orderStatistic t u ∧
        TauCeti.orderStatistic t u < cR t := by rfl

/-- Bonferroni order-statistic box coverage: if `U` is measurable and each `t : Fin T` satisfies
`1 - α / T ≤ P.real {ω | cL t < u_{(t)} < cR t}`, then simultaneous coverage ≥ `1 - α`. -/
theorem probReal_orderStat_box_ge_of_bonferroni {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (U : Ω → Fin T → ℝ) (hU : Measurable U)
    (cL cR : Fin T → ℝ) {α : ℝ}
    (hMarg : ∀ t : Fin T, 1 - α / (T : ℝ) ≤
      P.real {ω | cL t < TauCeti.orderStatistic t (U ω) ∧
        TauCeti.orderStatistic t (U ω) < cR t}) :
    1 - α ≤ P.real {ω | ∀ t : Fin T,
      cL t < TauCeti.orderStatistic t (U ω) ∧ TauCeti.orderStatistic t (U ω) < cR t} := by
  let A : Fin T → Set Ω := fun t ↦
    {ω | cL t < TauCeti.orderStatistic t (U ω) ∧ TauCeti.orderStatistic t (U ω) < cR t}
  have hA : ∀ t : Fin T, MeasurableSet (A t) := fun t ↦
    measurableSet_Ioo.preimage ((TauCeti.measurable_orderStatistic t).comp hU)
  have hcompl : ∀ t : Fin T, P.real (A t)ᶜ ≤ α / (T : ℝ) := fun t ↦ by
    rw [measureReal_compl (hA t), probReal_univ]
    have ht := hMarg t; change 1 - α / (T : ℝ) ≤ P.real (A t) at ht; linarith
  have hunion : P.real (⋃ t : Fin T, (A t)ᶜ) ≤ α :=
    (measureReal_iUnion_fintype_le fun t ↦ (A t)ᶜ).trans
      ((Finset.sum_le_sum fun t _ ↦ hcompl t).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [(Nat.cast_pos.mpr hT).ne']))
  have hev : {ω | ∀ t : Fin T,
      cL t < TauCeti.orderStatistic t (U ω) ∧ TauCeti.orderStatistic t (U ω) < cR t} =
      (⋃ t : Fin T, (A t)ᶜ)ᶜ := by ext ω; simp [A]
  rw [hev, measureReal_compl (MeasurableSet.iUnion fun t ↦ (hA t).compl), probReal_univ]; linarith

/-- Joint `1 - α` coverage for `plOrderStatBorelSet` under `(0, 1]`-valued coordinates and
marginal `1 - α / T` order-statistic bounds. -/
theorem coverage_plOrderStatBorelSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (U : Ω → Fin T → ℝ) (hU : Measurable U)
    (cL cR : Fin T → ℝ) {α : ℝ} (hUnit : ∀ᵐ ω ∂P, ∀ t : Fin T, 0 < U ω t ∧ U ω t ≤ 1)
    (hMarg : ∀ t : Fin T, 1 - α / (T : ℝ) ≤
      P.real {ω | cL t < TauCeti.orderStatistic t (U ω) ∧
        TauCeti.orderStatistic t (U ω) < cR t}) :
    1 - α ≤ P.real {ω | U ω ∈ plOrderStatBorelSet cL cR} := by
  refine (probReal_orderStat_box_ge_of_bonferroni P hT U hU cL cR hMarg).trans
    (measureReal_mono_ae' ?_)
  filter_upwards [hUnit] with ω h1 h2; exact mem_plOrderStatBorelSet_iff.mpr ⟨h1, h2⟩

/-- Plackett-Luce rank confidence set over 3-item comparison trials `j : ι → Fin 3 → Fin K`. -/
def plRankConfidenceSet {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (B : Set (∀ s : ι, Fin (L s) → ℝ)) (I : Finset (Fin K)) :
    Set (I → ℕ) :=
  {r | ∃ ustar ∈ B, ∀ k : I, #(plLowerNeighborSet j y ustar k.1) + 1 ≤ r k ∧
    r k ≤ K - #(plUpperNeighborSet j y ustar k.1)}

/-- Definitional expansion of `plRankConfidenceSet`. -/
lemma plRankConfidenceSet_def {ι : Type*} {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : ι → Fin 3 → ℕ) (B : Set (∀ s : ι, Fin (L s) → ℝ)) (I : Finset (Fin K)) :
    plRankConfidenceSet j y B I = {r | ∃ ustar ∈ B, ∀ k : I,
      #(plLowerNeighborSet j y ustar k.1) + 1 ≤ r k ∧
        r k ≤ K - #(plUpperNeighborSet j y ustar k.1)} := by rfl

/-- Membership characterization for `plRankConfidenceSet`. -/
@[simp, grind =]
lemma mem_plRankConfidenceSet_iff {ι : Type*} {L : ι → ℕ} {j : ι → Fin 3 → Fin K}
    {y : ι → Fin 3 → ℕ} {B : Set (∀ s : ι, Fin (L s) → ℝ)} {I : Finset (Fin K)} {r : I → ℕ} :
    r ∈ plRankConfidenceSet j y B I ↔ ∃ ustar ∈ B, ∀ k : I,
      #(plLowerNeighborSet j y ustar k.1) + 1 ≤ r k ∧
        r k ≤ K - #(plUpperNeighborSet j y ustar k.1) := by rfl

/-- Finite-sample `1 - α` validity for `plRankConfidenceSet`. -/
theorem coverage_plRankConfidenceSet {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ι → ℕ} (j : ι → Fin 3 → Fin K)
    (y : Ω → ι → Fin 3 → ℕ) (U : Ω → ∀ s : ι, Fin (L s) → ℝ)
    (B : Set (∀ s : ι, Fin (L s) → ℝ)) (θ₀ : Fin K → ℝ) (I : Finset (Fin K)) {α : ℝ}
    (hBorel : 1 - α ≤ P.real {ω | U ω ∈ B})
    (hModel : ∀ᵐ ω ∂P, ∀ s : ι, PlTripleRealization θ₀ (j s) (y ω s) (U ω s)) :
    1 - α ≤ P.real {ω | rankSubset (rankVector θ₀) I ∈ plRankConfidenceSet j (y ω) B I} := by
  refine hBorel.trans (measureReal_mono_ae' ?_)
  filter_upwards [hModel] with ω hω hU; rw [mem_plRankConfidenceSet_iff]
  exact ⟨U ω, hU, fun k ↦ (pl_brackets_valid θ₀ j (y ω) (U ω) hω).2.2 k.1⟩

end PlackettLuce

end Papers.arxiv_2512_00316
