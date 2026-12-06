module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Papers.arxiv_2512_16759.RaoBlackwellEStats
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Permutation-Based E-Variables and Sufficiency of Order Statistics

This module formalizes Section 3.3 (`sec:permutation`, `main.tex:226-236`) of `arXiv:2512.16759v2`
under standard Lean axioms:

- **Order statistics and permutation averaging**: `orderStatisticsMap`, `permAverage`, their
  measurability (`measurable_orderStatisticsMap`, `measurable_permAverage`,
  `measurable_permAverage_comap`), and permutation-invariance properties
  (`orderStatisticsMap_comp_perm`, `orderStatisticsMap_eq_comp_sort`, `permAverage_comp_perm`,
  `permAverage_eq_comp_orderStatisticsMap`).
- **Sufficiency and explicit conditional expectation**: for any finite permutation-invariant law
  `P`, the conditional expectation given the order statistics coincides `P`-a.s. with
  `permAverage E` (`nonnegCondExp_orderStatistics_eq_permAverage`), and `orderStatisticsMap n α`
  is a sufficient statistic for any family of finite permutation-invariant laws
  (`isSufficientStatistic_orderStatistics`), specialized to i.i.d. product models
  (`isSufficientStatistic_orderStatistics_pi`) and exchangeable prefix laws
  (`isSufficientStatistic_orderStatistics_prefixLaw`).
- **Rao-Blackwell theorems for `permAverage`**: preservation of null validity
  (`isNullEVariable_permAverage`), concave utility improvement
  (`erealExpectation_extendConcaveUtility_le_permAverage`), and the log-ratio bound
  (`erealExpectation_extendLogUtility_eRatio_permAverage_le_zero`).
- **Invariance coincidence and GRO permutation invariance**: coincidence of `permAverage E` with
  `E` when `E` is permutation-invariant (`permAverage_eq_self_of_permInvariant`), essential
  uniqueness of finite-growth GRO e-variables (`ae_eq_of_isGROEVariable`), and essential
  permutation invariance of finite-growth GRO e-variables under permutation-invariant models
  (`ae_eq_permAverage_of_isGROEVariable`, `ae_comp_perm_eq_of_isGROEVariable`,
  `permInvariant_of_isGROEVariable`, `permInvariant_of_isGROEVariable_of_klDiv_lt_top`,
  and the i.i.d. specialization `permInvariant_of_isGROEVariable_pi`).

## Main declarations

- `Papers.arxiv_2512_16759.orderStatisticsMap`, `Papers.arxiv_2512_16759.permAverage`.
- `Papers.arxiv_2512_16759.nonnegCondExp_orderStatistics_eq_permAverage`,
  `Papers.arxiv_2512_16759.isSufficientStatistic_orderStatistics`,
  `Papers.arxiv_2512_16759.isSufficientStatistic_orderStatistics_pi`,
  `Papers.arxiv_2512_16759.isSufficientStatistic_orderStatistics_prefixLaw`.
- `Papers.arxiv_2512_16759.isNullEVariable_permAverage`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_permAverage`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_eRatio_permAverage_le_zero`.
- `Papers.arxiv_2512_16759.permAverage_eq_self_of_permInvariant`,
  `Papers.arxiv_2512_16759.ae_eq_of_isGROEVariable`,
  `Papers.arxiv_2512_16759.ae_eq_permAverage_of_isGROEVariable`,
  `Papers.arxiv_2512_16759.ae_comp_perm_eq_of_isGROEVariable`,
  `Papers.arxiv_2512_16759.permInvariant_of_isGROEVariable`,
  `Papers.arxiv_2512_16759.lintegral_erealPosPart_extendLogUtility_lt_top_of_effectiveNull`,
  `Papers.arxiv_2512_16759.permInvariant_of_isGROEVariable_of_klDiv_lt_top`,
  `Papers.arxiv_2512_16759.permInvariant_of_isGROEVariable_pi`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`), Section 3.3
(`main.tex:226-236`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### 1. Order Statistics Map and Permutation Average -/

section OrderStatsAndPermAverage

/-- Order statistics map `x ↦ (x_{(1)}, …, x_{(n)})` on `Fin n → α` (`main.tex:230`). -/
@[nolint defsWithUnderscore]
noncomputable def orderStatisticsMap (n : ℕ) (α : Type*) [LinearOrder α]
    (x : Fin n → α) : Fin n → α :=
  fun k ↦ TauCeti.orderStatistic k x

lemma orderStatisticsMap_def (n : ℕ) (α : Type*) [LinearOrder α] (x : Fin n → α) :
    orderStatisticsMap n α x = fun k ↦ TauCeti.orderStatistic k x := by
  unfold orderStatisticsMap; rfl

@[simp]
lemma orderStatisticsMap_apply (n : ℕ) (α : Type*) [LinearOrder α] (x : Fin n → α) (k : Fin n) :
    orderStatisticsMap n α x k = TauCeti.orderStatistic k x := by
  unfold orderStatisticsMap; rfl

@[fun_prop]
lemma measurable_orderStatisticsMap {n : ℕ} {α : Type*} [LinearOrder α] [MeasurableSpace α]
    [MeasurableInf₂ α] [MeasurableSup₂ α] :
    Measurable (orderStatisticsMap n α) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simpa only [orderStatisticsMap_apply] using TauCeti.measurable_orderStatistic k

@[simp]
lemma orderStatisticsMap_comp_perm {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    orderStatisticsMap n α (x ∘ σ) = orderStatisticsMap n α x := by
  ext k; simp [TauCeti.orderStatistic_comp_perm]

lemma orderStatisticsMap_eq_comp_sort {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    orderStatisticsMap n α x = x ∘ Tuple.sort x := by
  ext k; simp [TauCeti.orderStatistic_def]

/-- Permutation average `(1 / n!) ∑_π E(x ∘ π)` of a `[0, ∞]`-valued statistic `E` over all
coordinate permutations `π : Equiv.Perm (Fin n)` (`main.tex:230`). -/
@[nolint defsWithUnderscore]
noncomputable def permAverage {n : ℕ} {α : Type*} (E : (Fin n → α) → ℝ≥0∞)
    (x : Fin n → α) : ℝ≥0∞ :=
  ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ π : Equiv.Perm (Fin n), E (x ∘ π)

lemma permAverage_def {n : ℕ} {α : Type*} (E : (Fin n → α) → ℝ≥0∞) (x : Fin n → α) :
    permAverage E x = ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ π : Equiv.Perm (Fin n), E (x ∘ π) := by
  unfold permAverage; rfl

private lemma measurable_comp_perm {n : ℕ} {α : Type*} [MeasurableSpace α]
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun x : Fin n → α ↦ x ∘ π) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (π i)

@[fun_prop]
lemma measurable_permAverage {n : ℕ} {α : Type*} [MeasurableSpace α]
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) :
    Measurable (permAverage E) := by
  rw [show permAverage E = fun x ↦
      ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ π : Equiv.Perm (Fin n), E (x ∘ π) from
    funext (permAverage_def E)]
  exact (Finset.measurable_sum Finset.univ fun π _ ↦
    hE.comp (measurable_comp_perm π)).const_mul _

@[simp]
lemma permAverage_comp_perm {n : ℕ} {α : Type*} (E : (Fin n → α) → ℝ≥0∞) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    permAverage E (x ∘ σ) = permAverage E x := by
  rw [permAverage_def, permAverage_def]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π ↦ by
    rw [Equiv.coe_mulLeft]
    rfl

lemma permAverage_eq_comp_orderStatisticsMap {n : ℕ} {α : Type*} [LinearOrder α]
    (E : (Fin n → α) → ℝ≥0∞) (x : Fin n → α) :
    permAverage E x = permAverage E (orderStatisticsMap n α x) := by
  rw [orderStatisticsMap_eq_comp_sort, permAverage_comp_perm]

lemma measurable_permAverage_comap {n : ℕ} {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) :
    Measurable[MeasurableSpace.comap (orderStatisticsMap n α) inferInstance] (permAverage E) := by
  rw [show permAverage E = (permAverage E) ∘ (orderStatisticsMap n α) from
    funext (permAverage_eq_comp_orderStatisticsMap E)]
  exact (measurable_permAverage hE).comp (comap_measurable (orderStatisticsMap n α))

end OrderStatsAndPermAverage

/-! ### 2. Sufficiency of Order Statistics and Explicit Conditional Expectation -/

section OrderStatisticsSufficiency

@[instance_reducible]
private def permInvariantSigmaField (n : ℕ) (α : Type*) [MeasurableSpace α] :
    MeasurableSpace (Fin n → α) where
  MeasurableSet' s :=
    MeasurableSet s ∧ ∀ π : Equiv.Perm (Fin n), (fun x ↦ x ∘ π) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun π ↦ by rw [Set.preimage_compl, hs.2 π]⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun π ↦ by
      rw [Set.preimage_iUnion]
      exact Set.iUnion_congr fun i ↦ (hf i).2 π⟩

private lemma permInvariantSigmaField_le (n : ℕ) (α : Type*) [MeasurableSpace α] :
    permInvariantSigmaField n α ≤ (inferInstance : MeasurableSpace (Fin n → α)) :=
  fun _ hs ↦ hs.1

private lemma measurable_permInvariantSigmaField_of_comp_perm {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {g : (Fin n → α) → β} (hg : Measurable g)
    (hperm : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → α), g (x ∘ π) = g x) :
    Measurable[permInvariantSigmaField n α] g := by
  intro t ht
  refine ⟨hg ht, fun π ↦ ?_⟩
  ext x
  simp only [Set.mem_preimage, hperm π x]

private lemma lintegral_comp_perm_eq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) (π : Equiv.Perm (Fin n)) :
    ∫⁻ x, E (x ∘ π) ∂P = ∫⁻ x, E x ∂P := by
  have hmap : P.map (fun x ↦ x ∘ π) = P := hP (DomMulAct.mk π)
  conv_rhs => rw [← hmap, lintegral_map hE (measurable_comp_perm π)]

private lemma setLIntegral_comp_perm_eq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) {s : Set (Fin n → α)}
    (hs_meas : MeasurableSet s) (π : Equiv.Perm (Fin n))
    (hs_perm : (fun x ↦ x ∘ π) ⁻¹' s = s) :
    ∫⁻ x in s, E (x ∘ π) ∂P = ∫⁻ x in s, E x ∂P := by
  rw [← lintegral_indicator hs_meas, ← lintegral_indicator hs_meas]
  have hind : (fun x ↦ s.indicator E (x ∘ π)) = s.indicator (fun x ↦ E (x ∘ π)) := by
    ext x
    have hmem : x ∘ π ∈ s ↔ x ∈ s := by
      change x ∈ (fun y ↦ y ∘ π) ⁻¹' s ↔ x ∈ s
      rw [hs_perm]
    by_cases hx : x ∈ s
    · simp [hx, hmem.mpr hx]
    · simp [hx, mt hmem.mp hx]
  calc
    ∫⁻ x, s.indicator (fun y ↦ E (y ∘ π)) x ∂P
      = ∫⁻ x, s.indicator E (x ∘ π) ∂P := by rw [hind]
    _ = ∫⁻ x, s.indicator E x ∂P := lintegral_comp_perm_eq hP (hE.indicator hs_meas) π

private lemma setLIntegral_permAverage_eq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) {s : Set (Fin n → α)}
    (hs_meas : MeasurableSet s)
    (hs_perm : ∀ π : Equiv.Perm (Fin n), (fun x ↦ x ∘ π) ⁻¹' s = s) :
    ∫⁻ x in s, permAverage E x ∂P = ∫⁻ x in s, E x ∂P := by
  have hsum_meas : Measurable fun x : Fin n → α ↦ ∑ π : Equiv.Perm (Fin n), E (x ∘ π) :=
    Finset.measurable_sum Finset.univ fun π _ ↦ hE.comp (measurable_comp_perm π)
  have hfac_ne0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  calc
    ∫⁻ x in s, permAverage E x ∂P
      = ((Nat.factorial n : ℝ≥0∞)⁻¹) *
          ∫⁻ x in s, ∑ π : Equiv.Perm (Fin n), E (x ∘ π) ∂P := by
          simp_rw [permAverage_def]; exact lintegral_const_mul _ hsum_meas
    _ = ((Nat.factorial n : ℝ≥0∞)⁻¹) *
          ∑ π : Equiv.Perm (Fin n), ∫⁻ x in s, E (x ∘ π) ∂P := by
          congr 1
          exact lintegral_finsetSum Finset.univ fun π _ ↦ hE.comp (measurable_comp_perm π)
    _ = ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ _π : Equiv.Perm (Fin n), ∫⁻ x in s, E x ∂P := by
          congr 1
          exact Finset.sum_congr rfl fun π _ ↦
            setLIntegral_comp_perm_eq hP hE hs_meas π (hs_perm π)
    _ = (((Nat.factorial n : ℝ≥0∞)⁻¹) * (Nat.factorial n : ℝ≥0∞)) * ∫⁻ x in s, E x ∂P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
    _ = ∫⁻ x in s, E x ∂P := by
          rw [ENNReal.inv_mul_cancel hfac_ne0 (ENNReal.natCast_ne_top _), one_mul]

/-- Under any permutation-invariant law `P`, `permAverage E` has the same `P`-integral as `E`. -/
lemma lintegral_permAverage {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) :
    ∫⁻ x, permAverage E x ∂P = ∫⁻ x, E x ∂P := by
  simpa using setLIntegral_permAverage_eq hP hE MeasurableSet.univ fun _ ↦ rfl

private lemma nonnegCondExp_permInvariant_eq_permAverage {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} [IsFiniteMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) :
    permAverage E =ᵐ[P] nonnegCondExp (permInvariantSigmaField n α) P E := by
  have hm := permInvariantSigmaField_le n α
  have hperm_meas : Measurable[permInvariantSigmaField n α] (permAverage E) :=
    measurable_permInvariantSigmaField_of_comp_perm (measurable_permAverage hE)
      fun π x ↦ permAverage_comp_perm E x π
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm hperm_meas
    (measurable_nonnegCondExp (permInvariantSigmaField n α) P E) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm hE hs]
  exact setLIntegral_permAverage_eq hP hE hs.1 hs.2

/-- Under any finite permutation-invariant law `P` on `Fin n → α`, the conditional expectation of
a measurable `E : (Fin n → α) → ℝ≥0∞` given the order statistics `orderStatisticsMap n α`
agrees `P`-a.s. with the permutation average `permAverage E` (`main.tex:230`). -/
theorem nonnegCondExp_orderStatistics_eq_permAverage {n : ℕ} {α : Type*} [LinearOrder α]
    [MeasurableSpace α] [MeasurableInf₂ α] [MeasurableSup₂ α] {P : Measure (Fin n → α)}
    [IsFiniteMeasure P] (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {E : (Fin n → α) → ℝ≥0∞} (hE : Measurable E) :
    permAverage E =ᵐ[P]
      nonnegCondExp (MeasurableSpace.comap (orderStatisticsMap n α) inferInstance) P E := by
  have hm := (measurable_orderStatisticsMap (n := n) (α := α)).comap_le
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_permAverage_comap hE)
    (measurable_nonnegCondExp _ P E) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm hE hs]
  obtain ⟨B, _, hsB⟩ := MeasurableSpace.measurableSet_comap.mp hs
  refine setLIntegral_permAverage_eq hP hE (hm _ hs) fun π ↦ ?_
  rw [← hsB]
  ext x
  simp only [Set.mem_preimage, orderStatisticsMap_comp_perm]

/-- For any family `{P_θ}_{θ ∈ A}` of finite permutation-invariant laws on `Fin n → α`, the
order statistics map `orderStatisticsMap n α` is a sufficient statistic for `A` (`main.tex:230`). -/
theorem isSufficientStatistic_orderStatistics {Θ : Type*} {n : ℕ} {α : Type*}
    [LinearOrder α] [MeasurableSpace α] [MeasurableInf₂ α] [MeasurableSup₂ α]
    {P : Θ → Measure (Fin n → α)} {A : Set Θ} (hfin : ∀ θ ∈ A, IsFiniteMeasure (P θ))
    (hP : ∀ θ ∈ A, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ)) :
    IsSufficientStatistic P A (orderStatisticsMap n α) := by
  rw [isSufficientStatistic_iff]
  refine ⟨measurable_orderStatisticsMap, ?_⟩
  rw [isSufficientSigmaField_iff]
  refine ⟨(measurable_orderStatisticsMap (n := n) (α := α)).comap_le, fun E hE ↦ ?_⟩
  refine ⟨permAverage E, measurable_permAverage_comap hE, fun θ hθ ↦ ?_⟩
  have : IsFiniteMeasure (P θ) := hfin θ hθ
  exact ae_iff.mp (nonnegCondExp_orderStatistics_eq_permAverage (hP θ hθ) hE)

/-- Sufficiency of order statistics for an i.i.d. product family `{μ_θ^{\otimes n}}_{θ ∈ A}`
(`main.tex:230`). -/
theorem isSufficientStatistic_orderStatistics_pi {Θ : Type*} {n : ℕ} {α : Type*}
    [LinearOrder α] [MeasurableSpace α] [MeasurableInf₂ α] [MeasurableSup₂ α]
    {μ : Θ → Measure α} {A : Set Θ} (hfin : ∀ θ ∈ A, IsFiniteMeasure (μ θ)) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : Fin n ↦ μ θ) A (orderStatisticsMap n α) := by
  refine isSufficientStatistic_orderStatistics (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_)
  · have : IsFiniteMeasure (μ θ) := hfin θ hθ
    infer_instance
  · have : SigmaFinite (μ θ) := (hfin θ hθ).toSigmaFinite
    exact isGroupInvariantLaw_domMulAct_pi (μ θ)

/-- Sufficiency of order statistics for a family of `n`-exchangeable prefix laws
(`main.tex:228-230`). -/
theorem isSufficientStatistic_orderStatistics_prefixLaw {Θ Ω : Type*} {n : ℕ} {α : Type*}
    [MeasurableSpace Ω] [LinearOrder α] [MeasurableSpace α] [MeasurableInf₂ α]
    [MeasurableSup₂ α] {P : Θ → Measure Ω} {X : ℕ → Ω → α} {A : Set Θ}
    (hfin : ∀ θ ∈ A, IsFiniteMeasure (P θ))
    (hexch : ∀ θ ∈ A, TauCeti.Probability.ExchangeableAt (P θ) X n)
    (hX : ∀ θ ∈ A, ∀ i : Fin n, AEMeasurable (X i.val) (P θ)) :
    IsSufficientStatistic (fun θ ↦ TauCeti.Probability.prefixLaw (P θ) X n) A
      (orderStatisticsMap n α) := by
  refine isSufficientStatistic_orderStatistics (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_)
  · have : IsFiniteMeasure (P θ) := hfin θ hθ
    refine ⟨?_⟩
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval (hX θ hθ)) MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_lt_top (P θ) Set.univ
  · exact isGroupInvariantLaw_domMulAct_prefixLaw (hexch θ hθ) (hX θ hθ)

end OrderStatisticsSufficiency

/-! ### 3. Rao-Blackwell Theorems for Permutation Averaging -/

section PermutationRaoBlackwell

/-- Averaging a null e-variable over all coordinate permutations preserves null validity under
permutation-invariant null laws (`main.tex:230`). -/
theorem isNullEVariable_permAverage {Θ : Type*} {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Θ → Measure (Fin n → α)} {Θ₀ : Set Θ}
    (hP : ∀ θ ∈ Θ₀, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ))
    {E : (Fin n → α) → ℝ≥0∞} (hE : IsNullEVariable P Θ₀ E) :
    IsNullEVariable P Θ₀ (permAverage E) := by
  rw [isNullEVariable_iff]
  intro θ hθ
  have hEθ := hE.isExtendedEVariable hθ
  rw [isExtendedEVariable_iff]
  refine ⟨measurable_permAverage hEθ.measurable, ?_⟩
  rw [lintegral_permAverage (hP θ hθ) hEθ.measurable]
  exact hEθ.lintegral_le_one

/-- Under a finite permutation-invariant law `P`, `E_P[f(permAverage E)]` inherits well-definedness
from `E_P[f(E)]` via finite `n!`-averaging (`main.tex:230`). -/
lemma hasWellDefinedExpectation_extendConcaveUtility_permAverage {n : ℕ} {α : Type*}
    [MeasurableSpace α] {P : Measure (Fin n → α)} [IsFiniteMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P) {E : (Fin n → α) → ℝ≥0∞}
    (hE : Measurable E) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation P (fun x ↦ extendConcaveUtility f (E x))) :
    HasWellDefinedExpectation P (fun x ↦ extendConcaveUtility f (permAverage E x)) := by
  have hm := permInvariantSigmaField_le n α
  have hm_fE : Measurable (fun x ↦ extendConcaveUtility f (E x)) :=
    (continuous_extendConcaveUtility hf).measurable.comp hE
  rcases hasWellDefinedExpectation_iff.mp hwell with hpos | hneg
  · rcases monotoneOn_or_eventually_decreasing hf with ⟨_, _, hmono⟩ | ⟨_, _, ⟨M, hM⟩, _⟩ |
        ⟨_, _, ⟨M, hM⟩, _⟩
    · rw [hasWellDefinedExpectation_iff]; left
      have hpoint : ∀ x, erealPosPart (extendConcaveUtility f (permAverage E x)) ≤
          ∑ π : Equiv.Perm (Fin n), erealPosPart (extendConcaveUtility f (E (x ∘ π))) := by
        intro x
        obtain ⟨π₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun π : Equiv.Perm (Fin n) ↦ E (x ∘ π))
        have hsum_le : ∑ π : Equiv.Perm (Fin n), E (x ∘ π) ≤
            (Nat.factorial n : ℝ≥0∞) * E (x ∘ π₀) := by
          calc
            ∑ π : Equiv.Perm (Fin n), E (x ∘ π)
              ≤ ∑ _π : Equiv.Perm (Fin n), E (x ∘ π₀) :=
                  Finset.sum_le_sum fun π _ ↦ by
                    rw [← hmax]
                    exact Finset.le_sup' (fun σ : Equiv.Perm (Fin n) ↦ E (x ∘ σ))
                      (Finset.mem_univ π)
            _ = (Nat.factorial n : ℝ≥0∞) * E (x ∘ π₀) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        have havg_le : permAverage E x ≤ E (x ∘ π₀) := by
          rw [permAverage_def]
          calc
            ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ π : Equiv.Perm (Fin n), E (x ∘ π)
              ≤ ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((Nat.factorial n : ℝ≥0∞) * E (x ∘ π₀)) := by
                  gcongr
            _ = (((Nat.factorial n : ℝ≥0∞)⁻¹) * (Nat.factorial n : ℝ≥0∞)) * E (x ∘ π₀) := by
                  rw [mul_assoc]
            _ = E (x ∘ π₀) := by
                  rw [ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos n).ne')
                    (ENNReal.natCast_ne_top _), one_mul]
        calc
          erealPosPart (extendConcaveUtility f (permAverage E x))
            ≤ erealPosPart (extendConcaveUtility f (E (x ∘ π₀))) := by
                rw [erealPosPart_def, erealPosPart_def]
                exact EReal.toENNReal_le_toENNReal (hmono havg_le)
          _ ≤ ∑ π : Equiv.Perm (Fin n), erealPosPart (extendConcaveUtility f (E (x ∘ π))) :=
                Finset.single_le_sum
                  (f := fun π : Equiv.Perm (Fin n) ↦
                    erealPosPart (extendConcaveUtility f (E (x ∘ π))))
                  (fun _ _ ↦ zero_le) (Finset.mem_univ π₀)
      have hmeas_perm : ∀ π : Equiv.Perm (Fin n),
          Measurable fun x ↦ erealPosPart (extendConcaveUtility f (E (x ∘ π))) := fun π ↦
        (measurable_erealPosPart.comp hm_fE).comp (measurable_comp_perm π)
      have hsum_lt : ∫⁻ x, ∑ π : Equiv.Perm (Fin n),
          erealPosPart (extendConcaveUtility f (E (x ∘ π))) ∂P < ⊤ := by
        rw [lintegral_finsetSum Finset.univ fun π _ ↦ hmeas_perm π]
        have hterm : ∀ π : Equiv.Perm (Fin n),
            ∫⁻ x, erealPosPart (extendConcaveUtility f (E (x ∘ π))) ∂P =
              ∫⁻ x, erealPosPart (extendConcaveUtility f (E x)) ∂P :=
          fun π ↦ lintegral_comp_perm_eq hP (measurable_erealPosPart.comp hm_fE) π
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hpos
      exact (lintegral_mono hpoint).trans_lt hsum_lt
    · exact hasWellDefinedExpectation_of_bddAbove fun x ↦ hM (permAverage E x)
    · exact hasWellDefinedExpectation_of_bddAbove fun x ↦ hM (permAverage E x)
  · have hj := condExp_extendConcaveUtility_le hm hE hf hwell
    have hae := nonnegCondExp_permInvariant_eq_permAverage hP hE
    let V := nonnegCondExp (permInvariantSigmaField n α) P
      (fun x ↦ erealNegPart (extendConcaveUtility f (E x)))
    have hV_int : ∫⁻ x, V x ∂P = ∫⁻ x, erealNegPart (extendConcaveUtility f (E x)) ∂P :=
      lintegral_nonnegCondExp hm (measurable_erealNegPart.comp hm_fE)
    have hV_ae : ∀ᵐ x ∂P, V x ≠ ⊤ :=
      (ae_lt_top ((measurable_nonnegCondExp _ P _).mono hm le_rfl) (hV_int ▸ hneg).ne).mono
        fun _ h ↦ h.ne
    have hneg_ce_le : ∀ᵐ x ∂P, erealNegPart (erealCondExp (permInvariantSigmaField n α) P
        (fun x' ↦ extendConcaveUtility f (E x')) x) ≤ V x :=
      hV_ae.mono fun x hx ↦ by
        rw [erealCondExp_def, erealNegPart_def,
          EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _))
            (.inr (by simpa [EReal.coe_ennreal_eq_top_iff] using hx)),
          add_comm, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
          EReal.toENNReal_coe, EReal.toENNReal_coe]
        exact tsub_le_self
    have hneg_perm_le : (fun x ↦ erealNegPart (extendConcaveUtility f (permAverage E x))) ≤ᵐ[P]
        V := by
      filter_upwards [hj, hae, hneg_ce_le] with x h1 h2 h3
      have h1' : erealCondExp (permInvariantSigmaField n α) P
          (fun x' ↦ extendConcaveUtility f (E x')) x ≤
          extendConcaveUtility f (permAverage E x) := by rwa [h2]
      have hle : erealNegPart (extendConcaveUtility f (permAverage E x)) ≤
          erealNegPart (erealCondExp (permInvariantSigmaField n α) P
            (fun x' ↦ extendConcaveUtility f (E x')) x) := by
        simp_rw [erealNegPart_def]
        exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h1')
      exact hle.trans h3
    rw [hasWellDefinedExpectation_iff]; right
    exact (lintegral_mono_ae hneg_perm_le).trans_lt (hV_int.symm ▸ hneg)

/-- Rao-Blackwell concave utility improvement for permutation averaging: under any finite
permutation-invariant law `P`, `E_P[f(E)] ≤ E_P[f(permAverage E)]` (`main.tex:230-232`). -/
theorem erealExpectation_extendConcaveUtility_le_permAverage {n : ℕ} {α : Type*}
    [MeasurableSpace α] {P : Measure (Fin n → α)} [IsFiniteMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P) {E : (Fin n → α) → ℝ≥0∞}
    (hE : Measurable E) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation P (fun x ↦ extendConcaveUtility f (E x))) :
    erealExpectation P (fun x ↦ extendConcaveUtility f (E x)) ≤
      erealExpectation P (fun x ↦ extendConcaveUtility f (permAverage E x)) := by
  have hm := permInvariantSigmaField_le n α
  have hae := nonnegCondExp_permInvariant_eq_permAverage hP hE
  have hce_eq : (fun x ↦ extendConcaveUtility f
        (nonnegCondExp (permInvariantSigmaField n α) P E x)) =ᵐ[P]
      fun x ↦ extendConcaveUtility f (permAverage E x) :=
    hae.symm.mono fun x hx ↦ by dsimp only; rw [hx]
  have hwell_ce : HasWellDefinedExpectation P
      (fun x ↦ extendConcaveUtility f (nonnegCondExp (permInvariantSigmaField n α) P E x)) :=
    (hasWellDefinedExpectation_congr_ae hce_eq).mpr
      (hasWellDefinedExpectation_extendConcaveUtility_permAverage hP hE hf hwell)
  have hj := erealExpectation_extendConcaveUtility_le hm hE hf hwell hwell_ce
  exact hj.trans_eq (erealExpectation_congr_ae hce_eq)

/-- Under any permutation-invariant probability measure `P`, the ratio `E / permAverage E` has
`P`-expectation at most `1` (`main.tex:230`). -/
theorem lintegral_eRatio_permAverage_le_one {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Measure (Fin n → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P) {E : (Fin n → α) → ℝ≥0∞}
    (hE : Measurable E) :
    (∀ᵐ x ∂P, permAverage E x = 0 → E x = 0) ∧
      ∫⁻ x, eRatio (E x) (permAverage E x) ∂P ≤ 1 := by
  have hm := permInvariantSigmaField_le n α
  have hperm_meas : Measurable[permInvariantSigmaField n α] (permAverage E) :=
    measurable_permInvariantSigmaField_of_comp_perm (measurable_permAverage hE)
      fun π x ↦ permAverage_comp_perm E x π
  exact lintegral_eRatio_le_one_of_ae_nonnegCondExp hm hE hperm_meas
    (nonnegCondExp_permInvariant_eq_permAverage hP hE)

/-- Log-utility Rao-Blackwell improvement for permutation averaging: under any
permutation-invariant probability measure `P`, `E_P[log(E / permAverage E)]` is well-defined and
at most `0` (`main.tex:230-232`). -/
theorem erealExpectation_extendLogUtility_eRatio_permAverage_le_zero {n : ℕ} {α : Type*}
    [MeasurableSpace α] {P : Measure (Fin n → α)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P) {E : (Fin n → α) → ℝ≥0∞}
    (hE : Measurable E) :
    HasWellDefinedExpectation P (fun x ↦ extendLogUtility (eRatio (E x) (permAverage E x))) ∧
      erealExpectation P (fun x ↦ extendLogUtility (eRatio (E x) (permAverage E x))) ≤ 0 := by
  have hratio_meas : Measurable (fun x ↦ eRatio (E x) (permAverage E x)) := by
    rw [show (fun x ↦ eRatio (E x) (permAverage E x)) =
        fun x ↦ if E x = ⊤ ∧ permAverage E x = ⊤ then 1 else E x / permAverage E x from
      funext fun x ↦ eRatio_def (E x) (permAverage E x)]
    exact Measurable.ite
      ((hE (measurableSet_singleton ⊤)).inter
        ((measurable_permAverage hE) (measurableSet_singleton ⊤)))
      measurable_const (hE.div (measurable_permAverage hE))
  exact erealExpectation_extendLogUtility_le_zero hratio_meas
    (lintegral_eRatio_permAverage_le_one hP hE).2

end PermutationRaoBlackwell

/-! ### 4. Permutation Invariance and Essential Uniqueness of GRO E-Variables -/

section GROPermutationInvariance

/-- If `E` is invariant under all coordinate permutations, then its permutation average coincides
with `E` (`main.tex:234`). -/
theorem permAverage_eq_self_of_permInvariant {n : ℕ} {α : Type*} (E : (Fin n → α) → ℝ≥0∞)
    (hE : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → α), E (x ∘ π) = E x) :
    permAverage E = E := by
  ext x
  have hfac_ne0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [permAverage_def]
  simp_rw [hE _ x]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 (ENNReal.natCast_ne_top _), one_mul]

/-- If `Y` has well-defined expectation under `P` and `erealExpectation P Y < ⊤`, then its
positive part `erealPosPart ∘ Y` has finite `P`-integral. -/
lemma lintegral_erealPosPart_lt_top_of_erealExpectation_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → EReal} (hwell : HasWellDefinedExpectation P Y)
    (hlt : erealExpectation P Y < ⊤) :
    ∫⁻ ω, erealPosPart (Y ω) ∂P < ⊤ := by
  by_contra htop
  have hpos_top : ∫⁻ ω, erealPosPart (Y ω) ∂P = ⊤ := top_le_iff.mp (not_lt.mp htop)
  rcases hasWellDefinedExpectation_iff.mp hwell with hpos | hneg
  · exact hpos.ne hpos_top
  · have hneg_ne : ((∫⁻ ω, erealNegPart (Y ω) ∂P : ℝ≥0∞) : EReal) ≠ ⊤ := by
      simpa [EReal.coe_ennreal_eq_top_iff] using hneg.ne
    have htop_exp : erealExpectation P Y = ⊤ := by
      rw [erealExpectation_def, hpos_top, EReal.coe_ennreal_top, EReal.top_sub hneg_ne]
    exact hlt.ne htop_exp

/-- If some `Q ∈ effectiveNull P Θ₀` has `klDiv (P θ) Q < ⊤`, then every null e-variable `E`
for `Θ₀` satisfies `∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ < ⊤` (`main.tex:137-140`). -/
lemma lintegral_erealPosPart_extendLogUtility_lt_top_of_effectiveNull {Θ Ω : Type*}
    [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ} {Q : Measure Ω}
    (hQ : Q ∈ effectiveNull P Θ₀) (hprob : ∀ θ₀ ∈ Θ₀, IsProbabilityMeasure (P θ₀))
    {θ : Θ} [IsProbabilityMeasure (P θ)] (hKL : klDiv (P θ) Q < ⊤)
    {E : Ω → ℝ≥0∞} (hE : IsNullEVariable P Θ₀ E) :
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ < ⊤ := by
  have hinf : (⨅ Q' ∈ effectiveNull P Θ₀, klDiv (P θ) Q') < ⊤ :=
    (biInf_le (fun Q' ↦ klDiv (P θ) Q') hQ).trans_lt hKL
  obtain ⟨hwell, hlt⟩ :=
    hasWellDefinedExpectation_extendLogUtility_of_inf_klDiv_lt_top hprob hinf hE
  exact lintegral_erealPosPart_lt_top_of_erealExpectation_lt_top hwell hlt

private lemma isGROEVariable_isNull {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {θ₁ : Θ} {Estar : Ω → ℝ≥0∞}
    (hGRO : IsGROEVariable P Θ₀ θ₁ Estar) : IsNullEVariable P Θ₀ Estar :=
  (isGROEVariable_iff.mp hGRO).1

private lemma isGROEVariable_le {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {θ₁ : Θ} {Estar : Ω → ℝ≥0∞}
    (hGRO : IsGROEVariable P Θ₀ θ₁ Estar) :
    ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
      erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω)) ≤
        erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω)) :=
  (isGROEVariable_iff.mp hGRO).2

private lemma erealExpectation_extendLogUtility_lt_top_of_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → ℝ≥0∞}
    (hpos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤) :
    erealExpectation P (fun ω ↦ extendLogUtility (E ω)) < ⊤ := by
  rw [erealExpectation_def]
  have hsub := EReal.sub_le_sub (le_rfl (a :=
    ((∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P : ℝ≥0∞) : EReal)))
    (EReal.coe_ennreal_nonneg (∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P))
  rw [sub_zero] at hsub
  exact hsub.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hpos)

private lemma ae_lt_top_of_lintegral_posPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hpos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤) :
    ∀ᵐ ω ∂P, E ω < ⊤ :=
  (ae_lt_top (measurable_erealPosPart.comp (measurable_extendLogUtility.comp hE))
    hpos.ne).mono fun ω hω ↦ lt_top_iff_ne_top.mpr fun htop ↦ by
      change erealPosPart (extendLogUtility (E ω)) < ⊤ at hω
      rw [htop, extendLogUtility_top, erealPosPart_top] at hω
      exact lt_irrefl ⊤ hω

private lemma ae_pos_of_lintegral_negPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hneg : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P < ⊤) :
    ∀ᵐ ω ∂P, 0 < E ω :=
  (ae_lt_top (measurable_erealNegPart.comp (measurable_extendLogUtility.comp hE))
    hneg.ne).mono fun ω hω ↦ pos_iff_ne_zero.mpr fun h0 ↦ by
      change erealNegPart (extendLogUtility (E ω)) < ⊤ at hω
      rw [h0, extendLogUtility_zero, erealNegPart_bot] at hω
      exact lt_irrefl ⊤ hω

private lemma ae_extendLogUtility_eq_coe_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → ℝ≥0∞} (h0 : ∀ᵐ ω ∂P, 0 < E ω) (htop : ∀ᵐ ω ∂P, E ω < ⊤) :
    (fun ω ↦ extendLogUtility (E ω)) =ᵐ[P] fun ω ↦ (Real.log (E ω).toReal : EReal) := by
  filter_upwards [h0, htop] with ω h0ω htω
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal htω.ne,
      extendLogUtility_ofReal (ENNReal.toReal_pos h0ω.ne' htω.ne)]

private lemma nonempty_and_measurable_of_isGROEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {θ₁ : Θ} [IsProbabilityMeasure (P θ₁)]
    {Estar : Ω → ℝ≥0∞} (hGRO : IsGROEVariable P Θ₀ θ₁ Estar)
    (hpos : ∫⁻ ω, erealPosPart (extendLogUtility (Estar ω)) ∂P θ₁ < ⊤) :
    Θ₀.Nonempty ∧ Measurable Estar := by
  have hne : Θ₀.Nonempty := by
    by_contra hemp
    have hle := isGROEVariable_le hGRO (fun _ : Ω ↦ (⊤ : ℝ≥0∞))
      (isNullEVariable_iff.mpr fun θ hθ ↦ absurd ⟨θ, hθ⟩ hemp)
    rw [show (fun _ : Ω ↦ extendLogUtility ⊤) = fun _ ↦ (⊤ : EReal) from
      funext fun _ ↦ extendLogUtility_top, erealExpectation_const ⊤] at hle
    exact not_lt_of_ge hle (erealExpectation_extendLogUtility_lt_top_of_posPart hpos)
  obtain ⟨θ₀, hθ₀⟩ := hne
  exact ⟨⟨θ₀, hθ₀⟩, ((isGROEVariable_isNull hGRO).isExtendedEVariable hθ₀).measurable⟩

private lemma lintegral_negPart_extendLogUtility_lt_top_of_isGROEVariable {Θ Ω : Type*}
    [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ)) {Estar : Ω → ℝ≥0∞}
    (hGRO : IsGROEVariable P Θ₀ θ₁ Estar) :
    ∫⁻ ω, erealNegPart (extendLogUtility (Estar ω)) ∂P θ₁ < ⊤ := by
  have : IsProbabilityMeasure (P θ₁) := hprob θ₁ (Or.inr rfl)
  have h1_null : IsNullEVariable P Θ₀ (fun _ : Ω ↦ (1 : ℝ≥0∞)) :=
    isNullEVariable_iff.mpr fun θ hθ ↦ by
      have : IsProbabilityMeasure (P θ) := hprob θ (Or.inl hθ)
      exact isExtendedEVariable_iff.mpr ⟨measurable_const, by simp⟩
  have h0_le : 0 ≤ erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω)) := by
    have h1_eq : extendLogUtility (1 : ℝ≥0∞) = (0 : EReal) := by
      rw [← ENNReal.ofReal_one, extendLogUtility_ofReal zero_lt_one, Real.log_one, EReal.coe_zero]
    have hle := isGROEVariable_le hGRO _ h1_null
    simpa [h1_eq, erealExpectation_const 0] using hle
  by_contra htop
  have hneg_top : ∫⁻ ω, erealNegPart (extendLogUtility (Estar ω)) ∂P θ₁ = ⊤ :=
    top_le_iff.mp (not_lt.mp htop)
  rw [erealExpectation_def, hneg_top, EReal.coe_ennreal_top, EReal.sub_top] at h0_le
  exact (EReal.bot_lt_coe 0).not_ge h0_le

private lemma ae_eq_of_erealExpectation_extendLogUtility_ge_of_eRatio {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E G : Ω → ℝ≥0∞}
    (hE_meas : Measurable E) (hG_meas : Measurable G)
    (hE_top : ∀ᵐ ω ∂P, E ω < ⊤) (hG_top : ∀ᵐ ω ∂P, G ω < ⊤)
    (hzero : ∀ᵐ ω ∂P, G ω = 0 → E ω = 0) (hRatio : ∫⁻ ω, eRatio (E ω) (G ω) ∂P ≤ 1)
    (hE_pos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤)
    (hE_neg : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P < ⊤)
    (hge : erealExpectation P (fun ω ↦ extendLogUtility (G ω)) ≤
      erealExpectation P (fun ω ↦ extendLogUtility (E ω))) :
    E =ᵐ[P] G := by
  have hE_pos_ae := ae_pos_of_lintegral_negPart_lt_top hE_meas hE_neg
  have hG_pos_ae : ∀ᵐ ω ∂P, 0 < G ω :=
    hE_pos_ae.mp (hzero.mono fun ω hz hEp ↦ pos_iff_ne_zero.mpr fun h0 ↦ hEp.ne' (hz h0))
  let r : Ω → ℝ := fun ω ↦ (eRatio (E ω) (G ω)).toReal
  have hr_meas : Measurable (fun ω ↦ eRatio (E ω) (G ω)) := by
    rw [show (fun ω ↦ eRatio (E ω) (G ω)) = _ from funext fun ω ↦ eRatio_def (E ω) (G ω)]
    exact Measurable.ite ((hE_meas (measurableSet_singleton ⊤)).inter
      (hG_meas (measurableSet_singleton ⊤))) measurable_const (hE_meas.div hG_meas)
  have hr_top : ∀ᵐ ω ∂P, eRatio (E ω) (G ω) < ⊤ :=
    ae_lt_top hr_meas (hRatio.trans_lt ENNReal.one_lt_top).ne
  have hr_int : Integrable r P := by
    refine ⟨hr_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_congr_ae (hr_top.mono fun ω hω ↦ ?_)).trans_lt
      (hRatio.trans_lt ENNReal.one_lt_top)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
  have hr_integral_le : ∫ ω, r ω ∂P ≤ 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hr_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    rw [lintegral_congr_ae (hr_top.mono fun ω hω ↦ ENNReal.ofReal_toReal hω.ne)] at hof
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      (hof.symm ▸ hRatio.trans_eq ENNReal.ofReal_one.symm)
  let u : Ω → ℝ := fun ω ↦ Real.log (E ω).toReal
  let v : Ω → ℝ := fun ω ↦ Real.log (G ω).toReal
  have hu_ae : (fun ω ↦ extendLogUtility (E ω)) =ᵐ[P] fun ω ↦ (u ω : EReal) :=
    ae_extendLogUtility_eq_coe_log hE_pos_ae hE_top
  have hv_ae : (fun ω ↦ extendLogUtility (G ω)) =ᵐ[P] fun ω ↦ (v ω : EReal) :=
    ae_extendLogUtility_eq_coe_log hG_pos_ae hG_top
  have huv_ae : ∀ᵐ ω ∂P, u ω ≤ v ω + (r ω - 1) := by
    filter_upwards [hE_pos_ae, hE_top, hG_pos_ae, hG_top] with ω hE0 hEt hG0 hGt
    have hEp := ENNReal.toReal_pos hE0.ne' hEt.ne
    have hGp := ENNReal.toReal_pos hG0.ne' hGt.ne
    have hr_eq : r ω = (E ω).toReal / (G ω).toReal := by
      simp only [r, eRatio_of_ne_top hGt.ne, ENNReal.toReal_div]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hEp hGp)
    rw [Real.log_div hEp.ne' hGp.ne', ← hr_eq] at hlog
    linarith
  have hm1 : Measurable fun ω ↦ erealNegPart (extendLogUtility (E ω)) :=
    measurable_erealNegPart.comp (measurable_extendLogUtility.comp hE_meas)
  have hG_neg_lt : ∫⁻ ω, erealNegPart (extendLogUtility (G ω)) ∂P < ⊤ := by
    have hle : (fun ω ↦ erealNegPart (extendLogUtility (G ω))) ≤ᵐ[P]
        fun ω ↦ erealNegPart (extendLogUtility (E ω)) + eRatio (E ω) (G ω) := by
      filter_upwards [hu_ae, hv_ae, huv_ae, hr_top] with ω hu hv huv hrt
      rw [hv, hu, erealNegPart_coe, erealNegPart_coe, ← ENNReal.ofReal_toReal hrt.ne]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    exact (lintegral_mono_ae hle).trans_lt (by
      rw [lintegral_add_left hm1]
      exact ENNReal.add_lt_top.mpr ⟨hE_neg, hRatio.trans_lt ENNReal.one_lt_top⟩)
  have hG_pos_lt : ∫⁻ ω, erealPosPart (extendLogUtility (G ω)) ∂P < ⊤ :=
    lintegral_erealPosPart_lt_top_of_erealExpectation_lt_top
      (hasWellDefinedExpectation_iff.mpr (Or.inr hG_neg_lt))
      (hge.trans_lt (erealExpectation_extendLogUtility_lt_top_of_posPart hE_pos))
  have hu_int : Integrable u P :=
    integrable_log_of_lintegral_lt_top hE_meas hu_ae hE_pos hE_neg
  have hv_int : Integrable v P :=
    integrable_log_of_lintegral_lt_top hG_meas hv_ae hG_pos_lt hG_neg_lt
  have hint_ge : ∫ ω, v ω ∂P ≤ ∫ ω, u ω ∂P := by
    rwa [erealExpectation_eq_coe_integral hu_int hu_ae,
      erealExpectation_eq_coe_integral hv_int hv_ae, EReal.coe_le_coe_iff] at hge
  let w : Ω → ℝ := fun ω ↦ v ω + (r ω - 1) - u ω
  have hvr_int : Integrable (fun ω ↦ v ω + (r ω - 1)) P :=
    hv_int.add (hr_int.sub (integrable_const 1))
  have hw_int : Integrable w P := hvr_int.sub hu_int
  have hw_nonneg : 0 ≤ᵐ[P] w := huv_ae.mono fun ω hω ↦ sub_nonneg.mpr hω
  have hw_int_eq : ∫ ω, w ω ∂P = ((∫ ω, v ω ∂P) - ∫ ω, u ω ∂P) + ((∫ ω, r ω ∂P) - 1) := by
    dsimp only [w]
    have hr1_int : Integrable (fun ω ↦ r ω - 1) P := hr_int.sub (integrable_const 1)
    rw [integral_sub hvr_int hu_int, integral_add hv_int hr1_int,
      integral_sub hr_int (integrable_const 1), integral_const, probReal_univ, one_smul]
    ring
  have hw_zero_int : ∫ ω, w ω ∂P = 0 :=
    le_antisymm (by rw [hw_int_eq]; linarith) (integral_nonneg_of_ae hw_nonneg)
  have hw_ae_zero : w =ᵐ[P] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hw_nonneg hw_int).mp hw_zero_int
  filter_upwards [hw_ae_zero, hE_pos_ae, hE_top, hG_pos_ae, hG_top] with ω hw hE0 hEt hG0 hGt
  have hEp := ENNReal.toReal_pos hE0.ne' hEt.ne
  have hGp := ENNReal.toReal_pos hG0.ne' hGt.ne
  have hr_eq : r ω = (E ω).toReal / (G ω).toReal := by
    simp only [r, eRatio_of_ne_top hGt.ne, ENNReal.toReal_div]
  have hlog_eq : Real.log (r ω) = r ω - 1 := by
    rw [hr_eq, Real.log_div hEp.ne' hGp.ne', ← hr_eq]
    have hw0 : v ω + (r ω - 1) - u ω = 0 := hw
    dsimp only [u, v] at hw0; linarith
  have hr_one : r ω = 1 := by
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (hr_eq ▸ div_pos hEp hGp) hne).ne hlog_eq
  rw [hr_eq, div_eq_one_iff_eq hGp.ne'] at hr_one
  rw [← ENNReal.ofReal_toReal hEt.ne, ← ENNReal.ofReal_toReal hGt.ne, hr_one]

/-- Essential uniqueness of finite-growth GRO e-variables: if `E₁` and `E₂` are both GRO for
`Θ₀` against `θ₁` with `∫⁻ (log E₁)⁺ ∂P θ₁ < ∞`, then `E₁ = E₂` `P θ₁`-a.s. (`main.tex:234`). -/
theorem ae_eq_of_isGROEVariable {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    {Θ₀ : Set Θ} {θ₁ : Θ} (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ))
    {E₁ E₂ : Ω → ℝ≥0∞} (hE₁ : IsGROEVariable P Θ₀ θ₁ E₁)
    (hE₂ : IsGROEVariable P Θ₀ θ₁ E₂)
    (hpos₁ : ∫⁻ ω, erealPosPart (extendLogUtility (E₁ ω)) ∂P θ₁ < ⊤) :
    E₁ =ᵐ[P θ₁] E₂ := by
  have : IsProbabilityMeasure (P θ₁) := hprob θ₁ (Or.inr rfl)
  obtain ⟨⟨θ₀, hθ₀⟩, hE₁_meas⟩ := nonempty_and_measurable_of_isGROEVariable hE₁ hpos₁
  have hE₂_meas : Measurable E₂ := ((isGROEVariable_isNull hE₂).isExtendedEVariable hθ₀).measurable
  have hneg₁ := lintegral_negPart_extendLogUtility_lt_top_of_isGROEVariable hprob hE₁
  have hneg₂ := lintegral_negPart_extendLogUtility_lt_top_of_isGROEVariable hprob hE₂
  have heq : erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E₁ ω)) =
      erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E₂ ω)) :=
    le_antisymm (isGROEVariable_le hE₂ _ (isGROEVariable_isNull hE₁))
      (isGROEVariable_le hE₁ _ (isGROEVariable_isNull hE₂))
  have hlt₁ := erealExpectation_extendLogUtility_lt_top_of_posPart hpos₁
  have hpos₂ : ∫⁻ ω, erealPosPart (extendLogUtility (E₂ ω)) ∂P θ₁ < ⊤ :=
    lintegral_erealPosPart_lt_top_of_erealExpectation_lt_top
      (hasWellDefinedExpectation_iff.mpr (Or.inr hneg₂)) (heq ▸ hlt₁)
  let M : Ω → ℝ≥0∞ := fun ω ↦ (2⁻¹ : ℝ≥0∞) * (E₁ ω + E₂ ω)
  have hM_meas : Measurable M := measurable_const.mul (hE₁_meas.fun_add hE₂_meas)
  have hM_null : IsNullEVariable P Θ₀ M := by
    refine isNullEVariable_iff.mpr fun θ hθ ↦ isExtendedEVariable_iff.mpr ⟨hM_meas, ?_⟩
    calc
      ∫⁻ ω, (2⁻¹ : ℝ≥0∞) * (E₁ ω + E₂ ω) ∂P θ
        = (2⁻¹ : ℝ≥0∞) * ((∫⁻ ω, E₁ ω ∂P θ) + ∫⁻ ω, E₂ ω ∂P θ) := by
            rw [lintegral_const_mul _ (hE₁_meas.fun_add hE₂_meas), lintegral_add_left hE₁_meas]
      _ ≤ (2⁻¹ : ℝ≥0∞) * (1 + 1) := mul_le_mul_right (add_le_add
            ((isGROEVariable_isNull hE₁).isExtendedEVariable hθ).lintegral_le_one
            ((isGROEVariable_isNull hE₂).isExtendedEVariable hθ).lintegral_le_one) _
      _ = 1 := by rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hE_top := ae_lt_top_of_lintegral_posPart_lt_top hE₁_meas hpos₁
  have hE₂_top := ae_lt_top_of_lintegral_posPart_lt_top hE₂_meas hpos₂
  have hE₁_pos_ae := ae_pos_of_lintegral_negPart_lt_top hE₁_meas hneg₁
  have hE₂_pos_ae := ae_pos_of_lintegral_negPart_lt_top hE₂_meas hneg₂
  have hM_top : ∀ᵐ ω ∂P θ₁, M ω < ⊤ := by
    filter_upwards [hE_top, hE₂_top] with ω h1 h2
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by norm_num : (0 : ℝ≥0∞) < 2))
      (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  have hM_pos_ae : ∀ᵐ ω ∂P θ₁, 0 < M ω := by
    filter_upwards [hE₁_pos_ae] with ω h1
    exact ENNReal.mul_pos (by simp) (lt_of_lt_of_le h1 le_self_add).ne'
  have hM_neg : ∫⁻ ω, erealNegPart (extendLogUtility (M ω)) ∂P θ₁ < ⊤ := by
    have hle : (fun ω ↦ erealNegPart (extendLogUtility (M ω))) ≤ᵐ[P θ₁]
        fun ω ↦ erealNegPart (extendLogUtility (E₁ ω)) + ENNReal.ofReal (Real.log 2) := by
      filter_upwards [hE₁_pos_ae, hE_top, hM_top] with ω h0 htop hMt
      have h1_pos : 0 < (E₁ ω).toReal := ENNReal.toReal_pos h0.ne' htop.ne
      have hM_ge : (2⁻¹ : ℝ≥0∞) * E₁ ω ≤ M ω := mul_le_mul_right le_self_add _
      have hM_r_ge : (E₁ ω).toReal / 2 ≤ (M ω).toReal := by
        have h2eq : ENNReal.ofReal ((E₁ ω).toReal / 2) = (2⁻¹ : ℝ≥0∞) * E₁ ω := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat, mul_comm]
        rw [← h2eq] at hM_ge
        exact (ENNReal.toReal_mono hMt.ne hM_ge).trans'
          (by rw [ENNReal.toReal_ofReal (by positivity)])
      have hM_pos_r : 0 < (M ω).toReal := lt_of_lt_of_le (half_pos h1_pos) hM_r_ge
      have hlog_ge : Real.log (E₁ ω).toReal - Real.log 2 ≤ Real.log (M ω).toReal := by
        rw [← Real.log_div h1_pos.ne' two_ne_zero]
        exact Real.log_le_log (half_pos h1_pos) hM_r_ge
      rw [← ENNReal.ofReal_toReal htop.ne, extendLogUtility_ofReal h1_pos, erealNegPart_coe,
        ← ENNReal.ofReal_toReal hMt.ne, extendLogUtility_ofReal hM_pos_r, erealNegPart_coe]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hneg₁, ENNReal.ofReal_lt_top⟩
  have hM_pos : ∫⁻ ω, erealPosPart (extendLogUtility (M ω)) ∂P θ₁ < ⊤ :=
    lintegral_erealPosPart_lt_top_of_erealExpectation_lt_top
      (hasWellDefinedExpectation_iff.mpr (Or.inr hM_neg))
      ((isGROEVariable_le hE₁ M hM_null).trans_lt hlt₁)
  have hu₁_ae := ae_extendLogUtility_eq_coe_log hE₁_pos_ae hE_top
  have hu₂_ae := ae_extendLogUtility_eq_coe_log hE₂_pos_ae hE₂_top
  have huM_ae := ae_extendLogUtility_eq_coe_log hM_pos_ae hM_top
  have hu₁_int := integrable_log_of_lintegral_lt_top hE₁_meas hu₁_ae hpos₁ hneg₁
  have hu₂_int := integrable_log_of_lintegral_lt_top hE₂_meas hu₂_ae hpos₂ hneg₂
  have huM_int := integrable_log_of_lintegral_lt_top hM_meas huM_ae hM_pos hM_neg
  have hint_le : ∫ ω, Real.log (M ω).toReal ∂P θ₁ ≤ ∫ ω, Real.log (E₁ ω).toReal ∂P θ₁ := by
    have hle := isGROEVariable_le hE₁ M hM_null
    rwa [erealExpectation_eq_coe_integral huM_int huM_ae,
      erealExpectation_eq_coe_integral hu₁_int hu₁_ae, EReal.coe_le_coe_iff] at hle
  have hint_eq : ∫ ω, Real.log (E₁ ω).toReal ∂P θ₁ = ∫ ω, Real.log (E₂ ω).toReal ∂P θ₁ := by
    rwa [erealExpectation_eq_coe_integral hu₁_int hu₁_ae,
      erealExpectation_eq_coe_integral hu₂_int hu₂_ae, EReal.coe_eq_coe_iff] at heq
  let d : Ω → ℝ := fun ω ↦
    Real.log (M ω).toReal - (2⁻¹ * Real.log (E₁ ω).toReal + 2⁻¹ * Real.log (E₂ ω).toReal)
  have hhalf_int : Integrable (fun ω ↦ 2⁻¹ * Real.log (E₁ ω).toReal +
      2⁻¹ * Real.log (E₂ ω).toReal) (P θ₁) :=
    (hu₁_int.const_mul _).add (hu₂_int.const_mul _)
  have hd_int : Integrable d (P θ₁) := huM_int.sub hhalf_int
  have hMr_fn : ∀ {ω}, E₁ ω < ⊤ → E₂ ω < ⊤ →
      (M ω).toReal = 2⁻¹ * (E₁ ω).toReal + 2⁻¹ * (E₂ ω).toReal := fun h1t h2t ↦ by
    dsimp only [M]
    rw [ENNReal.toReal_mul, ENNReal.toReal_add h1t.ne h2t.ne,
      show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ from by norm_num, mul_add]
  have hd_nonneg : 0 ≤ᵐ[P θ₁] d := by
    filter_upwards [hE₁_pos_ae, hE_top, hE₂_pos_ae, hE₂_top] with ω h10 h1t h20 h2t
    have h1p := ENNReal.toReal_pos h10.ne' h1t.ne
    have h2p := ENNReal.toReal_pos h20.ne' h2t.ne
    dsimp only [d]
    rw [Pi.zero_apply, hMr_fn h1t h2t, sub_nonneg]
    exact strictConcaveOn_log_Ioi.concaveOn.2 h1p h2p (by norm_num) (by norm_num) (by norm_num)
  have hd_int_le : ∫ ω, d ω ∂P θ₁ ≤ 0 := by
    dsimp only [d]
    rw [integral_sub huM_int hhalf_int, integral_add (hu₁_int.const_mul _) (hu₂_int.const_mul _),
      integral_const_mul, integral_const_mul, ← hint_eq]
    linarith
  have hd_zero : d =ᵐ[P θ₁] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_int).mp
      (le_antisymm hd_int_le (integral_nonneg_of_ae hd_nonneg))
  filter_upwards [hd_zero, hE₁_pos_ae, hE_top, hE₂_pos_ae, hE₂_top] with ω hd h10 h1t h20 h2t
  have h1p := ENNReal.toReal_pos h10.ne' h1t.ne
  have h2p := ENNReal.toReal_pos h20.ne' h2t.ne
  have heq_log : 2⁻¹ * Real.log (E₁ ω).toReal + 2⁻¹ * Real.log (E₂ ω).toReal =
      Real.log (2⁻¹ * (E₁ ω).toReal + 2⁻¹ * (E₂ ω).toReal) := by
    have hd0 : d ω = 0 := hd
    dsimp only [d] at hd0
    rw [hMr_fn h1t h2t] at hd0; linarith
  have htoReal : (E₁ ω).toReal = (E₂ ω).toReal := by
    by_contra hne
    have hlt : 2⁻¹ * Real.log (E₁ ω).toReal + 2⁻¹ * Real.log (E₂ ω).toReal <
        Real.log (2⁻¹ * (E₁ ω).toReal + 2⁻¹ * (E₂ ω).toReal) :=
      strictConcaveOn_log_Ioi.2 h1p h2p hne (by norm_num) (by norm_num) (by norm_num)
    exact hlt.ne heq_log
  rw [← ENNReal.ofReal_toReal h1t.ne, ← ENNReal.ofReal_toReal h2t.ne, htoReal]

/-- Under a permutation-invariant model `{P_θ}_{θ ∈ Θ₀ ∪ {θ₁}}`, any finite-growth GRO
e-variable `Estar` for `Θ₀` against `θ₁` agrees `P θ₁`-a.s. with its permutation average
`permAverage Estar` (`main.tex:234`). -/
theorem ae_eq_permAverage_of_isGROEVariable {Θ : Type*} {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Θ → Measure (Fin n → α)} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ))
    (hP : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ))
    {Estar : (Fin n → α) → ℝ≥0∞} (hGRO : IsGROEVariable P Θ₀ θ₁ Estar)
    (hpos : ∫⁻ x, erealPosPart (extendLogUtility (Estar x)) ∂P θ₁ < ⊤) :
    Estar =ᵐ[P θ₁] permAverage Estar := by
  have : IsProbabilityMeasure (P θ₁) := hprob θ₁ (Or.inr rfl)
  obtain ⟨_, hEstar_meas⟩ := nonempty_and_measurable_of_isGROEVariable hGRO hpos
  have hneg := lintegral_negPart_extendLogUtility_lt_top_of_isGROEVariable hprob hGRO
  have hE_top := ae_lt_top_of_lintegral_posPart_lt_top hEstar_meas hpos
  have hperm_top : ∀ π : Equiv.Perm (Fin n), ∀ᵐ x ∂P θ₁, Estar (x ∘ π) < ⊤ := fun π ↦ by
    have hs : MeasurableSet {x : Fin n → α | ¬ Estar x < ⊤} :=
      (measurableSet_lt hEstar_meas measurable_const).compl
    have hnull : P θ₁ {x : Fin n → α | ¬ Estar x < ⊤} = 0 := ae_iff.mp hE_top
    have hmap : (P θ₁).map (fun x ↦ x ∘ π) = P θ₁ := hP θ₁ (Or.inr rfl) (DomMulAct.mk π)
    rw [ae_iff]
    change P θ₁ ((fun x ↦ x ∘ π) ⁻¹' {x | ¬ Estar x < ⊤}) = 0
    rw [← Measure.map_apply (measurable_comp_perm π) hs, hmap, hnull]
  have hG_top : ∀ᵐ x ∂P θ₁, permAverage Estar x < ⊤ := by
    filter_upwards [ae_all_iff.mpr hperm_top] with x hx
    rw [permAverage_def]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos n))
      (ENNReal.sum_lt_top.mpr fun π _ ↦ hx π)
  obtain ⟨hzero, hRatio⟩ := lintegral_eRatio_permAverage_le_one (hP θ₁ (Or.inr rfl)) hEstar_meas
  have hG_null : IsNullEVariable P Θ₀ (permAverage Estar) :=
    isNullEVariable_permAverage (fun θ hθ ↦ hP θ (Or.inl hθ)) (isGROEVariable_isNull hGRO)
  exact ae_eq_of_erealExpectation_extendLogUtility_ge_of_eRatio hEstar_meas
    (measurable_permAverage hEstar_meas) hE_top hG_top hzero hRatio hpos hneg
    (isGROEVariable_le hGRO _ hG_null)

/-- Under a permutation-invariant model `{P_θ}_{θ ∈ Θ₀ ∪ {θ₁}}`, any finite-growth GRO
e-variable `Estar` is essentially permutation-invariant under `P θ₁`: for every
`π : Equiv.Perm (Fin n)`, `(fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] Estar` (`main.tex:234`). -/
theorem ae_comp_perm_eq_of_isGROEVariable {Θ : Type*} {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Θ → Measure (Fin n → α)} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ))
    (hP : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ))
    {Estar : (Fin n → α) → ℝ≥0∞} (hGRO : IsGROEVariable P Θ₀ θ₁ Estar)
    (hpos : ∫⁻ x, erealPosPart (extendLogUtility (Estar x)) ∂P θ₁ < ⊤)
    (π : Equiv.Perm (Fin n)) :
    (fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] Estar := by
  have : IsProbabilityMeasure (P θ₁) := hprob θ₁ (Or.inr rfl)
  obtain ⟨_, hEstar_meas⟩ := nonempty_and_measurable_of_isGROEVariable hGRO hpos
  have hae := ae_eq_permAverage_of_isGROEVariable hprob hP hGRO hpos
  have hs : MeasurableSet {x : Fin n → α | Estar x ≠ permAverage Estar x} :=
    (measurableSet_eq_fun hEstar_meas (measurable_permAverage hEstar_meas)).compl
  have hnull : P θ₁ {x : Fin n → α | Estar x ≠ permAverage Estar x} = 0 := ae_iff.mp hae
  have hcomp_ae : (fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] fun x ↦ permAverage Estar (x ∘ π) := by
    have hmap : (P θ₁).map (fun x ↦ x ∘ π) = P θ₁ := hP θ₁ (Or.inr rfl) (DomMulAct.mk π)
    rw [Filter.EventuallyEq, ae_iff]
    change P θ₁ ((fun x ↦ x ∘ π) ⁻¹' {x | Estar x ≠ permAverage Estar x}) = 0
    rw [← Measure.map_apply (measurable_comp_perm π) hs, hmap, hnull]
  filter_upwards [hcomp_ae, hae] with x hx1 hx2
  rw [hx1, permAverage_comp_perm, ← hx2]

/-- Combined essential permutation invariance of a finite-growth GRO e-variable under a
permutation-invariant model (`main.tex:234`): `Estar` coincides `P θ₁`-a.s. with
`permAverage Estar` and satisfies `(fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] Estar` for all
permutations `π`. -/
theorem permInvariant_of_isGROEVariable {Θ : Type*} {n : ℕ} {α : Type*} [MeasurableSpace α]
    {P : Θ → Measure (Fin n → α)} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ))
    (hP : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ))
    {Estar : (Fin n → α) → ℝ≥0∞} (hGRO : IsGROEVariable P Θ₀ θ₁ Estar)
    (hpos : ∫⁻ x, erealPosPart (extendLogUtility (Estar x)) ∂P θ₁ < ⊤) :
    Estar =ᵐ[P θ₁] permAverage Estar ∧
      ∀ π : Equiv.Perm (Fin n), (fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] Estar :=
  ⟨ae_eq_permAverage_of_isGROEVariable hprob hP hGRO hpos,
    ae_comp_perm_eq_of_isGROEVariable hprob hP hGRO hpos⟩

/-- Essential permutation invariance of a GRO e-variable whenever some effective null measure `Q`
satisfies `klDiv (P θ₁) Q < ⊤` (`main.tex:137-140, 234`, `lem:log-utility-defined`). -/
theorem permInvariant_of_isGROEVariable_of_klDiv_lt_top {Θ : Type*} {n : ℕ} {α : Type*}
    [MeasurableSpace α] {P : Θ → Measure (Fin n → α)} {Θ₀ : Set Θ} {θ₁ : Θ}
    {Q : Measure (Fin n → α)} (hQ : Q ∈ effectiveNull P Θ₀)
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (P θ))
    (hP : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (P θ))
    (hKL : klDiv (P θ₁) Q < ⊤) {Estar : (Fin n → α) → ℝ≥0∞}
    (hGRO : IsGROEVariable P Θ₀ θ₁ Estar) :
    Estar =ᵐ[P θ₁] permAverage Estar ∧
      ∀ π : Equiv.Perm (Fin n), (fun x ↦ Estar (x ∘ π)) =ᵐ[P θ₁] Estar := by
  have : IsProbabilityMeasure (P θ₁) := hprob θ₁ (Or.inr rfl)
  have hpos := lintegral_erealPosPart_extendLogUtility_lt_top_of_effectiveNull hQ
    (fun θ₀ hθ₀ ↦ hprob θ₀ (Or.inl hθ₀)) hKL (isGROEVariable_isNull hGRO)
  exact permInvariant_of_isGROEVariable hprob hP hGRO hpos

/-- Essential permutation invariance of a finite-growth GRO e-variable for an i.i.d. product
model `{μ_θ^{\otimes n}}_{θ ∈ Θ₀ ∪ {θ₁}}` (`main.tex:234`). -/
theorem permInvariant_of_isGROEVariable_pi {Θ : Type*} {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Θ → Measure α} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hprob : ∀ θ ∈ Θ₀ ∪ {θ₁}, IsProbabilityMeasure (μ θ))
    {Estar : (Fin n → α) → ℝ≥0∞}
    (hGRO : IsGROEVariable (fun θ ↦ Measure.pi fun _ : Fin n ↦ μ θ) Θ₀ θ₁ Estar)
    (hpos : ∫⁻ x, erealPosPart (extendLogUtility (Estar x))
      ∂(Measure.pi fun _ : Fin n ↦ μ θ₁) < ⊤) :
    Estar =ᵐ[Measure.pi fun _ : Fin n ↦ μ θ₁] permAverage Estar ∧
      ∀ π : Equiv.Perm (Fin n),
        (fun x ↦ Estar (x ∘ π)) =ᵐ[Measure.pi fun _ : Fin n ↦ μ θ₁] Estar := by
  refine permInvariant_of_isGROEVariable (P := fun θ ↦ Measure.pi fun _ : Fin n ↦ μ θ)
    (fun θ hθ ↦ ?_) (fun θ hθ ↦ ?_) hGRO hpos
  · have : IsProbabilityMeasure (μ θ) := hprob θ hθ
    infer_instance
  · have : IsProbabilityMeasure (μ θ) := hprob θ hθ
    exact isGroupInvariantLaw_domMulAct_pi (μ θ)

end GROPermutationInvariance

end Papers.arxiv_2512_16759
