module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultinomialSequential
public import Papers.arxiv_2506_14062.Model
public import Papers.arxiv_2506_14062.IntraLevel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Bulk Sampling, Sequential Binomial Decomposition, and Fixed-Width Bit Bounds

This module formalizes the exact bulk sampling pipeline of the Exact BUcket Sampling (EBUS)
algorithm of Hafner and Meligrana (`arXiv:2506.14062v2`) in Lean with standard Lean axioms.

Given a finite-precision weight configuration `weights : ι → Option (NormalizedWeight fmt)` with
at least one positive-weight item (`0 < activeCount weights`), we construct the exact target
probability simplices `scalarWeightSimplex` on `ι` and `levelWeightSimplex` on `Fin fmt.N`,
prove that grouping items by exponent level via `itemLevelMap` pushes `scalarWeightSimplex`
forward to `levelWeightSimplex`, and connect the fiber conditional simplices directly to the
exact intra-level rejection sampler `intraLevelItemPMF`. We then establish the two-stage bulk
decomposition (`bulk_decomposition_sequence` and `bulk_decomposition_counts`), the sequential
binomial realization of the level-count multinomial law (`sequential_binomial_multinomial` and
`seqCondProb_levelWeightSimplex_eq`), and the `< 2b + N` fixed-width integer representation bound
for all scaled level weights and suffix sums (`scaledSuffixWeight_lt_two_pow` and
`ieee64_scaledSuffixWeight_lt`).

## Main declarations

- `totalRawWeight_pos_of_activeCount_pos`, `scalarWeightSimplex`,
  `coe_scalarWeightSimplex_weights_apply`, `levelWeightSimplex`,
  `coe_levelWeightSimplex_weights_apply`, `itemLevelMap`, `itemLevelMap_def`,
  `scalarWeightSimplex_map_itemLevelMap`.
- `categoricalMeasure_scalarWeightSimplex_eq_toMeasure`,
  `weights_map_itemLevelMap_ne_zero_iff`, `levelActiveItemToFiber`,
  `fiberEquivLevelActiveItemsOfNeZero`, `fiberEquivLevelActiveItemsOfAllSome`,
  `map_intraLevelPMF_toFiber_eq_categoricalMeasure_fiberCondSimplex`,
  `categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF`,
  `categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF_equivFin`.
- `map_categoricalGroupCounts_pi_scalarWeightSimplex`, `bulk_decomposition_sequence`,
  `bulk_decomposition_counts`, `cond_bulk_decomposition_counts`,
  `bulk_decomposition_intraLevel_law`.
- `sequential_binomial_multinomial`, `seqBinomialPrefixMeasure_eq_multinomialMeasure`,
  `sequential_binomial_prefix_snoc`, `seqCondProb_levelWeightSimplex_eq`.
- `scaledLevelWeight`, `scaledLevelWeight_def`, `scaledSuffixWeight`,
  `scaledSuffixWeight_def`, `levelExactWeight_eq_scaledLevelWeight_mul_two_zpow`,
  `seqCondProb_levelWeightSimplex_eq_scaled_div`, `scaledSuffixWeight_lt_two_pow`,
  `ieee64FloatFormat_two_mul_b_add_N`, `ieee64_scaledSuffixWeight_lt`.
- `exists_bulkSampling_nontrivial_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Appendix C (`cor:bulk-sampling`): target distribution simplex representations
    `scalarWeightSimplex`, `levelWeightSimplex`, level grouping `itemLevelMap`, and intra-level
    conditional law bridge `categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF`.
  - Appendix C (`lem:bulk-decomposition`): `bulk_decomposition_sequence`,
    `bulk_decomposition_counts`, `cond_bulk_decomposition_counts`,
    `bulk_decomposition_intraLevel_law`.
  - Appendix C (`lem:sequential-binomial-multinomial`): `sequential_binomial_multinomial`,
    `seqBinomialPrefixMeasure_eq_multinomialMeasure`, `sequential_binomial_prefix_snoc`, and
    conditional binomial success probability `seqCondProb_levelWeightSimplex_eq`.
  - Appendix C (fixed-width `< 2b + N` integer bit bound): `scaledLevelWeight`,
    `scaledSuffixWeight`, `levelExactWeight_eq_scaledLevelWeight_mul_two_zpow`,
    `seqCondProb_levelWeightSimplex_eq_scaled_div`, `scaledSuffixWeight_lt_two_pow`, and
    IEEE-64 bound `ieee64_scaledSuffixWeight_lt` (`2226 < 2240 = 35 * 64`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Level-Grouping Map and Active-Item Fiber Equivalences -/

section ItemLevelMap

variable {fmt : FloatFormat} {ι : Type*}

/-- Level-grouping map sending each active item `some w` to its normalized level `w.level` and
each inactive slot `none` to level `⟨0, fmt.hN⟩`. -/
def itemLevelMap (fmt : FloatFormat) (weights : ι → Option (NormalizedWeight fmt)) (j : ι) :
    Fin fmt.N :=
  match weights j with
  | some w => w.level
  | none => ⟨0, fmt.hN⟩

/-- Unfolding formula for `itemLevelMap`. -/
lemma itemLevelMap_def (fmt : FloatFormat) (weights : ι → Option (NormalizedWeight fmt))
    (j : ι) :
    itemLevelMap fmt weights j =
      match weights j with
      | some w => w.level
      | none => ⟨0, fmt.hN⟩ := rfl

/-- Evaluation of `itemLevelMap` on an active item `weights j = some w`. -/
lemma itemLevelMap_of_eq_some (fmt : FloatFormat)
    {weights : ι → Option (NormalizedWeight fmt)} {j : ι} {w : NormalizedWeight fmt}
    (hw : weights j = some w) :
    itemLevelMap fmt weights j = w.level := by
  simp [itemLevelMap, hw]

/-- Evaluation of `itemLevelMap` on an inactive slot `weights j = none`. -/
lemma itemLevelMap_of_eq_none (fmt : FloatFormat)
    {weights : ι → Option (NormalizedWeight fmt)} {j : ι} (hw : weights j = none) :
    itemLevelMap fmt weights j = ⟨0, fmt.hN⟩ := by
  simp [itemLevelMap, hw]

end ItemLevelMap

/-! ### Simplex Representations of the EBUS Target Distribution -/

section SimplexRepresentations

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Every member of `levelActiveItems weights (fmt.levelExp i)` maps to `i` under
`itemLevelMap fmt weights`. -/
lemma itemLevelMap_eq_of_mem_levelActiveItems
    (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) {j : ι}
    (hj : j ∈ levelActiveItems weights (fmt.levelExp i)) :
    itemLevelMap fmt weights j = i := by
  obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights (fmt.levelExp i) j).mp hj
  rw [itemLevelMap_of_eq_some fmt hw]
  exact fmt.levelExp_injective ((NormalizedWeight.exp_def w).symm.trans hexp)

/-- If `itemLevelMap fmt weights j = i` and `j ∉ levelActiveItems weights (fmt.levelExp i)`,
then slot `j` is inactive (`weights j = none`). -/
lemma weights_eq_none_of_itemLevelMap_eq_of_notMem
    (weights : ι → Option (NormalizedWeight fmt)) {i : Fin fmt.N} {j : ι}
    (hfib : itemLevelMap fmt weights j = i)
    (hj : j ∉ levelActiveItems weights (fmt.levelExp i)) :
    weights j = none := by
  cases hw : weights j with
  | none => rfl
  | some w =>
    exfalso
    apply hj
    rw [mem_levelActiveItems_iff]
    refine ⟨w, hw, ?_⟩
    rw [NormalizedWeight.exp_def, ← hfib, itemLevelMap_of_eq_some fmt hw]

/-- Canonical embedding of active items at level `fmt.levelExp i` into the `itemLevelMap` fiber
over `i`. -/
def levelActiveItemToFiber (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) :
    {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)} ↪
      {j : ι // itemLevelMap fmt weights j = i} where
  toFun x := ⟨x.1, itemLevelMap_eq_of_mem_levelActiveItems weights i x.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

@[simp]
lemma coe_levelActiveItemToFiber
    (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N)
    (x : {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    (levelActiveItemToFiber weights i x : ι) = x.1 := rfl

/-- For every nonzero level index `i ≠ ⟨0, fmt.hN⟩`, the `itemLevelMap` fiber over `i` is
canonically equivalent to `{j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}`. -/
def fiberEquivLevelActiveItemsOfNeZero
    (weights : ι → Option (NormalizedWeight fmt)) {i : Fin fmt.N} (hi0 : i ≠ ⟨0, fmt.hN⟩) :
    {j : ι // itemLevelMap fmt weights j = i} ≃
      {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)} where
  toFun x := ⟨x.1, by
    by_contra hnot
    have hw_none := weights_eq_none_of_itemLevelMap_eq_of_notMem weights x.2 hnot
    exact hi0 (x.2.symm.trans (itemLevelMap_of_eq_none fmt hw_none))⟩
  invFun y := levelActiveItemToFiber weights i y
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- When all slots are active (`∀ j, (weights j).isSome`), the `itemLevelMap` fiber over any
level `i` is canonically equivalent to `{j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}`.
-/
def fiberEquivLevelActiveItemsOfAllSome
    (weights : ι → Option (NormalizedWeight fmt)) (hall : ∀ j : ι, (weights j).isSome)
    (i : Fin fmt.N) :
    {j : ι // itemLevelMap fmt weights j = i} ≃
      {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)} where
  toFun x := ⟨x.1, by
    by_contra hnot
    have hw_none := weights_eq_none_of_itemLevelMap_eq_of_notMem weights x.2 hnot
    have hsome := hall x.1
    rw [hw_none] at hsome
    simp at hsome⟩
  invFun y := levelActiveItemToFiber weights i y
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Whenever at least one item has a positive weight (`0 < activeCount weights`), the total
unshifted exact weight `totalRawWeight weights` is strictly positive. -/
theorem totalRawWeight_pos_of_activeCount_pos
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) :
    0 < totalRawWeight weights := by
  rw [totalRawWeight_eq_sum_items weights]
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hne
  rw [Finset.mem_filter] at hj₀
  cases hw : weights j₀ with
  | none => simp [hw] at hj₀
  | some w₀ =>
    have hitem : 0 < itemRealWeight (weights j₀) := by
      rw [hw, itemRealWeight_some]
      exact w₀.realVal_pos
    exact lt_of_lt_of_le hitem
      (Finset.single_le_sum (fun j _ ↦ itemRealWeight_nonneg (weights j)) (Finset.mem_univ j₀))

/-- Total unshifted exact weight is nonzero whenever `0 < activeCount weights`. -/
lemma totalRawWeight_ne_zero_of_activeCount_pos
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) :
    totalRawWeight weights ≠ 0 :=
  (totalRawWeight_pos_of_activeCount_pos weights hne).ne'

/-- Exact target probability simplex on items `ι`, assigning normalized weight
`itemRealWeight (weights j) / totalRawWeight weights` to each `j : ι`. -/
noncomputable def scalarWeightSimplex (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) : Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun j : ι ↦
    NNReal.mk (itemRealWeight (weights j) / totalRawWeight weights)
      (div_nonneg (itemRealWeight_nonneg (weights j)) (totalRawWeight_nonneg weights))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    rw [← Finset.sum_div, ← totalRawWeight_eq_sum_items weights]
    exact div_self (totalRawWeight_ne_zero_of_activeCount_pos weights hne)

/-- Real-valued weight assigned to item `j : ι` by `scalarWeightSimplex`. -/
@[simp, grind =]
theorem coe_scalarWeightSimplex_weights_apply
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (j : ι) :
    ((scalarWeightSimplex weights hne).weights j : ℝ) =
      itemRealWeight (weights j) / totalRawWeight weights := by
  simp [scalarWeightSimplex]

/-- Exact target probability simplex on exponent levels `Fin fmt.N`, assigning normalized weight
`levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights` to each level `i`. -/
noncomputable def levelWeightSimplex (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) : Convexity.StdSimplex ℝ≥0 (Fin fmt.N) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin fmt.N ↦
    NNReal.mk (levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights)
      (div_nonneg (levelExactWeight_nonneg weights (fmt.levelExp i))
        (totalRawWeight_nonneg weights))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    rw [← Finset.sum_div, ← totalRawWeight_def weights]
    exact div_self (totalRawWeight_ne_zero_of_activeCount_pos weights hne)

/-- Real-valued weight assigned to level `i : Fin fmt.N` by `levelWeightSimplex`. -/
@[simp, grind =]
theorem coe_levelWeightSimplex_weights_apply
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (i : Fin fmt.N) :
    ((levelWeightSimplex weights hne).weights i : ℝ) =
      levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights := by
  simp [levelWeightSimplex]

/-- Grouping `scalarWeightSimplex weights hne` by `itemLevelMap fmt weights` yields
`levelWeightSimplex weights hne`. -/
@[simp]
theorem scalarWeightSimplex_map_itemLevelMap
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) :
    (scalarWeightSimplex weights hne).map (itemLevelMap fmt weights) =
      levelWeightSimplex weights hne := by
  ext i
  rw [StdSimplex.weights_map_apply, NNReal.coe_sum, coe_levelWeightSimplex_weights_apply]
  simp_rw [coe_scalarWeightSimplex_weights_apply]
  rw [← Finset.sum_div]
  congr 1
  rw [← sum_levelActiveItems_realVal_eq_levelExactWeight weights (fmt.levelExp i)]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hx hj ↦ ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j, itemLevelMap_eq_of_mem_levelActiveItems weights i hj⟩
  · have hfib : itemLevelMap fmt weights j = i := (Finset.mem_filter.mp hx).2
    have hw_none : weights j = none :=
      weights_eq_none_of_itemLevelMap_eq_of_notMem weights hfib hj
    rw [hw_none, itemRealWeight_none]

/-- Any probability mass function `μ : PMF ι` whose `.toReal` probabilities agree with the exact
normalized item weights induces `categoricalMeasure (scalarWeightSimplex weights hne)`. -/
theorem categoricalMeasure_scalarWeightSimplex_eq_toMeasure
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (μ : PMF ι)
    (hμ : ∀ j : ι, (μ j).toReal = itemRealWeight (weights j) / totalRawWeight weights) :
    categoricalMeasure (scalarWeightSimplex weights hne) = μ.toMeasure := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [categoricalMeasure_singleton, μ.toMeasure_apply_singleton j (measurableSet_singleton j)]
  refine (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top (μ.apply_ne_top j)).mp ?_
  rw [ENNReal.coe_toReal, coe_scalarWeightSimplex_weights_apply, hμ j]

/-- A level `i : Fin fmt.N` has nonzero mapped simplex weight if and only if its exact
significand sum `levelSigSum weights (fmt.levelExp i)` is strictly positive. -/
theorem weights_map_itemLevelMap_ne_zero_iff
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (i : Fin fmt.N) :
    ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0 ↔
      0 < levelSigSum weights (fmt.levelExp i) := by
  rw [scalarWeightSimplex_map_itemLevelMap, ← NNReal.coe_ne_zero,
    coe_levelWeightSimplex_weights_apply, levelExactWeight_def]
  have htot : totalRawWeight weights ≠ 0 := totalRawWeight_ne_zero_of_activeCount_pos weights hne
  have hpow : (2 : ℝ) ^ fmt.levelExp i ≠ 0 := by positivity
  simp [htot, hpow, Nat.pos_iff_ne_zero]

/-- Pushing forward the intra-level rejection distribution `intraLevelPMF` along
`levelActiveItemToFiber weights i ∘ ord` recovers `categoricalMeasure` of the fiber conditional
simplex `(scalarWeightSimplex weights hne).fiberCondSimplex (itemLevelMap fmt weights) i hi`. -/
theorem map_intraLevelPMF_toFiber_eq_categoricalMeasure_fiberCondSimplex
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (i : Fin fmt.N)
    (hi : ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0)
    {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (hn : 1 ≤ n) :
    (intraLevelPMF fmt.b n hn (levelSlotSig weights (fmt.levelExp i) ord)
        (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
          (levelSlotSig weights (fmt.levelExp i) ord)
          (levelSlotSig_normalized weights (fmt.levelExp i) ord))).toMeasure.map
        (fun k ↦ levelActiveItemToFiber weights i (ord k)) =
      categoricalMeasure ((scalarWeightSimplex weights hne).fiberCondSimplex
        (itemLevelMap fmt weights) i hi) := by
  classical
  let pmf := intraLevelPMF fmt.b n hn (levelSlotSig weights (fmt.levelExp i) ord)
    (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
      (levelSlotSig weights (fmt.levelExp i) ord)
      (levelSlotSig_normalized weights (fmt.levelExp i) ord))
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton x),
    PMF.toMeasure_apply_fintype, categoricalMeasure_singleton]
  by_cases hx : x.1 ∈ levelActiveItems weights (fmt.levelExp i)
  · let k₀ : Fin n := ord.symm ⟨x.1, hx⟩
    have hk₀_val : (ord k₀).1 = x.1 := Subtype.ext_iff.mp (ord.apply_symm_apply ⟨x.1, hx⟩)
    have hk₀_eq : levelActiveItemToFiber weights i (ord k₀) = x := Subtype.ext hk₀_val
    have hk₀_mem : k₀ ∈ (fun k ↦ levelActiveItemToFiber weights i (ord k)) ⁻¹' ({x} : Set _) :=
      hk₀_eq
    rw [Finset.sum_eq_single (a := k₀)]
    · rw [Set.indicator_of_mem hk₀_mem]
      rw [intraLevelPMF_apply_eq fmt.b n hn (levelSlotSig weights (fmt.levelExp i) ord)
        (fun k ↦ (levelSlotSig_normalized weights (fmt.levelExp i) ord k).2.le)]
      have hnum : levelSlotSig weights (fmt.levelExp i) ord k₀ =
          itemLevelSig (weights x.1) (fmt.levelExp i) := by
        obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights (fmt.levelExp i) x.1).mp hx
        have hk₀_val : (ord k₀).1 = x.1 :=
          congrArg Subtype.val (ord.apply_symm_apply ⟨x.1, hx⟩)
        have hw' : weights (ord k₀).1 = some w := hk₀_val ▸ hw
        rw [levelSlotSig_eq_of_eq_some weights (fmt.levelExp i) ord k₀ hw', hw,
          itemLevelSig_some, ite_eq_left hexp]
      have hden : ∑ k : Fin n, (levelSlotSig weights (fmt.levelExp i) ord k : ℝ≥0∞) =
          (levelSigSum weights (fmt.levelExp i) : ℝ≥0∞) := by
        rw [← Nat.cast_sum, sum_levelSlotSig_eq_levelSigSum weights (fmt.levelExp i) ord]
      rw [hnum, hden]
      have hsig_pos : 0 < levelSigSum weights (fmt.levelExp i) :=
        (weights_map_itemLevelMap_ne_zero_iff weights hne i).mp hi
      have hden_ne : (levelSigSum weights (fmt.levelExp i) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr hsig_pos.ne'
      refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hden_ne)
        ENNReal.coe_ne_top).mp ?_
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.coe_toReal, StdSimplex.coe_weights_fiberCondSimplex_apply,
        coe_scalarWeightSimplex_weights_apply]
      have hmap_i :
          (((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i : ℝ) =
            levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights := by
        rw [scalarWeightSimplex_map_itemLevelMap, coe_levelWeightSimplex_weights_apply]
      rw [hmap_i, div_div_div_cancel_right₀ (totalRawWeight_ne_zero_of_activeCount_pos weights hne)]
      obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights (fmt.levelExp i) x.1).mp hx
      have hpow_ne : (2 : ℝ) ^ fmt.levelExp i ≠ 0 := by positivity
      rw [hw, itemLevelSig_some, ite_eq_left hexp, itemRealWeight_some,
        NormalizedWeight.realVal_def, hexp, levelExactWeight_def,
        mul_div_mul_right _ _ hpow_ne]
    · intro k _ hk
      have hne_x : k ∉ (fun k ↦ levelActiveItemToFiber weights i (ord k)) ⁻¹' ({x} : Set _) := by
        rw [Set.mem_preimage, Set.mem_singleton_iff]
        intro heq
        apply hk
        apply ord.injective
        apply Subtype.ext
        exact (congrArg Subtype.val heq).trans
          (congrArg Subtype.val (ord.apply_symm_apply ⟨x.1, hx⟩)).symm
      rw [Set.indicator_of_notMem hne_x]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  · have hsum0 : ∑ k : Fin n,
        ((fun k ↦ levelActiveItemToFiber weights i (ord k)) ⁻¹' ({x} : Set _)).indicator
          pmf k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : k ∉ (fun k ↦ levelActiveItemToFiber weights i (ord k)) ⁻¹' ({x} : Set _) := by
        rw [Set.mem_preimage, Set.mem_singleton_iff]
        intro heq
        exact hx ((congrArg Subtype.val heq) ▸ (ord k).2)
      rw [Set.indicator_of_notMem hnot]
    rw [hsum0]
    have hw_none : weights x.1 = none :=
      weights_eq_none_of_itemLevelMap_eq_of_notMem weights x.2 hx
    have hw_zero : (scalarWeightSimplex weights hne).weights x.1 = 0 := by
      refine NNReal.coe_injective ?_
      rw [coe_scalarWeightSimplex_weights_apply, hw_none, itemRealWeight_none, zero_div,
        NNReal.coe_zero]
    simp [StdSimplex.weights_fiberCondSimplex_apply, hw_zero]

/-- Pushing forward `categoricalMeasure` of the fiber conditional simplex
`(scalarWeightSimplex weights hne).fiberCondSimplex (itemLevelMap fmt weights) i hi` along
`Subtype.val` recovers `(intraLevelItemPMF weights (fmt.levelExp i) ord hn).toMeasure`. -/
theorem categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (i : Fin fmt.N)
    (hi : ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0)
    {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (hn : 1 ≤ n) :
    (categoricalMeasure ((scalarWeightSimplex weights hne).fiberCondSimplex
        (itemLevelMap fmt weights) i hi)).map Subtype.val =
      (intraLevelItemPMF weights (fmt.levelExp i) ord hn).toMeasure := by
  classical
  rw [← map_intraLevelPMF_toFiber_eq_categoricalMeasure_fiberCondSimplex weights hne i hi ord hn,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton j),
    PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j),
    PMF.toMeasure_apply_fintype (α := Fin n), intraLevelItemPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, coe_levelActiveItemToFiber, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff, eq_comm]

/-- Specialization of `categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF` using the
canonical `Finset.equivFin` slot ordering on `levelActiveItems weights (fmt.levelExp i)`. -/
theorem categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF_equivFin
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (i : Fin fmt.N)
    (hi : ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0) :
    (categoricalMeasure ((scalarWeightSimplex weights hne).fiberCondSimplex
        (itemLevelMap fmt weights) i hi)).map Subtype.val =
      (intraLevelItemPMF weights (fmt.levelExp i)
        (levelActiveItems weights (fmt.levelExp i)).equivFin.symm
        (Finset.card_pos.mpr ((levelActiveItems_nonempty_iff_levelSigSum_pos weights
          (fmt.levelExp i)).mpr
            ((weights_map_itemLevelMap_ne_zero_iff weights hne i).mp hi)))).toMeasure :=
  categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF weights hne i hi _ _

end SimplexRepresentations

/-! ### Bulk Decomposition of Independent EBUS Samples -/

section BulkDecomposition

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under `m` independent draws from `categoricalMeasure (scalarWeightSimplex weights hne)`, the
level-count vector `categoricalGroupCounts (itemLevelMap fmt weights)` has law
`multinomialMeasure m (levelWeightSimplex weights hne)`. -/
theorem map_categoricalGroupCounts_pi_scalarWeightSimplex
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne)).map
        (categoricalGroupCounts (itemLevelMap fmt weights)) =
      multinomialMeasure m (levelWeightSimplex weights hne) := by
  rw [ProbabilityTheory.map_categoricalGroupCounts_pi_categoricalMeasure,
    scalarWeightSimplex_map_itemLevelMap]

/-- **Bulk decomposition (sequence level)**: under `m` independent draws from
`categoricalMeasure (scalarWeightSimplex weights hne)`,
1. the level-count vector `categoricalGroupCounts (itemLevelMap fmt weights)` has law
   `multinomialMeasure m (levelWeightSimplex weights hne)`;
2. conditioned on any reachable level-count vector `C`
   (`multinomialMeasure m (levelWeightSimplex weights hne) {C} ≠ 0`), the ordered within-level
   draws `fiberOrderSample (scalarWeightSimplex weights hne) (itemLevelMap fmt weights) C i.1 i.2`
   across active levels are mutually independent and each has law
   `Measure.pi (fun _ : Fin (C i.1) ↦ categoricalMeasure`
   `((scalarWeightSimplex weights hne).fiberCondSimplex (itemLevelMap fmt weights) i.1 i.2))`;
3. their joint conditional distribution equals the product of those per-level product laws. -/
theorem bulk_decomposition_sequence
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne)).map
        (categoricalGroupCounts (itemLevelMap fmt weights)) =
      multinomialMeasure m (levelWeightSimplex weights hne) ∧
    (∀ C : Fin fmt.N → ℕ, multinomialMeasure m (levelWeightSimplex weights hne) {C} ≠ 0 →
      iIndepFun
          (fun (i : {i : Fin fmt.N //
              ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0})
            (ω : Fin m → ι) ↦
            fiberOrderSample (scalarWeightSimplex weights hne)
              (itemLevelMap fmt weights) C i.1 i.2 ω)
          ((Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne))[|
            {ω | categoricalGroupCounts (itemLevelMap fmt weights) ω = C}]) ∧
        ∀ i : {i : Fin fmt.N //
            ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0},
          HasLaw
            (fiberOrderSample (scalarWeightSimplex weights hne)
              (itemLevelMap fmt weights) C i.1 i.2)
            (Measure.pi fun _ : Fin (C i.1) ↦
              categoricalMeasure ((scalarWeightSimplex weights hne).fiberCondSimplex
                (itemLevelMap fmt weights) i.1 i.2))
            ((Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne))[|
              {ω | categoricalGroupCounts (itemLevelMap fmt weights) ω = C}])) ∧
    (∀ C : Fin fmt.N → ℕ, multinomialMeasure m (levelWeightSimplex weights hne) {C} ≠ 0 →
      ((Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne))[|
          {ω | categoricalGroupCounts (itemLevelMap fmt weights) ω = C}]).map
          (fun ω (i : {i : Fin fmt.N //
              ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0}) ↦
            fiberOrderSample (scalarWeightSimplex weights hne)
              (itemLevelMap fmt weights) C i.1 i.2 ω) =
        Measure.pi fun i : {i : Fin fmt.N //
            ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0} ↦
          Measure.pi fun _ : Fin (C i.1) ↦
            categoricalMeasure ((scalarWeightSimplex weights hne).fiberCondSimplex
              (itemLevelMap fmt weights) i.1 i.2)) := by
  let p := scalarWeightSimplex weights hne
  let g := itemLevelMap fmt weights
  have hmap : p.map g = levelWeightSimplex weights hne :=
    scalarWeightSimplex_map_itemLevelMap weights hne
  refine ⟨map_categoricalGroupCounts_pi_scalarWeightSimplex weights hne m,
    fun C hc ↦ ?_, fun C hc ↦ ?_⟩
  · have hc' : multinomialMeasure m (p.map g) {C} ≠ 0 := by rwa [hmap]
    exact ProbabilityTheory.iIndepFun_fiberOrderSample_cond_pi_categoricalMeasure m p g hc'
  · have hc' : multinomialMeasure m (p.map g) {C} ≠ 0 := by rwa [hmap]
    exact ProbabilityTheory.cond_pi_categoricalMeasure_map_fiberOrderSample m p g hc'

/-- **Bulk decomposition (count-histogram level)**: the item-count histogram
`categoricalItemCounts` of `m` independent draws from
`categoricalMeasure (scalarWeightSimplex weights hne)` equals drawing a level-count vector
`C ~ multinomialMeasure m (levelWeightSimplex weights hne)` and independently drawing per-level
count vectors
`groupedFiberMeasure (scalarWeightSimplex weights hne) (itemLevelMap fmt weights) i (C i)`. -/
theorem bulk_decomposition_counts
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne)).map
        categoricalItemCounts =
      (multinomialMeasure m (levelWeightSimplex weights hne)).bind fun C ↦
        (Measure.pi fun i : Fin fmt.N ↦
            groupedFiberMeasure (scalarWeightSimplex weights hne)
              (itemLevelMap fmt weights) i (C i)).map
          (fun K j ↦ K (itemLevelMap fmt weights j) ⟨j, rfl⟩) := by
  have h := (ProbabilityTheory.iid_categorical_eq_grouped_multinomial m
    (scalarWeightSimplex weights hne) (itemLevelMap fmt weights)).2.2
  rwa [scalarWeightSimplex_map_itemLevelMap] at h

/-- Conditioned on a reachable level-count vector `C`, the item-count histogram
`categoricalItemCounts` of `m` independent draws equals the reassembled product of independent
per-level multinomial count distributions `groupedFiberMeasure`. -/
theorem cond_bulk_decomposition_counts
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ)
    {C : Fin fmt.N → ℕ}
    (hc : multinomialMeasure m (levelWeightSimplex weights hne) {C} ≠ 0) :
    ((Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne))[|
        {ω | categoricalGroupCounts (itemLevelMap fmt weights) ω = C}]).map
        categoricalItemCounts =
      (Measure.pi fun i : Fin fmt.N ↦
          groupedFiberMeasure (scalarWeightSimplex weights hne)
            (itemLevelMap fmt weights) i (C i)).map
        (fun K j ↦ K (itemLevelMap fmt weights j) ⟨j, rfl⟩) := by
  have hc' : multinomialMeasure m
      ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)) {C} ≠ 0 := by
    rwa [scalarWeightSimplex_map_itemLevelMap]
  exact ProbabilityTheory.cond_pi_categoricalMeasure_map_categoricalItemCounts m
    (scalarWeightSimplex weights hne) (itemLevelMap fmt weights) hc'

/-- Conditioned on a reachable level-count vector `C`, for every active level `i`, the `C i.1`
within-level item draws obtained by projecting `fiberOrderSample` to `ι` follow the i.i.d.
product law of the intra-level rejection sampler `intraLevelItemPMF`. -/
theorem bulk_decomposition_intraLevel_law
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ)
    {C : Fin fmt.N → ℕ}
    (hc : multinomialMeasure m (levelWeightSimplex weights hne) {C} ≠ 0)
    (i : {i : Fin fmt.N //
      ((scalarWeightSimplex weights hne).map (itemLevelMap fmt weights)).weights i ≠ 0})
    {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i.1)})
    (hn : 1 ≤ n) :
    ((Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex weights hne))[|
        {ω | categoricalGroupCounts (itemLevelMap fmt weights) ω = C}]).map
        (fun ω (r : Fin (C i.1)) ↦
          (fiberOrderSample (scalarWeightSimplex weights hne)
            (itemLevelMap fmt weights) C i.1 i.2 ω r).1) =
      Measure.pi fun _ : Fin (C i.1) ↦
        (intraLevelItemPMF weights (fmt.levelExp i.1) ord hn).toMeasure := by
  have hlaw := ((bulk_decomposition_sequence weights hne m).2.1 C hc).2 i
  have hcomp :
      (fun (ω : Fin m → ι) (r : Fin (C i.1)) ↦
          (fiberOrderSample (scalarWeightSimplex weights hne)
            (itemLevelMap fmt weights) C i.1 i.2 ω r).1) =
        (fun f (r : Fin (C i.1)) ↦ (f r).1) ∘
          fiberOrderSample (scalarWeightSimplex weights hne)
            (itemLevelMap fmt weights) C i.1 i.2 := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hlaw.map_eq,
    Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)]
  congr 1
  funext _
  exact categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF weights hne i.1 i.2 ord hn

end BulkDecomposition

/-! ### Sequential Binomial Construction of the Level-Count Multinomial Law -/

section SequentialBinomial

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- **Sequential binomial realization**: for any sample size `m : ℕ`, the sequential binomial
measure `seqBinomialMeasure fmt.N m (levelWeightSimplex weights hne)` coincides with
`multinomialMeasure m (levelWeightSimplex weights hne)`. -/
theorem sequential_binomial_multinomial
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ) :
    seqBinomialMeasure fmt.N m (levelWeightSimplex weights hne) =
      multinomialMeasure m (levelWeightSimplex weights hne) :=
  ProbabilityTheory.seqBinomialMeasure_eq_multinomialMeasure fmt.hN m
    (levelWeightSimplex weights hne)

/-- Prefix-completion identity for `seqBinomialMeasure` on `levelWeightSimplex weights hne` when
`fmt.N = n + 1`: the full level-count vector is obtained by sampling the first `n` coordinates
via `seqBinomialPrefixMeasure` and setting the final coordinate to `m - ∑ j, c j`. -/
theorem sequential_binomial_prefix_snoc
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ)
    {n : ℕ} (hN : fmt.N = n + 1) :
    seqBinomialMeasure (n + 1) m ((levelWeightSimplex weights hne).map (finCongr hN)) =
      (seqBinomialPrefixMeasure m ((levelWeightSimplex weights hne).map (finCongr hN))
        n (Nat.le_succ n)).map
        fun c ↦ Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin n, c j) :=
  ProbabilityTheory.seqBinomialMeasure_succ_eq_prefix_map_snoc n m
    ((levelWeightSimplex weights hne).map (finCongr hN))

private lemma seqBinomialPrefixMeasure_eq_seqBinomialMeasure_succ
    (n m : ℕ) (p : StdSimplex ℝ≥0 (Fin (n + 1))) :
    seqBinomialPrefixMeasure m p (n + 1) le_rfl = seqBinomialMeasure (n + 1) m p := by
  let lastIdx : Fin (n + 1) := Fin.last n
  rw [ProbabilityTheory.seqBinomialMeasure_succ_eq_prefix_map_snoc n m p,
    ProbabilityTheory.seqBinomialPrefixMeasure_succ_eq_bind]
  change (seqBinomialPrefixMeasure m p n (Nat.le_succ n)).bind (fun c ↦
      (ProbabilityTheory.binomial (m - ∑ j : Fin n, c j) (p.seqCondProb lastIdx)).bind
        fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x)) = _
  have hlast_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j < lastIdx),
      (p.weights j : ℝ) = ∑ j : Fin n, (p.weights j.castSucc : ℝ) := by
    have hsplit : Finset.univ.filter (fun j : Fin (n + 1) ↦ j < lastIdx) =
        Finset.univ.image (Fin.castSucc (n := n)) := by
      ext j
      induction j using Fin.lastCases with
      | last => simp [lastIdx]
      | cast k => simp [lastIdx, Fin.castSucc_lt_last]
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  have htot : (p.weights lastIdx : ℝ) + ∑ j : Fin n, (p.weights j.castSucc : ℝ) = 1 := by
    have h := congrArg NNReal.toReal p.total_of_fintype
    rw [NNReal.coe_sum, Fin.sum_univ_castSucc, add_comm] at h
    exact h
  by_cases hlast : p.weights lastIdx = 0
  · have hprob0 : p.seqCondProb lastIdx = 0 := by
      ext
      rw [StdSimplex.coe_seqCondProb, hlast]
      simp
    have hae_last0 :
        ∀ᵐ c : Fin n → ℕ ∂seqBinomialPrefixMeasure m p n (Nat.le_succ n),
          m - ∑ j : Fin n, c j = 0 := by
      have hae_mn : ∀ᵐ k : Fin (n + 1) → ℕ
          ∂(seqBinomialPrefixMeasure m p n (Nat.le_succ n)).map
            (fun c ↦ Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin n, c j)),
          k lastIdx = 0 := by
        rw [← ProbabilityTheory.seqBinomialMeasure_succ_eq_prefix_map_snoc n m p,
          ProbabilityTheory.seqBinomialMeasure_succ_eq_multinomialMeasure n m p, ae_iff]
        have hzero : multinomialMeasure m p {k | k lastIdx ≠ 0} = 0 := by
          rw [TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
          by_cases hk : k lastIdx = 0
          · rw [Set.indicator_of_notMem (by simp [hk]), mul_zero]
          · have hw0 : TauCeti.Probability.multinomialWeight p.weights k = 0 := by
              by_contra hne0
              exact ((TauCeti.Probability.multinomialWeight_ne_zero_iff p.weights k).mp hne0
                lastIdx hk) hlast
            rw [hw0, zero_mul]
        simpa using hzero
      have hae_map := ae_of_ae_map (measurable_of_countable _).aemeasurable hae_mn
      filter_upwards [hae_map] with c hc
      change Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin n, c j) (Fin.last n) = 0 at hc
      rwa [Fin.snoc_last] at hc
    have hbind_eq :
        ((seqBinomialPrefixMeasure m p n (Nat.le_succ n)).bind fun c ↦
          (ProbabilityTheory.binomial (m - ∑ j : Fin n, c j) (p.seqCondProb lastIdx)).bind
            fun x ↦ Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c x)) =
        (seqBinomialPrefixMeasure m p n (Nat.le_succ n)).bind fun c ↦
          Measure.dirac (Fin.snoc (α := fun _ ↦ ℕ) c (m - ∑ j : Fin n, c j)) := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
        Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_last0] with c hc
      rw [hc, hprob0]
      have hbin0 : ProbabilityTheory.binomial 0 (0 : unitInterval) = Measure.dirac 0 := by
        refine Measure.ext_of_singleton fun k ↦ ?_
        rw [binomial_singleton, Measure.dirac_apply' _ (MeasurableSet.singleton k)]
        by_cases hk0 : k = 0 <;> simp [hk0]
      rw [hbin0, Measure.dirac_bind (measurable_of_countable _)]
    rw [hbind_eq, Measure.bind_dirac_eq_map _ (measurable_of_countable _)]
  · have hprob1 : p.seqCondProb lastIdx = 1 := by
      ext
      rw [StdSimplex.coe_seqCondProb, hlast_sum]
      have hsub : 1 - ∑ j : Fin n, (p.weights j.castSucc : ℝ) = (p.weights lastIdx : ℝ) := by
        linarith
      rw [hsub, div_self (NNReal.coe_ne_zero.mpr hlast)]
      rfl
    have hbin1 : ∀ r : ℕ, ProbabilityTheory.binomial r (1 : unitInterval) = Measure.dirac r := by
      intro r
      refine Measure.ext_of_singleton fun k ↦ ?_
      rw [binomial_singleton, Measure.dirac_apply' _ (MeasurableSet.singleton k)]
      by_cases hkr : k = r
      · subst hkr; simp
      · rcases lt_or_gt_of_ne hkr with hlt | hgt
        · simp [Nat.sub_ne_zero_of_lt hlt, hkr]
        · simp [Nat.choose_eq_zero_of_lt hgt, hkr]
    simp_rw [hprob1, hbin1, Measure.dirac_bind (measurable_of_countable _)]
    exact Measure.bind_dirac_eq_map _ (measurable_of_countable _)

private lemma seqBinomialPrefixMeasure_eq_multinomialMeasure_of_one_le
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (p : StdSimplex ℝ≥0 (Fin N)) :
    seqBinomialPrefixMeasure m p N le_rfl = multinomialMeasure m p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact (seqBinomialPrefixMeasure_eq_seqBinomialMeasure_succ n m p).trans
    (ProbabilityTheory.seqBinomialMeasure_succ_eq_multinomialMeasure n m p)

/-- Full-length `seqBinomialPrefixMeasure` on `levelWeightSimplex weights hne` agrees directly
with `multinomialMeasure m (levelWeightSimplex weights hne)`. -/
theorem seqBinomialPrefixMeasure_eq_multinomialMeasure
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (m : ℕ) :
    seqBinomialPrefixMeasure m (levelWeightSimplex weights hne) fmt.N le_rfl =
      multinomialMeasure m (levelWeightSimplex weights hne) :=
  seqBinomialPrefixMeasure_eq_multinomialMeasure_of_one_le fmt.hN m
    (levelWeightSimplex weights hne)

/-- **Exact conditional binomial success probability**: at every stage `k : Fin fmt.N` with
strictly positive suffix weight `0 < ∑ r ∈ Finset.univ.filter (fun r ↦ k ≤ r), W_r`, the
sequential binomial success parameter `(levelWeightSimplex weights hne).seqCondProb k` equals
`W_k / ∑ r ≥ k, W_r`. -/
theorem seqCondProb_levelWeightSimplex_eq
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (k : Fin fmt.N)
    (hsuff : 0 < ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r),
      levelExactWeight weights (fmt.levelExp r)) :
    ((levelWeightSimplex weights hne).seqCondProb k : ℝ) =
      levelExactWeight weights (fmt.levelExp k) /
        ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r),
          levelExactWeight weights (fmt.levelExp r) := by
  let p := levelWeightSimplex weights hne
  change (p.seqCondProb k : ℝ) = _
  rw [StdSimplex.coe_seqCondProb]
  have hsum_all : (∑ j : Fin fmt.N, (p.weights j : ℝ)) = 1 := by
    rw [← NNReal.coe_sum, p.total_of_fintype, NNReal.coe_one]
  have hpart :
      (∑ j ∈ Finset.univ.filter (fun j : Fin fmt.N ↦ j < k), (p.weights j : ℝ)) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r), (p.weights r : ℝ)) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin fmt.N ↦ j < k) (f := fun j : Fin fmt.N ↦ (p.weights j : ℝ))
    simp only [not_lt] at h
    exact h.trans hsum_all
  have hden :
      1 - (∑ j ∈ Finset.univ.filter (fun j : Fin fmt.N ↦ j < k), (p.weights j : ℝ)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r), (p.weights r : ℝ) := by
    linarith
  rw [hden]
  dsimp only [p]
  simp_rw [coe_levelWeightSimplex_weights_apply]
  rw [← Finset.sum_div]
  have htot_ne : totalRawWeight weights ≠ 0 := totalRawWeight_ne_zero_of_activeCount_pos weights hne
  have hsuff_ne : (∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r),
      levelExactWeight weights (fmt.levelExp r)) ≠ 0 := hsuff.ne'
  field_simp [htot_ne, hsuff_ne]

end SequentialBinomial

/-! ### Fixed-Width `< 2b + N` Integer Bit Bound -/

section FixedWidthBitBound

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Exact integer-scaled level weight `levelSigSum weights (fmt.levelExp i) * 2 ^ i.val`
obtained by multiplying `W_{eMin + i}` by `2 ^ (-eMin)`. -/
def scaledLevelWeight (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) : ℕ :=
  levelSigSum weights (fmt.levelExp i) * 2 ^ i.val

/-- Unfolding formula for `scaledLevelWeight`. -/
lemma scaledLevelWeight_def (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) :
    scaledLevelWeight weights i = levelSigSum weights (fmt.levelExp i) * 2 ^ i.val := rfl

/-- Exact integer-scaled suffix sum `∑_{r ≥ k} scaledLevelWeight weights r` obtained by
multiplying `∑_{r ≥ k} W_{eMin + r}` by `2 ^ (-eMin)`. -/
def scaledSuffixWeight (weights : ι → Option (NormalizedWeight fmt)) (k : Fin fmt.N) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r), scaledLevelWeight weights r

/-- Unfolding formula for `scaledSuffixWeight`. -/
lemma scaledSuffixWeight_def (weights : ι → Option (NormalizedWeight fmt)) (k : Fin fmt.N) :
    scaledSuffixWeight weights k =
      ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r), scaledLevelWeight weights r := rfl

/-- Every exact level weight `W_{levelExp i}` factors as
`(scaledLevelWeight weights i : ℝ) * 2 ^ eMin`. -/
theorem levelExactWeight_eq_scaledLevelWeight_mul_two_zpow
    (weights : ι → Option (NormalizedWeight fmt)) (i : Fin fmt.N) :
    levelExactWeight weights (fmt.levelExp i) =
      (scaledLevelWeight weights i : ℝ) * (2 : ℝ) ^ fmt.eMin := by
  rw [levelExactWeight_def, scaledLevelWeight_def, FloatFormat.levelExp_def]
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) i.val, ← zpow_add₀ (by norm_num), add_comm (i.val : ℤ)]

/-- Every suffix sum of exact level weights factors as
`(scaledSuffixWeight weights k : ℝ) * 2 ^ fmt.eMin`. -/
lemma sum_levelExactWeight_eq_scaledSuffixWeight_mul_two_zpow
    (weights : ι → Option (NormalizedWeight fmt)) (k : Fin fmt.N) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r),
        levelExactWeight weights (fmt.levelExp r)) =
      (scaledSuffixWeight weights k : ℝ) * (2 : ℝ) ^ fmt.eMin := by
  simp_rw [levelExactWeight_eq_scaledLevelWeight_mul_two_zpow]
  rw [← Finset.sum_mul, scaledSuffixWeight_def, Nat.cast_sum]

/-- Whenever `0 < scaledSuffixWeight weights k`, the sequential binomial conditional success
probability at stage `k` equals the exact integer ratio
`(scaledLevelWeight weights k : ℝ) / (scaledSuffixWeight weights k : ℝ)`. -/
theorem seqCondProb_levelWeightSimplex_eq_scaled_div
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    (k : Fin fmt.N) (hsuff : 0 < scaledSuffixWeight weights k) :
    ((levelWeightSimplex weights hne).seqCondProb k : ℝ) =
      (scaledLevelWeight weights k : ℝ) / (scaledSuffixWeight weights k : ℝ) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ fmt.eMin := by positivity
  have hsuff_real : 0 < ∑ r ∈ Finset.univ.filter (fun r : Fin fmt.N ↦ k ≤ r),
      levelExactWeight weights (fmt.levelExp r) := by
    rw [sum_levelExactWeight_eq_scaledSuffixWeight_mul_two_zpow]
    exact mul_pos (Nat.cast_pos.mpr hsuff) hpow_pos
  rw [seqCondProb_levelWeightSimplex_eq weights hne k hsuff_real,
    levelExactWeight_eq_scaledLevelWeight_mul_two_zpow,
    sum_levelExactWeight_eq_scaledSuffixWeight_mul_two_zpow,
    mul_div_mul_right _ _ hpow_pos.ne']

/-- **Fixed-width `< 2b + N` integer bit bound**: whenever `activeCount weights ≤ 2 ^ fmt.b`,
every scaled suffix weight `scaledSuffixWeight weights k` satisfies
`scaledSuffixWeight weights k < 2 ^ (2 * fmt.b + fmt.N - 1)` and
`scaledSuffixWeight weights k < 2 ^ (2 * fmt.b + fmt.N)`. -/
theorem scaledSuffixWeight_lt_two_pow
    (weights : ι → Option (NormalizedWeight fmt))
    (hact : activeCount weights ≤ 2 ^ fmt.b) (k : Fin fmt.N) :
    scaledSuffixWeight weights k < 2 ^ (2 * fmt.b + fmt.N - 1) ∧
      scaledSuffixWeight weights k < 2 ^ (2 * fmt.b + fmt.N) := by
  have hsum_sig : ∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r) ≤
      activeCount weights * (2 ^ fmt.b - 1) := by
    calc ∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r)
        = ∑ r : Fin fmt.N, ∑ j : ι, itemLevelSig (weights j) (fmt.levelExp r) := rfl
      _ = ∑ j : ι, ∑ r : Fin fmt.N, itemLevelSig (weights j) (fmt.levelExp r) := Finset.sum_comm
      _ ≤ ∑ j : ι, (if (weights j).isSome then 2 ^ fmt.b - 1 else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            cases hw : weights j with
            | none => simp
            | some w =>
              simp only [Option.isSome_some, ↓reduceIte, itemLevelSig_some,
                NormalizedWeight.exp_def, FloatFormat.levelExp_inj]
              rw [Finset.sum_eq_single w.level]
              · simp only [↓reduceIte]; exact Nat.le_pred_of_lt w.sig_lt
              · intro r _ hr; simp [hr.symm]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      _ = activeCount weights * (2 ^ fmt.b - 1) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  have h2b_pos : 0 < 2 ^ fmt.b := Nat.pow_pos (by norm_num)
  have hsum_sig_lt : ∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r) < 2 ^ (2 * fmt.b) := by
    calc ∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r)
        ≤ activeCount weights * (2 ^ fmt.b - 1) := hsum_sig
      _ ≤ 2 ^ fmt.b * (2 ^ fmt.b - 1) := Nat.mul_le_mul_right _ hact
      _ < 2 ^ fmt.b * 2 ^ fmt.b :=
            Nat.mul_lt_mul_of_pos_left (Nat.sub_lt h2b_pos Nat.one_pos) h2b_pos
      _ = 2 ^ (2 * fmt.b) := by rw [← Nat.pow_add, two_mul]
  have hpow_pos : 0 < 2 ^ (fmt.N - 1) := Nat.pow_pos (by norm_num)
  have hlt_pred : scaledSuffixWeight weights k < 2 ^ (2 * fmt.b + fmt.N - 1) := by
    calc scaledSuffixWeight weights k
        ≤ ∑ r : Fin fmt.N, scaledLevelWeight weights r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r) * 2 ^ (fmt.N - 1) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = (∑ r : Fin fmt.N, levelSigSum weights (fmt.levelExp r)) * 2 ^ (fmt.N - 1) :=
            (Finset.sum_mul _ _ _).symm
      _ < 2 ^ (2 * fmt.b) * 2 ^ (fmt.N - 1) :=
            Nat.mul_lt_mul_of_pos_right hsum_sig_lt hpow_pos
      _ = 2 ^ (2 * fmt.b + (fmt.N - 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (2 * fmt.b + fmt.N - 1) := by congr 1; have := fmt.hN; omega
  exact ⟨hlt_pred, lt_of_lt_of_le hlt_pred (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- In IEEE 754 binary64 (`b = 64`, `N = 2098`), `2 * b + N = 2226`. -/
theorem ieee64FloatFormat_two_mul_b_add_N :
    2 * ieee64FloatFormat.b + ieee64FloatFormat.N = 2226 := by
  rw [ieee64FloatFormat_b, ieee64FloatFormat_N]

/-- **IEEE-64 fixed-width integer bound**: for IEEE 754 binary64 (`b = 64`, `N = 2098`),
`2 * b + N = 2226` and every scaled suffix weight satisfies
`scaledSuffixWeight weights k < 2 ^ 2225`, `scaledSuffixWeight weights k < 2 ^ 2226`, and
`scaledSuffixWeight weights k < 2 ^ (35 * 64)`. -/
theorem ieee64_scaledSuffixWeight_lt
    (weights : ι → Option (NormalizedWeight ieee64FloatFormat))
    (hact : activeCount weights ≤ 2 ^ ieee64FloatFormat.b)
    (k : Fin ieee64FloatFormat.N) :
    2 * ieee64FloatFormat.b + ieee64FloatFormat.N = 2226 ∧
      scaledSuffixWeight weights k < 2 ^ 2225 ∧
      scaledSuffixWeight weights k < 2 ^ 2226 ∧
      scaledSuffixWeight weights k < 2 ^ (35 * 64) := by
  have h2226 := ieee64FloatFormat_two_mul_b_add_N
  have hlt := scaledSuffixWeight_lt_two_pow weights hact k
  rw [h2226, show 2226 - 1 = 2225 by rfl] at hlt
  have hpow_le : 2 ^ 2226 ≤ 2 ^ (35 * 64) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by decide)
  exact ⟨h2226, hlt.1, hlt.2, lt_of_lt_of_le hlt.2 hpow_le⟩

end FixedWidthBitBound

/-! ### Non-Degenerate Intended-Domain Witness (IEEE-64) -/

private def bulkWitnessFloat0 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

private def bulkWitnessFloat1 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨2 ^ 51, by decide⟩, by decide, by decide⟩

private def bulkWitnessFloat2 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1022, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

private def bulkNormalize64 (x : PositiveBinaryFloat 53 11) :
    NormalizedWeight ieee64FloatFormat :=
  x.normalize (by norm_num) (by norm_num) (by norm_num)

private def bulkWitnessWeights : Fin 4 → Option (NormalizedWeight ieee64FloatFormat)
  | 0 => some (bulkNormalize64 bulkWitnessFloat0)
  | 1 => some (bulkNormalize64 bulkWitnessFloat1)
  | 2 => some (bulkNormalize64 bulkWitnessFloat2)
  | 3 => none

private lemma bulkWitnessFloat0_level :
    (bulkNormalize64 bulkWitnessFloat0).level = ⟨1074, by decide⟩ := rfl
private lemma bulkWitnessFloat1_level :
    (bulkNormalize64 bulkWitnessFloat1).level = ⟨1074, by decide⟩ := rfl
private lemma bulkWitnessFloat2_level :
    (bulkNormalize64 bulkWitnessFloat2).level = ⟨1073, by decide⟩ := rfl

private lemma bulkWitnessFloat0_sig :
    (bulkNormalize64 bulkWitnessFloat0).sig = 2 ^ 63 := rfl
private lemma bulkWitnessFloat1_sig :
    (bulkNormalize64 bulkWitnessFloat1).sig = 3 * 2 ^ 62 := rfl
private lemma bulkWitnessFloat2_sig :
    (bulkNormalize64 bulkWitnessFloat2).sig = 2 ^ 63 := rfl

private lemma bulkWitness_levelSigSum (i : Fin ieee64FloatFormat.N) :
    levelSigSum bulkWitnessWeights (ieee64FloatFormat.levelExp i) =
      if i.val = 1074 then 5 * 2 ^ 62 else if i.val = 1073 then 2 ^ 63 else 0 := by
  rw [levelSigSum_def, Fin.sum_univ_four]
  change itemLevelSig (some (bulkNormalize64 bulkWitnessFloat0)) (ieee64FloatFormat.levelExp i) +
      itemLevelSig (some (bulkNormalize64 bulkWitnessFloat1)) (ieee64FloatFormat.levelExp i) +
      itemLevelSig (some (bulkNormalize64 bulkWitnessFloat2)) (ieee64FloatFormat.levelExp i) +
      itemLevelSig none (ieee64FloatFormat.levelExp i) = _
  simp only [itemLevelSig_some, itemLevelSig_none, add_zero, NormalizedWeight.exp_def,
    bulkWitnessFloat0_level, bulkWitnessFloat1_level, bulkWitnessFloat2_level,
    bulkWitnessFloat0_sig, bulkWitnessFloat1_sig, bulkWitnessFloat2_sig,
    FloatFormat.levelExp_inj, Fin.ext_iff]
  split_ifs <;> omega

/-- Concrete non-degenerate IEEE-64 bulk-sampling witness on `Fin 4` mixing three positive
floating-point weights (`1.0` and `1.5` in level `1074` at exponent `-63`, and `0.5` in level
`1073` at exponent `-64`) with one inactive `none` slot: verifies `activeCount = 3 ≤ 2 ^ 64`,
`totalRawWeight = 3`, level simplex weights `1 / 6` and `5 / 6`, sequential binomial conditional
probabilities `1 / 6` and `1`, scaled integer suffix sum `3 * 2 ^ 1137 < 2 ^ 2226`, and exact
two-sample (`m = 2`) sequential binomial and bulk level-count multinomial identities. -/
theorem exists_bulkSampling_nontrivial_witness :
    ∃ (weights : Fin 4 → Option (NormalizedWeight ieee64FloatFormat))
      (hne : 0 < activeCount weights),
      activeCount weights = 3 ∧
      activeCount weights ≤ 2 ^ ieee64FloatFormat.b ∧
      totalRawWeight weights = 3 ∧
      ((levelWeightSimplex weights hne).weights ⟨1073, by decide⟩ : ℝ) = 1 / 6 ∧
      ((levelWeightSimplex weights hne).weights ⟨1074, by decide⟩ : ℝ) = 5 / 6 ∧
      ((levelWeightSimplex weights hne).seqCondProb ⟨1073, by decide⟩ : ℝ) = 1 / 6 ∧
      ((levelWeightSimplex weights hne).seqCondProb ⟨1074, by decide⟩ : ℝ) = 1 ∧
      scaledSuffixWeight weights ⟨1073, by decide⟩ = 3 * 2 ^ 1137 ∧
      scaledSuffixWeight weights ⟨1073, by decide⟩ < 2 ^ 2226 ∧
      seqBinomialMeasure ieee64FloatFormat.N 2 (levelWeightSimplex weights hne) =
        multinomialMeasure 2 (levelWeightSimplex weights hne) ∧
      (Measure.pi fun _ : Fin 2 ↦ categoricalMeasure (scalarWeightSimplex weights hne)).map
          (categoricalGroupCounts (itemLevelMap ieee64FloatFormat weights)) =
        multinomialMeasure 2 (levelWeightSimplex weights hne) := by
  have hne : 0 < activeCount bulkWitnessWeights := by decide
  have hact_eq : activeCount bulkWitnessWeights = 3 := by decide
  have hact_le : activeCount bulkWitnessWeights ≤ 2 ^ ieee64FloatFormat.b := by
    rw [hact_eq, ieee64FloatFormat_b]; norm_num
  have hexp1074 : ieee64FloatFormat.levelExp ⟨1074, by decide⟩ = -63 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hexp1073 : ieee64FloatFormat.levelExp ⟨1073, by decide⟩ = -64 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hW1074 : levelExactWeight bulkWitnessWeights
      (ieee64FloatFormat.levelExp ⟨1074, by decide⟩) = 5 / 2 := by
    rw [levelExactWeight_def, bulkWitness_levelSigSum]
    simp only [↓reduceIte]
    rw [hexp1074]
    have hneg : (2 : ℝ) ^ (-63 : ℤ) = ((2 : ℝ) ^ (63 : ℕ))⁻¹ := by
      rw [show (-63 : ℤ) = -((63 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [hneg]
    push_cast
    norm_num
  have hW1073 : levelExactWeight bulkWitnessWeights
      (ieee64FloatFormat.levelExp ⟨1073, by decide⟩) = 1 / 2 := by
    rw [levelExactWeight_def, bulkWitness_levelSigSum]
    simp only [show (1073 : ℕ) ≠ 1074 by decide, ↓reduceIte]
    rw [hexp1073]
    have hneg : (2 : ℝ) ^ (-64 : ℤ) = ((2 : ℝ) ^ (64 : ℕ))⁻¹ := by
      rw [show (-64 : ℤ) = -((64 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [hneg]
    push_cast
    norm_num
  have htot : totalRawWeight bulkWitnessWeights = 3 := by
    rw [totalRawWeight_def]
    have hsub : ∑ i : Fin ieee64FloatFormat.N,
          levelExactWeight bulkWitnessWeights (ieee64FloatFormat.levelExp i) =
        ∑ i ∈ ({⟨1073, by decide⟩, ⟨1074, by decide⟩} : Finset (Fin ieee64FloatFormat.N)),
          levelExactWeight bulkWitnessWeights (ieee64FloatFormat.levelExp i) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [levelExactWeight_def, bulkWitness_levelSigSum]
      have h1 : i.val ≠ 1074 := fun h ↦ hi.2 (Fin.ext h)
      have h2 : i.val ≠ 1073 := fun h ↦ hi.1 (Fin.ext h)
      simp [h1, h2]
    rw [hsub, Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h),
      hW1073, hW1074]
    norm_num
  have hp1073 : ((levelWeightSimplex bulkWitnessWeights hne).weights ⟨1073, by decide⟩ : ℝ) =
      1 / 6 := by
    rw [coe_levelWeightSimplex_weights_apply, hW1073, htot]; norm_num
  have hp1074 : ((levelWeightSimplex bulkWitnessWeights hne).weights ⟨1074, by decide⟩ : ℝ) =
      5 / 6 := by
    rw [coe_levelWeightSimplex_weights_apply, hW1074, htot]; norm_num
  have hscaled1073 : scaledLevelWeight bulkWitnessWeights ⟨1073, by decide⟩ = 2 ^ 1136 := by
    have hval : (⟨1073, by decide⟩ : Fin ieee64FloatFormat.N).val = 1073 := rfl
    have hexp : (2 : ℕ) ^ (63 + 1073) = (2 : ℕ) ^ 1136 :=
      congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) (by norm_num)
    rw [scaledLevelWeight_def, bulkWitness_levelSigSum, hval,
      ite_eq_right (by decide), ite_eq_left rfl, ← pow_add, hexp]
  have hscaled1074 : scaledLevelWeight bulkWitnessWeights ⟨1074, by decide⟩ = 5 * 2 ^ 1136 := by
    have hval : (⟨1074, by decide⟩ : Fin ieee64FloatFormat.N).val = 1074 := rfl
    have hexp : (2 : ℕ) ^ (62 + 1074) = (2 : ℕ) ^ 1136 :=
      congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) (by norm_num)
    rw [scaledLevelWeight_def, bulkWitness_levelSigSum, hval,
      ite_eq_left rfl, mul_assoc, ← pow_add, hexp]
  have hsuff_val1073 : scaledSuffixWeight bulkWitnessWeights ⟨1073, by decide⟩ = 3 * 2 ^ 1137 := by
    rw [scaledSuffixWeight_def]
    have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin ieee64FloatFormat.N ↦
          (⟨1073, by decide⟩ : Fin _) ≤ r), scaledLevelWeight bulkWitnessWeights r =
        ∑ r ∈ ({⟨1073, by decide⟩, ⟨1074, by decide⟩} : Finset (Fin ieee64FloatFormat.N)),
          scaledLevelWeight bulkWitnessWeights r := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro r hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> decide
      · intro r hr hnot
        rw [Finset.mem_filter] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [scaledLevelWeight_def, bulkWitness_levelSigSum]
        have h1 : r.val ≠ 1074 := fun h ↦ hnot.2 (Fin.ext h)
        have h2 : r.val ≠ 1073 := fun h ↦ hnot.1 (Fin.ext h)
        simp [h1, h2]
    have h1137 : (2 : ℕ) ^ 1137 = (2 : ℕ) ^ 1136 * 2 :=
      (congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) (by norm_num : 1137 = 1136 + 1)).trans
        (pow_succ (2 : ℕ) 1136)
    rw [hsub, Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h),
      hscaled1073, hscaled1074, h1137]
    omega
  have hsuff_val1074 : scaledSuffixWeight bulkWitnessWeights ⟨1074, by decide⟩ = 5 * 2 ^ 1136 := by
    rw [scaledSuffixWeight_def]
    have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin ieee64FloatFormat.N ↦
          (⟨1074, by decide⟩ : Fin _) ≤ r), scaledLevelWeight bulkWitnessWeights r =
        ∑ r ∈ ({⟨1074, by decide⟩} : Finset (Fin ieee64FloatFormat.N)),
          scaledLevelWeight bulkWitnessWeights r := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro r hr
        rw [Finset.mem_singleton] at hr
        subst hr
        simp
      · intro r hr hnot
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_singleton] at hnot
        rw [scaledLevelWeight_def, bulkWitness_levelSigSum]
        have h1 : r.val ≠ 1074 := fun h ↦ hnot (Fin.ext h)
        have h2 : r.val ≠ 1073 := by
          have : 1074 ≤ r.val := hr.2
          omega
        simp [h1, h2]
    rw [hsub, Finset.sum_singleton, hscaled1074]
  have hcond1073 :
      ((levelWeightSimplex bulkWitnessWeights hne).seqCondProb ⟨1073, by decide⟩ : ℝ) =
        1 / 6 := by
    have h1137 : (2 : ℕ) ^ 1137 = (2 : ℕ) ^ 1136 * 2 :=
      (congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) (by norm_num : 1137 = 1136 + 1)).trans
        (pow_succ (2 : ℕ) 1136)
    have hP_pos : 0 < (2 : ℕ) ^ 1136 := pow_pos (by norm_num : (0 : ℕ) < 2) 1136
    rw [seqCondProb_levelWeightSimplex_eq_scaled_div bulkWitnessWeights hne ⟨1073, by decide⟩
      (by rw [hsuff_val1073]; positivity), hscaled1073, hsuff_val1073, h1137]
    generalize (2 : ℕ) ^ 1136 = P at hP_pos ⊢
    push_cast
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
    field_simp [hP_ne]
    norm_num
  have hcond1074 :
      ((levelWeightSimplex bulkWitnessWeights hne).seqCondProb ⟨1074, by decide⟩ : ℝ) = 1 := by
    rw [seqCondProb_levelWeightSimplex_eq_scaled_div bulkWitnessWeights hne ⟨1074, by decide⟩
      (by rw [hsuff_val1074]; positivity), hscaled1074, hsuff_val1074]
    exact div_self (by positivity)
  exact ⟨bulkWitnessWeights, hne, hact_eq, hact_le, htot, hp1073, hp1074, hcond1073, hcond1074,
    hsuff_val1073, (ieee64_scaledSuffixWeight_lt bulkWitnessWeights hact_le ⟨1073,
      by decide⟩).2.2.1,
    sequential_binomial_multinomial bulkWitnessWeights hne 2,
    map_categoricalGroupCounts_pi_scalarWeightSimplex bulkWitnessWeights hne 2⟩

end Papers.arxiv_2506_14062
