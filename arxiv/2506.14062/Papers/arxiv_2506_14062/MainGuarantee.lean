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

public import Papers.arxiv_2506_14062.CombinedSampler
public import Papers.arxiv_2506_14062.DynamicUpdates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Correctness and Performance Guarantees of EBUS

This module integrates the two-stage exact rejection sampler and coupled execution-work analysis
of `CombinedSampler` with the stateful dynamic bucket structure, lazy pre-sample shift
restoration, and amortized update/space guarantees of `DynamicUpdates` to establish the complete
end-to-end correctness and performance guarantees of Exact BUcket Sampling (EBUS) for Hafner and
Meligrana (`arXiv:2506.14062v2`) in Lean with standard Lean axioms.

## Main declarations

- Stateful sampling operations on `EBUSSampler`: `EBUSSampler.slotCount`,
  `EBUSSampler.slotCount_def`, `EBUSSampler.slotCount_apply`, `EBUSSampler.slotOrds`,
  `EBUSSampler.slotOrds_def`, `EBUSSampler.slotOrds_apply`, `EBUSSampler.prepareSample_slotCount`,
  `EBUSSampler.samplePMF`, `EBUSSampler.samplePMF_def`, `EBUSSampler.samplePMF_toReal_apply`,
  `EBUSSampler.samplePMF_apply`, `EBUSSampler.samplePMF_toMeasure_eq_categoricalMeasure`,
  `EBUSSampler.bulk_samplePMF_decomposition`, `EBUSSampler.sampleTracePMF`,
  `EBUSSampler.sampleTracePMF_def`, `EBUSSampler.sampleTraceDecode`,
  `EBUSSampler.sampleTraceDecode_def`, `EBUSSampler.map_decode_sampleTracePMF`,
  `EBUSSampler.summable_work_sampleTracePMF`, `EBUSSampler.sampleTracePMF_expected_work_le`,
  `EBUSSampler.applyWeightUpdates_weights`.
- Master end-to-end theorem and IEEE-64 specialization: `ebus_main_guarantee`,
  `ieee64_ebus_main_guarantee`.
- Concrete IEEE-64 dynamic lifecycle witness and internal proof-step remarks:
  `exists_ieee64_dynamic_ebus_witness`, `exists_min_terminating_digit_s_neg`,
  `exists_eagerDecrease_old_shift_post_insertion_unsafe`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.5 (`thm:main-guarantee`, lines 909–921): end-to-end exactness, worst-case $O(1)$
    expected sampling work, $O(1)$ amortized update work, dynamic $O(n)$ space, $O(n)$
    single-pass construction, and word-RAM machine-word bounds on `EBUSSampler`.
  - Appendix C (`cor:bulk-sampling`, `lem:bulk-decomposition`,
    `lem:sequential-binomial-multinomial`, fixed-width `< 2b + N` integer bit bound):
    `EBUSSampler.bulk_samplePMF_decomposition` bridging `m` independent draws from
    `s.samplePMF` to the sequential-binomial/multinomial level-count law, independent grouped
    fiber counts, conditional `intraLevelItemPMF` within-level sequence laws, and exact
    `< 2b + N`-bit scaled integer conditional binomial parameters.
  - Appendix A (`lem:boundary-refinement`) and Section 3.3 (`thm:max-updated-levels`): concrete
    IEEE-64 witnesses illustrating exact termination horizon `0 ≤ s₀ + D * b` and post-insertion
    eager downward shift safety (`card_approxLevelWeight_ne_eagerDecrease`).

## Formalization notes

See `Papers/arxiv-2506.14062/README.md` (`## Formalization Notes`) for two proof-step notes in
`arXiv:2506.14062v2` (`lem:boundary-refinement` minimal-`D` stopping in Appendix A, witnessed by
`exists_min_terminating_digit_s_neg`; and `thm:max-updated-levels` post-insertion `max G G'`
safety in Section 3.3, witnessed by `exists_eagerDecrease_old_shift_post_insertion_unsafe`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal

namespace Papers.arxiv_2506_14062

/-! ### Stateful Two-Stage Sampling Operations on `EBUSSampler` -/

namespace EBUSSampler

section StatefulSampling

variable {S : ShiftSchedule} {eMin : ℤ} {n : ℕ}

/-- Active bucket slot count at exponent level `i` in `s : EBUSSampler S eMin n`. -/
@[expose] def slotCount (s : EBUSSampler S eMin n) (i : Fin (S.toFloatFormat eMin).N) : ℕ :=
  (s.table.entries ⟨i.1, i.2⟩).length

/-- Unfolding formula for `EBUSSampler.slotCount`. -/
theorem slotCount_def (s : EBUSSampler S eMin n) :
    s.slotCount = fun i : Fin (S.toFloatFormat eMin).N ↦ (s.table.entries ⟨i.1, i.2⟩).length := by
  rfl

/-- Pointwise evaluation of `EBUSSampler.slotCount`. -/
@[simp, grind =]
theorem slotCount_apply (s : EBUSSampler S eMin n) (i : Fin (S.toFloatFormat eMin).N) :
    s.slotCount i = (s.table.entries ⟨i.1, i.2⟩).length := by
  rfl

/-- Concrete choice-free slot bijection between `Fin (s.slotCount i)` and active items in level `i`
induced by the stored per-level dynamic array and locator table of `s`. -/
def slotOrds (s : EBUSSampler S eMin n) (i : Fin (S.toFloatFormat eMin).N) :
    Fin (s.slotCount i) ≃
      {j : Fin n // j ∈ levelActiveItems s.weights ((S.toFloatFormat eMin).levelExp i)} :=
  s.levelSlotEquiv ⟨i.1, i.2⟩

/-- Unfolding formula for `EBUSSampler.slotOrds`. -/
theorem slotOrds_def (s : EBUSSampler S eMin n) :
    s.slotOrds = fun i : Fin (S.toFloatFormat eMin).N ↦ s.levelSlotEquiv ⟨i.1, i.2⟩ := by
  rfl

/-- Pointwise evaluation of `EBUSSampler.slotOrds`. -/
@[simp, grind =]
theorem slotOrds_apply (s : EBUSSampler S eMin n) (i : Fin (S.toFloatFormat eMin).N) :
    s.slotOrds i = s.levelSlotEquiv ⟨i.1, i.2⟩ := by
  rfl

/-- Pre-sample lazy shift restoration preserves `slotCount` identically at every level. -/
@[simp, grind =]
theorem prepareSample_slotCount (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    (s.prepareSample hn hne).1.slotCount = s.slotCount := by
  ext i
  rw [slotCount_apply, slotCount_apply, s.prepareSample_table hn hne]

/-- Exact output distribution of one stateful EBUS sample from `s : EBUSSampler S eMin n`,
applying lazy pre-sample shift restoration followed by two-stage exact rejection sampling. -/
noncomputable def samplePMF (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) : PMF (Fin n) :=
  let prep := s.prepareSample hn hne
  let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
  ebusSamplePMF (S.toFloatFormat eMin) prep.1.weights prep.1.G hne' prep.1.slotCount
    prep.1.slotOrds

/-- Unfolding formula for `EBUSSampler.samplePMF`. -/
theorem samplePMF_def (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    s.samplePMF hn hne =
      let prep := s.prepareSample hn hne
      let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
      ebusSamplePMF (S.toFloatFormat eMin) prep.1.weights prep.1.G hne' prep.1.slotCount
        prep.1.slotOrds := by
  rfl

/-- Exactness of stateful EBUS sampling: every item `j : Fin n` is drawn with real probability
`itemRealWeight (s.weights j) / totalRawWeight s.weights`. -/
theorem samplePMF_toReal_apply (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) (j : Fin n) :
    (s.samplePMF hn hne j).toReal = itemRealWeight (s.weights j) / totalRawWeight s.weights := by
  rw [samplePMF_def, ebusSamplePMF_toReal_apply, s.prepareSample_weights hn hne]

/-- Exact `ℝ≥0∞` output probability of `EBUSSampler.samplePMF` at item `j : Fin n`. -/
@[simp]
theorem samplePMF_apply (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) (j : Fin n) :
    s.samplePMF hn hne j =
      ENNReal.ofReal (itemRealWeight (s.weights j) / totalRawWeight s.weights) := by
  rw [samplePMF_def, ebusSamplePMF_apply, s.prepareSample_weights hn hne]

/-- Measure-theoretic exactness of `EBUSSampler.samplePMF`: its induced measure on `Fin n` equals
`categoricalMeasure (scalarWeightSimplex s.weights hne)`. -/
theorem samplePMF_toMeasure_eq_categoricalMeasure (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    (s.samplePMF hn hne).toMeasure = categoricalMeasure (scalarWeightSimplex s.weights hne) :=
  (categoricalMeasure_scalarWeightSimplex_eq_toMeasure s.weights hne (s.samplePMF hn hne)
    (s.samplePMF_toReal_apply hn hne)).symm

/-- Bulk decomposition bridge for stateful EBUS sampling: `m` independent draws from
`(s.samplePMF hn hne).toMeasure` decompose into:
1. the sequential-binomial / multinomial level-count law on `levelWeightSimplex s.weights hne`,
2. independent per-level fiber count histograms `groupedFiberMeasure` bound to `seqBinomialMeasure`,
3. conditionally independent within-level item sequences matching the i.i.d. product law of
   `intraLevelItemPMF` using `s.slotOrds`, and
4. exact conditional binomial parameters `(levelWeightSimplex s.weights hne).seqCondProb k` given
   by the integer ratio `scaledLevelWeight s.weights k / scaledSuffixWeight s.weights k` with
   `scaledLevelWeight s.weights k = s.sigSum ⟨k.1, k.2⟩ * 2 ^ k.val` and `< 2b + N`-bit
   denominators `scaledSuffixWeight s.weights k < 2 ^ (2 * S.b + S.N - 1)`. -/
theorem bulk_samplePMF_decomposition (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) (m : ℕ) :
    let fmt := S.toFloatFormat eMin
    ((Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure).map
        (categoricalGroupCounts (itemLevelMap fmt s.weights)) =
      seqBinomialMeasure fmt.N m (levelWeightSimplex s.weights hne) ∧
    seqBinomialMeasure fmt.N m (levelWeightSimplex s.weights hne) =
      multinomialMeasure m (levelWeightSimplex s.weights hne)) ∧
    ((Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure).map categoricalItemCounts =
      (seqBinomialMeasure fmt.N m (levelWeightSimplex s.weights hne)).bind fun C ↦
        (Measure.pi fun i : Fin fmt.N ↦
            groupedFiberMeasure (scalarWeightSimplex s.weights hne)
              (itemLevelMap fmt s.weights) i (C i)).map
          (fun K j ↦ K (itemLevelMap fmt s.weights j) ⟨j, rfl⟩)) ∧
    (∀ C : Fin fmt.N → ℕ,
      multinomialMeasure m (levelWeightSimplex s.weights hne) {C} ≠ 0 →
        (iIndepFun
            (fun (i : {i : Fin fmt.N //
                ((scalarWeightSimplex s.weights hne).map
                  (itemLevelMap fmt s.weights)).weights i ≠ 0})
              (ω : Fin m → Fin n) (r : Fin (C i.1)) ↦
              (fiberOrderSample (scalarWeightSimplex s.weights hne)
                (itemLevelMap fmt s.weights) C i.1 i.2 ω r).1)
            ((Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure)[|
              {ω | categoricalGroupCounts (itemLevelMap fmt s.weights) ω = C}]) ∧
          (∀ i : {i : Fin fmt.N //
              ((scalarWeightSimplex s.weights hne).map
                (itemLevelMap fmt s.weights)).weights i ≠ 0},
            ((Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure)[|
                {ω | categoricalGroupCounts (itemLevelMap fmt s.weights) ω = C}]).map
                (fun ω (r : Fin (C i.1)) ↦
                  (fiberOrderSample (scalarWeightSimplex s.weights hne)
                    (itemLevelMap fmt s.weights) C i.1 i.2 ω r).1) =
              Measure.pi fun _ : Fin (C i.1) ↦
                (intraLevelItemPMF s.weights (fmt.levelExp i.1) (s.slotOrds i.1)
                  (Nat.succ_le_of_lt
                    ((s.slotOrds i.1).symm
                      ⟨_, ((levelActiveItems_nonempty_iff_levelSigSum_pos s.weights
                        (fmt.levelExp i.1)).mpr
                        ((weights_map_itemLevelMap_ne_zero_iff s.weights hne i.1).mp
                          i.2)).choose_spec⟩).pos)).toMeasure) ∧
          ((Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure)[|
              {ω | categoricalGroupCounts (itemLevelMap fmt s.weights) ω = C}]).map
              (fun ω (i : {i : Fin fmt.N //
                  ((scalarWeightSimplex s.weights hne).map
                    (itemLevelMap fmt s.weights)).weights i ≠ 0})
                (r : Fin (C i.1)) ↦
                (fiberOrderSample (scalarWeightSimplex s.weights hne)
                  (itemLevelMap fmt s.weights) C i.1 i.2 ω r).1) =
            Measure.pi fun i : {i : Fin fmt.N //
                ((scalarWeightSimplex s.weights hne).map
                  (itemLevelMap fmt s.weights)).weights i ≠ 0} ↦
              Measure.pi fun _ : Fin (C i.1) ↦
                (intraLevelItemPMF s.weights (fmt.levelExp i.1) (s.slotOrds i.1)
                  (Nat.succ_le_of_lt
                    ((s.slotOrds i.1).symm
                      ⟨_, ((levelActiveItems_nonempty_iff_levelSigSum_pos s.weights
                        (fmt.levelExp i.1)).mpr
                        ((weights_map_itemLevelMap_ne_zero_iff s.weights hne i.1).mp
                          i.2)).choose_spec⟩).pos)).toMeasure)) ∧
    (∀ k : Fin fmt.N,
      scaledLevelWeight s.weights k = s.sigSum ⟨k.1, k.2⟩ * 2 ^ k.val ∧
      ((levelWeightSimplex s.weights hne).seqCondProb k : ℝ) =
        (scaledLevelWeight s.weights k : ℝ) / (scaledSuffixWeight s.weights k : ℝ) ∧
      scaledSuffixWeight s.weights k < 2 ^ (2 * S.b + S.N - 1)) := by
  intro fmt
  have hpi : (Measure.pi fun _ : Fin m ↦ (s.samplePMF hn hne).toMeasure) =
      Measure.pi fun _ : Fin m ↦ categoricalMeasure (scalarWeightSimplex s.weights hne) := by
    congr 1
    funext _
    exact s.samplePMF_toMeasure_eq_categoricalMeasure hn hne
  have hseq : seqBinomialMeasure fmt.N m (levelWeightSimplex s.weights hne) =
      multinomialMeasure m (levelWeightSimplex s.weights hne) :=
    sequential_binomial_multinomial s.weights hne m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpi, map_categoricalGroupCounts_pi_scalarWeightSimplex s.weights hne m]
    exact ⟨hseq.symm, hseq⟩
  · rw [hpi, bulk_decomposition_counts s.weights hne m, hseq]
  · intro C hc
    rw [hpi]
    refine ⟨?_, ?_, ?_⟩
    · exact ((bulk_decomposition_sequence s.weights hne m).2.1 C hc).1.comp
        (fun _ f r ↦ (f r).1) (fun _ ↦ measurable_of_finite _)
    · intro i
      exact bulk_decomposition_intraLevel_law s.weights hne m hc i (s.slotOrds i.1) _
    · have hjoint := (bulk_decomposition_sequence s.weights hne m).2.2 C hc
      have hmap := congrArg
        (Measure.map fun F
          (i : {i : Fin fmt.N //
            ((scalarWeightSimplex s.weights hne).map
              (itemLevelMap fmt s.weights)).weights i ≠ 0})
          (r : Fin (C i.1)) ↦ (F i r).1)
        hjoint
      rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)] at hmap
      refine hmap.trans ?_
      have hpi1 := Measure.pi_map_pi
        (μ := fun i : {i : Fin fmt.N //
            ((scalarWeightSimplex s.weights hne).map
              (itemLevelMap fmt s.weights)).weights i ≠ 0} ↦
          Measure.pi fun _ : Fin (C i.1) ↦
            categoricalMeasure ((scalarWeightSimplex s.weights hne).fiberCondSimplex
              (itemLevelMap fmt s.weights) i.1 i.2))
        (f := fun i (f : Fin (C i.1) → {j : Fin n // itemLevelMap fmt s.weights j = i.1})
          (r : Fin (C i.1)) ↦ (f r).1)
        (fun _ ↦ (measurable_of_finite _).aemeasurable)
      refine hpi1.trans ?_
      congr 1
      funext i
      rw [Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)]
      congr 1
      funext _
      exact categoricalMeasure_fiberCondSimplex_eq_intraLevelItemPMF s.weights hne i.1 i.2
        (s.slotOrds i.1) _
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [scaledLevelWeight_def, s.sigSum_eq_levelSigSum ⟨k.1, k.2⟩]
      rfl
    · by_cases hk_pos : 0 < scaledSuffixWeight s.weights k
      · exact seqCondProb_levelWeightSimplex_eq_scaled_div s.weights hne k hk_pos
      · have hk0 : scaledSuffixWeight s.weights k = 0 := by omega
        have hlev0 : scaledLevelWeight s.weights k = 0 := by
          have hle : scaledLevelWeight s.weights k ≤ scaledSuffixWeight s.weights k := by
            rw [scaledSuffixWeight_def]
            exact Finset.single_le_sum (f := scaledLevelWeight s.weights)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
          omega
        have hW0 : levelExactWeight s.weights (fmt.levelExp k) = 0 := by
          rw [levelExactWeight_eq_scaledLevelWeight_mul_two_zpow, hlev0]
          simp
        rw [Convexity.StdSimplex.coe_seqCondProb, coe_levelWeightSimplex_weights_apply,
          hW0, zero_div, zero_div, hlev0, hk0]
        simp
    · have hact : activeCount s.weights ≤ 2 ^ fmt.b := by
        calc activeCount s.weights
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Finset.card_fin n
          _ ≤ 2 ^ S.b := hn
          _ = 2 ^ fmt.b := rfl
      exact (scaledSuffixWeight_lt_two_pow s.weights hact k).1

/-- Coupled stopped execution trace distribution of one stateful EBUS sample after
`s.prepareSample hn hne`. -/
noncomputable def sampleTracePMF (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    PMF (EBUSSampleTrace (S.toFloatFormat eMin) (s.prepareSample hn hne).1.slotCount) :=
  let prep := s.prepareSample hn hne
  let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
  ebusSampleTracePMF (S.toFloatFormat eMin) prep.1.weights prep.1.G hne' prep.1.slotCount
    prep.1.slotOrds

/-- Unfolding formula for `EBUSSampler.sampleTracePMF`. -/
theorem sampleTracePMF_def (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    s.sampleTracePMF hn hne =
      let prep := s.prepareSample hn hne
      let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
      ebusSampleTracePMF (S.toFloatFormat eMin) prep.1.weights prep.1.G hne' prep.1.slotCount
        prep.1.slotOrds := by
  rfl

/-- Deterministic decoder extracting the sampled item in `Fin n` from a stopped trace of
`s.sampleTracePMF hn hne`. -/
noncomputable def sampleTraceDecode (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    EBUSSampleTrace (S.toFloatFormat eMin) (s.prepareSample hn hne).1.slotCount → Fin n :=
  let prep := s.prepareSample hn hne
  let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
  ebusSampleTraceDecode (S.toFloatFormat eMin) prep.1.weights prep.1.slotCount prep.1.slotOrds
    hne'

/-- Unfolding formula for `EBUSSampler.sampleTraceDecode`. -/
theorem sampleTraceDecode_def (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    s.sampleTraceDecode hn hne =
      let prep := s.prepareSample hn hne
      let hne' : 0 < activeCount prep.1.weights := by rwa [s.prepareSample_weights hn hne]
      ebusSampleTraceDecode (S.toFloatFormat eMin) prep.1.weights prep.1.slotCount prep.1.slotOrds
        hne' := by
  rfl

/-- Decoding a stopped execution trace drawn from `s.sampleTracePMF hn hne` recovers
`s.samplePMF hn hne`. -/
theorem map_decode_sampleTracePMF (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    (s.sampleTracePMF hn hne).map (s.sampleTraceDecode hn hne) = s.samplePMF hn hne := by
  rw [sampleTracePMF_def, sampleTraceDecode_def, samplePMF_def, map_decode_ebusSampleTracePMF]

/-- Expected elementary work `tr.work` is summable under `s.sampleTracePMF hn hne`. -/
theorem summable_work_sampleTracePMF (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) :
    Summable (fun tr ↦ (s.sampleTracePMF hn hne tr).toReal * tr.work) := by
  rw [sampleTracePMF_def]
  exact summable_work_ebusSampleTracePMF _ _ _ _ _ _

/-- Worst-case constant expected total sampling work on `EBUSSampler` when `n < 2 ^ S.b`,
summing pre-sample lazy summary repairs `(s.prepareSample hn hne).2` and two-stage rejection work.
-/
theorem sampleTracePMF_expected_work_le (s : EBUSSampler S eMin n) (hn : n ≤ 2 ^ S.b)
    (hne : 0 < activeCount s.weights) (hn_lt : n < 2 ^ S.b) :
    ((s.prepareSample hn hne).2 : ℝ) +
      ∑' tr, (s.sampleTracePMF hn hne tr).toReal * tr.work ≤
        2 * (S.b : ℝ) + ebusGoodShiftWorkBound (S.toFloatFormat eMin) S.K := by
  have hprep : ((s.prepareSample hn hne).2 : ℝ) ≤ 2 * (S.b : ℝ) := by
    exact_mod_cast s.prepareSample_summaryUpdates_le hne hn_lt
  obtain ⟨hsafe, hgood⟩ := s.prepareSample_isSafe_and_isGood hn hne
  have hact : activeCount (s.prepareSample hn hne).1.weights < 2 ^ (S.toFloatFormat eMin).b := by
    rw [s.prepareSample_weights hn hne, S.toFloatFormat_b, activeCount_def]
    exact lt_of_le_of_lt ((Finset.card_le_univ _).trans (by simp)) hn_lt
  rw [sampleTracePMF_def]
  exact add_le_add hprep
    (ebusSampleTracePMF_expected_work_le (S.toFloatFormat eMin)
      (s.prepareSample hn hne).1.weights S.K (s.prepareSample hn hne).1.G _ hact hsafe hgood
      S.N_lt_two_pow_K (s.prepareSample hn hne).1.slotCount (s.prepareSample hn hne).1.slotOrds)

/-- Applying an arbitrary sequence of dynamic weight updates evolves `s₀.weights` identically to
left-folding `Function.update`. -/
@[simp, grind =]
theorem applyWeightUpdates_weights (p : DynArrayPolicy) (s₀ : EBUSSampler S eMin n)
    (updates : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin)))) :
    (s₀.applyWeightUpdates p updates).1.weights =
      updates.foldl (fun w u ↦ Function.update w u.1 u.2) s₀.weights := by
  induction updates generalizing s₀ with
  | nil => rw [applyWeightUpdates_nil]; rfl
  | cons u us ih =>
    rw [applyWeightUpdates_cons, List.foldl_cons, ih, s₀.updateWeight_weights p u.1 u.2]

end StatefulSampling

end EBUSSampler

/-! ### Master End-to-End Guarantee and IEEE-64 Specialization -/

/-- Complete end-to-end correctness and performance guarantees of Exact BUcket Sampling (EBUS)
in the word-RAM model (`n < 2 ^ S.b`) for any admissible `ShiftSchedule` and eager geometric
resizing policy with `0 < p.threshold`:
1. Single-pass $O(n)$-work and $O(n)$-space construction `EBUSSampler.ofWeights`.
2. Exact sampling distribution and worst-case $O(1)$ expected sampling work (including lazy
   pre-sample shift restoration).
3. Exact dynamic state evolution, $O(1)$ amortized update work, and preserved $O(n)$ space across
   arbitrary sequences of insertions, deletions, and weight modifications.
4. Machine-word bounds `approx i < 2 ^ b`, `totalApprox < 2 ^ b`, and `sigSum i < 2 ^ (2 * b)`. -/
theorem ebus_main_guarantee (S : ShiftSchedule) (eMin : ℤ) (p : DynArrayPolicy)
    (hp : p.IsEager) (ht : 0 < p.threshold) {n : ℕ} (hn : n < 2 ^ S.b) :
    (∀ initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat eMin)),
      let c := EBUSSampler.ofWeights p S eMin initWeights
      c.1.weights = initWeights ∧
        (c.1.table.HasBoundedCapacity p ∧
          ∑ i : Fin S.N, c.1.table.cap i ≤ S.N + Nat.ceil (1 / p.threshold) * n) ∧
        ((c.2.1 : ℝ) ≤ ((S.N : ℝ) + 2 * (n : ℝ)) / (1 - 2 * p.threshold) ∧
          c.2.2 ≤ 2 * S.b * n)) ∧
    (∀ (s : EBUSSampler S eMin n) (hne : 0 < activeCount s.weights),
      (s.sampleTracePMF hn.le hne).map (s.sampleTraceDecode hn.le hne) = s.samplePMF hn.le hne ∧
        (∀ j : Fin n, (s.samplePMF hn.le hne j).toReal =
          itemRealWeight (s.weights j) / totalRawWeight s.weights) ∧
        ((s.prepareSample hn.le hne).2 : ℝ) +
          ∑' tr, (s.sampleTracePMF hn.le hne tr).toReal * tr.work ≤
            2 * (S.b : ℝ) + ebusGoodShiftWorkBound (S.toFloatFormat eMin) S.K) ∧
    (∀ (s₀ : EBUSSampler S eMin n), s₀.table.HasBoundedCapacity p →
      ∀ updates : List (Fin n × Option (NormalizedWeight (S.toFloatFormat eMin))),
        let res := s₀.applyWeightUpdates p updates
        res.1.weights = updates.foldl (fun w u ↦ Function.update w u.1 u.2) s₀.weights ∧
          (res.2.2 : ℝ) + (res.2.1 : ℝ) + 2 * (updates.length : ℝ) ≤
            multiLevelPotential p.threshold s₀.table.bucketBuffer +
              ((2 * (S.b : ℝ) + 3) + 4 / (1 - 2 * p.threshold)) * (updates.length : ℝ) ∧
          (∑ i : Fin S.N, res.1.table.cap i ≤
              S.N + Nat.ceil (1 / p.threshold) * activeCount res.1.weights ∧
            ∑ i : Fin S.N, res.1.table.cap i ≤ S.N + Nat.ceil (1 / p.threshold) * n)) ∧
    (∀ (s : EBUSSampler S eMin n) (i : Fin S.N),
      s.approx i < 2 ^ S.b ∧ s.totalApprox < 2 ^ S.b ∧ s.sigSum i < 2 ^ (2 * S.b)) := by
  refine ⟨fun initWeights ↦ ?_, fun s hne ↦ ?_, fun s₀ hb₀ updates ↦ ?_, fun s i ↦ ?_⟩
  · exact ⟨EBUSSampler.ofWeights_weights p S eMin initWeights,
      EBUSSampler.ofWeights_space_le p hp ht S eMin initWeights,
      EBUSSampler.ofWeights_resizeMoves_le p S eMin initWeights,
      EBUSSampler.ofWeights_summaryUpdates_le p S eMin initWeights hn⟩
  · exact ⟨s.map_decode_sampleTracePMF hn.le hne, s.samplePMF_toReal_apply hn.le hne,
      s.sampleTracePMF_expected_work_le hn.le hne hn⟩
  · obtain ⟨_, hcap_act, hcap_n⟩ := s₀.applyWeightUpdates_space_le p hp ht hb₀ updates
    exact ⟨s₀.applyWeightUpdates_weights p updates, s₀.applyWeightUpdates_totalWork_le p updates hn,
      hcap_act, hcap_n⟩
  · exact ⟨s.approx_lt_two_pow_b i, s.totalApprox_lt_two_pow_b,
      s.sigSum_lt_two_pow_two_mul_b hn.le i⟩

/-- Concrete IEEE-64 specialization of `ebus_main_guarantee` (`ieee64ShiftSchedule`, `eMin = -1137`,
`DynArrayPolicy.quarter`, `n < 2 ^ 64`), establishing explicit numerical constants:
total bucket capacity `≤ 2098 + 4 * n`, construction work `≤ 4196 + 4 * n` moves and `≤ 128 * n`
summary updates, worst-case expected sampling work `< 261`, amortized per-update constant `139`,
and `64`-bit / `128`-bit machine-word fit. -/
theorem ieee64_ebus_main_guarantee {n : ℕ} (hn : n < 2 ^ 64) :
    let S := ieee64ShiftSchedule
    let p := DynArrayPolicy.quarter
    (∀ initWeights : Fin n → Option (NormalizedWeight (S.toFloatFormat (-1137))),
      let c := EBUSSampler.ofWeights p S (-1137) initWeights
      c.1.weights = initWeights ∧
        (c.1.table.HasBoundedCapacity p ∧ ∑ i : Fin S.N, c.1.table.cap i ≤ 2098 + 4 * n) ∧
        ((c.2.1 : ℝ) ≤ 4196 + 4 * (n : ℝ) ∧ c.2.2 ≤ 128 * n)) ∧
    (∀ (s : EBUSSampler S (-1137) n) (hne : 0 < activeCount s.weights),
      (s.sampleTracePMF hn.le hne).map (s.sampleTraceDecode hn.le hne) = s.samplePMF hn.le hne ∧
        (∀ j : Fin n, (s.samplePMF hn.le hne j).toReal =
          itemRealWeight (s.weights j) / totalRawWeight s.weights) ∧
        ((s.prepareSample hn.le hne).2 : ℝ) +
          ∑' tr, (s.sampleTracePMF hn.le hne tr).toReal * tr.work < 261) ∧
    (∀ (s₀ : EBUSSampler S (-1137) n), s₀.table.HasBoundedCapacity p →
      ∀ updates : List (Fin n × Option (NormalizedWeight (S.toFloatFormat (-1137)))),
        let res := s₀.applyWeightUpdates p updates
        res.1.weights = updates.foldl (fun w u ↦ Function.update w u.1 u.2) s₀.weights ∧
          (res.2.2 : ℝ) + (res.2.1 : ℝ) + 2 * (updates.length : ℝ) ≤
            multiLevelPotential (1 / 4) s₀.table.bucketBuffer + 139 * (updates.length : ℝ) ∧
          (∑ i : Fin S.N, res.1.table.cap i ≤ 2098 + 4 * activeCount res.1.weights ∧
            ∑ i : Fin S.N, res.1.table.cap i ≤ 2098 + 4 * n)) ∧
    (∀ (s : EBUSSampler S (-1137) n) (i : Fin S.N),
      s.approx i < 2 ^ 64 ∧ s.totalApprox < 2 ^ 64 ∧ s.sigSum i < 2 ^ 128) := by
  have hpos : 0 < DynArrayPolicy.quarter.threshold := by
    rw [DynArrayPolicy.quarter_threshold]; norm_num
  have hnS : n < 2 ^ ieee64ShiftSchedule.b := by rwa [ieee64ShiftSchedule_b]
  obtain ⟨hcon, hsamp, hupd, hword⟩ :=
    ebus_main_guarantee ieee64ShiftSchedule (-1137) DynArrayPolicy.quarter
      DynArrayPolicy.quarter_isEager hpos hnS
  have hceil : Nat.ceil (1 / DynArrayPolicy.quarter.threshold) = 4 := by
    rw [DynArrayPolicy.quarter_threshold,
      show (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hfmt : ieee64ShiftSchedule.toFloatFormat (-1137) = ieee64FloatFormat := by
    rw [← ieee64FloatFormat_eMin, ieee64ShiftSchedule_toFloatFormat]
  refine ⟨fun initWeights ↦ ?_, fun s hne ↦ ?_, fun s₀ hb₀ updates ↦ ?_, fun s i ↦ ?_⟩
  · obtain ⟨hw, ⟨hb, hcap⟩, hmov, hsum⟩ := hcon initWeights
    rw [ieee64ShiftSchedule_N, DynArrayPolicy.quarter_threshold] at hmov
    rw [ieee64ShiftSchedule_b] at hsum
    push_cast at hmov
    rw [show (2098 + 2 * (n : ℝ)) / (1 - 2 * (1 / 4)) = 4196 + 4 * (n : ℝ) by ring] at hmov
    exact ⟨hw, ⟨hb, hcap.trans (le_of_eq (by rw [ieee64ShiftSchedule_N, hceil]))⟩,
      by linarith, by omega⟩
  · obtain ⟨hmap, hexact, hwork⟩ := hsamp s hne
    have hlt : 2 * (ieee64ShiftSchedule.b : ℝ) +
        ebusGoodShiftWorkBound (ieee64ShiftSchedule.toFloatFormat (-1137))
          ieee64ShiftSchedule.K < 261 := by
      rw [ieee64ShiftSchedule_b, hfmt]
      push_cast
      linarith [ieee64_ebusGoodShiftWorkBound_lt]
    exact ⟨hmap, hexact, hwork.trans_lt hlt⟩
  · obtain ⟨hw, hwork, hcap_act, hcap_n⟩ := hupd s₀ hb₀ updates
    rw [ieee64ShiftSchedule_b, DynArrayPolicy.quarter_threshold] at hwork
    exact ⟨hw, by linarith,
      hcap_act.trans (le_of_eq (by rw [ieee64ShiftSchedule_N, hceil])),
      hcap_n.trans (le_of_eq (by rw [ieee64ShiftSchedule_N, hceil]))⟩
  · obtain ⟨h1, h2, h3⟩ := hword s i
    rw [ieee64ShiftSchedule_b] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-! ### Concrete IEEE-64 Dynamic Lifecycle Witness and Proof-Step Remarks -/

section WitnessesAndRemarks

private noncomputable def mkIeee64W (lv s : ℕ) (hlv : lv < 2098) (hs1 : 2 ^ 63 ≤ s)
    (hs2 : s < 2 ^ 64) : NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137)) where
  level := ⟨lv, by rw [ieee64ShiftSchedule.toFloatFormat_N, ieee64ShiftSchedule_N]; exact hlv⟩
  sig := s
  sig_ge := by rw [ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b]; exact hs1
  sig_lt := by rw [ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b]; exact hs2

private noncomputable def dynInitW :
    Fin 4 → Option (NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137)))
  | 0 => some (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num))
  | 1 => some (mkIeee64W 1074 (3 * 2 ^ 62) (by norm_num) (by norm_num) (by norm_num))
  | 2 => some (mkIeee64W 0 (2 ^ 63) (by norm_num) le_rfl (by norm_num))
  | 3 => none

private noncomputable def dynUpdates :
    List (Fin 4 × Option (NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137)))) :=
  [(3, some (mkIeee64W 1075 (2 ^ 63) (by norm_num) le_rfl (by norm_num))),
   (1, some (mkIeee64W 1075 (3 * 2 ^ 62) (by norm_num) (by norm_num) (by norm_num))),
   (2, none)]

/-- Concrete non-degenerate IEEE-64 dynamic lifecycle witness on `Fin 4`: constructs an
`EBUSSampler` via `EBUSSampler.ofWeights`, executes a 3-step dynamic update sequence consisting of
an insertion, a cross-level weight modification, and a deletion, and verifies exact output
probabilities `(1 / 6, 1 / 2, 0, 1 / 3)`, worst-case expected sampling work `< 261`, amortized
update work bound, and total bucket capacity `≤ 2098 + 4 * 4`. -/
theorem exists_ieee64_dynamic_ebus_witness :
    let S := ieee64ShiftSchedule
    let fmt := S.toFloatFormat (-1137)
    let p := DynArrayPolicy.quarter
    let hn : 4 < 2 ^ S.b := by rw [ieee64ShiftSchedule_b]; norm_num
    ∃ (initW : Fin 4 → Option (NormalizedWeight fmt))
      (updates : List (Fin 4 × Option (NormalizedWeight fmt)))
      (hne : 0 < activeCount
        (((EBUSSampler.ofWeights p S (-1137) initW).1.applyWeightUpdates p updates).1.weights)),
      let s₀ := (EBUSSampler.ofWeights p S (-1137) initW).1
      let res := s₀.applyWeightUpdates p updates
      updates.length = 3 ∧
      activeCount res.1.weights = 3 ∧
      (∀ j : Fin 4, (res.1.samplePMF hn.le hne j).toReal =
        itemRealWeight (res.1.weights j) / totalRawWeight res.1.weights) ∧
      (res.1.samplePMF hn.le hne 0).toReal = 1 / 6 ∧
      (res.1.samplePMF hn.le hne 1).toReal = 1 / 2 ∧
      (res.1.samplePMF hn.le hne 2).toReal = 0 ∧
      (res.1.samplePMF hn.le hne 3).toReal = 1 / 3 ∧
      ((res.1.prepareSample hn.le hne).2 : ℝ) +
        ∑' tr, (res.1.sampleTracePMF hn.le hne tr).toReal * tr.work < 261 ∧
      (res.2.2 : ℝ) + (res.2.1 : ℝ) + 2 * (updates.length : ℝ) ≤
        multiLevelPotential (1 / 4) s₀.table.bucketBuffer + 139 * (updates.length : ℝ) ∧
      ∑ i : Fin S.N, res.1.table.cap i ≤ 2098 + 4 * 4 := by
  set S := ieee64ShiftSchedule
  set fmt := S.toFloatFormat (-1137)
  set p := DynArrayPolicy.quarter
  have hn64 : (4 : ℕ) < 2 ^ 64 := by norm_num
  obtain ⟨hcon, hsamp, hupd, _⟩ := ieee64_ebus_main_guarantee hn64
  set s₀ := (EBUSSampler.ofWeights p S (-1137) dynInitW).1
  set res := s₀.applyWeightUpdates p dynUpdates
  obtain ⟨hs₀_w, ⟨hs₀_hb, _⟩, _⟩ := hcon dynInitW
  obtain ⟨hres_w, hres_work, _, hres_cap⟩ := hupd s₀ hs₀_hb dynUpdates
  have hw0 : res.1.weights 0 =
      some (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num)) := by
    rw [hres_w, hs₀_w]; rfl
  have hw1 : res.1.weights 1 =
      some (mkIeee64W 1075 (3 * 2 ^ 62) (by norm_num) (by norm_num) (by norm_num)) := by
    rw [hres_w, hs₀_w]; rfl
  have hw2 : res.1.weights 2 = none := by
    rw [hres_w, hs₀_w]; rfl
  have hw3 : res.1.weights 3 =
      some (mkIeee64W 1075 (2 ^ 63) (by norm_num) le_rfl (by norm_num)) := by
    rw [hres_w, hs₀_w]; rfl
  have hact : activeCount res.1.weights = 3 := by
    rw [activeCount_def, show (Finset.univ.filter fun j : Fin 4 ↦ (res.1.weights j).isSome) =
        {0, 1, 3} by
      ext j; fin_cases j <;> simp [hw0, hw1, hw2, hw3]]
    decide
  have hne : 0 < activeCount res.1.weights := by omega
  obtain ⟨_, hexact, hwork_lt⟩ := hsamp res.1 hne
  have hr0 : itemRealWeight (res.1.weights 0) = 1 := by
    rw [hw0, itemRealWeight_some, NormalizedWeight.realVal_def, NormalizedWeight.exp_def,
      FloatFormat.levelExp_def, S.toFloatFormat_eMin]
    dsimp [mkIeee64W]; norm_num
  have hr1 : itemRealWeight (res.1.weights 1) = 3 := by
    rw [hw1, itemRealWeight_some, NormalizedWeight.realVal_def, NormalizedWeight.exp_def,
      FloatFormat.levelExp_def, S.toFloatFormat_eMin]
    dsimp [mkIeee64W]; norm_num
  have hr2 : itemRealWeight (res.1.weights 2) = 0 := by
    rw [hw2, itemRealWeight_none]
  have hr3 : itemRealWeight (res.1.weights 3) = 2 := by
    rw [hw3, itemRealWeight_some, NormalizedWeight.realVal_def, NormalizedWeight.exp_def,
      FloatFormat.levelExp_def, S.toFloatFormat_eMin]
    dsimp [mkIeee64W]; norm_num
  have htot : totalRawWeight res.1.weights = 6 := by
    rw [totalRawWeight_eq_sum_items, Fin.sum_univ_four, hr0, hr1, hr2, hr3]; norm_num
  refine ⟨dynInitW, dynUpdates, hne, rfl, hact, hexact, ?_, ?_, ?_, ?_, hwork_lt, hres_work,
    hres_cap⟩
  · rw [hexact 0, hr0, htot]
  · rw [hexact 1, hr1, htot]; norm_num
  · rw [hexact 2, hr2, htot]; norm_num
  · rw [hexact 3, hr3, htot]; norm_num

private def termDigitWeights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)
  | 0 => some ⟨⟨1009, by decide⟩, 2 ^ 63, by decide, by decide⟩
  | 1 => some ⟨⟨1009, by decide⟩, 2 ^ 63, by decide, by decide⟩

/-- Concrete IEEE-64 witness (`b = 64`, `SS_ℓ = 2 ^ 64` across two items of significand `2 ^ 63` in
level `ℓ = -128`, shift `G = 0`) showing that `M_ℓ = SS_ℓ * 2 ^ (G + ℓ) = 2 ^ (-64)` already
satisfies `M_ℓ * (2 ^ 64) ^ 1 = 1 ∈ ℤ` (`D = 1`), yet after `1` step of `s ← s + b` from
`s₀ = -128` one still has `s₁ = -64 < 0` (`¬ (0 ≤ s₁)`), so `dyadicMinDigits 64 (-128) = 2` is
the exact `0 ≤ s` termination horizon while the acceptance probability equals `Int.fract M_ℓ`. -/
theorem exists_min_terminating_digit_s_neg :
    ∃ (weights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)),
      let ℓ : ℤ := -128
      let G : ℤ := 0
      let M_ℓ : ℝ := levelExactWeight weights ℓ * (2 : ℝ) ^ G
      levelSigSum weights ℓ = 2 ^ 64 ∧
      M_ℓ = (2 : ℝ) ^ (-64 : ℤ) ∧
      M_ℓ * (((2 ^ ieee64FloatFormat.b : ℕ) : ℝ) ^ (1 : ℕ)) = ((1 : ℤ) : ℝ) ∧
      ¬ (0 ≤ G + ℓ + (ieee64FloatFormat.b : ℤ)) ∧
      ProbabilityTheory.dyadicMinDigits ieee64FloatFormat.b (G + ℓ) = 2 ∧
      0 ≤ (G + ℓ) + ((ProbabilityTheory.dyadicMinDigits ieee64FloatFormat.b (G + ℓ) *
        ieee64FloatFormat.b : ℕ) : ℤ) ∧
      (((boundaryRefinementPMF ieee64FloatFormat.b ieee64FloatFormat.hb
          (levelSigSum weights ℓ) (G + ℓ)).map Prod.fst) true).toReal = Int.fract M_ℓ := by
  refine ⟨termDigitWeights, ?_⟩
  have hexp : ieee64FloatFormat.levelExp ⟨1009, by decide⟩ = -128 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hss : levelSigSum termDigitWeights (-128) = 2 ^ 64 := by
    rw [levelSigSum_def, Fin.sum_univ_two]
    dsimp [termDigitWeights]
    simp only [NormalizedWeight.exp_def, hexp, ↓reduceIte]
  have hM : levelExactWeight termDigitWeights (-128) * (2 : ℝ) ^ (0 : ℤ) =
      (2 : ℝ) ^ (-64 : ℤ) := by
    rw [levelExactWeight_def, hss]
    norm_num
  have hd : ProbabilityTheory.dyadicMinDigits ieee64FloatFormat.b (0 + (-128)) = 2 := by
    rw [ieee64FloatFormat_b]; decide
  refine ⟨hss, hM, ?_, ?_, hd, ?_,
    toReal_map_fst_boundaryRefinementPMF_true termDigitWeights 0 (-128)⟩
  · rw [hM, ieee64FloatFormat_b]; norm_num
  · rw [ieee64FloatFormat_b]; norm_num
  · rw [hd, ieee64FloatFormat_b]; norm_num

private noncomputable def eagerUnsafeOld :
    Fin 2 → Option (NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137)))
  | 0 => some (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num))
  | 1 => none

/-- Concrete IEEE-64 single-insertion witness (`ieee64ShiftSchedule`, `eMin = -1137`, `G = 63`,
level `ℓ = -63`) where `weights_old` is safe at `G`, inserting one item at level `ℓ` triggers an
eager downward shift `G' = eagerUpdateShift ieee64ShiftSchedule weights_new G ℓ < G` so
`max G G' = G`, and `weights_new` overflows at `max G G'` (`¬ IsSafeShift _ weights_new (max G G')`,
`2 ^ 64 ≤ totalApproxWeight weights_new G`), while `card_approxLevelWeight_ne_eagerDecrease` still
bounds the number of updated level summaries by `2 * 64 = 128`. -/
theorem exists_eagerDecrease_old_shift_post_insertion_unsafe :
    let S := ieee64ShiftSchedule
    let fmt := S.toFloatFormat (-1137)
    ∃ (weights_old weights_new : Fin 2 → Option (NormalizedWeight fmt))
      (w_ins : NormalizedWeight fmt) (G : ℤ),
      let ℓ := w_ins.exp
      let G' := eagerUpdateShift S weights_new G ℓ
      weights_old 1 = none ∧
      weights_new = Function.update weights_old 1 (some w_ins) ∧
      IsSafeShift fmt weights_old G ∧
      G' < G ∧
      max G G' = G ∧
      2 ^ 64 ≤ totalApproxWeight weights_new G ∧
      ¬ IsSafeShift fmt weights_new (max G G') ∧
      IsSafeShift fmt weights_new G' ∧
      (Finset.univ.filter fun i : Fin fmt.N ↦
        approxLevelWeight weights_old G (fmt.levelExp i) ≠
          approxLevelWeight weights_new G' (fmt.levelExp i)).card ≤ 128 := by
  set S := ieee64ShiftSchedule
  set fmt := S.toFloatFormat (-1137)
  let w_ins : NormalizedWeight fmt := mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num)
  let weights_new := Function.update eagerUnsafeOld 1 (some w_ins)
  have hN1074 : 1074 < fmt.N := by
    rw [S.toFloatFormat_N, ieee64ShiftSchedule_N]; norm_num
  let i₀ : Fin fmt.N := ⟨1074, hN1074⟩
  have hexp : fmt.levelExp i₀ = -63 := by
    rw [FloatFormat.levelExp_def, S.toFloatFormat_eMin]; dsimp [i₀]
  have hw_exp : w_ins.exp = -63 := by
    rw [NormalizedWeight.exp_def]; exact hexp
  have hmk_exp : (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num)).exp =
      fmt.levelExp i₀ := by
    rw [NormalizedWeight.exp_def, FloatFormat.levelExp_def,
      ieee64ShiftSchedule.toFloatFormat_eMin, hexp]; rfl
  have hmk_sig : (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num)).sig = 2 ^ 63 := rfl
  have h0_def : eagerUnsafeOld 0 =
      some (mkIeee64W 1074 (2 ^ 63) (by norm_num) le_rfl (by norm_num)) := rfl
  have h1_def : eagerUnsafeOld 1 = none := rfl
  have hss_old : ∀ i : Fin fmt.N, levelSigSum eagerUnsafeOld (fmt.levelExp i) =
      if i = i₀ then 2 ^ 63 else 0 := fun i ↦ by
    rw [levelSigSum_def, Fin.sum_univ_two, h0_def, h1_def, itemLevelSig_some, itemLevelSig_none,
      add_zero]
    simp only [hmk_exp, hmk_sig, FloatFormat.levelExp_inj, eq_comm]
  have hss_new : ∀ i : Fin fmt.N, levelSigSum weights_new (fmt.levelExp i) =
      if i = i₀ then 2 ^ 64 else 0 := fun i ↦ by
    rw [levelSigSum_def, Fin.sum_univ_two]
    have h0 : weights_new 0 = eagerUnsafeOld 0 := by dsimp [weights_new]; simp
    have h1 : weights_new 1 = some w_ins := by dsimp [weights_new]; simp
    rw [h0, h1, h0_def, itemLevelSig_some]
    simp only [hmk_exp, hmk_sig, FloatFormat.levelExp_inj]
    by_cases hi : i = i₀ <;> simp [hi, eq_comm]
  have hother : ∀ r ≠ w_ins.exp, levelSigSum weights_new r = levelSigSum eagerUnsafeOld r := by
    intro r hr
    by_cases hmem : ∃ i : Fin fmt.N, fmt.levelExp i = r
    · obtain ⟨i, rfl⟩ := hmem
      have hi : i ≠ i₀ := fun h ↦ hr (by rw [h, hexp, hw_exp])
      rw [hss_new i, hss_old i, ite_eq_right_iff.mpr fun h ↦ False.elim (hi h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
    · push Not at hmem
      have hzero : ∀ w : Fin 2 → Option (NormalizedWeight fmt), levelSigSum w r = 0 := fun w ↦ by
        rw [levelSigSum_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        cases hwj : w j with
        | none => simp
        | some wv =>
          rw [itemLevelSig_some, NormalizedWeight.exp_def]
          exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hmem wv.level heq)
      rw [hzero, hzero]
  have hA_old : totalApproxWeight eagerUnsafeOld 63 = 2 ^ 63 + 1 := by
    rw [totalApproxWeight_def, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [approxLevelWeight_eq_zero_iff, hss_old i]; simp [hi])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      approxLevelWeight_eq_of_sigSum_pos 63 (by rw [hss_old i₀]; simp),
      levelExactWeight_def, hss_old i₀, hexp]
    simp only [↓reduceIte]
    have hfl : ⌊((2 ^ 63 : ℕ) : ℝ) * (2 : ℝ) ^ (-63 : ℤ) * (2 : ℝ) ^ (63 : ℤ)⌋ = 2 ^ 63 := by
      norm_num
    rw [hfl]; norm_num
  have hA_new_i0 : approxLevelWeight weights_new 63 (-63) = 2 ^ 64 + 1 := by
    rw [← hexp, approxLevelWeight_eq_of_sigSum_pos 63 (by rw [hss_new i₀]; simp),
      levelExactWeight_def, hss_new i₀, hexp]
    simp only [↓reduceIte]
    have hfl : ⌊((2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ (-63 : ℤ) * (2 : ℝ) ^ (63 : ℤ)⌋ = 2 ^ 64 := by
      norm_num
    rw [hfl]; norm_num
  have hA_new : totalApproxWeight weights_new 63 = 2 ^ 64 + 1 := by
    rw [totalApproxWeight_def, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [approxLevelWeight_eq_zero_iff, hss_new i]; simp [hi])
      (fun h ↦ False.elim (h (Finset.mem_univ _))), hexp, hA_new_i0]
  have hsafe_old : IsSafeShift fmt eagerUnsafeOld 63 := by
    rw [isSafeShift_iff, hA_old, S.toFloatFormat_b, ieee64ShiftSchedule_b]; norm_num
  set G' := eagerUpdateShift S weights_new 63 w_ins.exp
  have hG'_val : G' = 47 := by
    dsimp only [G']
    rw [eagerUpdateShift_def, hw_exp, hA_new_i0, ieee64ShiftSchedule_b,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by norm_num)),
      ← hexp, hss_new i₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), hexp,
      levelOverflowShift_def, ieee64ShiftSchedule_R, show Nat.log 2 (2 ^ 64) = 64 by decide]
    norm_num
  have hG'_lt : G' < 63 := by omega
  have hmax : max (63 : ℤ) G' = 63 := max_eq_left hG'_lt.le
  have hsafe_new : IsSafeShift fmt weights_new G' :=
    eagerUpdateShift_isSafe S hsafe_old fun r hr ↦ (hother r hr).le
  have hact_new : activeCount weights_new < 2 ^ fmt.b := by
    rw [activeCount_def, S.toFloatFormat_b, ieee64ShiftSchedule_b]
    exact lt_of_le_of_lt (Finset.card_le_univ _) (by norm_num)
  have hcard := card_approxLevelWeight_ne_eagerDecrease eagerUnsafeOld weights_new
    hsafe_old hG'_lt.le hact_new hother
  rw [S.toFloatFormat_b, ieee64ShiftSchedule_b] at hcard
  refine ⟨eagerUnsafeOld, weights_new, w_ins, 63, rfl, rfl, hsafe_old, hG'_lt, hmax,
    by omega, ?_, hsafe_new, by omega⟩
  rw [hmax, isSafeShift_iff, hA_new, S.toFloatFormat_b, ieee64ShiftSchedule_b]
  norm_num

end WitnessesAndRemarks

end Papers.arxiv_2506_14062
