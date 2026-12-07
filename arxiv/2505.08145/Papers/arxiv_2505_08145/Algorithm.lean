module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_08145.SystemModel

import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Intra-Layer Schedule and Sequential Iteration Sample Spaces

This module formalizes the mixed-radix intra-layer iteration schedule and sequential `Fin m → R`
product-measure combinators for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.totalLocalSteps`, `prefixSteps`, `IntraIndex`, `lexIndex`, `lexEquiv`:
  mixed-radix intra-layer schedule combinatorics, bijection onto `Fin (totalLocalSteps τ)`, and
  linear-index summation identities.
* `Papers.arxiv_2505_08145.LoopSample`, `loopSampleMeasure`, `runLoopSteps`, `loopSamplePrefix`,
  `loopSampleStepAt`, `loopIntermediate`, `runLoopSteps_sub_eq_sum`: sequential sample-space
  combinator, prefix and step-coordinate projections, measure-preservation lemmas, and telescoping
  trajectory decomposition.

## Source correspondence

* Section III, Remark 2 (`Intra-layer schedule`): `totalLocalSteps`, `prefixSteps`, `IntraIndex`,
  `lexIndex`, `lexEquiv`, `sum_lexIndex_eq`, `sum_cast_lexIndex_eq`.
* Appendix A (`Proof of Theorem 1`, nested sequential step unrolling): `LoopSample`,
  `loopSampleMeasure`, `runLoopSteps`, `loopSamplePrefix`, `loopSampleStepAt`, `loopIntermediate`,
  `runLoopSteps_sub_eq_sum`, `loopIntermediate_sub_eq_sum`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2505_08145

/-! ### Intra-Layer Schedule and Mixed-Radix Combinatorics -/

section IntraLayerSchedule

variable {N : ℕ}

/-- Total number of local gradient updates $\prod_{m=0}^{N-1} \tau_m$ performed per device during
one global round. -/
@[expose]
def totalLocalSteps (τ : Fin N → ℕ) : ℕ :=
  ∏ m : Fin N, τ m

theorem totalLocalSteps_def (τ : Fin N → ℕ) :
    totalLocalSteps τ = ∏ m : Fin N, τ m :=
  rfl

/-- Positivity of `totalLocalSteps τ` whenever every layer runs at least one iteration. -/
theorem totalLocalSteps_pos {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) :
    0 < totalLocalSteps τ :=
  Finset.prod_pos fun m _ ↦ hτ m

/-- Positivity of `totalLocalSteps τ` cast to `ℝ`. -/
theorem cast_totalLocalSteps_pos {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) :
    (0 : ℝ) < (totalLocalSteps τ : ℝ) :=
  Nat.cast_pos.mpr (totalLocalSteps_pos hτ)

/-- Prefix product $\prod_{m < k} \tau_m$ of iteration counts below layer `k`. -/
@[expose]
def prefixSteps (τ : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < k), τ m

theorem prefixSteps_def (τ : Fin N → ℕ) (k : ℕ) :
    prefixSteps τ k = ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < k), τ m :=
  rfl

@[simp, grind =]
theorem prefixSteps_zero (τ : Fin N → ℕ) :
    prefixSteps τ 0 = 1 := by
  simp [prefixSteps]

/-- Multiplicative step identity `prefixSteps τ (m.val + 1) = prefixSteps τ m.val * τ m`. -/
theorem prefixSteps_succ (τ : Fin N → ℕ) (m : Fin N) :
    prefixSteps τ (m.val + 1) = prefixSteps τ m.val * τ m := by
  have hsplit :
      Finset.univ.filter (fun j : Fin N ↦ j.val < m.val + 1) =
        insert m (Finset.univ.filter (fun j : Fin N ↦ j.val < m.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hm_notin : m ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m.val) := by
    simp
  rw [prefixSteps_def, hsplit, Finset.prod_insert hm_notin, mul_comm, prefixSteps_def]

/-- For `N ≤ k`, `prefixSteps τ k` covers all layers and equals `totalLocalSteps τ`. -/
theorem prefixSteps_ge (τ : Fin N → ℕ) {k : ℕ} (hk : N ≤ k) :
    prefixSteps τ k = totalLocalSteps τ := by
  have huniv : Finset.univ.filter (fun m : Fin N ↦ m.val < k) = Finset.univ := by
    ext m
    simp [lt_of_lt_of_le m.isLt hk]
  rw [prefixSteps_def, huniv, totalLocalSteps_def]

/-- Positivity of `prefixSteps τ k` whenever every layer runs at least one iteration. -/
theorem prefixSteps_pos {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) (k : ℕ) :
    0 < prefixSteps τ k :=
  Finset.prod_pos fun m _ ↦ hτ m

/-- Tuple of intra-layer iteration indices $(t_0, \dots, t_{N-1})$ with $t_m < \tau_m$. -/
@[expose]
def IntraIndex (τ : Fin N → ℕ) : Type :=
  ∀ m : Fin N, Fin (τ m)

instance instFintypeIntraIndex (τ : Fin N → ℕ) : Fintype (IntraIndex τ) :=
  Pi.instFintype

instance instDecidableEqIntraIndex (τ : Fin N → ℕ) : DecidableEq (IntraIndex τ) :=
  inferInstanceAs (DecidableEq (∀ m : Fin N, Fin (τ m)))

/-- Total cardinality of `IntraIndex τ` equals `totalLocalSteps τ`. -/
theorem card_intraIndex (τ : Fin N → ℕ) :
    Fintype.card (IntraIndex τ) = totalLocalSteps τ := by
  change Fintype.card (∀ m : Fin N, Fin (τ m)) = _
  simp [totalLocalSteps_def]

/-- Mixed-radix linear index $\sum_{m=0}^{N-1} t_m \prod_{j < m} \tau_j$ of an intra-layer
index tuple `idx`. -/
@[expose]
def lexIndex {τ : Fin N → ℕ} (idx : IntraIndex τ) : ℕ :=
  ∑ m : Fin N, (idx m).val * prefixSteps τ m.val

theorem lexIndex_def {τ : Fin N → ℕ} (idx : IntraIndex τ) :
    lexIndex idx = ∑ m : Fin N, (idx m).val * prefixSteps τ m.val :=
  rfl

private theorem prefix_lex_sum_lt {τ : Fin N → ℕ} (idx : IntraIndex τ) :
    ∀ k : ℕ,
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < k),
          (idx m).val * prefixSteps τ m.val <
        prefixSteps τ k
  | 0 => by
    simp
  | k + 1 => by
    by_cases hk : k < N
    · let m₀ : Fin N := ⟨k, hk⟩
      have hsplit :
          Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1) =
            insert m₀ (Finset.univ.filter (fun j : Fin N ↦ j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change j.val < k + 1 ↔ j.val = k ∨ j.val < k
        omega
      have hm₀_notin : m₀ ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by
        simp [m₀]
      have ih := prefix_lex_sum_lt idx k
      have hm₀_lt : (idx m₀).val + 1 ≤ τ m₀ := (idx m₀).isLt
      rw [hsplit, Finset.sum_insert hm₀_notin, prefixSteps_succ τ m₀]
      calc
        (idx m₀).val * prefixSteps τ m₀.val +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k),
              (idx j).val * prefixSteps τ j.val
          < (idx m₀).val * prefixSteps τ k + prefixSteps τ k := Nat.add_lt_add_left ih _
        _ = ((idx m₀).val + 1) * prefixSteps τ k := by ring
        _ ≤ τ m₀ * prefixSteps τ k := Nat.mul_le_mul_right _ hm₀_lt
        _ = prefixSteps τ k * τ m₀ := mul_comm _ _
    · have hsame :
          Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1) =
            Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj : j.val < N := j.isLt
        omega
      have hpre : prefixSteps τ (k + 1) = prefixSteps τ k := by
        rw [prefixSteps_ge τ (by omega), prefixSteps_ge τ (by omega)]
      rw [hsame, hpre]
      exact prefix_lex_sum_lt idx k

/-- Every mixed-radix linear index `lexIndex idx` is strictly bounded by `totalLocalSteps τ`. -/
theorem lexIndex_lt_totalLocalSteps {τ : Fin N → ℕ} (_hτ : ∀ m, 0 < τ m)
    (idx : IntraIndex τ) :
    lexIndex idx < totalLocalSteps τ := by
  have huniv : Finset.univ.filter (fun m : Fin N ↦ m.val < N) = Finset.univ := by
    ext m
    simp
  rw [lexIndex_def, ← prefixSteps_ge τ (le_rfl : N ≤ N), ← huniv]
  exact prefix_lex_sum_lt idx N

/-- Injectivity of `lexIndex` on `IntraIndex τ`. -/
theorem lexIndex_injective {τ : Fin N → ℕ} :
    Function.Injective (lexIndex (τ := τ)) := by
  classical
  intro idx₁ idx₂ h
  by_contra hne
  have hex : ∃ m : Fin N, idx₁ m ≠ idx₂ m := by
    by_contra hnone
    push Not at hnone
    exact hne (funext hnone)
  let S : Finset (Fin N) := Finset.univ.filter (fun m ↦ idx₁ m ≠ idx₂ m)
  have hS : S.Nonempty := by
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let m₀ : Fin N := S.max' hS
  have hm₀_mem : m₀ ∈ S := S.max'_mem hS
  have hm₀_ne : idx₁ m₀ ≠ idx₂ m₀ := (Finset.mem_filter.mp hm₀_mem).2
  have hgt_eq : ∀ j : Fin N, m₀ < j → idx₁ j = idx₂ j := by
    intro j hj
    by_contra hjne
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    exact absurd (S.le_max' j hjS) (not_le_of_gt hj)
  have hpart : ∀ idx : IntraIndex τ,
      lexIndex idx =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m₀.val),
            (idx j).val * prefixSteps τ j.val) +
          (idx m₀).val * prefixSteps τ m₀.val +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ m₀ < j),
            (idx j).val * prefixSteps τ j.val := by
    intro idx
    rw [lexIndex_def]
    have hsplit1 :
        (Finset.univ : Finset (Fin N)) =
          Finset.univ.filter (fun j : Fin N ↦ j ≤ m₀) ∪
            Finset.univ.filter (fun j : Fin N ↦ m₀ < j) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt j m₀
    have hdisj1 :
        Disjoint (Finset.univ.filter (fun j : Fin N ↦ j ≤ m₀))
          (Finset.univ.filter (fun j : Fin N ↦ m₀ < j)) := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact absurd hj₂ (not_lt_of_ge hj₁)
    have hsplit2 :
        Finset.univ.filter (fun j : Fin N ↦ j ≤ m₀) =
          insert m₀ (Finset.univ.filter (fun j : Fin N ↦ j.val < m₀.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def]
      omega
    have hm₀_notin : m₀ ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < m₀.val) := by
      simp
    nth_rw 1 [hsplit1]
    rw [Finset.sum_union hdisj1, hsplit2, Finset.sum_insert hm₀_notin]
    ring
  have htail :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ m₀ < j),
          (idx₁ j).val * prefixSteps τ j.val) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ m₀ < j),
          (idx₂ j).val * prefixSteps τ j.val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hgt_eq j (Finset.mem_filter.mp hj).2]
  have heq_sub :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m₀.val),
          (idx₁ j).val * prefixSteps τ j.val) + (idx₁ m₀).val * prefixSteps τ m₀.val =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m₀.val),
          (idx₂ j).val * prefixSteps τ j.val) + (idx₂ m₀).val * prefixSteps τ m₀.val := by
    have hp1 := hpart idx₁
    have hp2 := hpart idx₂
    omega
  have hlt1 := prefix_lex_sum_lt idx₁ m₀.val
  have hlt2 := prefix_lex_sum_lt idx₂ m₀.val
  have hval_ne : (idx₁ m₀).val ≠ (idx₂ m₀).val := fun hval ↦ hm₀_ne (Fin.ext hval)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hstep : (idx₁ m₀).val + 1 ≤ (idx₂ m₀).val := hlt
    have hmul :
        (idx₁ m₀).val * prefixSteps τ m₀.val + prefixSteps τ m₀.val ≤
          (idx₂ m₀).val * prefixSteps τ m₀.val := by
      calc
        (idx₁ m₀).val * prefixSteps τ m₀.val + prefixSteps τ m₀.val
          = ((idx₁ m₀).val + 1) * prefixSteps τ m₀.val := by ring
        _ ≤ (idx₂ m₀).val * prefixSteps τ m₀.val := Nat.mul_le_mul_right _ hstep
    omega
  · have hstep : (idx₂ m₀).val + 1 ≤ (idx₁ m₀).val := hgt
    have hmul :
        (idx₂ m₀).val * prefixSteps τ m₀.val + prefixSteps τ m₀.val ≤
          (idx₁ m₀).val * prefixSteps τ m₀.val := by
      calc
        (idx₂ m₀).val * prefixSteps τ m₀.val + prefixSteps τ m₀.val
          = ((idx₂ m₀).val + 1) * prefixSteps τ m₀.val := by ring
        _ ≤ (idx₁ m₀).val * prefixSteps τ m₀.val := Nat.mul_le_mul_right _ hstep
    omega

/-- Bijection between `IntraIndex τ` and `Fin (totalLocalSteps τ)` induced by `lexIndex`. -/
@[expose]
noncomputable def lexEquiv {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) :
    IntraIndex τ ≃ Fin (totalLocalSteps τ) :=
  let f : IntraIndex τ → Fin (totalLocalSteps τ) :=
    fun idx ↦ ⟨lexIndex idx, lexIndex_lt_totalLocalSteps hτ idx⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    lexIndex_injective (congrArg Fin.val h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [card_intraIndex, Fintype.card_fin]⟩
  Equiv.ofBijective f hbij

@[simp, grind =]
theorem lexEquiv_apply_val {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) (idx : IntraIndex τ) :
    (lexEquiv hτ idx).val = lexIndex idx :=
  rfl

/-- Sum of `lexIndex idx` over all `idx : IntraIndex τ`. -/
theorem sum_lexIndex_eq {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) :
    ∑ idx : IntraIndex τ, lexIndex idx = totalLocalSteps τ * (totalLocalSteps τ - 1) / 2 := by
  have hrew :
      (∑ idx : IntraIndex τ, lexIndex idx) =
        ∑ k : Fin (totalLocalSteps τ), (k.val : ℕ) := by
    refine Fintype.sum_equiv (lexEquiv hτ) _ _ fun idx ↦ ?_
    rfl
  rw [hrew, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id]

/-- Real-valued sum of `(lexIndex idx : ℝ)` over all `idx : IntraIndex τ`. -/
theorem sum_cast_lexIndex_eq {τ : Fin N → ℕ} (hτ : ∀ m, 0 < τ m) :
    ∑ idx : IntraIndex τ, (lexIndex idx : ℝ) =
      (totalLocalSteps τ : ℝ) * ((totalLocalSteps τ : ℝ) - 1) / 2 := by
  have hnat := sum_lexIndex_eq hτ
  have hpos : 0 < totalLocalSteps τ := totalLocalSteps_pos hτ
  have hdvd : 2 ∣ totalLocalSteps τ * (totalLocalSteps τ - 1) := by
    rcases Nat.even_or_odd (totalLocalSteps τ) with heven | hodd
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp heven) _
    · have heven_sub : Even (totalLocalSteps τ - 1) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp heven_sub) _
  have hcast :
      (∑ idx : IntraIndex τ, (lexIndex idx : ℝ)) =
        ((totalLocalSteps τ * (totalLocalSteps τ - 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hnat]
  rw [hcast, Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  simp

end IntraLayerSchedule

/-! ### Sequential Iteration Sample Spaces and Telescoping Combinators -/

section SequentialLoop

universe u v

/-- Sequential sample space for `m` steps drawing i.i.d. randomness from `μ : Measure R`,
represented canonically as `Fin m → R`. -/
abbrev LoopSample (R : Type u) (m : ℕ) : Type u :=
  Fin m → R

/-- Product probability measure `Measure.pi (fun _ : Fin m ↦ μ)` on `LoopSample R m`. -/
@[expose]
noncomputable def loopSampleMeasure {R : Type u} [MeasurableSpace R]
    (μ : Measure R) (m : ℕ) : Measure (LoopSample R m) :=
  Measure.pi fun _ : Fin m ↦ μ

theorem loopSampleMeasure_def {R : Type u} [MeasurableSpace R] (μ : Measure R) (m : ℕ) :
    loopSampleMeasure μ m = Measure.pi fun _ : Fin m ↦ μ :=
  rfl

/-- `loopSampleMeasure μ m` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureLoopSampleMeasure {R : Type u} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (loopSampleMeasure μ m) := by
  rw [loopSampleMeasure_def]
  infer_instance

/-- Sequential state transition over `m` steps starting from `x₀ : α`, applying `stepFn (ω r)`
in chronological order `r = 0, …, m - 1`. -/
@[expose]
def runLoopSteps {R : Type u} {α : Type v} (stepFn : R → α → α) :
    ∀ (m : ℕ), (Fin m → R) → α → α
  | 0, _, x₀ => x₀
  | m + 1, ω, x₀ => stepFn (ω (Fin.last m)) (runLoopSteps stepFn m (Fin.init ω) x₀)

@[simp]
theorem runLoopSteps_zero {R : Type u} {α : Type v} (stepFn : R → α → α)
    (ω : Fin 0 → R) (x₀ : α) :
    runLoopSteps stepFn 0 ω x₀ = x₀ :=
  rfl

@[simp]
theorem runLoopSteps_succ {R : Type u} {α : Type v} (stepFn : R → α → α)
    (m : ℕ) (ω : Fin (m + 1) → R) (x₀ : α) :
    runLoopSteps stepFn (m + 1) ω x₀ =
      stepFn (ω (Fin.last m)) (runLoopSteps stepFn m (Fin.init ω) x₀) :=
  rfl

/-- Step-`r` evaluation along `Fin.snoc` uses `runLoopSteps` on the initial `m` steps followed by
the appended sample `rLast`. -/
theorem runLoopSteps_snoc {R : Type u} {α : Type v} (stepFn : R → α → α)
    (m : ℕ) (ω : Fin m → R) (rLast : R) (x₀ : α) :
    runLoopSteps stepFn (m + 1) (Fin.snoc ω rLast) x₀ =
      stepFn rLast (runLoopSteps stepFn m ω x₀) := by
  simp [runLoopSteps_succ, Fin.snoc_last, Fin.init_snoc]

/-- Prefix projection from `Fin m → R` to `Fin k → R` for `k ≤ m` via `Fin.castLE`. -/
@[expose]
def loopSamplePrefix {R : Type u} {k m : ℕ} (h : k ≤ m) (ω : Fin m → R) : Fin k → R :=
  fun j ↦ ω (Fin.castLE h j)

theorem loopSamplePrefix_def {R : Type u} {k m : ℕ} (h : k ≤ m) (ω : Fin m → R) :
    loopSamplePrefix h ω = fun j ↦ ω (Fin.castLE h j) :=
  rfl

@[simp]
theorem loopSamplePrefix_apply {R : Type u} {k m : ℕ} (h : k ≤ m) (ω : Fin m → R) (j : Fin k) :
    loopSamplePrefix h ω j = ω (Fin.castLE h j) :=
  rfl

@[simp]
theorem loopSamplePrefix_rfl {R : Type u} {m : ℕ} (ω : Fin m → R) :
    loopSamplePrefix (le_rfl : m ≤ m) ω = ω := by
  ext j
  simp

/-- `loopSamplePrefix` is independent of the exact proof `h : k ≤ m`. -/
theorem loopSamplePrefix_proof_irrel {R : Type u} {k m : ℕ} (h₁ h₂ : k ≤ m) (ω : Fin m → R) :
    loopSamplePrefix h₁ ω = loopSamplePrefix h₂ ω :=
  rfl

@[simp]
theorem loopSamplePrefix_le_succ {R : Type u} {m : ℕ} (ω : Fin (m + 1) → R) :
    loopSamplePrefix (Nat.le_succ m) ω = Fin.init ω := by
  ext j
  rfl

/-- Functoriality of `loopSamplePrefix` along `k ≤ l ≤ m`. -/
theorem loopSamplePrefix_trans {R : Type u} {m l k : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (ω : Fin m → R) :
    loopSamplePrefix hkl (loopSamplePrefix hlm ω) = loopSamplePrefix (hkl.trans hlm) ω := by
  ext j
  simp [loopSamplePrefix_apply]

/-- Measurability of `loopSamplePrefix h : (Fin m → R) → (Fin k → R)`. -/
theorem measurable_loopSamplePrefix {R : Type u} [MeasurableSpace R] {k m : ℕ} (h : k ≤ m) :
    Measurable (loopSamplePrefix (R := R) h) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j)

open TauCeti (measurePreserving_pi_comp_embedding) in
/-- Pushing `loopSampleMeasure μ m` forward by `loopSamplePrefix h` yields `loopSampleMeasure μ k`.
-/
theorem measurePreserving_loopSamplePrefix {R : Type u} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] {k m : ℕ} (h : k ≤ m) :
    MeasurePreserving (loopSamplePrefix (R := R) h)
      (loopSampleMeasure μ m) (loopSampleMeasure μ k) := by
  have hfun : loopSamplePrefix (R := R) h = fun (ω : Fin m → R) (j : Fin k) ↦
      ω (Fin.castLEEmb h j) := rfl
  refine ⟨measurable_loopSamplePrefix h, ?_⟩
  rw [hfun, loopSampleMeasure_def, loopSampleMeasure_def]
  exact (measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ μ) (Fin.castLEEmb h)).map_eq

/-- Extracting the `r`-th step randomness (`r < m`) from `ω : Fin m → R`. -/
@[expose]
def loopSampleStepAt {R : Type u} {m : ℕ} (r : ℕ) (hr : r < m) (ω : Fin m → R) : R :=
  ω ⟨r, hr⟩

theorem loopSampleStepAt_def {R : Type u} {m : ℕ} (r : ℕ) (hr : r < m) (ω : Fin m → R) :
    loopSampleStepAt r hr ω = ω ⟨r, hr⟩ :=
  rfl

@[simp]
theorem loopSampleStepAt_apply {R : Type u} {m : ℕ} (r : ℕ) (hr : r < m) (ω : Fin m → R) :
    loopSampleStepAt r hr ω = ω ⟨r, hr⟩ :=
  rfl

/-- At step `k ≤ m`, `loopSamplePrefix` followed by `loopSampleStepAt` coincides with
`loopSampleStepAt` on the full trace whenever `r < k`. -/
theorem loopSampleStepAt_loopSamplePrefix {R : Type u} {m k r : ℕ} (hrk : r < k) (hkm : k ≤ m)
    (ω : Fin m → R) :
    loopSampleStepAt r hrk (loopSamplePrefix hkm ω) =
      loopSampleStepAt r (lt_of_lt_of_le hrk hkm) ω :=
  rfl

/-- Measurability of `loopSampleStepAt r hr : (Fin m → R) → R`. -/
theorem measurable_loopSampleStepAt {R : Type u} [MeasurableSpace R] {m r : ℕ} (hr : r < m) :
    Measurable (loopSampleStepAt (R := R) r hr) :=
  measurable_pi_apply (⟨r, hr⟩ : Fin m)

/-- Pushing `loopSampleMeasure μ m` forward by `loopSampleStepAt r hr` yields `μ`. -/
theorem measurePreserving_loopSampleStepAt {R : Type u} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] {m r : ℕ} (hr : r < m) :
    MeasurePreserving (loopSampleStepAt (R := R) r hr) (loopSampleMeasure μ m) μ := by
  rw [loopSampleMeasure_def]
  exact measurePreserving_eval (fun _ : Fin m ↦ μ) (⟨r, hr⟩ : Fin m)

/-- Paired intermediate prefix-and-step projection `ω ↦ (loopSamplePrefix hr.le ω,
loopSampleStepAt r hr ω)` mapping `Fin m → R` to `(Fin r → R) × R` and preserving product measure.
-/
theorem measurePreserving_loopSamplePrefix_prod_stepAt {R : Type u} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] {m r : ℕ} (hr : r < m) :
    MeasurePreserving
      (fun ω : Fin m → R ↦
        (loopSamplePrefix (Nat.le_of_lt hr) ω, loopSampleStepAt r hr ω))
      (loopSampleMeasure μ m) ((loopSampleMeasure μ r).prod μ) := by
  let emb : Fin (r + 1) ↪ Fin m := Fin.castLEEmb hr
  have hcast : MeasurePreserving
      (fun (ω : Fin m → R) (j : Fin (r + 1)) ↦ ω (emb j))
      (loopSampleMeasure μ m) (loopSampleMeasure μ (r + 1)) := by
    rw [loopSampleMeasure_def, loopSampleMeasure_def]
    exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ μ) emb
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ R) (Fin.last r))
      (loopSampleMeasure μ (r + 1))
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := by
    rw [loopSampleMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) (Fin.last r)
  have hswap := MeasurePreserving.comp
    (Measure.measurePreserving_swap (μ := μ) (ν := loopSampleMeasure μ r)) hsplit
  have hcomp := hswap.comp hcast
  have hmeas : Measurable (fun ω : Fin m → R ↦
      (loopSamplePrefix (Nat.le_of_lt hr) ω, loopSampleStepAt r hr ω)) :=
    (measurable_loopSamplePrefix (Nat.le_of_lt hr)).prodMk (measurable_loopSampleStepAt hr)
  refine hcomp.congr hmeas (ae_of_all _ fun ω ↦ ?_)
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · exact congrArg ω (Fin.ext (by simp [emb, Fin.succAbove_last]))
  · exact congrArg ω (Fin.ext rfl)

/-- Splitting `Fin (m + 1) → R` into `(Fin.init ω, ω (Fin.last m))` preserves
`loopSampleMeasure μ (m + 1) → (loopSampleMeasure μ m).prod μ`. -/
theorem measurePreserving_init_prod_last {R : Type u} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun ω : Fin (m + 1) → R ↦ (Fin.init ω, ω (Fin.last m)))
      (loopSampleMeasure μ (m + 1)) ((loopSampleMeasure μ m).prod μ) := by
  have h := measurePreserving_loopSamplePrefix_prod_stepAt μ (Nat.lt_succ_self m)
  have hmeas : Measurable (fun ω : Fin (m + 1) → R ↦ (Fin.init ω, ω (Fin.last m))) :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  refine h.congr hmeas (ae_of_all _ fun ω ↦ ?_)
  ext j
  · rfl
  · simp [loopSampleStepAt_apply, Fin.last]

/-- Intermediate state after `k` steps (`k ≤ m`) of running `stepFn` along `ω : Fin m → R`. -/
@[expose]
def loopIntermediate {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m : ℕ} (k : ℕ) (hk : k ≤ m) (ω : Fin m → R) (x₀ : α) : α :=
  runLoopSteps stepFn k (loopSamplePrefix hk ω) x₀

theorem loopIntermediate_def {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m : ℕ} (k : ℕ) (hk : k ≤ m) (ω : Fin m → R) (x₀ : α) :
    loopIntermediate stepFn k hk ω x₀ = runLoopSteps stepFn k (loopSamplePrefix hk ω) x₀ :=
  rfl

@[simp]
theorem loopIntermediate_zero {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m : ℕ} (ω : Fin m → R) (x₀ : α) :
    loopIntermediate stepFn 0 (Nat.zero_le m) ω x₀ = x₀ :=
  rfl

@[simp]
theorem loopIntermediate_top {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m : ℕ} (ω : Fin m → R) (x₀ : α) :
    loopIntermediate stepFn m le_rfl ω x₀ = runLoopSteps stepFn m ω x₀ := by
  simp [loopIntermediate, loopSamplePrefix_rfl]

/-- Prefix recurrence for `loopIntermediate`: step `r + 1` applies `stepFn` with sample
`loopSampleStepAt r hr ω` to the state at step `r`. -/
theorem loopIntermediate_succ {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m r : ℕ} (hr : r < m) (ω : Fin m → R) (x₀ : α) :
    loopIntermediate stepFn (r + 1) hr ω x₀ =
      stepFn (loopSampleStepAt r hr ω) (loopIntermediate stepFn r (Nat.le_of_lt hr) ω x₀) := by
  rw [loopIntermediate, runLoopSteps_succ, loopIntermediate]
  have hinit : Fin.init (loopSamplePrefix (R := R) (k := r + 1) hr ω) =
      loopSamplePrefix (R := R) (k := r) (Nat.le_of_lt hr) ω := by
    ext j
    rfl
  have hlast : loopSamplePrefix (R := R) (k := r + 1) hr ω (Fin.last r) =
      loopSampleStepAt r hr ω := rfl
  rw [hinit, hlast]

/-- `loopIntermediate` after `k ≤ m` steps depends only on the `k`-step prefix
`loopSamplePrefix hk ω`. -/
theorem loopIntermediate_eq_of_prefix_eq {R : Type u} {α : Type v} (stepFn : R → α → α)
    {m k : ℕ} (hk : k ≤ m) {ω₁ ω₂ : Fin m → R}
    (hpref : loopSamplePrefix hk ω₁ = loopSamplePrefix hk ω₂) (x₀ : α) :
    loopIntermediate stepFn k hk ω₁ x₀ = loopIntermediate stepFn k hk ω₂ x₀ := by
  simp [loopIntermediate, hpref]

/-- Running `runLoopSteps` for `m + 1` steps along `ω` equals evaluating `stepFn` with the last
coordinate on the intermediate state at step `m`. -/
theorem runLoopSteps_eq_step_loopIntermediate {R : Type u} {α : Type v} (stepFn : R → α → α)
    (m : ℕ) (ω : Fin (m + 1) → R) (x₀ : α) :
    runLoopSteps stepFn (m + 1) ω x₀ =
      stepFn (ω (Fin.last m))
        (loopIntermediate stepFn m (Nat.le_succ m) ω x₀) := by
  rw [runLoopSteps_succ, loopIntermediate, loopSamplePrefix_le_succ]

/-- Telescoping increment decomposition over `Fin m`: when `stepFn r state = state + inc r state`,
the net change `runLoopSteps stepFn m ω x₀ - x₀` equals the sum of increments evaluated at
intermediate states. -/
theorem runLoopSteps_sub_eq_sum {R : Type u} {E : Type v} [AddCommGroup E]
    (inc : R → E → E) (m : ℕ) (ω : Fin m → R) (x₀ : E) :
    runLoopSteps (fun r state ↦ state + inc r state) m ω x₀ - x₀ =
      ∑ r : Fin m,
        inc (loopSampleStepAt r.val r.isLt ω)
          (loopIntermediate (fun r' state ↦ state + inc r' state)
            r.val (Nat.le_of_lt r.isLt) ω x₀) := by
  let stepFn := fun (r : R) (state : E) ↦ state + inc r state
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      loopIntermediate stepFn k hk ω x₀ - x₀ =
        ∑ r : Fin k,
          inc (loopSampleStepAt r.val (lt_of_lt_of_le r.isLt hk) ω)
            (loopIntermediate stepFn r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt hk)) ω x₀) by
    simpa [loopIntermediate_top] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    rw [Fin.sum_univ_castSucc, loopIntermediate_succ stepFn hk ω x₀]
    have hprev := ih hk_le
    have hsum :
        (∑ i : Fin k,
          inc (loopSampleStepAt i.castSucc.val (lt_of_lt_of_le i.castSucc.isLt hk) ω)
            (loopIntermediate stepFn i.castSucc.val
              (Nat.le_of_lt (lt_of_lt_of_le i.castSucc.isLt hk)) ω x₀)) =
        ∑ i : Fin k,
          inc (loopSampleStepAt i.val (lt_of_lt_of_le i.isLt hk_le) ω)
            (loopIntermediate stepFn i.val (Nat.le_of_lt (lt_of_lt_of_le i.isLt hk_le)) ω x₀) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum, ← hprev]
    simp only [stepFn, Fin.val_last]
    abel

/-- Truncated telescoping difference after `k ≤ m` steps along `ω : Fin m → R`. -/
theorem loopIntermediate_sub_eq_sum {R : Type u} {E : Type v} [AddCommGroup E]
    (inc : R → E → E) {m : ℕ} (k : ℕ) (hk : k ≤ m) (ω : Fin m → R) (x₀ : E) :
    loopIntermediate (fun r state ↦ state + inc r state) k hk ω x₀ - x₀ =
      ∑ r : Fin k,
        inc (loopSampleStepAt r.val (lt_of_lt_of_le r.isLt hk) ω)
          (loopIntermediate (fun r' state ↦ state + inc r' state)
            r.val (Nat.le_of_lt (lt_of_lt_of_le r.isLt hk)) ω x₀) := by
  rw [loopIntermediate, runLoopSteps_sub_eq_sum inc k (loopSamplePrefix hk ω) x₀]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [loopSampleStepAt_loopSamplePrefix r.isLt hk ω]
  simp only [loopIntermediate, loopSamplePrefix_trans (Nat.le_of_lt r.isLt) hk ω]

end SequentialLoop

end Papers.arxiv_2505_08145
