module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2512_05539.DeadLeavesModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Ideal Observer: Bayes/MAP Equivalence, Partition Restriction, and Prior Decomposition

Formalization of Section 3 intro (`ideal_observer.tex`) and Section 3.1.1 (`prior.tex`) of
Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Main declarations

* `bayes_cond_eq`, `bayes_cond_toReal_eq`, `bayes_cond_toReal_of_pos`, `map_iff`, `map_toReal_iff`,
  `map_rv_toReal_iff`, `map_log_iff`, `exists_map_of_finite`: Bayes' theorem (Eq. (4))
  and MAP equivalence (Eq. (5)).
* `IsOrderedFinpartition`, `IsOrderedFinpartition.toFinpartition`, `isOrderedFinpartition_tail`,
  `isOrderedFinpartition_of_finpartition`, `remainingPixels`: ordered partitions, part-0
  restriction, forgetful map to `Finpartition a`, and permutation correspondence (`n!` orderings).
* `isClosed_mem_closeds`, `measurableSet_mem_closeds`, `measurableSet_closeds_inter_eq`,
  `orderedLeafRealization`, `orderedLeafEvent`, `unorderedLeafRealization`, `unorderedLeafEvent`:
  Borel measurability on `TopologicalSpace.Closeds` and leaf realization events.
* `indepFun_leaf_zero_shift`, `map_shift_leaf_eq`, `top_leaf_prob`, `top_leaf_prob_reduced`:
  shift-invariance of `(L_i)_{i ∈ ℕ}`, three-case conditioning (Eq. (8)), and
  recursive reduction (Eq. (10)).
* `orderedPrior_eq_prod`, `unorderedPrior_eq_sum_perm_prod`, `inclusionProb`,
  `orderedPrior_eq_prod_inclusionProb`, `leafHitNonempty_eq_sum`,
  `inclusionProb_ratio_invariant_of_subset`, `orderedPrior_invariant_of_subset`,
  `unorderedPrior_invariant_of_subset`: prior decomposition (Theorem 1),
  inclusion probabilities `Q_{a,i}`, non-empty leaf sum/complement remark, and `B`-invariance.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Papers.arxiv_2512_05539

/-! ### Bayes' theorem and MAP equivalence (`eq:Bayes`, `eq:MAP`) -/

section BayesAndMAP

/-- Event Bayes' theorem (Eq. (4)) in `ℝ≥0∞`. -/
theorem bayes_cond_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P[A | B] = (P[B | A] * P A) / P B := by
  rw [cond_eq_inv_mul_cond_mul hB hA P, mul_assoc, ENNReal.div_eq_inv_mul, mul_comm]

/-- Event Bayes' theorem (Eq. (4)) in real probability ratios when `P B ≠ 0`. -/
theorem bayes_cond_toReal_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPB : P B ≠ 0) :
    (P[A | B]).toReal = ((P[B | A]).toReal * (P A).toReal) / (P B).toReal := by
  refine (eq_div_iff (ENNReal.toReal_ne_zero.mpr ⟨hPB, measure_ne_top P B⟩)).mpr ?_
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, cond_mul_eq_inter hB A P,
    cond_mul_eq_inter hA B P, Set.inter_comm]

/-- Positive-probability version of `bayes_cond_toReal_eq` confirming conditional probability
measures on both `A` and `B`. -/
theorem bayes_cond_toReal_of_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPA : P A ≠ 0) (hPB : P B ≠ 0) :
    IsProbabilityMeasure (P[|A]) ∧ IsProbabilityMeasure (P[|B]) ∧
      (P[A | B]).toReal = ((P[B | A]).toReal * (P A).toReal) / (P B).toReal :=
  ⟨cond_isProbabilityMeasure hPA, cond_isProbabilityMeasure hPB,
    bayes_cond_toReal_eq P hA hB hPB⟩

/-- MAP equivalence (Eq. (5)) for an indexed event family in `ℝ≥0∞`. -/
theorem map_iff {Ω 𝓜 : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {E : 𝓜 → Set Ω} (hE : ∀ m, MeasurableSet (E m)) {obs : Set Ω} (hobs : MeasurableSet obs)
    (hobs_pos : 0 < P obs) (mStar : 𝓜) :
    (∀ m : 𝓜, P[E m | obs] ≤ P[E mStar | obs]) ↔
      ∀ m : 𝓜, P[obs | E m] * P (E m) ≤ P[obs | E mStar] * P (E mStar) := by
  have hinv0 : (P obs)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P obs)
  have hinv_top : (P obs)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hobs_pos.ne'
  refine forall_congr' fun m ↦ ?_
  rw [bayes_cond_eq P (hE m) hobs, bayes_cond_eq P (hE mStar) hobs,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_le_mul_iff_right hinv0 hinv_top]

/-- Real-valued MAP equivalence (Eq. (5)) for an indexed event family. -/
theorem map_toReal_iff {Ω 𝓜 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : 𝓜 → Set Ω} (hE : ∀ m, MeasurableSet (E m)) {obs : Set Ω}
    (hobs : MeasurableSet obs) (hobs_pos : 0 < P obs) (mStar : 𝓜) :
    (∀ m : 𝓜, (P[E m | obs]).toReal ≤ (P[E mStar | obs]).toReal) ↔
      ∀ m : 𝓜, (P[obs | E m]).toReal * (P (E m)).toReal ≤
        (P[obs | E mStar]).toReal * (P (E mStar)).toReal := by
  have h1 : ∀ m, P[E m | obs] ≠ ⊤ := fun m ↦ measure_ne_top (P[|obs]) (E m)
  have h2 : ∀ m, P[obs | E m] * P (E m) ≠ ⊤ := fun m ↦ by
    rw [cond_mul_eq_inter (hE m) obs P]; exact measure_ne_top P _
  refine (forall_congr' fun m ↦ ENNReal.toReal_le_toReal (h1 m) (h1 mStar)).trans ?_
  refine (map_iff P hE hobs hobs_pos mStar).trans (forall_congr' fun m ↦ ?_)
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ENNReal.toReal_le_toReal (h2 m) (h2 mStar)]

/-- Random-variable MAP equivalence (Eq. (5)) for `M : Ω → 𝓜` and `S : Ω → 𝓢`. -/
theorem map_rv_toReal_iff {Ω 𝓜 𝓢 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    [MeasurableSingletonClass 𝓜] [MeasurableSpace 𝓢] [MeasurableSingletonClass 𝓢]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : Ω → 𝓜} {S : Ω → 𝓢}
    (hM : Measurable M) (hS : Measurable S) {s : 𝓢} (hs_pos : 0 < P (S ⁻¹' {s}))
    (mStar : 𝓜) :
    (∀ m : 𝓜, (P[M ⁻¹' {m} | S ⁻¹' {s}]).toReal ≤ (P[M ⁻¹' {mStar} | S ⁻¹' {s}]).toReal) ↔
      ∀ m : 𝓜, (P[S ⁻¹' {s} | M ⁻¹' {m}]).toReal * (P (M ⁻¹' {m})).toReal ≤
        (P[S ⁻¹' {s} | M ⁻¹' {mStar}]).toReal * (P (M ⁻¹' {mStar})).toReal :=
  map_toReal_iff P (fun m ↦ hM (MeasurableSet.singleton m))
    (hS (MeasurableSet.singleton s)) hs_pos mStar

/-- Log-space MAP equivalence (Eq. (5) and Algorithm 3) for strictly positive joints. -/
theorem map_log_iff {Ω 𝓜 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : 𝓜 → Set Ω} (hE : ∀ m, MeasurableSet (E m)) {obs : Set Ω}
    (hobs : MeasurableSet obs) (hobs_pos : 0 < P obs) (hpos : ∀ m, 0 < P (E m ∩ obs))
    (mStar : 𝓜) :
    (∀ m : 𝓜, (P[E m | obs]).toReal ≤ (P[E mStar | obs]).toReal) ↔
      ∀ m : 𝓜, Real.log (P[obs | E m]).toReal + Real.log (P (E m)).toReal ≤
        Real.log (P[obs | E mStar]).toReal + Real.log (P (E mStar)).toReal := by
  rw [map_toReal_iff P hE hobs hobs_pos mStar]
  refine forall_congr' fun m ↦ ?_
  have hp : ∀ k, 0 < (P[obs | E k]).toReal * (P (E k)).toReal := fun k ↦ by
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter (hE k) obs P]
    exact ENNReal.toReal_pos (hpos k).ne' (measure_ne_top P _)
  have h1 : ∀ k, 0 < (P[obs | E k]).toReal := fun k ↦
    pos_of_mul_pos_left (hp k) ENNReal.toReal_nonneg
  have h2 : ∀ k, 0 < (P (E k)).toReal := fun k ↦
    pos_of_mul_pos_right (hp k) ENNReal.toReal_nonneg
  rw [← Real.log_mul (h1 m).ne' (h2 m).ne', ← Real.log_mul (h1 mStar).ne' (h2 mStar).ne',
    Real.log_le_log_iff (hp m) (hp mStar)]

/-- Existence of a MAP maximizer on any nonempty finite partition space (`Finpartition a`). -/
theorem exists_map_of_finite {Ω 𝓜 : Type*} [MeasurableSpace Ω] [Finite 𝓜] [Nonempty 𝓜]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : 𝓜 → Set Ω} (hE : ∀ m, MeasurableSet (E m))
    {obs : Set Ω} (hobs : MeasurableSet obs) (hobs_pos : 0 < P obs) :
    ∃ mStar : 𝓜, (∀ m : 𝓜, (P[E m | obs]).toReal ≤ (P[E mStar | obs]).toReal) ∧
      ∀ m : 𝓜, (P[obs | E m]).toReal * (P (E m)).toReal ≤
        (P[obs | E mStar]).toReal * (P (E mStar)).toReal := by
  have : Fintype 𝓜 := Fintype.ofFinite 𝓜
  obtain ⟨mStar, _, hmStar⟩ :=
    Finset.exists_max_image Finset.univ (fun m ↦ (P[E m | obs]).toReal) Finset.univ_nonempty
  have hmax : ∀ m : 𝓜, (P[E m | obs]).toReal ≤ (P[E mStar | obs]).toReal :=
    fun m ↦ hmStar m (Finset.mem_univ m)
  exact ⟨mStar, hmax, (map_toReal_iff P hE hobs hobs_pos mStar).mp hmax⟩

end BayesAndMAP

/-! ### Ordered partitions, restriction, and permutation correspondence -/

section OrderedPartitions

/-- Ordered finite partition `v : Fin n → Finset α` of `a : Finset α`. -/
def IsOrderedFinpartition {α : Type*} [DecidableEq α] {n : ℕ} (a : Finset α)
    (v : Fin n → Finset α) : Prop :=
  (∀ i, (v i).Nonempty) ∧ Pairwise (Function.onFun Disjoint v) ∧ Finset.univ.biUnion v = a

/-- Definitional characterization of `IsOrderedFinpartition`. -/
@[simp, grind =]
lemma isOrderedFinpartition_iff {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} :
    IsOrderedFinpartition a v ↔
      (∀ i, (v i).Nonempty) ∧ Pairwise (Function.onFun Disjoint v) ∧
        Finset.univ.biUnion v = a :=
  Iff.rfl

/-- Every part of an ordered partition of `a` is a subset of `a`. -/
lemma IsOrderedFinpartition.subset {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) (i : Fin n) : v i ⊆ a := by
  rw [← h.2.2]; exact Finset.subset_biUnion_of_mem v (Finset.mem_univ i)

/-- The indexing of parts in an ordered partition is injective. -/
lemma IsOrderedFinpartition.injective {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) : Function.Injective v := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint (v i) (v j) := h.2.1 hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (h.1 j).ne_empty hdisj

/-- An ordered partition of a nonempty finite set has `0 < n`. -/
lemma IsOrderedFinpartition.pos_of_nonempty {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) (ha : a.Nonempty) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  exact ha.ne_empty (by rw [← h.2.2]; simp)

/-- An ordered partition of the empty set has `n = 0`. -/
lemma IsOrderedFinpartition.eq_zero_of_empty {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) (ha : a = ∅) : n = 0 := by
  by_contra hn
  have hsub := h.subset ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [ha, Finset.subset_empty] at hsub
  exact (h.1 ⟨0, Nat.pos_of_ne_zero hn⟩).ne_empty hsub

/-- Forgetful map from an ordered partition of `a` to `Finpartition a`. -/
def IsOrderedFinpartition.toFinpartition {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) : Finpartition a where
  parts := Finset.univ.image v
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    exact h.2.1 fun hij ↦ hne (congrArg v hij)
  sup_parts := by rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, h.2.2]
  bot_notMem := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    exact (h.1 i).ne_empty hi

/-- The unordered partition associated to `v : Fin n → Finset α` has `n` parts. -/
lemma IsOrderedFinpartition.toFinpartition_parts_card {α : Type*} [DecidableEq α] {n : ℕ}
    {a : Finset α} {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) :
    h.toFinpartition.parts.card = n :=
  (Finset.card_image_of_injective Finset.univ h.injective).trans (Finset.card_fin n)

/-- Removing `v 0` from `a` and taking `Fin.tail v` preserves `IsOrderedFinpartition`. -/
lemma isOrderedFinpartition_tail {α : Type*} [DecidableEq α] {m : ℕ} {a : Finset α}
    {v : Fin (m + 1) → Finset α} (h : IsOrderedFinpartition a v) :
    IsOrderedFinpartition (a \ v 0) (Fin.tail v) := by
  refine ⟨fun i ↦ h.1 i.succ, fun i j hij ↦ h.2.1 ((Fin.succ_injective _).ne hij), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.tail, Finset.mem_sdiff]
  refine ⟨fun ⟨i, hxi⟩ ↦ ⟨h.subset i.succ hxi, fun hx0 ↦
    Finset.disjoint_left.mp (h.2.1 (Fin.succ_ne_zero i).symm) hx0 hxi⟩, ?_⟩
  rintro ⟨hxa, hx0⟩
  rw [← h.2.2, Finset.mem_biUnion] at hxa
  rcases hxa with ⟨k, -, hxk⟩
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · exact False.elim (hx0 hxk)
  · exact ⟨i, hxk⟩

/-- Permuting an ordered partition preserves `IsOrderedFinpartition`. -/
lemma isOrderedFinpartition_comp_perm {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) (σ : Equiv.Perm (Fin n)) :
    IsOrderedFinpartition a (v ∘ σ) := by
  refine ⟨fun i ↦ h.1 (σ i), fun i j hij ↦ h.2.1 (σ.injective.ne hij), ?_⟩
  rw [← h.2.2]; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hxi⟩ ↦ ⟨σ i, hxi⟩, fun ⟨j, hxj⟩ ↦ ⟨σ.symm j, by simpa using hxj⟩⟩

/-- Any bijection `e : Fin n ≃ P.parts` composed with `σ : Perm (Fin n)` yields an ordered
partition of `a`. -/
lemma isOrderedFinpartition_of_finpartition {α : Type*} [DecidableEq α] {a : Finset α}
    (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) (σ : Equiv.Perm (Fin n)) :
    IsOrderedFinpartition a (fun i ↦ (e (σ i)).1) := by
  refine ⟨fun i ↦ P.nonempty_of_mem_parts (e (σ i)).2, fun i j hij ↦ ?_, ?_⟩
  · exact P.disjoint (e (σ i)).2 (e (σ j)).2 fun hval ↦
      hij (σ.injective (e.injective (Subtype.ext hval)))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hxi⟩ ↦ P.le (e (σ i)).2 hxi, fun hxa ↦ ?_⟩
    obtain ⟨t, htp, hxt⟩ := P.exists_mem hxa
    exact ⟨σ.symm (e.symm ⟨t, htp⟩), by simpa using hxt⟩

/-- Forgetting order on `(e (σ ·)).1` recovers `P` (`Finpartition a`). -/
lemma toFinpartition_of_finpartition {α : Type*} [DecidableEq α] {a : Finset α}
    (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) (σ : Equiv.Perm (Fin n)) :
    (isOrderedFinpartition_of_finpartition P e σ).toFinpartition = P := by
  ext s
  simp only [IsOrderedFinpartition.toFinpartition, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e (σ i)).2,
    fun hs ↦ ⟨σ.symm (e.symm ⟨s, hs⟩), by simp⟩⟩

/-- For an ordered partition `v` of `a`, permutations of `v` number `(#h.toFinpartition.parts)!`
(`prior.tex:20`). -/
lemma card_perm_toFinpartition {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) :
    Fintype.card (Equiv.Perm (Fin n)) = h.toFinpartition.parts.card.factorial := by
  rw [h.toFinpartition_parts_card, Fintype.card_perm, Fintype.card_fin]

/-- Remaining uncovered pixels `a_{∖ i}` after removing parts `v 0, ..., v (i - 1)`. -/
@[expose] def remainingPixels {α : Type*} [DecidableEq α] {n : ℕ} (a : Finset α)
    (v : Fin n → Finset α) (i : Fin n) : Finset α :=
  a \ (Finset.univ.filter (· < i)).biUnion v

/-- At index `0`, `remainingPixels a v 0 = a`. -/
@[simp, grind =]
lemma remainingPixels_zero {α : Type*} [DecidableEq α] {m : ℕ} (a : Finset α)
    (v : Fin (m + 1) → Finset α) : remainingPixels a v 0 = a := by
  simp [remainingPixels]

/-- Removing `v 0` shifts `remainingPixels` from `a \ v 0` to `a` at `i.succ`. -/
lemma remainingPixels_tail {α : Type*} [DecidableEq α] {m : ℕ} (a : Finset α)
    (v : Fin (m + 1) → Finset α) (i : Fin m) :
    remainingPixels (a \ v 0) (Fin.tail v) i = remainingPixels a v i.succ := by
  ext x
  simp only [remainingPixels, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.tail, not_exists, not_and]
  refine ⟨fun ⟨⟨hxa, hxv0⟩, htail⟩ ↦ ⟨hxa, fun j hj hxj ↦ ?_⟩,
    fun ⟨hxa, hprev⟩ ↦ ⟨⟨hxa, hprev 0 (Fin.succ_pos i)⟩,
      fun l hl hxl ↦ hprev l.succ (Fin.succ_lt_succ_iff.mpr hl) hxl⟩⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
  · exact hxv0 hxj
  · exact htail l (Fin.succ_lt_succ_iff.mp hj) hxj

/-- In an ordered partition, `v i ⊆ remainingPixels a v i`. -/
lemma subset_remainingPixels {α : Type*} [DecidableEq α] {n : ℕ} {a : Finset α}
    {v : Fin n → Finset α} (h : IsOrderedFinpartition a v) (i : Fin n) :
    v i ⊆ remainingPixels a v i := by
  intro x hxi
  rw [remainingPixels, Finset.mem_sdiff, Finset.mem_biUnion]
  exact ⟨h.subset i hxi, fun ⟨j, hj, hxj⟩ ↦
    Finset.disjoint_left.mp (h.2.1 (Finset.mem_filter.mp hj).2.ne) hxj hxi⟩

/-- `remainingPixels a v i ⊆ a`. -/
lemma remainingPixels_subset {α : Type*} [DecidableEq α] {n : ℕ} (a : Finset α)
    (v : Fin n → Finset α) (i : Fin n) : remainingPixels a v i ⊆ a :=
  Finset.sdiff_subset

end OrderedPartitions

/-! ### Measurability on `Closeds` and leaf realization events (`ideal_observer.tex:12-20`) -/

section LeafEvents

/-- `{C : Closeds E | x ∈ (C : Set E)}` is closed in the Hausdorff topology on `Closeds E`. -/
lemma isClosed_mem_closeds {E : Type*} [EMetricSpace E] (x : E) :
    IsClosed {C : Closeds E | x ∈ (C : Set E)} := by
  have hcont : Continuous (fun C : Closeds E ↦ Metric.infEDist x (C : Set E)) :=
    Closeds.continuous_infEDist.comp (continuous_const.prodMk continuous_id)
  have heq : {C : Closeds E | x ∈ (C : Set E)} =
      (fun C : Closeds E ↦ Metric.infEDist x (C : Set E)) ⁻¹' {0} := by
    ext C; exact Metric.mem_iff_infEDist_zero_of_closed C.isClosed
  rw [heq]; exact isClosed_singleton.preimage hcont

/-- Borel measurability of `{C : Closeds E | x ∈ (C : Set E)}`. -/
lemma measurableSet_mem_closeds {E : Type*} [EMetricSpace E] [MeasurableSpace (Closeds E)]
    [BorelSpace (Closeds E)] (x : E) :
    MeasurableSet {C : Closeds E | x ∈ (C : Set E)} :=
  (isClosed_mem_closeds x).measurableSet

private lemma measurableSet_sep_eq {E X : Type*} [MeasurableSpace X] (a w : Finset E)
    (p : E → Set X) (hp : ∀ x, MeasurableSet (p x)) (f : X → Set E)
    (hf : ∀ z x, x ∈ f z ↔ x ∈ a ∧ z ∈ p x) :
    MeasurableSet {z : X | f z = (w : Set E)} := by
  classical
  by_cases hwa : w ⊆ a
  · have heq : {z : X | f z = (w : Set E)} =
        (⋂ x ∈ w, p x) ∩ (⋂ x ∈ a \ w, (p x)ᶜ) := by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, Finset.mem_sdiff]
      refine ⟨fun hz ↦ ?_, fun ⟨hw, haw⟩ ↦ ?_⟩
      · have hzx := fun x ↦ (Set.ext_iff.mp hz x).trans Finset.mem_coe
        exact ⟨fun x hx ↦ ((hf z x).mp ((hzx x).mpr hx)).2,
          fun x ⟨hxa, hxw⟩ hzp ↦ hxw ((hzx x).mp ((hf z x).mpr ⟨hxa, hzp⟩))⟩
      · ext x; rw [hf z x, Finset.mem_coe]
        exact ⟨fun ⟨hxa, hzp⟩ ↦ by_contra fun hxw ↦ haw x ⟨hxa, hxw⟩ hzp,
          fun hxw ↦ ⟨hwa hxw, hw x hxw⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun x _ ↦ hp x).inter
      (Finset.measurableSet_biInter _ fun x _ ↦ (hp x).compl)
  · have heq : {z : X | f z = (w : Set E)} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hz ↦ hwa fun x hxw ↦ ((hf z x).mp ((Set.ext_iff.mp hz x).mpr hxw)).1
    rw [heq]; exact MeasurableSet.empty

/-- Borel measurability of `{C : Closeds E | (C : Set E) ∩ (a : Set E) = (v : Set E)}`. -/
lemma measurableSet_closeds_inter_eq {E : Type*} [EMetricSpace E] [MeasurableSpace (Closeds E)]
    [BorelSpace (Closeds E)] (a v : Finset E) :
    MeasurableSet {C : Closeds E | (C : Set E) ∩ (a : Set E) = (v : Set E)} :=
  measurableSet_sep_eq a v (fun x ↦ {C : Closeds E | x ∈ (C : Set E)}) measurableSet_mem_closeds
    (fun C ↦ (C : Set E) ∩ (a : Set E)) (fun C x ↦ by simp [and_comm])

/-- Borel measurability of `{C : Closeds E | ((C : Set E) ∩ (a : Set E)).Nonempty}`. -/
lemma measurableSet_closeds_inter_nonempty {E : Type*} [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)] (a : Finset E) :
    MeasurableSet {C : Closeds E | ((C : Set E) ∩ (a : Set E)).Nonempty} := by
  have heq : {C : Closeds E | ((C : Set E) ∩ (a : Set E)).Nonempty} =
      {C : Closeds E | (C : Set E) ∩ (a : Set E) = ((∅ : Finset E) : Set E)}ᶜ := by
    ext C; simp [Set.nonempty_iff_ne_empty]
  rw [heq]; exact (measurableSet_closeds_inter_eq a ∅).compl

/-- Restricting the visible part from `A` to `a ⊆ A` matches `visiblePart` on `a`. -/
lemma visiblePart_inter_subset {α : Type*} (L : ℕ → Set α) {A a : Set α} (haA : a ⊆ A)
    (m : ℕ) : visiblePart L A m ∩ a = visiblePart L a m := by
  ext x; simp only [mem_inter_iff, mem_visiblePart_iff]
  exact ⟨fun ⟨⟨hxL, hocc, _⟩, hxa⟩ ↦ ⟨hxL, hocc, hxa⟩,
    fun ⟨hxL, hocc, hxa⟩ ↦ ⟨⟨hxL, hocc, haA hxa⟩, hxa⟩⟩

/-- Realization set in `ℕ → Closeds E` for an ordered partition `v` (`ideal_observer.tex:12-17`). -/
def orderedLeafRealization {E : Type*} [TopologicalSpace E] (a : Finset E) {n : ℕ}
    (v : Fin n → Finset E) : Set (ℕ → Closeds E) :=
  {c | (a : Set E) ⊆ ⋃ m, (c m : Set E) ∧
    ∃ k : Fin n → ℕ, StrictMono k ∧
      ∀ i : Fin n, visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k i) = (v i : Set E)}

/-- Membership characterization for `orderedLeafRealization`. -/
@[simp, grind =]
lemma mem_orderedLeafRealization_iff {E : Type*} [TopologicalSpace E] {a : Finset E} {n : ℕ}
    {v : Fin n → Finset E} {c : ℕ → Closeds E} :
    c ∈ orderedLeafRealization a v ↔
      (a : Set E) ⊆ ⋃ m, (c m : Set E) ∧
        ∃ k : Fin n → ℕ, StrictMono k ∧
          ∀ i : Fin n, visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k i) = (v i : Set E) :=
  Iff.rfl

/-- Domain-restriction characterization (`ideal_observer.tex:12-17`): for `a ⊆ A`, `v_{A,k_i} ∩ a`
agrees with `visiblePart` on `a`. -/
lemma mem_orderedLeafRealization_iff_visiblePart_subset {E : Type*} [TopologicalSpace E]
    {A : Set E} {a : Finset E} (haA : (a : Set E) ⊆ A) {n : ℕ} {v : Fin n → Finset E}
    {c : ℕ → Closeds E} :
    c ∈ orderedLeafRealization a v ↔
      (a : Set E) ⊆ ⋃ m, (c m : Set E) ∧
        ∃ k : Fin n → ℕ, StrictMono k ∧
          ∀ i : Fin n,
            visiblePart (fun m ↦ (c m : Set E)) A (k i) ∩ (a : Set E) = (v i : Set E) := by
  simp_rw [mem_orderedLeafRealization_iff, visiblePart_inter_subset _ haA]

/-- Event on `Ω` that `L` induces the ordered partition `v` on `a` (`ideal_observer.tex:12-19`). -/
def orderedLeafEvent {Ω E : Type*} [TopologicalSpace E] (L : ℕ → Ω → Closeds E) (a : Finset E)
    {n : ℕ} (v : Fin n → Finset E) : Set Ω :=
  {ω | (fun m ↦ L m ω) ∈ orderedLeafRealization a v}

/-- Membership characterization for `orderedLeafEvent`. -/
@[simp, grind =]
lemma mem_orderedLeafEvent_iff {Ω E : Type*} [TopologicalSpace E] {L : ℕ → Ω → Closeds E}
    {a : Finset E} {n : ℕ} {v : Fin n → Finset E} {ω : Ω} :
    ω ∈ orderedLeafEvent L a v ↔
      (a : Set E) ⊆ ⋃ m, (L m ω : Set E) ∧
        ∃ k : Fin n → ℕ, StrictMono k ∧
          ∀ i : Fin n,
            visiblePart (fun m ↦ (L m ω : Set E)) (a : Set E) (k i) = (v i : Set E) :=
  Iff.rfl

private lemma measurableSet_visiblePart_eq {E : Type*} [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)] (a w : Finset E) (m : ℕ) :
    MeasurableSet {c : ℕ → Closeds E |
      visiblePart (fun j ↦ (c j : Set E)) (a : Set E) m = (w : Set E)} := by
  classical
  refine measurableSet_sep_eq a w
    (fun x ↦ {c : ℕ → Closeds E | x ∈ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) m})
    (fun x ↦ ?_) (fun c ↦ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) m)
    (fun c x ↦ ⟨fun h ↦ ⟨(mem_visiblePart_iff.mp h).2.2, h⟩, fun h ↦ h.2⟩)
  by_cases hxa : x ∈ a
  · have heq : {c : ℕ → Closeds E |
        x ∈ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) m} =
        (Function.eval m ⁻¹' {C : Closeds E | x ∈ (C : Set E)}) ∩
          (⋂ j ∈ Finset.range m,
            (Function.eval j ⁻¹' {C : Closeds E | x ∈ (C : Set E)})ᶜ) := by
      ext c; simp [mem_visiblePart_iff, hxa, Finset.mem_range]
    rw [heq]
    exact ((measurableSet_mem_closeds x).preimage (measurable_pi_apply m)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        ((measurableSet_mem_closeds x).preimage (measurable_pi_apply j)).compl)
  · have heq : {c : ℕ → Closeds E |
        x ∈ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) m} = ∅ := by
      ext c; simp [mem_visiblePart_iff, hxa]
    rw [heq]; exact MeasurableSet.empty

/-- Measurability of `orderedLeafRealization a v` in `ℕ → Closeds E`. -/
lemma measurableSet_orderedLeafRealization {E : Type*} [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)]
    (a : Finset E) {n : ℕ} (v : Fin n → Finset E) :
    MeasurableSet (orderedLeafRealization a v) := by
  have heq : orderedLeafRealization a v =
      (⋂ x ∈ a, ⋃ m : ℕ, Function.eval m ⁻¹' {C : Closeds E | x ∈ (C : Set E)}) ∩
      (⋃ k : {k : Fin n → ℕ // StrictMono k}, ⋂ i : Fin n,
        {c : ℕ → Closeds E |
          visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k.1 i) = (v i : Set E)}) := by
    ext c
    simp only [mem_orderedLeafRealization_iff, mem_inter_iff, mem_iInter, mem_iUnion,
      mem_preimage, mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨hcov, k, hk, hv⟩ ↦ ⟨fun x hx ↦ by simpa using hcov hx, ⟨k, hk, hv⟩⟩,
      fun ⟨hcov, k, hk, hv⟩ ↦ ⟨fun x hx ↦ by simpa using hcov x hx, ⟨k, hk, hv⟩⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun x _ ↦ MeasurableSet.iUnion fun m ↦
      (measurableSet_mem_closeds x).preimage (measurable_pi_apply m)).inter
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun i ↦
      measurableSet_visiblePart_eq a (v i) (k.1 i))

/-- Measurability of `orderedLeafEvent L a v`. -/
lemma measurableSet_orderedLeafEvent {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)]
    {L : ℕ → Ω → Closeds E} (hL : ∀ m, Measurable (L m))
    (a : Finset E) {n : ℕ} (v : Fin n → Finset E) :
    MeasurableSet (orderedLeafEvent L a v) :=
  (measurableSet_orderedLeafRealization a v).preimage (measurable_pi_iff.mpr hL)

/-- Realization set in `ℕ → Closeds E` for `P : Finpartition a` (`ideal_observer.tex:19-20`). -/
def unorderedLeafRealization {E : Type*} [TopologicalSpace E] [DecidableEq E] (a : Finset E)
    (P : Finpartition a) : Set (ℕ → Closeds E) :=
  {c | (a : Set E) ⊆ ⋃ m, (c m : Set E) ∧
    ∃ k : P.parts → ℕ, Function.Injective k ∧
      ∀ t : P.parts, visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k t) = (t.1 : Set E)}

/-- Event on `Ω` that a random leaf sequence `L` induces `P : Finpartition a` on `a`. -/
def unorderedLeafEvent {Ω E : Type*} [TopologicalSpace E] [DecidableEq E]
    (L : ℕ → Ω → Closeds E) (a : Finset E) (P : Finpartition a) : Set Ω :=
  {ω | (fun m ↦ L m ω) ∈ unorderedLeafRealization a P}

/-- Membership characterization for `unorderedLeafRealization`. -/
@[simp, grind =]
lemma mem_unorderedLeafRealization_iff {E : Type*} [TopologicalSpace E] [DecidableEq E]
    {a : Finset E} {P : Finpartition a} {c : ℕ → Closeds E} :
    c ∈ unorderedLeafRealization a P ↔
      (a : Set E) ⊆ ⋃ m, (c m : Set E) ∧
        ∃ k : P.parts → ℕ, Function.Injective k ∧
          ∀ t : P.parts,
            visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k t) = (t.1 : Set E) :=
  Iff.rfl

/-- Membership characterization for `unorderedLeafEvent`. -/
@[simp, grind =]
lemma mem_unorderedLeafEvent_iff {Ω E : Type*} [TopologicalSpace E] [DecidableEq E]
    {L : ℕ → Ω → Closeds E} {a : Finset E} {P : Finpartition a} {ω : Ω} :
    ω ∈ unorderedLeafEvent L a P ↔
      (a : Set E) ⊆ ⋃ m, (L m ω : Set E) ∧
        ∃ k : P.parts → ℕ, Function.Injective k ∧
          ∀ t : P.parts,
            visiblePart (fun m ↦ (L m ω : Set E)) (a : Set E) (k t) = (t.1 : Set E) :=
  Iff.rfl

private lemma exists_perm_strictMono_of_injective {n : ℕ} {f : Fin n → ℕ}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (f ∘ σ) := by
  let s : Finset ℕ := Finset.univ.image f
  have hcard : s.card = n :=
    (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin n)
  let g : Fin n ≃o s := s.orderIsoOfFin hcard
  let toS : Fin n → s := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let e : Fin n ≃ s := Equiv.ofBijective toS
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), by simp [hcard]⟩)
  refine ⟨g.toEquiv.trans e.symm, fun i j hij ↦ ?_⟩
  have heq : ∀ x : Fin n, f ((g.toEquiv.trans e.symm) x) = (g x).1 :=
    fun x ↦ congrArg Subtype.val (e.apply_symm_apply (g x))
  rw [Function.comp_apply, Function.comp_apply, heq i, heq j]
  exact g.strictMono hij

private lemma strictMono_eq_of_range_eq {n : ℕ} {k₁ k₂ : Fin n → ℕ}
    (hk₁ : StrictMono k₁) (hk₂ : StrictMono k₂) (hr : Set.range k₁ = Set.range k₂) :
    k₁ = k₂ := by
  have hle : ∀ {f g : Fin n → ℕ}, StrictMono f → StrictMono g →
      Set.range f ⊆ Set.range g → ∀ m (hm : m < n), g ⟨m, hm⟩ ≤ f ⟨m, hm⟩ := by
    intro f g hf hg hsub m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases hsub ⟨⟨m, hm⟩, rfl⟩ with ⟨j, hj⟩
      by_cases hji : j.1 < m
      · have h1 : f ⟨j.1, j.2⟩ < f ⟨m, hm⟩ := hf hji
        have h2 : g j ≤ f ⟨j.1, j.2⟩ := ih j.1 hji j.2
        omega
      · exact (hg.monotone (Nat.le_of_not_lt hji)).trans_eq hj
  ext i
  exact le_antisymm (hle hk₂ hk₁ hr.symm.subset i.1 i.2) (hle hk₁ hk₂ hr.subset i.1 i.2)

/-- Every unordered realization equals the union of ordered realizations over permutations. -/
lemma unorderedLeafRealization_eq_iUnion {E : Type*} [TopologicalSpace E] [DecidableEq E]
    (a : Finset E) (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) :
    unorderedLeafRealization a P =
      ⋃ σ : Equiv.Perm (Fin n), orderedLeafRealization a (fun i ↦ (e (σ i)).1) := by
  ext c
  simp only [mem_unorderedLeafRealization_iff, mem_iUnion, mem_orderedLeafRealization_iff]
  constructor
  · rintro ⟨hcov, k, hk_inj, hvis⟩
    obtain ⟨σ, hmono⟩ := exists_perm_strictMono_of_injective (hk_inj.comp e.injective)
    exact ⟨σ, hcov, k ∘ e ∘ σ, hmono,
      fun i ↦ by simpa [Function.comp_apply] using hvis (e (σ i))⟩
  · rintro ⟨σ, hcov, k, hk_mono, hvis⟩
    exact ⟨hcov, fun t ↦ k (σ.symm (e.symm t)),
      hk_mono.injective.comp (σ.symm.injective.comp e.symm.injective),
      fun t ↦ by simpa using hvis (σ.symm (e.symm t))⟩

/-- Distinct permutations give disjoint ordered realizations (`prior.tex:20, 80-84`). -/
lemma pairwise_disjoint_orderedLeafRealization_perm {E : Type*} [TopologicalSpace E] [DecidableEq E]
    (a : Finset E) (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) :
    Pairwise (Function.onFun Disjoint
      (fun σ : Equiv.Perm (Fin n) ↦ orderedLeafRealization a (fun i ↦ (e (σ i)).1))) := by
  intro σ₁ σ₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro c ⟨_, k₁, hk₁, hv₁⟩ ⟨_, k₂, hk₂, hv₂⟩
  dsimp only at hv₁ hv₂
  have hsub : ∀ {s₁ s₂ : Equiv.Perm (Fin n)} {f₁ f₂ : Fin n → ℕ},
      (∀ i, visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (f₁ i) = ((e (s₁ i)).1 : Set E)) →
      (∀ i, visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (f₂ i) = ((e (s₂ i)).1 : Set E)) →
      Set.range f₁ ⊆ Set.range f₂ := by
    intro s₁ s₂ f₁ f₂ hf₁ hf₂ y hy
    rcases hy with ⟨i, rfl⟩
    let j := s₂.symm (s₁ i)
    rcases P.nonempty_of_mem_parts (e (s₁ i)).2 with ⟨x, hx⟩
    have hx₁ : x ∈ visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (f₁ i) := hf₁ i ▸ hx
    have hx₂ : x ∈ visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (f₂ j) := by
      rw [hf₂ j]; simpa [j] using hx
    have heq : f₁ i = f₂ j := by_contra fun hneq ↦
      Set.disjoint_left.mp (disjoint_visiblePart _ (a : Set E) hneq) hx₁ hx₂
    exact ⟨j, heq.symm⟩
  have hkeq := strictMono_eq_of_range_eq hk₁ hk₂ (subset_antisymm (hsub hv₁ hv₂) (hsub hv₂ hv₁))
  apply hne; refine Equiv.ext fun i ↦ ?_
  have h1 : ((e (σ₁ i)).1 : Set E) =
      visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k₁ i) := (hv₁ i).symm
  have h2 : visiblePart (fun m ↦ (c m : Set E)) (a : Set E) (k₁ i) =
      ((e (σ₂ i)).1 : Set E) := by
    rw [hkeq]; exact hv₂ i
  exact e.injective (Subtype.ext (Finset.coe_injective (h1.trans h2)))

/-- Unordered leaf event as a pairwise disjoint union of ordered leaf events. -/
lemma unorderedLeafEvent_eq_iUnion {Ω E : Type*} [TopologicalSpace E] [DecidableEq E]
    (L : ℕ → Ω → Closeds E) (a : Finset E) (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) :
    unorderedLeafEvent L a P =
      ⋃ σ : Equiv.Perm (Fin n), orderedLeafEvent L a (fun i ↦ (e (σ i)).1) := by
  ext ω
  have h := congrArg (fun S : Set (ℕ → Closeds E) ↦ (fun m ↦ L m ω) ∈ S)
    (unorderedLeafRealization_eq_iUnion a P e)
  simpa [unorderedLeafEvent, orderedLeafEvent] using h

/-- Distinct permutations give disjoint ordered leaf events in `Ω`. -/
lemma pairwise_disjoint_orderedLeafEvent_perm {Ω E : Type*} [TopologicalSpace E] [DecidableEq E]
    (L : ℕ → Ω → Closeds E) (a : Finset E) (P : Finpartition a) {n : ℕ} (e : Fin n ≃ P.parts) :
    Pairwise (Function.onFun Disjoint
      (fun σ : Equiv.Perm (Fin n) ↦ orderedLeafEvent L a (fun i ↦ (e (σ i)).1))) := by
  intro σ₁ σ₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  exact Set.disjoint_left.mp (pairwise_disjoint_orderedLeafRealization_perm a P e hne) h₁ h₂

/-- Measurability of `unorderedLeafRealization a P`. -/
lemma measurableSet_unorderedLeafRealization {E : Type*} [DecidableEq E] [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)] (a : Finset E) (P : Finpartition a) :
    MeasurableSet (unorderedLeafRealization a P) := by
  rw [unorderedLeafRealization_eq_iUnion a P P.parts.equivFin.symm]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_orderedLeafRealization a _

/-- Measurability of `unorderedLeafEvent L a P`. -/
lemma measurableSet_unorderedLeafEvent {Ω E : Type*} [DecidableEq E] [MeasurableSpace Ω]
    [EMetricSpace E] [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)]
    {L : ℕ → Ω → Closeds E} (hL : ∀ m, Measurable (L m)) (a : Finset E) (P : Finpartition a) :
    MeasurableSet (unorderedLeafEvent L a P) :=
  (measurableSet_unorderedLeafRealization a P).preimage (measurable_pi_iff.mpr hL)

/-- Event that the `i`-th leaf restricted to `a` equals `u`. -/
def leafHitEq {Ω E : Type*} [TopologicalSpace E] (L : ℕ → Ω → Closeds E) (i : ℕ)
    (a u : Finset E) : Set Ω :=
  {ω | (L i ω : Set E) ∩ (a : Set E) = (u : Set E)}

/-- Event that the `i`-th leaf meets `a`. -/
def leafHitNonempty {Ω E : Type*} [TopologicalSpace E] (L : ℕ → Ω → Closeds E) (i : ℕ)
    (a : Finset E) : Set Ω :=
  {ω | ((L i ω : Set E) ∩ (a : Set E)).Nonempty}

/-- Membership characterization for `leafHitEq`. -/
@[simp, grind =]
lemma mem_leafHitEq_iff {Ω E : Type*} [TopologicalSpace E] {L : ℕ → Ω → Closeds E} {i : ℕ}
    {a u : Finset E} {ω : Ω} :
    ω ∈ leafHitEq L i a u ↔ (L i ω : Set E) ∩ (a : Set E) = (u : Set E) :=
  Iff.rfl

/-- Membership characterization for `leafHitNonempty`. -/
@[simp, grind =]
lemma mem_leafHitNonempty_iff {Ω E : Type*} [TopologicalSpace E] {L : ℕ → Ω → Closeds E} {i : ℕ}
    {a : Finset E} {ω : Ω} :
    ω ∈ leafHitNonempty L i a ↔ ((L i ω : Set E) ∩ (a : Set E)).Nonempty :=
  Iff.rfl

/-- `leafHitNonempty L i a` is the complement of `leafHitEq L i a ∅`. -/
lemma leafHitNonempty_eq_compl {Ω E : Type*} [TopologicalSpace E] (L : ℕ → Ω → Closeds E)
    (i : ℕ) (a : Finset E) : leafHitNonempty L i a = (leafHitEq L i a ∅)ᶜ := by
  ext ω; simp [Set.nonempty_iff_ne_empty]

/-- Measurability of `leafHitEq L i a u`. -/
lemma measurableSet_leafHitEq {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)]
    {L : ℕ → Ω → Closeds E} {i : ℕ} (hL : Measurable (L i)) (a u : Finset E) :
    MeasurableSet (leafHitEq L i a u) :=
  (measurableSet_closeds_inter_eq a u).preimage hL

/-- Measurability of `leafHitNonempty L i a`. -/
lemma measurableSet_leafHitNonempty {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    [MeasurableSpace (Closeds E)] [BorelSpace (Closeds E)]
    {L : ℕ → Ω → Closeds E} {i : ℕ} (hL : Measurable (L i)) (a : Finset E) :
    MeasurableSet (leafHitNonempty L i a) :=
  (measurableSet_closeds_inter_nonempty a).preimage hL

end LeafEvents

/-! ### Shift-invariance and first-hit conditioning (`prior.tex:27-66`) -/

section ShiftAndFirstHit

private lemma measurable_leaf {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (i : ℕ) : Measurable (env.leaf i) :=
  (isConnectedRandomClosedSet_iff.mp (env.isConnectedRandomClosedSet_leaf i)).1.2

private lemma measurable_shape {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (i : ℕ) : Measurable (env.shape i) :=
  (isConnectedRandomClosedSet_iff.mp (env.shape_connected_closed i)).1.2

private def shiftSeq {E : Type*} [TopologicalSpace E] (c : ℕ → Closeds E) : ℕ → Closeds E :=
  fun k ↦ c (k + 1)

private lemma measurable_shiftSeq {E : Type*} [TopologicalSpace E] [MeasurableSpace (Closeds E)] :
    Measurable (shiftSeq : (ℕ → Closeds E) → ℕ → Closeds E) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)

/-- In a `DeadLeavesEnvironment`, leaf `0` is independent of the shifted leaf sequence
`(fun ω k ↦ env.leaf (k + 1) ω)` (`prior.tex:46-59`). -/
lemma indepFun_leaf_zero_shift {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω) :
    IndepFun (env.leaf 0) (fun ω k ↦ env.leaf (k + 1) ω) env.measure := by
  have hdisj : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]; rintro x hx ⟨k, rfl⟩; simp at hx
  exact (env.iIndepFun_leaf.indepFun_set {0} (Set.range Nat.succ) hdisj
    (measurable_leaf env)).comp (measurable_pi_apply ⟨0, rfl⟩)
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ⟨k + 1, k, rfl⟩)

/-- In a `DeadLeavesEnvironment`, the shifted leaf sequence has the exact same joint law as
`(fun ω k ↦ env.leaf k ω)` (`prior.tex:46-48`). -/
lemma map_shift_leaf_eq {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω) :
    env.measure.map (fun ω k ↦ env.leaf (k + 1) ω) =
      env.measure.map (fun ω k ↦ env.leaf k ω) := by
  have := env.isProb
  have hm_pi : Measurable (fun ω k ↦ env.leaf k ω) := measurable_pi_iff.mpr (measurable_leaf env)
  have hcomp : (fun ω k ↦ env.leaf (k + 1) ω) = shiftSeq ∘ (fun ω k ↦ env.leaf k ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_shiftSeq hm_pi,
    env.iIndepFun_leaf.map_fun_eq_infinitePi_map (measurable_leaf env)]
  change (Measure.infinitePi (fun k ↦ env.measure.map (env.leaf k))).map
      (fun f k ↦ f (Nat.succ k)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
  congrm Measure.infinitePi fun k ↦ ?_
  exact (env.identDistrib_leaf (k + 1) k).map_eq

/-- Every leaf `env.leaf i` has the same hitting-event probability as `env.leaf 0`. -/
lemma measure_leafHitEq_eq {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a u : Finset (EuclideanSpace ℝ (Fin 2))) :
    env.measure (leafHitEq env.leaf i a u) = env.measure (leafHitEq env.leaf 0 a u) := by
  let S : Set (Closeds (EuclideanSpace ℝ (Fin 2))) :=
    {C | (C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _) = (u : Set _)}
  have hS : MeasurableSet S := measurableSet_closeds_inter_eq a u
  change env.measure (env.leaf i ⁻¹' S) = env.measure (env.leaf 0 ⁻¹' S)
  rw [← Measure.map_apply (measurable_leaf env i) hS,
    ← Measure.map_apply (measurable_leaf env 0) hS, (env.identDistrib_leaf i 0).map_eq]

/-- Every leaf `env.leaf i` has the same nonempty-hit probability as `env.leaf 0`. -/
lemma measure_leafHitNonempty_eq {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a : Finset (EuclideanSpace ℝ (Fin 2))) :
    env.measure (leafHitNonempty env.leaf i a) = env.measure (leafHitNonempty env.leaf 0 a) := by
  let S : Set (Closeds (EuclideanSpace ℝ (Fin 2))) :=
    {C | ((C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty}
  have hS : MeasurableSet S := measurableSet_closeds_inter_nonempty a
  change env.measure (env.leaf i ⁻¹' S) = env.measure (env.leaf 0 ⁻¹' S)
  rw [← Measure.map_apply (measurable_leaf env i) hS,
    ← Measure.map_apply (measurable_leaf env 0) hS, (env.identDistrib_leaf i 0).map_eq]

private lemma measure_leaf0_inter_shift {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {S₀ : Set (Closeds (EuclideanSpace ℝ (Fin 2)))}
    (hS₀ : MeasurableSet S₀) {R : Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2)))}
    (hR : MeasurableSet R) :
    env.measure ((env.leaf 0 ⁻¹' S₀) ∩ ((fun ω k ↦ env.leaf (k + 1) ω) ⁻¹' R)) =
      env.measure (env.leaf 0 ⁻¹' S₀) * env.measure ((fun ω k ↦ env.leaf k ω) ⁻¹' R) := by
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_leaf_zero_shift env)) _ _ hS₀ hR
  have hm_shift : Measurable (fun ω k ↦ env.leaf (k + 1) ω) :=
    measurable_pi_iff.mpr fun k ↦ measurable_leaf env (k + 1)
  have hm_pi : Measurable (fun ω k ↦ env.leaf k ω) := measurable_pi_iff.mpr (measurable_leaf env)
  rw [hind, ← Measure.map_apply hm_shift hR, map_shift_leaf_eq env, Measure.map_apply hm_pi hR]

private lemma visiblePart_shift_of_inter_eq_empty {E : Type*} [TopologicalSpace E]
    (c : ℕ → Closeds E) (a : Finset E) (h0 : (c 0 : Set E) ∩ (a : Set E) = ∅) (r : ℕ) :
    visiblePart (fun j ↦ (c j : Set E)) (a : Set E) (r + 1) =
      visiblePart (fun j ↦ (c (j + 1) : Set E)) (a : Set E) r := by
  ext x; simp only [mem_visiblePart_iff]
  refine ⟨fun ⟨hx, hocc, hxa⟩ ↦ ⟨hx, fun j hj ↦ hocc (j + 1) (Nat.succ_lt_succ hj), hxa⟩,
    fun ⟨hx, hocc, hxa⟩ ↦ ⟨hx, fun j hj ↦ ?_, hxa⟩⟩
  rcases j with _ | j
  · intro hx0; exact False.elim (by rw [← h0]; exact ⟨hx0, hxa⟩ : x ∈ (∅ : Set E))
  · exact hocc j (Nat.succ_lt_succ_iff.mp hj)

private lemma visiblePart_shift_of_inter_eq_part {E : Type*} [TopologicalSpace E] [DecidableEq E]
    (c : ℕ → Closeds E) (a u : Finset E) (h0 : (c 0 : Set E) ∩ (a : Set E) = (u : Set E))
    (r : ℕ) :
    visiblePart (fun j ↦ (c j : Set E)) (a : Set E) (r + 1) =
      visiblePart (fun j ↦ (c (j + 1) : Set E)) ((a \ u : Finset E) : Set E) r := by
  ext x
  simp only [mem_visiblePart_iff, Finset.coe_sdiff, mem_sdiff, Finset.mem_coe]
  have h0x : (x ∈ (c 0 : Set E) ∧ x ∈ a) ↔ x ∈ u := by
    simpa [mem_inter_iff, Finset.mem_coe] using Set.ext_iff.mp h0 x
  refine ⟨fun ⟨hx, hocc, hxa⟩ ↦ ⟨hx, fun j hj ↦ hocc (j + 1) (Nat.succ_lt_succ hj), hxa,
      fun hxu ↦ hocc 0 (Nat.succ_pos r) (h0x.mpr hxu).1⟩,
    fun ⟨hx, hocc, hxa, hxu⟩ ↦ ⟨hx, fun j hj ↦ ?_, hxa⟩⟩
  rcases j with _ | j
  · intro hx0; exact hxu (h0x.mp ⟨hx0, hxa⟩)
  · exact hocc j (Nat.succ_lt_succ_iff.mp hj)

private lemma real_inter_empty_eq {E : Type*} [TopologicalSpace E] [DecidableEq E]
    {a : Finset E} {m : ℕ} {v : Fin (m + 1) → Finset E} (hv : IsOrderedFinpartition a v) :
    {c : ℕ → Closeds E | (c 0 : Set E) ∩ (a : Set E) = ∅} ∩ orderedLeafRealization a v =
      {c : ℕ → Closeds E | (c 0 : Set E) ∩ (a : Set E) = ∅} ∩
        shiftSeq ⁻¹' orderedLeafRealization a v := by
  ext c
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_orderedLeafRealization_iff]
  constructor
  · rintro ⟨h0, hcov, k, hk_mono, hvis⟩
    have hkpos : ∀ i, 0 < k i := fun i ↦ by
      by_contra hle
      rcases hv.1 i with ⟨x, hxi⟩
      have hx0 : x ∈ visiblePart (fun m ↦ (c m : Set E)) (a : Set E) 0 := by
        rw [← Nat.eq_zero_of_not_pos hle, hvis i]; exact hxi
      have hm := mem_visiblePart_iff.mp hx0
      exact (by rw [← h0]; exact ⟨hm.1, hm.2.2⟩ : x ∈ (∅ : Set E))
    refine ⟨h0, fun x hxa ↦ ?_, fun i ↦ k i - 1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rcases mem_iUnion.mp (hcov hxa) with ⟨_ | j, hxj⟩
      · exact False.elim (by rw [← h0]; exact ⟨hxj, hxa⟩ : x ∈ (∅ : Set E))
      · exact mem_iUnion.mpr ⟨j, hxj⟩
    · have h1 := hkpos i; have h2 := hk_mono hij; dsimp only; omega
    · change visiblePart (fun j ↦ (c (j + 1) : Set E)) (a : Set E) (k i - 1) = (v i : Set E)
      rw [← visiblePart_shift_of_inter_eq_empty c a h0, Nat.sub_add_cancel (hkpos i)]; exact hvis i
  · rintro ⟨h0, hcov, k, hk_mono, hvis⟩
    refine ⟨h0, fun x hxa ↦ ?_, fun i ↦ k i + 1,
      fun i j hij ↦ Nat.succ_lt_succ (hk_mono hij), fun i ↦ ?_⟩
    · rcases mem_iUnion.mp (hcov hxa) with ⟨j, hxj⟩; exact mem_iUnion.mpr ⟨j + 1, hxj⟩
    · rw [visiblePart_shift_of_inter_eq_empty c a h0]; exact hvis i

private lemma real_inter_v0_eq {E : Type*} [TopologicalSpace E] [DecidableEq E]
    {a : Finset E} {m : ℕ} {v : Fin (m + 1) → Finset E} (hv : IsOrderedFinpartition a v) :
    {c : ℕ → Closeds E | (c 0 : Set E) ∩ (a : Set E) = (v 0 : Set E)} ∩
        orderedLeafRealization a v =
      {c : ℕ → Closeds E | (c 0 : Set E) ∩ (a : Set E) = (v 0 : Set E)} ∩
        shiftSeq ⁻¹' orderedLeafRealization (a \ v 0) (Fin.tail v) := by
  ext c
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_orderedLeafRealization_iff, Fin.tail]
  constructor
  · rintro ⟨h0, hcov, k, hk_mono, hvis⟩
    have hk0 : k 0 = 0 := by
      by_contra hne
      rcases hv.1 0 with ⟨x, hx0⟩
      have hx_inter : x ∈ (c 0 : Set E) ∩ (a : Set E) := by rw [h0]; exact hx0
      have hx_vis0 : x ∈ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) 0 :=
        mem_visiblePart_iff.mpr ⟨hx_inter.1, fun j hj ↦ False.elim (Nat.not_lt_zero j hj),
          hx_inter.2⟩
      exact Set.disjoint_left.mp (disjoint_visiblePart _ (a : Set E) (Ne.symm hne))
        hx_vis0 (by rw [hvis 0]; exact hx0)
    have hksucc_pos : ∀ i : Fin m, 0 < k i.succ := fun i ↦ hk0 ▸ hk_mono (Fin.succ_pos i)
    refine ⟨h0, fun x hx ↦ ?_, fun i ↦ k i.succ - 1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Finset.coe_sdiff, mem_sdiff, Finset.mem_coe] at hx
      rcases mem_iUnion.mp (hcov hx.1) with ⟨_ | j, hxj⟩
      · exact False.elim (hx.2 ((Set.ext_iff.mp h0 x).mp ⟨hxj, hx.1⟩))
      · exact mem_iUnion.mpr ⟨j, hxj⟩
    · have h1 := hksucc_pos i; have h2 := hk_mono (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only; omega
    · change visiblePart (fun j ↦ (c (j + 1) : Set E)) ((a \ v 0 : Finset E) : Set E)
        (k i.succ - 1) = (v i.succ : Set E)
      rw [← visiblePart_shift_of_inter_eq_part c a (v 0) h0, Nat.sub_add_cancel (hksucc_pos i)]
      exact hvis i.succ
  · rintro ⟨h0, hcov, k, hk_mono, hvis⟩
    refine ⟨h0, fun x hxa ↦ ?_, Fin.cons 0 (fun i ↦ k i + 1), ?_, ?_⟩
    · by_cases hxv0 : x ∈ v 0
      · exact mem_iUnion.mpr ⟨0, ((Set.ext_iff.mp h0 x).mpr hxv0).1⟩
      · rcases mem_iUnion.mp (hcov (by rw [Finset.coe_sdiff]; exact ⟨hxa, hxv0⟩)) with ⟨j, hxj⟩
        exact mem_iUnion.mpr ⟨j + 1, hxj⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact False.elim (lt_irrefl 0 hij)
      · exact Nat.succ_pos _
      · exact False.elim (Fin.not_lt_zero _ hij)
      · exact Nat.succ_lt_succ (hk_mono (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Fin.cons_zero]
        ext x; have h0x := Set.ext_iff.mp h0 x
        simpa [mem_visiblePart_iff, mem_inter_iff, Finset.mem_coe] using h0x
      · simp only [Fin.cons_succ]
        rw [visiblePart_shift_of_inter_eq_part c a (v 0) h0]; exact hvis j

private lemma real_inter_other_eq_empty {E : Type*} [TopologicalSpace E] [DecidableEq E]
    {a : Finset E} {m : ℕ} {v : Fin (m + 1) → Finset E} (hv : IsOrderedFinpartition a v) :
    {c : ℕ → Closeds E |
      (c 0 : Set E) ∩ (a : Set E) ≠ (v 0 : Set E) ∧
        (c 0 : Set E) ∩ (a : Set E) ≠ ∅} ∩ orderedLeafRealization a v = ∅ := by
  ext c
  simp only [mem_inter_iff, mem_ofPred_eq, mem_orderedLeafRealization_iff, mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨hne_v0, hne_emp⟩, _, k, hk_mono, hvis⟩
  by_cases hk0 : k 0 = 0
  · apply hne_v0; rw [← hvis 0, hk0]
    ext x; simp [mem_visiblePart_iff, mem_inter_iff]
  · apply hne_emp; ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxc hxa
    rcases Finset.mem_biUnion.mp (hv.2.2.symm ▸ hxa) with ⟨i, -, hxi⟩
    have hx_vis0 : x ∈ visiblePart (fun j ↦ (c j : Set E)) (a : Set E) 0 :=
      mem_visiblePart_iff.mpr ⟨hxc, fun j hj ↦ False.elim (Nat.not_lt_zero j hj), hxa⟩
    have hki0 : 0 ≠ k i := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Ne.symm hk0
      · exact (lt_of_le_of_lt (Nat.zero_le _) (hk_mono (Fin.succ_pos j))).ne
    exact Set.disjoint_left.mp (disjoint_visiblePart _ (a : Set E) hki0) hx_vis0
      (by rw [hvis i]; exact hxi)

/-- Three-case partition of `orderedLeafEvent` by `L_0 ∩ a` (`prior.tex:31-38`). -/
lemma three_case_partition_leafHit {Ω E : Type*} [TopologicalSpace E] [DecidableEq E]
    {L : ℕ → Ω → Closeds E} {a : Finset E} {m : ℕ} {v : Fin (m + 1) → Finset E}
    (hv : IsOrderedFinpartition a v) :
    Disjoint (leafHitEq L 0 a (v 0)) (leafHitEq L 0 a ∅) ∧
      ((leafHitEq L 0 a (v 0))ᶜ ∩ (leafHitEq L 0 a ∅)ᶜ) ∩ orderedLeafEvent L a v = ∅ := by
  refine ⟨Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_, ?_⟩
  · simp only [mem_leafHitEq_iff, Finset.coe_empty] at h1 h2
    exact (hv.1 0).ne_empty (Finset.coe_eq_empty.mp (h1.symm.trans h2))
  · ext ω
    have h := congrArg (fun S : Set (ℕ → Closeds E) ↦ (fun k ↦ L k ω) ∈ S)
      (real_inter_other_eq_empty hv)
    simpa [orderedLeafEvent, leafHitEq] using h

/-- First-hit decomposition (Eq. (8), `prior.tex:41-44`) in `ℝ≥0∞`. -/
theorem top_leaf_prob {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    env.measure (orderedLeafEvent env.leaf a v) =
      env.measure[orderedLeafEvent env.leaf a v | leafHitEq env.leaf 0 a (v 0)] *
          env.measure (leafHitEq env.leaf 0 a (v 0)) +
        env.measure[orderedLeafEvent env.leaf a v | leafHitEq env.leaf 0 a ∅] *
          env.measure (leafHitEq env.leaf 0 a ∅) := by
  have := env.isProb
  have hM := measurableSet_orderedLeafEvent (measurable_leaf env) a v
  have h1 := measurableSet_leafHitEq (measurable_leaf env 0) a (v 0)
  have h2 := measurableSet_leafHitEq (measurable_leaf env 0) a ∅
  obtain ⟨hdisj, himp⟩ := three_case_partition_leafHit (L := env.leaf) hv
  rw [cond_mul_eq_inter h1 _ env.measure, cond_mul_eq_inter h2 _ env.measure]
  have hsplit : orderedLeafEvent env.leaf a v =
      (leafHitEq env.leaf 0 a (v 0) ∩ orderedLeafEvent env.leaf a v) ∪
        (leafHitEq env.leaf 0 a ∅ ∩ orderedLeafEvent env.leaf a v) := by
    ext ω; simp only [mem_union, mem_inter_iff]
    refine ⟨fun hω ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    by_cases hv0 : ω ∈ leafHitEq env.leaf 0 a (v 0)
    · exact Or.inl ⟨hv0, hω⟩
    · by_cases hemp : ω ∈ leafHitEq env.leaf 0 a ∅
      · exact Or.inr ⟨hemp, hω⟩
      · exact False.elim (Set.notMem_empty ω (himp ▸ ⟨⟨hv0, hemp⟩, hω⟩))
  conv_lhs => rw [hsplit]
  exact measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left) (h2.inter hM)

private lemma inter_leafHitEq_empty_measure {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    env.measure (leafHitEq env.leaf 0 a ∅ ∩ orderedLeafEvent env.leaf a v) =
      env.measure (leafHitEq env.leaf 0 a ∅) * env.measure (orderedLeafEvent env.leaf a v) := by
  have hinter : leafHitEq env.leaf 0 a ∅ ∩ orderedLeafEvent env.leaf a v =
      (env.leaf 0 ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
        (C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _) =
          ((∅ : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))}) ∩
      ((fun ω k ↦ env.leaf (k + 1) ω) ⁻¹' orderedLeafRealization a v) := by
    ext ω
    have h := congrArg (fun S : Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) ↦
      (fun k ↦ env.leaf k ω) ∈ S) (real_inter_empty_eq hv)
    simpa [leafHitEq, orderedLeafEvent, shiftSeq] using h
  rw [hinter]
  exact measure_leaf0_inter_shift env
    (measurableSet_closeds_inter_eq a (∅ : Finset (EuclideanSpace ℝ (Fin 2))))
    (measurableSet_orderedLeafRealization a v)

private lemma inter_leafHitEq_v0_measure {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    env.measure (leafHitEq env.leaf 0 a (v 0) ∩ orderedLeafEvent env.leaf a v) =
      env.measure (leafHitEq env.leaf 0 a (v 0)) *
        env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v)) := by
  have hinter : leafHitEq env.leaf 0 a (v 0) ∩ orderedLeafEvent env.leaf a v =
      (env.leaf 0 ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
        (C : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _) = (v 0 : Set _)}) ∩
      ((fun ω k ↦ env.leaf (k + 1) ω) ⁻¹' orderedLeafRealization (a \ v 0) (Fin.tail v)) := by
    ext ω
    have h := congrArg (fun S : Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) ↦
      (fun k ↦ env.leaf k ω) ∈ S) (real_inter_v0_eq hv)
    simpa [leafHitEq, orderedLeafEvent, shiftSeq] using h
  rw [hinter]
  exact measure_leaf0_inter_shift env (measurableSet_closeds_inter_eq a (v 0))
    (measurableSet_orderedLeafRealization (a \ v 0) (Fin.tail v))

/-- Conditioning on `L_0 ∩ a = ∅` preserves `P(M_a)` (`prior.tex:52`). -/
lemma cond_empty_hit_eq {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hne : env.measure (leafHitEq env.leaf 0 a ∅) ≠ 0) :
    env.measure[orderedLeafEvent env.leaf a v | leafHitEq env.leaf 0 a ∅] =
      env.measure (orderedLeafEvent env.leaf a v) := by
  have := env.isProb
  rw [cond_apply (measurableSet_leafHitEq (measurable_leaf env 0) a ∅),
    inter_leafHitEq_empty_measure env hv, ← mul_assoc,
    ENNReal.inv_mul_cancel hne (measure_ne_top env.measure _), one_mul]

/-- Conditioning on `L_0 ∩ a = v 0` reduces `P(M_a)` to `P(M_{a \ v 0})` (`prior.tex:58`). -/
lemma cond_v0_hit_eq {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hne : env.measure (leafHitEq env.leaf 0 a (v 0)) ≠ 0) :
    env.measure[orderedLeafEvent env.leaf a v | leafHitEq env.leaf 0 a (v 0)] =
      env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v)) := by
  have := env.isProb
  rw [cond_apply (measurableSet_leafHitEq (measurable_leaf env 0) a (v 0)),
    inter_leafHitEq_v0_measure env hv, ← mul_assoc,
    ENNReal.inv_mul_cancel hne (measure_ne_top env.measure _), one_mul]

/-- Any nonempty finite `a ⊆ A` on a dead-leaves-partitioned domain `A` is hit by leaf `0`
with strictly positive probability (`prior.tex:63-64`). -/
lemma leafHitNonempty_pos_of_isDeadLeavesPartition {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) (hane : a.Nonempty) :
    0 < env.measure (leafHitNonempty env.leaf 0 a) := by
  have := env.isProb
  by_contra hle
  have hunion : env.measure (⋃ i : ℕ, leafHitNonempty env.leaf i a) = 0 :=
    measure_iUnion_null fun i ↦ by
      rw [measure_leafHitNonempty_eq env i a, le_antisymm (not_lt.mp hle) bot_le]
  rcases hane with ⟨x, hxa⟩
  have hmem : ∀ᵐ ω ∂env.measure, ω ∈ ⋃ i : ℕ, leafHitNonempty env.leaf i a := by
    refine ((isDeadLeavesPartition_iff_ae_isPartitionOf.mp hpart).mono fun ω hω ↦
      (isPartitionOf_iff.mp hω).2).mono fun ω hω ↦ ?_
    rcases mem_iUnion.mp (by rw [hω]; exact haA hxa) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨i, ⟨x, (mem_visiblePart_iff.mp hxi).1, hxa⟩⟩
  have hcompl : env.measure (⋃ i : ℕ, leafHitNonempty env.leaf i a)ᶜ = 0 := ae_iff.mp hmem
  have hle_univ : env.measure Set.univ ≤
      env.measure (⋃ i, leafHitNonempty env.leaf i a) +
        env.measure (⋃ i, leafHitNonempty env.leaf i a)ᶜ := by
    rw [← union_compl_self (⋃ i, leafHitNonempty env.leaf i a)]; exact measure_union_le _ _
  rw [measure_univ, hunion, hcompl, add_zero] at hle_univ
  exact one_ne_zero (le_antisymm hle_univ bot_le)

private lemma top_leaf_prob_reduced_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {a : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hne : 0 < env.measure (leafHitNonempty env.leaf 0 a)) :
    env.measure (orderedLeafEvent env.leaf a v) =
      (env.measure (leafHitEq env.leaf 0 a (v 0)) /
          env.measure (leafHitNonempty env.leaf 0 a)) *
        env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v)) := by
  have := env.isProb
  have h1 := measurableSet_leafHitEq (measurable_leaf env 0) a (v 0)
  have h2 := measurableSet_leafHitEq (measurable_leaf env 0) a ∅
  have htop := top_leaf_prob env hv
  rw [cond_mul_eq_inter h1 _ env.measure, cond_mul_eq_inter h2 _ env.measure,
    inter_leafHitEq_v0_measure env hv, inter_leafHitEq_empty_measure env hv] at htop
  have hsum_one : env.measure (leafHitNonempty env.leaf 0 a) +
      env.measure (leafHitEq env.leaf 0 a ∅) = 1 := by
    rw [leafHitNonempty_eq_compl, add_comm, measure_add_measure_compl h2, measure_univ]
  have hprod_eq : env.measure (leafHitNonempty env.leaf 0 a) *
      env.measure (orderedLeafEvent env.leaf a v) =
      env.measure (leafHitEq env.leaf 0 a (v 0)) *
        env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v)) := by
    apply (ENNReal.add_left_inj
      (ENNReal.mul_ne_top (measure_ne_top env.measure _) (measure_ne_top env.measure _))).mp
    rw [← add_mul, hsum_one, one_mul]
    exact htop
  rw [← one_mul (env.measure (orderedLeafEvent env.leaf a v)),
    ← ENNReal.inv_mul_cancel hne.ne' (measure_ne_top env.measure _), mul_assoc, hprod_eq,
    ENNReal.div_eq_inv_mul]
  ac_rfl

/-- Recursive reduction formula (Eq. (10), `prior.tex:61-66`) in
`ℝ≥0∞`. -/
theorem top_leaf_prob_reduced {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hpart : IsDeadLeavesPartition env A)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    {m : ℕ} {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hv : IsOrderedFinpartition a v) :
    env.measure (orderedLeafEvent env.leaf a v) =
      (env.measure (leafHitEq env.leaf 0 a (v 0)) /
          env.measure (leafHitNonempty env.leaf 0 a)) *
        env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v)) :=
  top_leaf_prob_reduced_of_pos env hv (leafHitNonempty_pos_of_isDeadLeavesPartition env hpart haA
    (by rcases hv.1 0 with ⟨x, hx⟩; exact ⟨x, hv.subset 0 hx⟩))

/-- Real-valued recursive reduction (Eq. (10), `prior.tex:61-66`). -/
theorem top_leaf_prob_reduced_toReal {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    (env.measure (orderedLeafEvent env.leaf a v)).toReal =
      ((env.measure (leafHitEq env.leaf 0 a (v 0))).toReal /
          (env.measure (leafHitNonempty env.leaf 0 a)).toReal) *
        (env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v))).toReal := by
  rw [top_leaf_prob_reduced env hpart haA hv, ENNReal.toReal_mul, ENNReal.toReal_div]

end ShiftAndFirstHit

/-! ### Prior decomposition, inclusion probabilities, and `B`-invariance -/

section PriorDecompositionTheorem

private lemma orderedLeafEvent_empty {Ω E : Type*} [TopologicalSpace E] (L : ℕ → Ω → Closeds E)
    (v : Fin 0 → Finset E) : orderedLeafEvent L ∅ v = Set.univ := by
  ext ω
  simp only [mem_orderedLeafEvent_iff, Finset.coe_empty, empty_subset, true_and, mem_univ,
    iff_true]
  exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

private lemma orderedPrior_eq_prod_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) :
    ∀ {n : ℕ} {a : Finset (EuclideanSpace ℝ (Fin 2))}
      {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))},
      IsOrderedFinpartition a v →
      (∀ i : Fin n, 0 < env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i))) →
      env.measure (orderedLeafEvent env.leaf a v) =
        ∏ i : Fin n,
          env.measure (leafHitEq env.leaf i.1 (remainingPixels a v i) (v i)) /
            env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i))
  | 0, a, v, hv, _ => by
    have := env.isProb
    have ha0 : a = ∅ := by rw [← hv.2.2]; simp
    subst ha0; simp [orderedLeafEvent_empty]
  | m + 1, a, v, hv, hpos => by
    have hred := top_leaf_prob_reduced_of_pos env hv (by simpa using hpos 0)
    have ih := orderedPrior_eq_prod_of_pos env (isOrderedFinpartition_tail hv) fun i ↦ by
      rw [remainingPixels_tail, measure_leafHitNonempty_eq env i.1,
        ← measure_leafHitNonempty_eq env i.succ.1]
      exact hpos i.succ
    rw [hred, ih, Fin.prod_univ_succ]
    congr 1
    · simp [remainingPixels_zero]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [remainingPixels_tail, measure_leafHitEq_eq env i.1,
        ← measure_leafHitEq_eq env i.succ.1, measure_leafHitNonempty_eq env i.1,
        ← measure_leafHitNonempty_eq env i.succ.1]
      rfl

/-- Theorem 1 (ordered case, `prior.tex:15`). -/
theorem orderedPrior_eq_prod {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hpart : IsDeadLeavesPartition env A)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    {n : ℕ} {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    env.measure (orderedLeafEvent env.leaf a v) =
      ∏ i : Fin n,
        env.measure (leafHitEq env.leaf i.1 (remainingPixels a v i) (v i)) /
          env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i)) := by
  refine orderedPrior_eq_prod_of_pos env hv fun i ↦ ?_
  rw [measure_leafHitNonempty_eq env i.1]
  rcases hv.1 i with ⟨x, hx⟩
  exact leafHitNonempty_pos_of_isDeadLeavesPartition env hpart
    ((Finset.coe_subset.mpr (remainingPixels_subset a v i)).trans haA)
    ⟨x, subset_remainingPixels hv i hx⟩

/-- Real-valued version of `orderedPrior_eq_prod` (`prior.tex:15`). -/
theorem orderedPrior_eq_prod_toReal {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {n : ℕ}
    {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    (env.measure (orderedLeafEvent env.leaf a v)).toReal =
      ∏ i : Fin n,
        (env.measure (leafHitEq env.leaf i.1 (remainingPixels a v i) (v i))).toReal /
          (env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i))).toReal := by
  rw [orderedPrior_eq_prod env hpart haA hv, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_div _ _

/-- Theorem 1 (unordered case, `prior.tex:20`). -/
theorem unorderedPrior_eq_sum_perm_prod {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) (P : Finpartition a)
    {n : ℕ} (e : Fin n ≃ P.parts) :
    env.measure (unorderedLeafEvent env.leaf a P) =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n,
          env.measure (leafHitEq env.leaf i.1
            (remainingPixels a (fun j ↦ (e (σ j)).1) i) (e (σ i)).1) /
            env.measure (leafHitNonempty env.leaf i.1
              (remainingPixels a (fun j ↦ (e (σ j)).1) i)) := by
  rw [unorderedLeafEvent_eq_iUnion env.leaf a P e,
    measure_iUnion (pairwise_disjoint_orderedLeafEvent_perm env.leaf a P e)
      (fun _ ↦ measurableSet_orderedLeafEvent (measurable_leaf env) a _), tsum_fintype]
  exact Finset.sum_congr rfl fun σ _ ↦
    orderedPrior_eq_prod env hpart haA (isOrderedFinpartition_of_finpartition P e σ)

/-- Real-valued version of `unorderedPrior_eq_sum_perm_prod` (`prior.tex:20`). -/
theorem unorderedPrior_eq_sum_perm_prod_toReal {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) (P : Finpartition a)
    {n : ℕ} (e : Fin n ≃ P.parts) :
    (env.measure (unorderedLeafEvent env.leaf a P)).toReal =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n,
          (env.measure (leafHitEq env.leaf i.1
            (remainingPixels a (fun j ↦ (e (σ j)).1) i) (e (σ i)).1)).toReal /
            (env.measure (leafHitNonempty env.leaf i.1
              (remainingPixels a (fun j ↦ (e (σ j)).1) i))).toReal := by
  have := env.isProb
  rw [unorderedPrior_eq_sum_perm_prod env hpart haA P e, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_div _ _
  · intro σ _
    rw [← orderedPrior_eq_prod env hpart haA (isOrderedFinpartition_of_finpartition P e σ)]
    exact measure_ne_top env.measure _

/-- Inclusion probability `Q_{a,i}(v) = P(L_{a,i} = v)` (`prior.tex:415-417`). -/
@[expose] noncomputable def inclusionProb {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (i : ℕ) (a v : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (env.measure (leafHitEq env.leaf i a v)).toReal

/-- Definitional formula for `inclusionProb`. -/
lemma inclusionProb_def {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a v : Finset (EuclideanSpace ℝ (Fin 2))) :
    inclusionProb env i a v = (env.measure (leafHitEq env.leaf i a v)).toReal :=
  rfl

/-- Inclusion probabilities lie in `[0, 1]` (`prior.tex:416`). -/
lemma inclusionProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a v : Finset (EuclideanSpace ℝ (Fin 2))) :
    inclusionProb env i a v ∈ Set.Icc 0 1 := by
  have := env.isProb
  rw [inclusionProb_def]
  exact ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans_eq
      ENNReal.toReal_one⟩

/-- Independence of `Q_{a,i}(v)` from leaf index `i`. -/
lemma inclusionProb_eq_zero_index {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a v : Finset (EuclideanSpace ℝ (Fin 2))) :
    inclusionProb env i a v = inclusionProb env 0 a v := by
  rw [inclusionProb_def, inclusionProb_def, measure_leafHitEq_eq env i a v]

/-- Complement formula `P(L_{a,i} ≠ ∅) = 1 - Q_{a,i}(∅)` (`prior.tex:95`). -/
lemma toReal_leafHitNonempty_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (i : ℕ) (a : Finset (EuclideanSpace ℝ (Fin 2))) :
    (env.measure (leafHitNonempty env.leaf i a)).toReal = 1 - inclusionProb env i a ∅ := by
  have := env.isProb
  have h2 := measurableSet_leafHitEq (measurable_leaf env i) a ∅
  rw [leafHitNonempty_eq_compl, prob_compl_eq_one_sub h2, ENNReal.toReal_sub_of_le
    (by simpa using prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one, inclusionProb_def]

/-- Non-empty leaf sum formula `P(L_{a,i} ≠ ∅) = ∑ v ∈ a.powerset.erase ∅, P(L_{a,i} = v)`
(`prior.tex:90`). -/
lemma leafHitNonempty_eq_sum {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (i : ℕ) (a : Finset (EuclideanSpace ℝ (Fin 2))) :
    env.measure (leafHitNonempty env.leaf i a) =
      ∑ v ∈ a.powerset.erase ∅, env.measure (leafHitEq env.leaf i a v) := by
  classical
  have hunion : leafHitNonempty env.leaf i a =
      ⋃ v ∈ a.powerset.erase ∅, leafHitEq env.leaf i a v := by
    ext ω
    simp only [mem_leafHitNonempty_iff, mem_iUnion, Finset.mem_erase, Finset.mem_powerset,
      mem_leafHitEq_iff, exists_prop]
    refine ⟨fun hne ↦ ?_, fun ⟨v, ⟨hvne, _⟩, hveq⟩ ↦
      by rw [hveq]; exact Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hvne)⟩
    let u : Finset (EuclideanSpace ℝ (Fin 2)) :=
      a.filter (· ∈ (env.leaf i ω : Set (EuclideanSpace ℝ (Fin 2))))
    have hueq : (env.leaf i ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (a : Set (EuclideanSpace ℝ (Fin 2))) = (u : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp [u, and_comm]
    exact ⟨u, ⟨fun h ↦ hne.ne_empty (by rw [h, Finset.coe_empty] at hueq; exact hueq),
      Finset.filter_subset _ _⟩, hueq⟩
  have hdisj : (a.powerset.erase ∅ : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun v ↦ leafHitEq env.leaf i a v) := fun v₁ _ v₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Finset.coe_injective (h1.symm.trans h2))
  rw [hunion]
  exact measure_biUnion_finset hdisj fun v _ ↦ measurableSet_leafHitEq (measurable_leaf env i) a v

/-- Real-valued non-empty leaf sum formula (`prior.tex:90, 95`). -/
lemma inclusionProb_one_sub_empty_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (i : ℕ) (a : Finset (EuclideanSpace ℝ (Fin 2))) :
    1 - inclusionProb env i a ∅ = ∑ v ∈ a.powerset.erase ∅, inclusionProb env i a v := by
  have := env.isProb
  rw [← toReal_leafHitNonempty_eq_one_sub, leafHitNonempty_eq_sum, ENNReal.toReal_sum]
  · rfl
  · intro v _; exact measure_ne_top env.measure _

/-- Single-step `Q`-form (`prior.tex:421`, Pitkow Eq. 14). -/
theorem top_leaf_prob_reduced_inclusionProb {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {m : ℕ}
    {v : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    (env.measure (orderedLeafEvent env.leaf a v)).toReal =
      (inclusionProb env 0 a (v 0) / (1 - inclusionProb env 0 a ∅)) *
        (env.measure (orderedLeafEvent env.leaf (a \ v 0) (Fin.tail v))).toReal := by
  rw [top_leaf_prob_reduced_toReal env hpart haA hv, inclusionProb_def,
    toReal_leafHitNonempty_eq_one_sub]

/-- Ordered prior decomposition in `Q`-notation (`prior.tex:425`). -/
theorem orderedPrior_eq_prod_inclusionProb {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {n : ℕ}
    {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v) :
    (env.measure (orderedLeafEvent env.leaf a v)).toReal =
      ∏ i : Fin n,
        inclusionProb env i.1 (remainingPixels a v i) (v i) /
          (1 - inclusionProb env i.1 (remainingPixels a v i) ∅) := by
  rw [orderedPrior_eq_prod_toReal env hpart haA hv]
  exact Finset.prod_congr rfl fun i _ ↦
    by rw [inclusionProb_def, toReal_leafHitNonempty_eq_one_sub]

/-! #### `B`-scaling invariance (`prior.tex:97`, `discussion.tex:5`) -/

private lemma measure_leaf0_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {S : Set (Closeds (EuclideanSpace ℝ (Fin 2)))}
    (hS : MeasurableSet S) :
    env.measure (env.leaf 0 ⁻¹' S) * MeasureTheory.volume env.boundSet =
      ∫⁻ X, MeasureTheory.volume (env.boundSet ∩
          {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})
        ∂(env.measure.map (env.shape 0)) := by
  have := env.isProb
  have hpi : IndepFun (env.pos 0) (env.shape 0) env.measure :=
    env.indep_pos_shape.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hlaw : env.measure.map (fun ω ↦ (env.pos 0 ω, env.shape 0 ω)) =
      (MeasureTheory.volume[|env.boundSet]).prod (env.measure.map (env.shape 0)) := by
    rw [hpi.map_prod_eq_prod_map_map (env.pos_measurable 0).aemeasurable
      (measurable_shape env 0).aemeasurable, (env.uniform_pos 0).map_eq]
  let T : Set (EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2))) :=
    (fun q ↦ translateCloseds q.1 q.2) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage measurable_translateCloseds
  have hpre : env.leaf 0 ⁻¹' S = (fun ω ↦ (env.pos 0 ω, env.shape 0 ω)) ⁻¹' T := by
    ext ω; simp [T]
  have hprob_vol : IsProbabilityMeasure (MeasureTheory.volume[|env.boundSet]) :=
    cond_isProbabilityMeasure_of_finite env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top
  have hm_int : Measurable (fun X : Closeds (EuclideanSpace ℝ (Fin 2)) ↦
      MeasureTheory.volume (env.boundSet ∩
        {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})) := by
    have hBS : MeasurableSet ((env.boundSet ×ˢ Set.univ) ∩ T) :=
      (env.measurable_boundSet.prod MeasurableSet.univ).inter hT
    simpa [T, Set.inter_def] using measurable_measure_prodMk_right (μ := MeasureTheory.volume) hBS
  have hl : env.measure (env.leaf 0 ⁻¹' S) = (MeasureTheory.volume env.boundSet)⁻¹ *
      ∫⁻ X, MeasureTheory.volume (env.boundSet ∩
          {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S})
        ∂(env.measure.map (env.shape 0)) := by
    rw [hpre, ← Measure.map_apply ((env.pos_measurable 0).prodMk (measurable_shape env 0)) hT,
      hlaw, Measure.prod_apply_symm hT]
    have hfun : (fun X : Closeds (EuclideanSpace ℝ (Fin 2)) ↦
          (MeasureTheory.volume[|env.boundSet]) ((fun p ↦ (p, X)) ⁻¹' T)) =
        fun X ↦ (MeasureTheory.volume env.boundSet)⁻¹ *
          MeasureTheory.volume (env.boundSet ∩
            {p : EuclideanSpace ℝ (Fin 2) | translateCloseds p X ∈ S}) := by
      ext X; rw [cond_apply env.measurable_boundSet]; rfl
    rw [hfun, lintegral_const_mul _ hm_int]
  rw [hl, mul_comm ((MeasureTheory.volume env.boundSet)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top, mul_one]

private lemma measure_leaf0_mul_boundSet_eq_of_subset {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (env₁ : DeadLeavesEnvironment Ω₁) (env₂ : DeadLeavesEnvironment Ω₂)
    (hB : env₁.boundSet ⊆ env₂.boundSet)
    (hshape : IdentDistrib (env₁.shape 0) (env₂.shape 0) env₁.measure env₂.measure)
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (hpad : ∀ᵐ X ∂(env₁.measure.map (env₁.shape 0)),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty →
          p ∈ env₁.boundSet)
    {S : Set (Closeds (EuclideanSpace ℝ (Fin 2)))} (hS : MeasurableSet S)
    (hsub : ∀ X p, translateCloseds p X ∈ S →
      ((translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty) :
    env₁.measure (env₁.leaf 0 ⁻¹' S) * MeasureTheory.volume env₁.boundSet =
      env₂.measure (env₂.leaf 0 ⁻¹' S) * MeasureTheory.volume env₂.boundSet := by
  rw [measure_leaf0_eq_lintegral env₁ hS, measure_leaf0_eq_lintegral env₂ hS, ← hshape.map_eq]
  refine lintegral_congr_ae (hpad.mono fun X hX ↦ congrArg MeasureTheory.volume ?_)
  ext p; exact ⟨fun ⟨hp, hS'⟩ ↦ ⟨hB hp, hS'⟩, fun ⟨_, hS'⟩ ↦ ⟨hX p (hsub X p hS'), hS'⟩⟩

/-- Enlarging `B₁ ⊆ B₂` scales `P(L_{b,0} = u)` (`u` nonempty) and `P(L_{b,0} ≠ ∅)` equally,
preserving every inclusion ratio `Q_b(u) / (1 - Q_b(∅))` (`prior.tex:97`, `discussion.tex:5`). -/
theorem inclusionProb_ratio_invariant_of_subset {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (env₁ : DeadLeavesEnvironment Ω₁) (env₂ : DeadLeavesEnvironment Ω₂)
    (hB : env₁.boundSet ⊆ env₂.boundSet)
    (hshape : IdentDistrib (env₁.shape 0) (env₂.shape 0) env₁.measure env₂.measure)
    {a b u : Finset (EuclideanSpace ℝ (Fin 2))} (hba : b ⊆ a) (hu : u.Nonempty)
    (hpad : ∀ᵐ X ∂(env₁.measure.map (env₁.shape 0)),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty →
          p ∈ env₁.boundSet)
    (hne₁ : 0 < env₁.measure (leafHitNonempty env₁.leaf 0 b)) :
    0 < env₂.measure (leafHitNonempty env₂.leaf 0 b) ∧
      env₂.measure (leafHitEq env₂.leaf 0 b u) /
          env₂.measure (leafHitNonempty env₂.leaf 0 b) =
        env₁.measure (leafHitEq env₁.leaf 0 b u) /
          env₁.measure (leafHitNonempty env₁.leaf 0 b) ∧
      inclusionProb env₂ 0 b u / (1 - inclusionProb env₂ 0 b ∅) =
        inclusionProb env₁ 0 b u / (1 - inclusionProb env₁ 0 b ∅) := by
  have heq_u : env₁.measure (leafHitEq env₁.leaf 0 b u) * MeasureTheory.volume env₁.boundSet =
      env₂.measure (leafHitEq env₂.leaf 0 b u) * MeasureTheory.volume env₂.boundSet :=
    measure_leaf0_mul_boundSet_eq_of_subset env₁ env₂ hB hshape hpad
      (measurableSet_closeds_inter_eq b u) fun X p hp ↦ by
        rcases hu with ⟨x, hxu⟩
        have hp' : (translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩
            (b : Set (EuclideanSpace ℝ (Fin 2))) = (u : Set (EuclideanSpace ℝ (Fin 2))) := hp
        have hxb : x ∈ (translateCloseds p X : Set _) ∩ (b : Set _) := by rw [hp']; exact hxu
        exact ⟨x, hxb.1, hba hxb.2⟩
  have heq_ne :
      env₁.measure (leafHitNonempty env₁.leaf 0 b) * MeasureTheory.volume env₁.boundSet =
        env₂.measure (leafHitNonempty env₂.leaf 0 b) * MeasureTheory.volume env₂.boundSet :=
    measure_leaf0_mul_boundSet_eq_of_subset env₁ env₂ hB hshape hpad
      (measurableSet_closeds_inter_nonempty b) fun _ _ ⟨x, hxX, hxb⟩ ↦ ⟨x, hxX, hba hxb⟩
  have hne₂ : 0 < env₂.measure (leafHitNonempty env₂.leaf 0 b) := by
    have hprod_pos : 0 < env₂.measure (leafHitNonempty env₂.leaf 0 b) *
        MeasureTheory.volume env₂.boundSet := by
      rw [← heq_ne]; exact ENNReal.mul_pos hne₁.ne' env₁.volume_boundSet_pos.ne'
    exact pos_iff_ne_zero.mpr (left_ne_zero_of_mul hprod_pos.ne')
  have hratio : env₂.measure (leafHitEq env₂.leaf 0 b u) /
      env₂.measure (leafHitNonempty env₂.leaf 0 b) =
      env₁.measure (leafHitEq env₁.leaf 0 b u) /
        env₁.measure (leafHitNonempty env₁.leaf 0 b) := by
    calc _ = (env₂.measure (leafHitEq env₂.leaf 0 b u) * MeasureTheory.volume env₂.boundSet) /
            (env₂.measure (leafHitNonempty env₂.leaf 0 b) * MeasureTheory.volume env₂.boundSet) :=
          (ENNReal.mul_div_mul_right _ _ env₂.volume_boundSet_pos.ne'
            env₂.volume_boundSet_ne_top).symm
      _ = (env₁.measure (leafHitEq env₁.leaf 0 b u) * MeasureTheory.volume env₁.boundSet) /
            (env₁.measure (leafHitNonempty env₁.leaf 0 b) *
              MeasureTheory.volume env₁.boundSet) := by rw [heq_u, heq_ne]
      _ = _ := ENNReal.mul_div_mul_right _ _ env₁.volume_boundSet_pos.ne'
            env₁.volume_boundSet_ne_top
  refine ⟨hne₂, hratio, ?_⟩
  rw [inclusionProb_def, ← toReal_leafHitNonempty_eq_one_sub, inclusionProb_def,
    ← toReal_leafHitNonempty_eq_one_sub, ← ENNReal.toReal_div, ← ENNReal.toReal_div, hratio]

/-- `B`-scaling invariance for ordered partition priors (`prior.tex:97`, `discussion.tex:5`). -/
theorem orderedPrior_invariant_of_subset {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (env₁ : DeadLeavesEnvironment Ω₁) (env₂ : DeadLeavesEnvironment Ω₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hpart₁ : IsDeadLeavesPartition env₁ A)
    (hB : env₁.boundSet ⊆ env₂.boundSet)
    (hshape : IdentDistrib (env₁.shape 0) (env₂.shape 0) env₁.measure env₂.measure)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    {n : ℕ} {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hpad : ∀ᵐ X ∂(env₁.measure.map (env₁.shape 0)),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty →
          p ∈ env₁.boundSet) :
    env₂.measure (orderedLeafEvent env₂.leaf a v) =
      env₁.measure (orderedLeafEvent env₁.leaf a v) := by
  have hstep : ∀ i : Fin n,
      0 < env₂.measure (leafHitNonempty env₂.leaf i.1 (remainingPixels a v i)) ∧
        env₂.measure (leafHitEq env₂.leaf i.1 (remainingPixels a v i) (v i)) /
            env₂.measure (leafHitNonempty env₂.leaf i.1 (remainingPixels a v i)) =
          env₁.measure (leafHitEq env₁.leaf i.1 (remainingPixels a v i) (v i)) /
            env₁.measure (leafHitNonempty env₁.leaf i.1 (remainingPixels a v i)) := fun i ↦ by
    have hpos1 : 0 < env₁.measure (leafHitNonempty env₁.leaf 0 (remainingPixels a v i)) := by
      rcases hv.1 i with ⟨x, hx⟩
      exact leafHitNonempty_pos_of_isDeadLeavesPartition env₁ hpart₁
        ((Finset.coe_subset.mpr (remainingPixels_subset a v i)).trans haA)
        ⟨x, subset_remainingPixels hv i hx⟩
    obtain ⟨h2, hr, _⟩ := inclusionProb_ratio_invariant_of_subset env₁ env₂ hB hshape
      (remainingPixels_subset a v i) (hv.1 i) hpad hpos1
    refine ⟨by rwa [measure_leafHitNonempty_eq env₂ i.1], ?_⟩
    rw [measure_leafHitEq_eq env₂ i.1, measure_leafHitNonempty_eq env₂ i.1,
      measure_leafHitEq_eq env₁ i.1, measure_leafHitNonempty_eq env₁ i.1, hr]
  rw [orderedPrior_eq_prod_of_pos env₂ hv (fun i ↦ (hstep i).1),
    orderedPrior_eq_prod env₁ hpart₁ haA hv]
  exact Finset.prod_congr rfl fun i _ ↦ (hstep i).2

/-- `B`-scaling invariance for unordered partition priors (`prior.tex:97`, `discussion.tex:5`). -/
theorem unorderedPrior_invariant_of_subset {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (env₁ : DeadLeavesEnvironment Ω₁) (env₂ : DeadLeavesEnvironment Ω₂)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hpart₁ : IsDeadLeavesPartition env₁ A)
    (hB : env₁.boundSet ⊆ env₂.boundSet)
    (hshape : IdentDistrib (env₁.shape 0) (env₂.shape 0) env₁.measure env₂.measure)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    (P : Finpartition a)
    (hpad : ∀ᵐ X ∂(env₁.measure.map (env₁.shape 0)),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        ((translateCloseds p X : Set (EuclideanSpace ℝ (Fin 2))) ∩ (a : Set _)).Nonempty →
          p ∈ env₁.boundSet) :
    env₂.measure (unorderedLeafEvent env₂.leaf a P) =
      env₁.measure (unorderedLeafEvent env₁.leaf a P) := by
  let e := P.parts.equivFin.symm
  rw [unorderedLeafEvent_eq_iUnion env₂.leaf a P e, unorderedLeafEvent_eq_iUnion env₁.leaf a P e,
    measure_iUnion (pairwise_disjoint_orderedLeafEvent_perm env₂.leaf a P e)
      (fun _ ↦ measurableSet_orderedLeafEvent (measurable_leaf env₂) a _),
    measure_iUnion (pairwise_disjoint_orderedLeafEvent_perm env₁.leaf a P e)
      (fun _ ↦ measurableSet_orderedLeafEvent (measurable_leaf env₁) a _),
    tsum_fintype, tsum_fintype]
  exact Finset.sum_congr rfl fun σ _ ↦
    orderedPrior_invariant_of_subset env₁ env₂ hpart₁ hB hshape haA
      (isOrderedFinpartition_of_finpartition P e σ) hpad

end PriorDecompositionTheorem

end Papers.arxiv_2512_05539
