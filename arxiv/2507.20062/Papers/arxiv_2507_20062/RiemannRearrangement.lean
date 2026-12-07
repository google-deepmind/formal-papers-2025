module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polymath Jr. 2020 Collaboration (Hadi Hammoud,
   Andrew D Harsh, Antonio Marino, Assaf Marzan, Daniil Nikolievich Shaposhnikov, Kealan Vasquez,
   Hui Xiao, Yunus Zeytuncu), "Type R $\lambda$-Permutation Approach to Velleman's Open Problem",
   arXiv:2507.20062, https://arxiv.org/abs/2507.20062v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20062.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Greedy Riemann Rearrangement and Type R Permutations

This module formalizes the textbook greedy Riemann rearrangement procedure and its Type R order
preservation and convergence properties for real series, under standard Lean axioms.

We isolate the structural rearrangeability condition `IsRiemannRearrangeable`, capturing term decay
to zero together with unboundedness of positive finite subsums above and nonpositive finite subsums
below. Both conditionally divergent series (`IsConditionallyDivergent.isRiemannRearrangeable`) and
conditionally convergent series (`isRiemannRearrangeable_of_seriesConverges_of_abs_seriesDiverges`)
satisfy `IsRiemannRearrangeable`.

For any `a : ℕ → ℝ` and target limit `r : ℝ`, we construct the greedy rearrangement permutation
`riemannPerm a r : Equiv.Perm ℕ` that repeatedly chooses the least unused positive index whenever
the current partial sum is at most `r` and the least unused nonpositive index whenever the current
partial sum exceeds `r` (defaulting to `Equiv.refl ℕ` when `a` is not rearrangeable). When
`IsRiemannRearrangeable a` holds, we prove that `riemannPerm a r` is a bijection on `ℕ`, is a
Type R permutation of `a`, rearranges `a` to converge to `r`, and satisfies exact step-threshold
characterizations before positive and nonpositive selections.

## Main declarations

* `Papers.arxiv_2507_20062.IsRiemannRearrangeable`,
  `Papers.arxiv_2507_20062.isRiemannRearrangeable_def`: predicate expressing term decay to zero
  and unbounded positive and nonpositive interval subsums, with infinitude of `posIndices` and
  `negIndices` (`IsRiemannRearrangeable.posIndices_infinite`,
  `IsRiemannRearrangeable.negIndices_infinite`, `IsRiemannRearrangeable.hasAlternatingBlocks`) and
  transfer from conditionally divergent and conditionally convergent series
  (`IsConditionallyDivergent.isRiemannRearrangeable`,
  `isRiemannRearrangeable_of_seriesConverges_of_abs_seriesDiverges`,
  `isRiemannRearrangeable_of_isConditionallyConvergent`,
  `riemann_rearrangement_of_isConditionallyConvergent`).
* `Papers.arxiv_2507_20062.riemannPerm`: the greedy Riemann rearrangement permutation of `ℕ`
  targeting `r : ℝ`.
* `Papers.arxiv_2507_20062.isTypeRPerm_riemannPerm`,
  `Papers.arxiv_2507_20062.seriesTendsto_riemannPerm`,
  `Papers.arxiv_2507_20062.fixesSeriesTo_riemannPerm`,
  `Papers.arxiv_2507_20062.fixesSeries_riemannPerm`: proof that `riemannPerm a r` is a Type R
  permutation fixing `a` to `r`, together with `IsConditionallyDivergent` wrappers.
* `Papers.arxiv_2507_20062.partialSum_riemannPerm_le_iff_pos`,
  `Papers.arxiv_2507_20062.lt_partialSum_riemannPerm_iff_nonpos`,
  `Papers.arxiv_2507_20062.partialSum_riemannPerm_le_of_pos`,
  `Papers.arxiv_2507_20062.lt_partialSum_riemannPerm_of_nonpos`: step-threshold characterizations
  bounding the partial sum immediately before `riemannPerm a r` selects a positive or nonpositive
  index.

## Source correspondence

* `TypeRLambda_draft.tex`, Subsection 1.2 (Conditionally divergent
  series, lines 58–65): greedy Riemann rearrangement procedure, properties (a) and (b) shared by
  conditionally convergent and conditionally divergent series, and rearrangement of conditionally
  divergent series to an arbitrary real limit `r`.
* `TypeRLambda_draft.tex`, Section 2, Remark following Definition
  2.3 (line 101): verification that the greedy Riemann rearrangement permutation is a Type R
  permutation.
* `TypeRLambda_draft.tex`, Section 3, Proof of Theorem 3.1 Part (1)
  (lines 154 and 184–187): Type R greedy construction fixing `S` to `r` and strict lower/upper
  partial-sum thresholds prior to selecting a nonpositive or positive index.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Riemann Rearrangeability Predicate and Infinite Sign Sets -/

/-- A real sequence `a : ℕ → ℝ` satisfies the Riemann rearrangement hypotheses if its terms tend
to zero, its positive subsums over finite intervals are unbounded above, and its nonpositive
subsums over finite intervals are unbounded below. -/
def IsRiemannRearrangeable (a : ℕ → ℝ) : Prop :=
  Filter.Tendsto a Filter.atTop (nhds 0) ∧
    (∀ B : ℝ, ∀ N : ℕ, ∃ M ≥ N, B < ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n) ∧
    (∀ B : ℝ, ∀ N : ℕ, ∃ M ≥ N, ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0), a n < B)

/-- Unfolding identity for `IsRiemannRearrangeable`. -/
theorem isRiemannRearrangeable_def (a : ℕ → ℝ) :
    IsRiemannRearrangeable a ↔
      Filter.Tendsto a Filter.atTop (nhds 0) ∧
        (∀ B : ℝ, ∀ N : ℕ, ∃ M ≥ N, B < ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n) ∧
        (∀ B : ℝ, ∀ N : ℕ, ∃ M ≥ N,
          ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0), a n < B) := by
  rfl

/-- The terms of any Riemann-rearrangeable sequence tend to zero. -/
theorem IsRiemannRearrangeable.tendsto_zero {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) :
    Filter.Tendsto a Filter.atTop (nhds 0) :=
  ha.1

/-- Positive finite-interval subsums of a Riemann-rearrangeable sequence are unbounded above. -/
theorem IsRiemannRearrangeable.forall_exists_pos_sum_gt {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) (B : ℝ) (N : ℕ) :
    ∃ M ≥ N, B < ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n :=
  ha.2.1 B N

/-- Nonpositive finite-interval subsums of a Riemann-rearrangeable sequence are unbounded below. -/
theorem IsRiemannRearrangeable.forall_exists_neg_sum_lt {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) (B : ℝ) (N : ℕ) :
    ∃ M ≥ N, ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0), a n < B :=
  ha.2.2 B N

/-- Every conditionally divergent real series satisfies `IsRiemannRearrangeable`. -/
theorem IsConditionallyDivergent.isRiemannRearrangeable {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) : IsRiemannRearrangeable a :=
  ⟨ha.tendsto_zero, ha.forall_exists_pos_sum_gt, ha.forall_exists_neg_sum_lt⟩

/-- Any Riemann-rearrangeable sequence has infinitely many strictly positive indices. -/
theorem IsRiemannRearrangeable.posIndices_infinite {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) : (posIndices a).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨M, _, hM⟩ := ha.forall_exists_pos_sum_gt 0 (N + 1)
  have hne : ((Finset.Ico (N + 1) M).filter (fun n ↦ 0 < a n)).Nonempty := by
    by_contra hemp
    simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hM
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  exact ⟨n, mem_posIndices_iff.mpr hn.2, by omega⟩

/-- Any Riemann-rearrangeable sequence has infinitely many nonpositive indices. -/
theorem IsRiemannRearrangeable.negIndices_infinite {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) : (negIndices a).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨M, _, hM⟩ := ha.forall_exists_neg_sum_lt 0 (N + 1)
  have hne : ((Finset.Ico (N + 1) M).filter (fun n ↦ a n ≤ 0)).Nonempty := by
    by_contra hemp
    simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hM
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  exact ⟨n, mem_negIndices_iff.mpr hn.2, by omega⟩

/-- Any Riemann-rearrangeable sequence has infinitely many positive and nonpositive indices. -/
theorem IsRiemannRearrangeable.hasAlternatingBlocks {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) : HasAlternatingBlocks a := by
  rw [hasAlternatingBlocks_def]
  exact ⟨ha.posIndices_infinite, ha.negIndices_infinite⟩

private theorem sum_filter_pos_add_nonpos_eq (F : Finset ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ F.filter (fun n ↦ 0 < a n), a n) + (∑ n ∈ F.filter (fun n ↦ a n ≤ 0), a n) =
      ∑ n ∈ F, a n := by
  simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not F (fun n ↦ 0 < a n) a

private theorem sum_filter_pos_sub_nonpos_eq_abs (F : Finset ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ F.filter (fun n ↦ 0 < a n), a n) - (∑ n ∈ F.filter (fun n ↦ a n ≤ 0), a n) =
      ∑ n ∈ F, |a n| := by
  have hpos :
      ∑ n ∈ F.filter (fun n ↦ 0 < a n), |a n| = ∑ n ∈ F.filter (fun n ↦ 0 < a n), a n :=
    Finset.sum_congr rfl fun n hn ↦ abs_of_pos (Finset.mem_filter.mp hn).2
  have hneg :
      ∑ n ∈ F.filter (fun n ↦ a n ≤ 0), |a n| = -∑ n ∈ F.filter (fun n ↦ a n ≤ 0), a n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ abs_of_nonpos (Finset.mem_filter.mp hn).2
  have hsplit :
      (∑ n ∈ F.filter (fun n ↦ 0 < a n), |a n|) + (∑ n ∈ F.filter (fun n ↦ a n ≤ 0), |a n|) =
        ∑ n ∈ F, |a n| := by
    simpa only [not_lt] using
      Finset.sum_filter_add_sum_filter_not F (fun n ↦ 0 < a n) (fun n ↦ |a n|)
  linarith

private theorem sum_range_filter_split (a : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p]
    {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ (Finset.range M).filter p, a n =
      (∑ n ∈ (Finset.range N).filter p, a n) + ∑ n ∈ (Finset.Ico N M).filter p, a n := by
  have hrange_split : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hNM]
  have hdisj : Disjoint ((Finset.range N).filter p) ((Finset.Ico N M).filter p) := by
    refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 N M
  rw [hrange_split, Finset.filter_union, Finset.sum_union hdisj]

/-- Every conditionally convergent real series (convergent, with divergent absolute-value series)
satisfies `IsRiemannRearrangeable`. -/
theorem isRiemannRearrangeable_of_seriesConverges_of_abs_seriesDiverges {a : ℕ → ℝ}
    (hc : SeriesConverges a) (habs : SeriesDiverges (fun n ↦ |a n|)) :
    IsRiemannRearrangeable a := by
  have hzero : Filter.Tendsto a Filter.atTop (nhds 0) := hc.tendsto_zero
  rw [seriesConverges_def] at hc
  obtain ⟨L, hL⟩ := hc
  rw [seriesTendsto_def] at hL
  have habs_eq : partialSum (fun n ↦ |a n|) = fun M : ℕ ↦
      (∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) -
        (∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n) := by
    ext M
    rw [partialSum_def, sum_filter_pos_sub_nonpos_eq_abs]
  have hnot_pos_bdd :
      ¬ BddAbove (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) := by
    intro hbdd
    have hP := tendsto_atTop_ciSup (fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono hmn))
      fun _ hk _ ↦ le_of_lt (Finset.mem_filter.mp hk).2) hbdd
    have hQ_eq : (fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n) =
        fun M : ℕ ↦ partialSum a M - ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n := by
      ext M; linarith [sum_filter_pos_add_nonpos_eq (Finset.range M) a, partialSum_def a M]
    have hQ := hQ_eq ▸ hL.sub hP
    exact (seriesDiverges_iff.mp habs)
      ((seriesConverges_def _).mpr ⟨_, (seriesTendsto_def _ _).mpr (habs_eq ▸ hP.sub hQ)⟩)
  have hnot_neg_bdd :
      ¬ BddBelow (Set.range fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n) := by
    intro hbdd
    have hQ := tendsto_atTop_ciInf (fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonpos
      (Finset.filter_subset_filter _ (Finset.range_mono hmn))
      fun _ hk _ ↦ (Finset.mem_filter.mp hk).2) hbdd
    have hP_eq : (fun M : ℕ ↦ ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 < a n), a n) =
        fun M : ℕ ↦ partialSum a M - ∑ n ∈ (Finset.range M).filter (fun n ↦ a n ≤ 0), a n := by
      ext M; linarith [sum_filter_pos_add_nonpos_eq (Finset.range M) a, partialSum_def a M]
    have hP := hP_eq ▸ hL.sub hQ
    exact (seriesDiverges_iff.mp habs)
      ((seriesConverges_def _).mpr ⟨_, (seriesTendsto_def _ _).mpr (habs_eq ▸ hP.sub hQ)⟩)
  refine ⟨hzero, fun B N ↦ ?_, fun B N ↦ ?_⟩
  · let S₀ : ℝ := ∑ n ∈ (Finset.range N).filter (fun n ↦ 0 < a n), a n
    obtain ⟨_, ⟨M₀, rfl⟩, hM₀⟩ := not_bddAbove_iff.mp hnot_pos_bdd (max B 0 + S₀)
    refine ⟨max M₀ N, le_max_right M₀ N, ?_⟩
    have hM_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := a)
      (Finset.filter_subset_filter _ (Finset.range_mono (le_max_left M₀ N)))
      fun _ hk _ ↦ le_of_lt (Finset.mem_filter.mp hk).2
    have hsum_eq := sum_range_filter_split a (fun n ↦ 0 < a n) (le_max_right M₀ N)
    linarith [le_max_left B 0]
  · let S₀ : ℝ := ∑ n ∈ (Finset.range N).filter (fun n ↦ a n ≤ 0), a n
    obtain ⟨_, ⟨M₀, rfl⟩, hM₀⟩ := not_bddBelow_iff.mp hnot_neg_bdd (min B 0 + S₀)
    refine ⟨max M₀ N, le_max_right M₀ N, ?_⟩
    have hM_le := Finset.sum_le_sum_of_subset_of_nonpos (f := a)
      (Finset.filter_subset_filter _ (Finset.range_mono (le_max_left M₀ N)))
      fun _ hk _ ↦ (Finset.mem_filter.mp hk).2
    have hsum_eq := sum_range_filter_split a (fun n ↦ a n ≤ 0) (le_max_right M₀ N)
    linarith [min_le_left B 0]

/-! ### Greedy Selection State, Injectivity, Oscillation, and Surjectivity -/

/-- Least natural number in an infinite set `S ⊆ ℕ` that does not belong to `U : Finset ℕ`. -/
private noncomputable def leastUnused {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (hS.exists_notMem_finset U)

private theorem leastUnused_spec {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) :
    leastUnused hS U ∈ S ∧ leastUnused hS U ∉ U := by
  classical
  unfold leastUnused
  exact Nat.find_spec (hS.exists_notMem_finset U)

private theorem leastUnused_mem {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) :
    leastUnused hS U ∈ S :=
  (leastUnused_spec hS U).1

private theorem leastUnused_notMem {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) :
    leastUnused hS U ∉ U :=
  (leastUnused_spec hS U).2

private theorem leastUnused_le {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) {m : ℕ}
    (hmS : m ∈ S) (hmU : m ∉ U) : leastUnused hS U ≤ m := by
  classical
  unfold leastUnused
  exact Nat.find_min' (hS.exists_notMem_finset U) ⟨hmS, hmU⟩

private theorem mem_of_lt_leastUnused {S : Set ℕ} (hS : S.Infinite) (U : Finset ℕ) {m : ℕ}
    (hm : m < leastUnused hS U) (hmS : m ∈ S) : m ∈ U := by
  by_contra hmU
  exact not_le_of_gt hm (leastUnused_le hS U hmS hmU)

/-- One greedy step: choose the least unused positive index when `s ≤ r`, and the least unused
nonpositive index when `r < s`. -/
private noncomputable def riemannStepChoice {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (U : Finset ℕ) (s : ℝ) : ℕ := by
  classical
  exact if s ≤ r then leastUnused ha.posIndices_infinite U
  else leastUnused ha.negIndices_infinite U

private theorem riemannStepChoice_of_le {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    {r : ℝ} (U : Finset ℕ) {s : ℝ} (hs : s ≤ r) :
    riemannStepChoice ha r U s = leastUnused ha.posIndices_infinite U := by
  unfold riemannStepChoice
  split_ifs
  rfl

private theorem riemannStepChoice_of_gt {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    {r : ℝ} (U : Finset ℕ) {s : ℝ} (hs : r < s) :
    riemannStepChoice ha r U s = leastUnused ha.negIndices_infinite U := by
  simp [riemannStepChoice, not_le_of_gt hs]

private theorem riemannStepChoice_notMem {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (U : Finset ℕ) (s : ℝ) : riemannStepChoice ha r U s ∉ U := by
  unfold riemannStepChoice
  split_ifs
  · exact leastUnused_notMem ha.posIndices_infinite U
  · exact leastUnused_notMem ha.negIndices_infinite U

/-- State `(usedIndices, runningSum)` of the greedy Riemann rearrangement after `k` selections. -/
private noncomputable def riemannState {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    ℕ → Finset ℕ × ℝ
  | 0 => (∅, 0)
  | k + 1 =>
    let st := riemannState ha r k
    let x := riemannStepChoice ha r st.1 st.2
    (insert x st.1, st.2 + a x)

/-- The `k`-th index selected by the greedy Riemann rearrangement of `a` toward `r`. -/
private noncomputable def riemannSeq {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ)
    (k : ℕ) : ℕ :=
  riemannStepChoice ha r (riemannState ha r k).1 (riemannState ha r k).2

private theorem riemannState_zero {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    riemannState ha r 0 = (∅, 0) :=
  rfl

private theorem riemannState_succ {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) (k : ℕ) :
    riemannState ha r (k + 1) =
      (insert (riemannSeq ha r k) (riemannState ha r k).1,
        (riemannState ha r k).2 + a (riemannSeq ha r k)) :=
  rfl

private theorem riemannSeq_notMem_state {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ)
    (k : ℕ) : riemannSeq ha r k ∉ (riemannState ha r k).1 :=
  riemannStepChoice_notMem ha r (riemannState ha r k).1 (riemannState ha r k).2

private theorem riemannState_fst {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) (k : ℕ) :
    (riemannState ha r k).1 = (Finset.range k).image (riemannSeq ha r) := by
  induction k with
  | zero => simp [riemannState_zero]
  | succ k ih => rw [riemannState_succ, ih, Finset.range_add_one, Finset.image_insert]

private theorem riemannState_snd {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) (k : ℕ) :
    (riemannState ha r k).2 = partialSum (a ∘ riemannSeq ha r) k := by
  induction k with
  | zero => rw [partialSum_zero]; rfl
  | succ k ih =>
    rw [riemannState_succ, ih, partialSum_succ]
    rfl

private theorem riemannSeq_eq_leastUnused_pos_of_le {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    {r : ℝ} {k : ℕ} (hk : partialSum (a ∘ riemannSeq ha r) k ≤ r) :
    riemannSeq ha r k = leastUnused ha.posIndices_infinite (riemannState ha r k).1 := by
  rw [← riemannState_snd ha r k] at hk
  exact riemannStepChoice_of_le ha (riemannState ha r k).1 hk

private theorem riemannSeq_eq_leastUnused_neg_of_gt {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    {r : ℝ} {k : ℕ} (hk : r < partialSum (a ∘ riemannSeq ha r) k) :
    riemannSeq ha r k = leastUnused ha.negIndices_infinite (riemannState ha r k).1 := by
  rw [← riemannState_snd ha r k] at hk
  exact riemannStepChoice_of_gt ha (riemannState ha r k).1 hk

private theorem riemannSeq_pos_of_le {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) {r : ℝ} {k : ℕ}
    (hk : partialSum (a ∘ riemannSeq ha r) k ≤ r) : 0 < a (riemannSeq ha r k) := by
  rw [riemannSeq_eq_leastUnused_pos_of_le ha hk, ← mem_posIndices_iff]
  exact leastUnused_mem ha.posIndices_infinite (riemannState ha r k).1

private theorem riemannSeq_nonpos_of_gt {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) {r : ℝ}
    {k : ℕ} (hk : r < partialSum (a ∘ riemannSeq ha r) k) : a (riemannSeq ha r k) ≤ 0 := by
  rw [riemannSeq_eq_leastUnused_neg_of_gt ha hk, ← mem_negIndices_iff]
  exact leastUnused_mem ha.negIndices_infinite (riemannState ha r k).1

private theorem partialSum_riemannSeq_le_iff_pos {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (k : ℕ) :
    partialSum (a ∘ riemannSeq ha r) k ≤ r ↔ 0 < a (riemannSeq ha r k) := by
  refine ⟨riemannSeq_pos_of_le ha, fun hpos ↦ ?_⟩
  by_contra hnot
  have hgt : r < partialSum (a ∘ riemannSeq ha r) k := lt_of_not_ge hnot
  exact not_lt_of_ge (riemannSeq_nonpos_of_gt ha hgt) hpos

private theorem lt_partialSum_riemannSeq_iff_nonpos {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (k : ℕ) :
    r < partialSum (a ∘ riemannSeq ha r) k ↔ a (riemannSeq ha r k) ≤ 0 := by
  rw [← not_le, partialSum_riemannSeq_le_iff_pos ha r k, not_lt]

private theorem riemannSeq_injective {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    Function.Injective (riemannSeq ha r) := by
  have hlt_ne : ∀ {i j : ℕ}, i < j → riemannSeq ha r i ≠ riemannSeq ha r j := by
    intro i j hij heq
    have hmem : riemannSeq ha r j ∈ (riemannState ha r j).1 := by
      rw [riemannState_fst, ← heq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩
    exact riemannSeq_notMem_state ha r j hmem
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (hlt_ne hij)
  · rfl
  · exact absurd heq.symm (hlt_ne hji)

/-- Partial sums of `a ∘ riemannSeq ha r` cannot remain `≤ r` for all sufficiently large steps,
because choosing consecutive positive indices eventually exhausts an interval whose positive sum
exceeds `r - s_{K₀}`. -/
private theorem exists_gt_partialSum_riemannSeq {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (K₀ : ℕ) : ∃ k ≥ K₀, r < partialSum (a ∘ riemannSeq ha r) k := by
  by_contra h_all
  push Not at h_all
  let f := riemannSeq ha r
  have hinj : Function.Injective f := riemannSeq_injective ha r
  let U₀ := (riemannState ha r K₀).1
  let N : ℕ := U₀.sup id + 1
  have hU₀_lt : ∀ x ∈ U₀, x < N := fun x hx ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  obtain ⟨M, _, hM⟩ := ha.forall_exists_pos_sum_gt (r - partialSum (a ∘ f) K₀) N
  obtain ⟨K₁, hK₁⟩ := Filter.tendsto_atTop_atTop.mp hinj.nat_tendsto_atTop M
  let k := max K₀ K₁
  have hk₀ : K₀ ≤ k := le_max_left K₀ K₁
  have hMk : M ≤ f k := hK₁ k (le_max_right K₀ K₁)
  have hfk_eq : f k = leastUnused ha.posIndices_infinite (riemannState ha r k).1 :=
    riemannSeq_eq_leastUnused_pos_of_le ha (h_all k hk₀)
  have hsub : (Finset.Ico N M).filter (fun n ↦ 0 < a n) ⊆ (Finset.Ico K₀ k).image f := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hn_lt : n < leastUnused ha.posIndices_infinite (riemannState ha r k).1 := by
      rw [← hfk_eq]
      exact lt_of_lt_of_le hn.1.2 hMk
    have hn_mem : n ∈ (riemannState ha r k).1 :=
      mem_of_lt_leastUnused ha.posIndices_infinite (riemannState ha r k).1 hn_lt
        (mem_posIndices_iff.mpr hn.2)
    rw [riemannState_fst] at hn_mem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn_mem
    rw [Finset.mem_range] at hj
    have hK₀j : K₀ ≤ j := by
      by_contra hj_lt
      have hmem₀ : f j ∈ U₀ := by
        change f j ∈ (riemannState ha r K₀).1
        rw [riemannState_fst]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_not_ge hj_lt), rfl⟩
      exact not_lt_of_ge hn.1.1 (hU₀_lt (f j) hmem₀)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hK₀j, hj⟩, rfl⟩
  have hnonneg : ∀ x ∈ (Finset.Ico K₀ k).image f, x ∉ (Finset.Ico N M).filter (fun n ↦ 0 < a n) →
      0 ≤ a x := by
    intro x hx _
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hj
    exact le_of_lt (riemannSeq_pos_of_le ha (h_all j hj.1))
  have hle_sum : ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ 0 < a n), a n ≤
      ∑ x ∈ (Finset.Ico K₀ k).image f, a x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have himg_sum : ∑ x ∈ (Finset.Ico K₀ k).image f, a x =
      partialSum (a ∘ f) k - partialSum (a ∘ f) K₀ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← partialSum_sub_partialSum hk₀]
    rfl
  linarith [h_all k hk₀]

/-- Partial sums of `a ∘ riemannSeq ha r` cannot remain `> r` for all sufficiently large steps,
because choosing consecutive nonpositive indices eventually exhausts an interval whose nonpositive
sum is strictly below `r - s_{K₀}`. -/
private theorem exists_le_partialSum_riemannSeq {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (K₀ : ℕ) : ∃ k ≥ K₀, partialSum (a ∘ riemannSeq ha r) k ≤ r := by
  by_contra h_all
  push Not at h_all
  let f := riemannSeq ha r
  have hinj : Function.Injective f := riemannSeq_injective ha r
  let U₀ := (riemannState ha r K₀).1
  let N : ℕ := U₀.sup id + 1
  have hU₀_lt : ∀ x ∈ U₀, x < N := fun x hx ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  obtain ⟨M, _, hM⟩ := ha.forall_exists_neg_sum_lt (r - partialSum (a ∘ f) K₀) N
  obtain ⟨K₁, hK₁⟩ := Filter.tendsto_atTop_atTop.mp hinj.nat_tendsto_atTop M
  let k := max K₀ K₁
  have hk₀ : K₀ ≤ k := le_max_left K₀ K₁
  have hMk : M ≤ f k := hK₁ k (le_max_right K₀ K₁)
  have hfk_eq : f k = leastUnused ha.negIndices_infinite (riemannState ha r k).1 :=
    riemannSeq_eq_leastUnused_neg_of_gt ha (h_all k hk₀)
  have hsub : (Finset.Ico N M).filter (fun n ↦ a n ≤ 0) ⊆ (Finset.Ico K₀ k).image f := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hn_lt : n < leastUnused ha.negIndices_infinite (riemannState ha r k).1 := by
      rw [← hfk_eq]
      exact lt_of_lt_of_le hn.1.2 hMk
    have hn_mem : n ∈ (riemannState ha r k).1 :=
      mem_of_lt_leastUnused ha.negIndices_infinite (riemannState ha r k).1 hn_lt
        (mem_negIndices_iff.mpr hn.2)
    rw [riemannState_fst] at hn_mem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn_mem
    rw [Finset.mem_range] at hj
    have hK₀j : K₀ ≤ j := by
      by_contra hj_lt
      have hmem₀ : f j ∈ U₀ := by
        change f j ∈ (riemannState ha r K₀).1
        rw [riemannState_fst]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_not_ge hj_lt), rfl⟩
      exact not_lt_of_ge hn.1.1 (hU₀_lt (f j) hmem₀)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hK₀j, hj⟩, rfl⟩
  have hnonpos : ∀ x ∈ (Finset.Ico K₀ k).image f, x ∉ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0) →
      a x ≤ 0 := by
    intro x hx _
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hj
    exact riemannSeq_nonpos_of_gt ha (h_all j hj.1)
  have hge_sum : ∑ x ∈ (Finset.Ico K₀ k).image f, a x ≤
      ∑ n ∈ (Finset.Ico N M).filter (fun n ↦ a n ≤ 0), a n :=
    Finset.sum_le_sum_of_subset_of_nonpos hsub hnonpos
  have himg_sum : ∑ x ∈ (Finset.Ico K₀ k).image f, a x =
      partialSum (a ∘ f) k - partialSum (a ∘ f) K₀ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← partialSum_sub_partialSum hk₀]
    rfl
  linarith [h_all k hk₀]

private theorem riemannSeq_surjective {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    Function.Surjective (riemannSeq ha r) := by
  intro x
  have hinj : Function.Injective (riemannSeq ha r) := riemannSeq_injective ha r
  obtain ⟨K₀, hK₀⟩ := Filter.tendsto_atTop_atTop.mp hinj.nat_tendsto_atTop (x + 1)
  rcases lt_or_ge 0 (a x) with hpos | hneg
  · obtain ⟨k, hkK₀, hkle⟩ := exists_le_partialSum_riemannSeq ha r K₀
    have hlt : x < leastUnused ha.posIndices_infinite (riemannState ha r k).1 := by
      rw [← riemannSeq_eq_leastUnused_pos_of_le ha hkle]
      exact hK₀ k hkK₀
    have hx_mem : x ∈ (riemannState ha r k).1 :=
      mem_of_lt_leastUnused ha.posIndices_infinite (riemannState ha r k).1 hlt
        (mem_posIndices_iff.mpr hpos)
    rw [riemannState_fst] at hx_mem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx_mem
    exact ⟨j, hj⟩
  · obtain ⟨k, hkK₀, hkgt⟩ := exists_gt_partialSum_riemannSeq ha r K₀
    have hlt : x < leastUnused ha.negIndices_infinite (riemannState ha r k).1 := by
      rw [← riemannSeq_eq_leastUnused_neg_of_gt ha hkgt]
      exact hK₀ k hkK₀
    have hx_mem : x ∈ (riemannState ha r k).1 :=
      mem_of_lt_leastUnused ha.negIndices_infinite (riemannState ha r k).1 hlt
        (mem_negIndices_iff.mpr hneg)
    rw [riemannState_fst] at hx_mem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx_mem
    exact ⟨j, hj⟩

private theorem riemannSeq_bijective {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    Function.Bijective (riemannSeq ha r) :=
  ⟨riemannSeq_injective ha r, riemannSeq_surjective ha r⟩

/-! ### Greedy Riemann Rearrangement Permutation and Step-Threshold API -/

/-- The greedy Riemann rearrangement permutation of `ℕ` associated with `a : ℕ → ℝ` and target sum
`r : ℝ`. When `IsRiemannRearrangeable a` holds, each step selects the least unused positive index
if the partial sum of previously selected terms is at most `r`, and the least unused nonpositive
index otherwise; when `IsRiemannRearrangeable a` fails, it defaults to `Equiv.refl ℕ`. -/
noncomputable def riemannPerm (a : ℕ → ℝ) (r : ℝ) : Equiv.Perm ℕ := by
  classical
  exact if ha : IsRiemannRearrangeable a then
    Equiv.ofBijective (riemannSeq ha r) (riemannSeq_bijective ha r)
  else
    Equiv.refl ℕ

/-- When `a` does not satisfy `IsRiemannRearrangeable`, `riemannPerm a r` is the identity
permutation. -/
theorem riemannPerm_of_not_isRiemannRearrangeable {a : ℕ → ℝ}
    (ha : ¬ IsRiemannRearrangeable a) (r : ℝ) :
    riemannPerm a r = Equiv.refl ℕ := by
  unfold riemannPerm
  split_ifs
  rfl

private theorem riemannPerm_apply_eq_riemannSeq {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) (k : ℕ) : riemannPerm a r k = riemannSeq ha r k := by
  have hperm : riemannPerm a r =
      Equiv.ofBijective (riemannSeq ha r) (riemannSeq_bijective ha r) := by
    unfold riemannPerm
    split_ifs
    rfl
  rw [hperm]
  rfl

private theorem comp_riemannPerm_eq {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    a ∘ riemannPerm a r = a ∘ riemannSeq ha r :=
  funext fun k ↦ congrArg a (riemannPerm_apply_eq_riemannSeq ha r k)

/-- At step `k`, the partial sum of `a ∘ riemannPerm a r` is at most `r` if and only if the index
selected at step `k` has a strictly positive term. -/
theorem partialSum_riemannPerm_le_iff_pos {a : ℕ → ℝ} {r : ℝ} (ha : IsRiemannRearrangeable a)
    (k : ℕ) :
    partialSum (a ∘ riemannPerm a r) k ≤ r ↔ 0 < a (riemannPerm a r k) := by
  rw [comp_riemannPerm_eq ha r, riemannPerm_apply_eq_riemannSeq ha r k]
  exact partialSum_riemannSeq_le_iff_pos ha r k

/-- At step `k`, the partial sum of `a ∘ riemannPerm a r` strictly exceeds `r` if and only if the
index selected at step `k` has a nonpositive term. -/
theorem lt_partialSum_riemannPerm_iff_nonpos {a : ℕ → ℝ} {r : ℝ} (ha : IsRiemannRearrangeable a)
    (k : ℕ) :
    r < partialSum (a ∘ riemannPerm a r) k ↔ a (riemannPerm a r k) ≤ 0 := by
  rw [comp_riemannPerm_eq ha r, riemannPerm_apply_eq_riemannSeq ha r k]
  exact lt_partialSum_riemannSeq_iff_nonpos ha r k

/-- Immediately before `riemannPerm a r` selects a positive index `x` (with `0 < a x`), the
partial sum of all previously selected terms is at most `r`. -/
theorem partialSum_riemannPerm_le_of_pos {a : ℕ → ℝ} {r : ℝ} (ha : IsRiemannRearrangeable a)
    {x : ℕ} (hx : 0 < a x) :
    partialSum (a ∘ riemannPerm a r) ((riemannPerm a r).symm x) ≤ r := by
  rw [partialSum_riemannPerm_le_iff_pos ha, Equiv.apply_symm_apply]
  exact hx

/-- Immediately before `riemannPerm a r` selects a nonpositive index `y` (with `a y ≤ 0`), the
partial sum of all previously selected terms strictly exceeds `r`. -/
theorem lt_partialSum_riemannPerm_of_nonpos {a : ℕ → ℝ} {r : ℝ} (ha : IsRiemannRearrangeable a)
    {y : ℕ} (hy : a y ≤ 0) :
    r < partialSum (a ∘ riemannPerm a r) ((riemannPerm a r).symm y) := by
  rw [lt_partialSum_riemannPerm_iff_nonpos ha, Equiv.apply_symm_apply]
  exact hy

/-- Expressed over the image of `Finset.range`, the sum of all terms chosen by `riemannPerm a r`
strictly before a positive index `x` is at most `r`. -/
theorem sum_image_range_riemannPerm_le_of_pos {a : ℕ → ℝ} {r : ℝ}
    (ha : IsRiemannRearrangeable a) {x : ℕ} (hx : 0 < a x) :
    ∑ z ∈ (Finset.range ((riemannPerm a r).symm x)).image (riemannPerm a r), a z ≤ r := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (riemannPerm a r).injective h)]
  simpa only [partialSum_def, Function.comp_apply] using
    partialSum_riemannPerm_le_of_pos ha (r := r) hx

/-- Expressed over the image of `Finset.range`, the sum of all terms chosen by `riemannPerm a r`
strictly before a nonpositive index `y` strictly exceeds `r`. -/
theorem lt_sum_image_range_riemannPerm_of_nonpos {a : ℕ → ℝ} {r : ℝ}
    (ha : IsRiemannRearrangeable a) {y : ℕ} (hy : a y ≤ 0) :
    r < ∑ z ∈ (Finset.range ((riemannPerm a r).symm y)).image (riemannPerm a r), a z := by
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (riemannPerm a r).injective h)]
  simpa only [partialSum_def, Function.comp_apply] using
    lt_partialSum_riemannPerm_of_nonpos ha (r := r) hy

/-! ### Type R Order Preservation and Series Convergence for `riemannPerm` -/

/-- The greedy Riemann rearrangement permutation `riemannPerm a r` is a Type R permutation of `a`,
preserving the relative order of positive indices and of nonpositive indices. -/
theorem isTypeRPerm_riemannPerm {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    IsTypeRPerm a (riemannPerm a r) := by
  have hlt_of_mem : ∀ {i j : ℕ}, riemannPerm a r i ∈ (riemannState ha r j).1 → i < j := by
    intro i j hmem
    rw [riemannState_fst] at hmem
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hmem
    rw [← riemannPerm_apply_eq_riemannSeq ha r m] at heq
    exact ((riemannPerm a r).injective heq) ▸ Finset.mem_range.mp hm
  rw [isTypeRPerm_def]
  intro i j hij hsign
  rcases hsign with ⟨hpi, hpj⟩ | ⟨hni, hnj⟩
  · have hle_j : partialSum (a ∘ riemannSeq ha r) j ≤ r := by
      rw [partialSum_riemannSeq_le_iff_pos ha r j, ← riemannPerm_apply_eq_riemannSeq ha r j]
      exact hpj
    have hlt : riemannPerm a r i < leastUnused ha.posIndices_infinite (riemannState ha r j).1 := by
      rw [← riemannSeq_eq_leastUnused_pos_of_le ha hle_j,
        ← riemannPerm_apply_eq_riemannSeq ha r j]
      exact hij
    exact hlt_of_mem (mem_of_lt_leastUnused ha.posIndices_infinite (riemannState ha r j).1 hlt
      (mem_posIndices_iff.mpr hpi))
  · have hgt_j : r < partialSum (a ∘ riemannSeq ha r) j := by
      rw [lt_partialSum_riemannSeq_iff_nonpos ha r j, ← riemannPerm_apply_eq_riemannSeq ha r j]
      exact hnj
    have hlt : riemannPerm a r i < leastUnused ha.negIndices_infinite (riemannState ha r j).1 := by
      rw [← riemannSeq_eq_leastUnused_neg_of_gt ha hgt_j,
        ← riemannPerm_apply_eq_riemannSeq ha r j]
      exact hij
    exact hlt_of_mem (mem_of_lt_leastUnused ha.negIndices_infinite (riemannState ha r j).1 hlt
      (mem_negIndices_iff.mpr hni))

private theorem exists_first_transition {P : ℕ → Prop} {K₁ : ℕ}
    (h0 : ¬ P K₁) (hex : ∃ m ≥ K₁ + 1, P m) :
    ∃ j ≥ K₁, ¬ P j ∧ P (j + 1) := by
  classical
  obtain ⟨m, hmK₁, hmP⟩ := hex
  let T := (Finset.Icc (K₁ + 1) m).filter P
  have hTne : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmK₁, le_rfl⟩, hmP⟩⟩
  let K₂ := T.min' hTne
  have hK₂_mem : K₂ ∈ T := Finset.min'_mem T hTne
  rw [Finset.mem_filter, Finset.mem_Icc] at hK₂_mem
  let j := K₂ - 1
  have hj_succ : j + 1 = K₂ := by omega
  have hjK₁ : K₁ ≤ j := by omega
  refine ⟨j, hjK₁, ?_, hj_succ ▸ hK₂_mem.2⟩
  rcases eq_or_lt_of_le hjK₁ with hj_eq | hj_gt
  · exact hj_eq ▸ h0
  · intro hjP
    have hmin_le : K₂ ≤ j := Finset.min'_le T j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjP⟩)
    omega

/-- Given a tail threshold `K₁` beyond which `|a (riemannPerm a r k)| < ε`, there is a crossing
step `K₂ ≥ K₁` at which the partial sum lies within `ε` of `r`. -/
private theorem exists_crossing_within_eps {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a)
    (r : ℝ) {ε : ℝ} (K₁ : ℕ)
    (hK₁ : ∀ k ≥ K₁, |a (riemannPerm a r k)| < ε) :
    ∃ K₂ ≥ K₁, |partialSum (a ∘ riemannPerm a r) K₂ - r| < ε := by
  let σ := riemannPerm a r
  let s := partialSum (a ∘ σ)
  have hs_eq : s = partialSum (a ∘ riemannSeq ha r) := by
    change partialSum (a ∘ riemannPerm a r) = partialSum (a ∘ riemannSeq ha r)
    rw [comp_riemannPerm_eq ha r]
  rcases le_or_gt (s K₁) r with hle₁ | hgt₁
  · have hex : ∃ m ≥ K₁ + 1, r < s m := by
      obtain ⟨m, hm, hgt⟩ := exists_gt_partialSum_riemannSeq ha r (K₁ + 1)
      exact ⟨m, hm, hs_eq ▸ hgt⟩
    obtain ⟨j, hjK₁, hsj_not_gt, hs_succ_gt⟩ :=
      exists_first_transition (P := fun k ↦ r < s k) (not_lt_of_ge hle₁) hex
    have hsj_le : s j ≤ r := le_of_not_gt hsj_not_gt
    have habs_j : -ε < a (σ j) ∧ a (σ j) < ε := abs_lt.mp (hK₁ j hjK₁)
    have hstep : s (j + 1) = s j + a (σ j) := partialSum_succ (a ∘ σ) j
    refine ⟨j + 1, by omega, abs_lt.mpr ?_⟩
    constructor <;> linarith
  · have hex : ∃ m ≥ K₁ + 1, s m ≤ r := by
      obtain ⟨m, hm, hle⟩ := exists_le_partialSum_riemannSeq ha r (K₁ + 1)
      exact ⟨m, hm, hs_eq ▸ hle⟩
    obtain ⟨j, hjK₁, hsj_not_le, hs_succ_le⟩ :=
      exists_first_transition (P := fun k ↦ s k ≤ r) (not_le_of_gt hgt₁) hex
    have hsj_gt : r < s j := lt_of_not_ge hsj_not_le
    have habs_j : -ε < a (σ j) ∧ a (σ j) < ε := abs_lt.mp (hK₁ j hjK₁)
    have hstep : s (j + 1) = s j + a (σ j) := partialSum_succ (a ∘ σ) j
    refine ⟨j + 1, by omega, abs_lt.mpr ?_⟩
    constructor <;> linarith

/-- For any Riemann-rearrangeable sequence `a` and any `r : ℝ`, the rearranged series
`a ∘ riemannPerm a r` converges sequentially to `r`. -/
theorem seriesTendsto_riemannPerm {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    SeriesTendsto (a ∘ riemannPerm a r) r := by
  rw [seriesTendsto_def, Metric.tendsto_atTop]
  intro ε hε
  let σ := riemannPerm a r
  have hterm : Filter.Tendsto (a ∘ σ) Filter.atTop (nhds 0) :=
    ha.tendsto_zero.comp σ.injective.nat_tendsto_atTop
  obtain ⟨K₁, hK₁_dist⟩ := Metric.tendsto_atTop.mp hterm ε hε
  have hK₁ : ∀ k ≥ K₁, |a (σ k)| < ε := by
    intro k hk
    simpa [Real.dist_eq, Function.comp_apply] using hK₁_dist k hk
  obtain ⟨K₂, hK₁K₂, hK₂⟩ := exists_crossing_within_eps ha r K₁ hK₁
  refine ⟨K₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  obtain ⟨d, rfl⟩ : ∃ d, n = K₂ + d := ⟨n - K₂, by omega⟩
  induction d with
  | zero => simpa using hK₂
  | succ d ih =>
    have hk_ge : K₁ ≤ K₂ + d := by omega
    have habs_k : -ε < a (σ (K₂ + d)) ∧ a (σ (K₂ + d)) < ε := abs_lt.mp (hK₁ (K₂ + d) hk_ge)
    have hih : -ε < partialSum (a ∘ σ) (K₂ + d) - r ∧ partialSum (a ∘ σ) (K₂ + d) - r < ε :=
      abs_lt.mp ( ih (by omega) )
    have hstep : partialSum (a ∘ σ) (K₂ + (d + 1)) =
        partialSum (a ∘ σ) (K₂ + d) + a (σ (K₂ + d)) := by
      rw [← Nat.add_assoc, partialSum_succ]
      rfl
    rw [hstep]
    refine abs_lt.mpr ?_
    rcases le_or_gt (partialSum (a ∘ σ) (K₂ + d)) r with hle | hgt
    · have hpos : 0 < a (σ (K₂ + d)) := (partialSum_riemannPerm_le_iff_pos ha (K₂ + d)).mp hle
      constructor <;> linarith
    · have hnonpos : a (σ (K₂ + d)) ≤ 0 :=
        (lt_partialSum_riemannPerm_iff_nonpos ha (K₂ + d)).mp hgt
      constructor <;> linarith

/-- The greedy Riemann rearrangement permutation `riemannPerm a r` fixes any Riemann-rearrangeable
series `a` to `r`. -/
theorem fixesSeriesTo_riemannPerm {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    FixesSeriesTo a (riemannPerm a r) r := by
  rw [fixesSeriesTo_def]
  exact seriesTendsto_riemannPerm ha r

/-- The greedy Riemann rearrangement permutation `riemannPerm a r` fixes any Riemann-rearrangeable
series `a` to converge. -/
theorem fixesSeries_riemannPerm {a : ℕ → ℝ} (ha : IsRiemannRearrangeable a) (r : ℝ) :
    FixesSeries a (riemannPerm a r) :=
  (fixesSeriesTo_riemannPerm ha r).fixesSeries

/-- Every Riemann-rearrangeable sequence can be rearranged by a Type R permutation to converge to
any prescribed real value `r`. -/
theorem IsRiemannRearrangeable.exists_typeRPerm_fixesSeriesTo {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) (r : ℝ) :
    ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ FixesSeriesTo a σ r :=
  ⟨riemannPerm a r, isTypeRPerm_riemannPerm ha r, fixesSeriesTo_riemannPerm ha r⟩

/-- Any divergent series satisfying `IsRiemannRearrangeable` is conditionally divergent. -/
theorem IsRiemannRearrangeable.isConditionallyDivergent_of_seriesDiverges {a : ℕ → ℝ}
    (ha : IsRiemannRearrangeable a) (hdiv : SeriesDiverges a) :
    IsConditionallyDivergent a := by
  rw [isConditionallyDivergent_def]
  exact ⟨hdiv, riemannPerm a 0, fixesSeries_riemannPerm ha 0⟩

/-- A real series is conditionally divergent if and only if it diverges and satisfies
`IsRiemannRearrangeable`. -/
theorem isConditionallyDivergent_iff_seriesDiverges_and_isRiemannRearrangeable {a : ℕ → ℝ} :
    IsConditionallyDivergent a ↔ SeriesDiverges a ∧ IsRiemannRearrangeable a :=
  ⟨fun ha ↦ ⟨ha.seriesDiverges, ha.isRiemannRearrangeable⟩,
    fun ⟨hdiv, ha⟩ ↦ ha.isConditionallyDivergent_of_seriesDiverges hdiv⟩

/-- Textbook Riemann rearrangement theorem for conditionally convergent series: any convergent real
series whose absolute-value series diverges can be rearranged by a Type R permutation to converge
to any prescribed real number `r`. -/
theorem exists_typeRPerm_fixesSeriesTo_of_conditionallyConvergent {a : ℕ → ℝ}
    (hc : SeriesConverges a) (habs : SeriesDiverges (fun n ↦ |a n|)) (r : ℝ) :
    ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ FixesSeriesTo a σ r :=
  (isRiemannRearrangeable_of_seriesConverges_of_abs_seriesDiverges hc habs)
    |>.exists_typeRPerm_fixesSeriesTo r

/-- Every conditionally convergent real series in the sense of `Filter.IsConditionallyConvergent`
satisfies `IsRiemannRearrangeable`. -/
theorem isRiemannRearrangeable_of_isConditionallyConvergent {a : ℕ → ℝ}
    (ha : Filter.IsConditionallyConvergent a) : IsRiemannRearrangeable a := by
  rw [Filter.isConditionallyConvergent_def] at ha
  refine isRiemannRearrangeable_of_seriesConverges_of_abs_seriesDiverges
    (seriesConverges_iff_isSeriesConvergent.mpr ha.1) ?_
  rw [seriesDiverges_iff_not_isSeriesConvergent]
  simpa only [Real.norm_eq_abs, Filter.isAbsolutelyConvergent_def] using ha.2

/-- Divergence clause of Riemann's rearrangement theorem (Subsection 1.2): any conditionally
convergent real series can be rearranged by a permutation of `ℕ` to diverge. -/
theorem exists_perm_seriesDiverges_of_isConditionallyConvergent {a : ℕ → ℝ}
    (ha : Filter.IsConditionallyConvergent a) :
    ∃ σ : Equiv.Perm ℕ, SeriesDiverges (a ∘ σ) := by
  obtain ⟨σ, hnot, _, _⟩ := ha.exists_perm_not_tendsto
  refine ⟨σ, (seriesDiverges_def _).mpr fun hc ↦ ?_⟩
  obtain ⟨r, hr⟩ := (seriesConverges_def _).mp hc
  have hr' : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) Filter.atTop (nhds r) := by
    rw [seriesTendsto_def] at hr
    convert hr using 1
    ext N
    rw [partialSum_def]
    rfl
  exact hnot r hr'

/-- Complete Riemann rearrangement theorem for conditionally convergent real series
(Subsection 1.2): `a` can be rearranged by a Type R permutation to converge to any prescribed
`r : ℝ`, and can also be rearranged by a permutation of `ℕ` to diverge. -/
theorem riemann_rearrangement_of_isConditionallyConvergent {a : ℕ → ℝ}
    (ha : Filter.IsConditionallyConvergent a) :
    (∀ r : ℝ, ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ FixesSeriesTo a σ r) ∧
      (∃ σ : Equiv.Perm ℕ, SeriesDiverges (a ∘ σ)) :=
  ⟨fun r ↦
      (isRiemannRearrangeable_of_isConditionallyConvergent ha).exists_typeRPerm_fixesSeriesTo r,
    exists_perm_seriesDiverges_of_isConditionallyConvergent ha⟩

/-! ### Convenience Wrappers for Conditionally Divergent Series -/

/-- For any conditionally divergent series `a` and target `r : ℝ`, `riemannPerm a r` is a Type R
permutation of `a`. -/
theorem IsConditionallyDivergent.isTypeRPerm_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (r : ℝ) :
    IsTypeRPerm a (riemannPerm a r) :=
  Papers.arxiv_2507_20062.isTypeRPerm_riemannPerm ha.isRiemannRearrangeable r

/-- For any conditionally divergent series `a` and target `r : ℝ`, `a ∘ riemannPerm a r` converges
to `r`. -/
theorem IsConditionallyDivergent.seriesTendsto_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (r : ℝ) :
    SeriesTendsto (a ∘ riemannPerm a r) r :=
  Papers.arxiv_2507_20062.seriesTendsto_riemannPerm ha.isRiemannRearrangeable r

/-- For any conditionally divergent series `a` and target `r : ℝ`, `riemannPerm a r` fixes `a` to
`r`. -/
theorem IsConditionallyDivergent.fixesSeriesTo_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (r : ℝ) :
    FixesSeriesTo a (riemannPerm a r) r :=
  Papers.arxiv_2507_20062.fixesSeriesTo_riemannPerm ha.isRiemannRearrangeable r

/-- For any conditionally divergent series `a` and target `r : ℝ`, `riemannPerm a r` fixes `a`. -/
theorem IsConditionallyDivergent.fixesSeries_riemannPerm {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (r : ℝ) :
    FixesSeries a (riemannPerm a r) :=
  Papers.arxiv_2507_20062.fixesSeries_riemannPerm ha.isRiemannRearrangeable r

/-- For any conditionally divergent series `a` and target `r : ℝ`, the partial sum of
`a ∘ riemannPerm a r` immediately before selecting a positive index `x` is at most `r`. -/
theorem IsConditionallyDivergent.partialSum_riemannPerm_le_of_pos {a : ℕ → ℝ} {r : ℝ}
    (ha : IsConditionallyDivergent a) {x : ℕ} (hx : 0 < a x) :
    partialSum (a ∘ riemannPerm a r) ((riemannPerm a r).symm x) ≤ r :=
  Papers.arxiv_2507_20062.partialSum_riemannPerm_le_of_pos ha.isRiemannRearrangeable hx

/-- For any conditionally divergent series `a` and target `r : ℝ`, the partial sum of
`a ∘ riemannPerm a r` immediately before selecting a nonpositive index `y` strictly exceeds `r`. -/
theorem IsConditionallyDivergent.lt_partialSum_riemannPerm_of_nonpos {a : ℕ → ℝ} {r : ℝ}
    (ha : IsConditionallyDivergent a) {y : ℕ} (hy : a y ≤ 0) :
    r < partialSum (a ∘ riemannPerm a r) ((riemannPerm a r).symm y) :=
  Papers.arxiv_2507_20062.lt_partialSum_riemannPerm_of_nonpos ha.isRiemannRearrangeable hy

/-- Every conditionally divergent real series can be rearranged by a Type R permutation to converge
to any prescribed real number `r`. -/
theorem IsConditionallyDivergent.exists_typeRPerm_fixesSeriesTo {a : ℕ → ℝ}
    (ha : IsConditionallyDivergent a) (r : ℝ) :
    ∃ σ : Equiv.Perm ℕ, IsTypeRPerm a σ ∧ FixesSeriesTo a σ r :=
  ha.isRiemannRearrangeable.exists_typeRPerm_fixesSeriesTo r

end Papers.arxiv_2507_20062
