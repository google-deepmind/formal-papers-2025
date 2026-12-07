module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eray Can Elumar, Cem Tekin, Osman Yagan,
   "Cost-aware LLM-based Online Dataset Annotation", arXiv:2505.15101 (v2),
   https://arxiv.org/abs/2505.15101v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Beta.Cdf
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Weighted Majority Voting and Subset Confidence Lower Bound

This module formalizes weighted majority voting over finite subsets of models, deterministic
tie-breaking over `Fin M`, subset joint correctness probabilities, the subset confidence lower
bound under conditional independence, and the regularized incomplete Beta cumulative distribution
approximation. All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_15101.totalWeight`, `Papers.arxiv_2505_15101.voteWeight`,
  `Papers.arxiv_2505_15101.IsWeightedMajorityWinner`,
  `Papers.arxiv_2505_15101.IsStrictWeightedMajorityWinner`, and
  `Papers.arxiv_2505_15101.weightedMajorityVote`: weighted majority voting rule, strict-half
  sufficiency, and single-model and asymmetric-pair reductions.
* `Papers.arxiv_2505_15101.subsetJointProb` and `Papers.arxiv_2505_15101.subsetConfidence`:
  subset correctness probability and aggregated subset confidence, together with normalization
  `sum_subsetJointProb_eq_one` and monotonicity `subsetConfidence_mono`.
* `Papers.arxiv_2505_15101.prob_weightedCorrectSum_gt_half_eq_subsetConfidence`,
  `Papers.arxiv_2505_15101.subsetConfidence_le_prob_isStrictWeightedMajorityWinner`, and
  `Papers.arxiv_2505_15101.subsetConfidence_le_prob_weightedMajorityVote`: exact Bernoulli
  weighted-sum law and probabilistic lower bound on majority-vote accuracy.
* `Papers.arxiv_2505_15101.weightedLowerSum` and
  `Papers.arxiv_2505_15101.betaCdfConfidenceApprox`: practical Beta-CDF approximation and its
  closed-form agreement with `ProbabilityTheory.betaMeasure`.
* `Papers.arxiv_2505_15101.subsetConfidence_fin_three_const`: concrete verification on a
  three-model ensemble giving `27 / 32 > 3 / 4`.

## Source correspondence

* Weighted majority voting and ensemble size behavior: `arxiv.tex`,
  Section `prob_state` (`arXiv:2505.15101v2`), Sections 3 and 4.1.
* Subset confidence lower bound and Beta-CDF approximation:
  `arxiv.tex`, Lemma `lemma:subset_conf` and Appendix
  `proof:subset_conf` (`arXiv:2505.15101v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15101

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

/-! ### Weighted majority voting -/

/-- Cumulative voting weight of a finite subset `A` of models under weight assignment `w`. -/
noncomputable def totalWeight {ι : Type*} (A : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ A, w i

/-- Unfolding equation for `totalWeight`. -/
theorem totalWeight_def {ι : Type*} (A : Finset ι) (w : ι → ℝ) :
    totalWeight A w = ∑ i ∈ A, w i := by rfl

/-- The total weight of the empty subset is zero. -/
@[simp]
theorem totalWeight_empty {ι : Type*} (w : ι → ℝ) :
    totalWeight (∅ : Finset ι) w = 0 := by simp [totalWeight_def]

/-- The total weight of a singleton subset `{i}` equals `w i`. -/
@[simp]
theorem totalWeight_singleton {ι : Type*} (i : ι) (w : ι → ℝ) :
    totalWeight ({i} : Finset ι) w = w i := by simp [totalWeight_def]

/-- Total weight is nonnegative when every weight on `A` is nonnegative. -/
theorem totalWeight_nonneg {ι : Type*} {A : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i) : 0 ≤ totalWeight A w := by
  rw [totalWeight_def]; exact Finset.sum_nonneg hw

/-- Cumulative voting weight cast by models in `A` for candidate label `m`. -/
noncomputable def voteWeight {ι α : Type*} [DecidableEq α] (A : Finset ι) (w : ι → ℝ)
    (y : ι → α) (m : α) : ℝ :=
  ∑ i ∈ A, if y i = m then w i else 0

/-- Unfolding equation for `voteWeight`. -/
theorem voteWeight_def {ι α : Type*} [DecidableEq α] (A : Finset ι) (w : ι → ℝ)
    (y : ι → α) (m : α) :
    voteWeight A w y m = ∑ i ∈ A, if y i = m then w i else 0 := by rfl

/-- Vote weight on the empty subset is zero. -/
@[simp]
theorem voteWeight_empty {ι α : Type*} [DecidableEq α] (w : ι → ℝ) (y : ι → α) (m : α) :
    voteWeight (∅ : Finset ι) w y m = 0 := by simp [voteWeight_def]

/-- Vote weight on a singleton `{i}` equals `w i` if `y i = m` and `0` otherwise. -/
@[simp]
theorem voteWeight_singleton {ι α : Type*} [DecidableEq α] (i : ι) (w : ι → ℝ)
    (y : ι → α) (m : α) :
    voteWeight ({i} : Finset ι) w y m = if y i = m then w i else 0 := by simp [voteWeight_def]

/-- Vote weight agrees with `totalWeight` on the sub-ensemble predicting `m`. -/
theorem voteWeight_eq_totalWeight_filter {ι α : Type*} [DecidableEq α] (A : Finset ι)
    (w : ι → ℝ) (y : ι → α) (m : α) :
    voteWeight A w y m = totalWeight (A.filter (fun i ↦ y i = m)) w := by
  rw [voteWeight_def, totalWeight_def, Finset.sum_filter]

/-- Vote weight for any candidate label is nonnegative when weights on `A` are nonnegative. -/
theorem voteWeight_nonneg {ι α : Type*} [DecidableEq α] {A : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i) (y : ι → α) (m : α) : 0 ≤ voteWeight A w y m := by
  rw [voteWeight_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  split_ifs
  · exact hw i hi
  · exact le_rfl

/-- Summing vote weights across all labels in a finite label type recovers `totalWeight A w`. -/
theorem sum_voteWeight_eq_totalWeight {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset ι) (w : ι → ℝ) (y : ι → α) :
    ∑ m : α, voteWeight A w y m = totalWeight A w := by
  simp only [voteWeight_def, totalWeight_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The sum of vote weights of two distinct labels is at most `totalWeight A w` when weights on
`A` are nonnegative. -/
theorem voteWeight_add_le_totalWeight {ι α : Type*} [DecidableEq α] {A : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (y : ι → α) {m₁ m₂ : α} (hne : m₁ ≠ m₂) :
    voteWeight A w y m₁ + voteWeight A w y m₂ ≤ totalWeight A w := by
  rw [voteWeight_def, voteWeight_def, totalWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · linarith
  · linarith
  · linarith [hw i hi]

/-- A candidate label `m` is a weak weighted majority winner if its vote weight is at least the
vote weight of every candidate label. -/
def IsWeightedMajorityWinner {ι α : Type*} [DecidableEq α] (A : Finset ι) (w : ι → ℝ)
    (y : ι → α) (m : α) : Prop :=
  ∀ m' : α, voteWeight A w y m' ≤ voteWeight A w y m

/-- Characterization of `IsWeightedMajorityWinner`. -/
@[simp]
theorem isWeightedMajorityWinner_iff {ι α : Type*} [DecidableEq α] (A : Finset ι)
    (w : ι → ℝ) (y : ι → α) (m : α) :
    IsWeightedMajorityWinner A w y m ↔ ∀ m' : α, voteWeight A w y m' ≤ voteWeight A w y m :=
  Iff.rfl

/-- A candidate label `m` is a strict weighted majority winner if its vote weight strictly
exceeds the vote weight of every other candidate label. -/
def IsStrictWeightedMajorityWinner {ι α : Type*} [DecidableEq α] (A : Finset ι) (w : ι → ℝ)
    (y : ι → α) (m : α) : Prop :=
  ∀ m' : α, m' ≠ m → voteWeight A w y m' < voteWeight A w y m

/-- Characterization of `IsStrictWeightedMajorityWinner`. -/
@[simp]
theorem isStrictWeightedMajorityWinner_iff {ι α : Type*} [DecidableEq α] (A : Finset ι)
    (w : ι → ℝ) (y : ι → α) (m : α) :
    IsStrictWeightedMajorityWinner A w y m ↔
      ∀ m' : α, m' ≠ m → voteWeight A w y m' < voteWeight A w y m :=
  Iff.rfl

/-- Every strict weighted majority winner is a weak weighted majority winner. -/
theorem IsStrictWeightedMajorityWinner.isWeightedMajorityWinner {ι α : Type*} [DecidableEq α]
    {A : Finset ι} {w : ι → ℝ} {y : ι → α} {m : α}
    (h : IsStrictWeightedMajorityWinner A w y m) :
    IsWeightedMajorityWinner A w y m := fun m' ↦
  if hne : m' = m then hne ▸ le_rfl else (h m' hne).le

/-- A strict weighted majority winner is the unique weak weighted majority winner. -/
theorem IsStrictWeightedMajorityWinner.eq_of_isWeightedMajorityWinner {ι α : Type*}
    [DecidableEq α] {A : Finset ι} {w : ι → ℝ} {y : ι → α} {m m' : α}
    (hs : IsStrictWeightedMajorityWinner A w y m)
    (hw : IsWeightedMajorityWinner A w y m') : m' = m := by
  by_contra hne
  exact not_le_of_gt (hs m' hne) (hw m)

/-- If candidate label `yStar` receives strictly more than half of `totalWeight A w` under
nonnegative weights, then `yStar` is a strict weighted majority winner. -/
theorem isStrictWeightedMajorityWinner_of_gt_half {ι α : Type*} [DecidableEq α]
    {A : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (y : ι → α) {yStar : α}
    (hgt : totalWeight A w / 2 < voteWeight A w y yStar) :
    IsStrictWeightedMajorityWinner A w y yStar := fun m' hne ↦ by
  linarith [voteWeight_add_le_totalWeight hw y hne]

/-- Nonempty finset of weak weighted majority winners in `Fin M`. -/
private noncomputable def winnerFinset {ι : Type*} {M : ℕ} (A : Finset ι) (w : ι → ℝ)
    (y : ι → Fin M) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun m : Fin M ↦ IsWeightedMajorityWinner A w y m

private theorem winnerFinset_nonempty {ι : Type*} {M : ℕ} [NeZero M] (A : Finset ι)
    (w : ι → ℝ) (y : ι → Fin M) : (winnerFinset A w y).Nonempty := by
  classical
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin M)) (voteWeight A w y) Finset.univ_nonempty
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun m' ↦ hm m' (Finset.mem_univ m')⟩⟩

/-- Deterministic weighted majority vote over `Fin M`, selecting the smallest label in the
canonical order on `Fin M` that maximizes `voteWeight A w y`. -/
noncomputable def weightedMajorityVote {ι : Type*} {M : ℕ} [NeZero M] (A : Finset ι)
    (w : ι → ℝ) (y : ι → Fin M) : Fin M :=
  (winnerFinset A w y).min' (winnerFinset_nonempty A w y)

/-- The label selected by `weightedMajorityVote` is always a weighted majority winner. -/
theorem weightedMajorityVote_isWinner {ι : Type*} {M : ℕ} [NeZero M] (A : Finset ι)
    (w : ι → ℝ) (y : ι → Fin M) :
    IsWeightedMajorityWinner A w y (weightedMajorityVote A w y) := by
  classical
  rw [weightedMajorityVote]
  have hmem := Finset.min'_mem (winnerFinset A w y) (winnerFinset_nonempty A w y)
  simpa [winnerFinset] using hmem

/-- Any weak weighted majority winner is at least `weightedMajorityVote A w y` in `Fin M`. -/
theorem weightedMajorityVote_le_of_isWinner {ι : Type*} {M : ℕ} [NeZero M] {A : Finset ι}
    {w : ι → ℝ} {y : ι → Fin M} {m : Fin M} (hm : IsWeightedMajorityWinner A w y m) :
    weightedMajorityVote A w y ≤ m := by
  classical
  rw [weightedMajorityVote]
  exact Finset.min'_le (winnerFinset A w y) m (by simpa [winnerFinset] using hm)

/-- Whenever `yStar` is a strict weighted majority winner, `weightedMajorityVote` selects
`yStar`. -/
theorem weightedMajorityVote_eq_of_strictWinner {ι : Type*} {M : ℕ} [NeZero M]
    {A : Finset ι} {w : ι → ℝ} {y : ι → Fin M} {yStar : Fin M}
    (hs : IsStrictWeightedMajorityWinner A w y yStar) :
    weightedMajorityVote A w y = yStar :=
  hs.eq_of_isWeightedMajorityWinner (weightedMajorityVote_isWinner A w y)

/-- If candidate label `yStar` receives strictly more than half of `totalWeight A w` under
nonnegative weights, then `weightedMajorityVote A w y = yStar`. -/
theorem weightedMajorityVote_eq_of_gt_half {ι : Type*} {M : ℕ} [NeZero M]
    {A : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) {y : ι → Fin M} {yStar : Fin M}
    (hgt : totalWeight A w / 2 < voteWeight A w y yStar) :
    weightedMajorityVote A w y = yStar :=
  weightedMajorityVote_eq_of_strictWinner (isStrictWeightedMajorityWinner_of_gt_half hw y hgt)

/-- Tie-breaking characterization of `weightedMajorityVote A w y = m`: `m` is a weak winner and
strictly beats every smaller label in `Fin M`. -/
theorem weightedMajorityVote_eq_iff {ι : Type*} {M : ℕ} [NeZero M] (A : Finset ι)
    (w : ι → ℝ) (y : ι → Fin M) (m : Fin M) :
    weightedMajorityVote A w y = m ↔
      IsWeightedMajorityWinner A w y m ∧
        ∀ m' : Fin M, m' < m → voteWeight A w y m' < voteWeight A w y m := by
  constructor
  · rintro rfl
    refine ⟨weightedMajorityVote_isWinner A w y, fun m' hm' ↦ ?_⟩
    refine lt_of_le_of_ne (weightedMajorityVote_isWinner A w y m') fun heq ↦ ?_
    have hwin : IsWeightedMajorityWinner A w y m' := fun k ↦
      (weightedMajorityVote_isWinner A w y k).trans heq.symm.le
    exact not_le_of_gt hm' (weightedMajorityVote_le_of_isWinner hwin)
  · rintro ⟨hwin, hlt⟩
    refine le_antisymm (weightedMajorityVote_le_of_isWinner hwin) ?_
    by_contra hnotle
    exact not_le_of_gt (hlt _ (lt_of_not_ge hnotle)) (weightedMajorityVote_isWinner A w y m)

/-- For a single queried model `{i}` with positive weight, the weighted majority vote always
equals that model's prediction `y i`. -/
theorem weightedMajorityVote_singleton {ι : Type*} {M : ℕ} [NeZero M] (i : ι)
    {w : ι → ℝ} (hw : 0 < w i) (y : ι → Fin M) :
    weightedMajorityVote ({i} : Finset ι) w y = y i :=
  weightedMajorityVote_eq_of_strictWinner fun _ hne ↦ by simp [hne.symm, hw]

/-- For a pair `{i, j}` of distinct models where `0 ≤ w j` and `w j < w i`, the weighted
majority vote always equals the higher-weight model's prediction `y i`. -/
theorem weightedMajorityVote_pair {ι : Type*} [DecidableEq ι] {M : ℕ} [NeZero M]
    {i j : ι} (hij : i ≠ j) {w : ι → ℝ} (hwj : 0 ≤ w j) (hwji : w j < w i)
    (y : ι → Fin M) :
    weightedMajorityVote ({i, j} : Finset ι) w y = y i := by
  refine weightedMajorityVote_eq_of_gt_half (fun k hk ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · linarith
    · exact Finset.mem_singleton.mp hk ▸ hwj
  · rw [totalWeight_def, voteWeight_def, Finset.sum_pair hij, Finset.sum_pair hij]
    by_cases hy : y j = y i <;> simp [hy] <;> linarith

/-- Measurability of the empirical vote weight `ω ↦ voteWeight A w (fun i ↦ Y i ω) m`. -/
theorem measurable_voteWeight {Ω ι α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (A : Finset ι) (w : ι → ℝ)
    {Y : ι → Ω → α} (hY : ∀ i ∈ A, Measurable (Y i)) (m : α) :
    Measurable (fun ω ↦ voteWeight A w (fun i ↦ Y i ω) m) := by
  simp only [voteWeight_def]
  exact Finset.measurable_sum A fun i hi ↦
    measurable_const.ite (hY i hi (measurableSet_singleton m)) measurable_const

/-- Measurability of `ω ↦ weightedMajorityVote A w (fun i ↦ Y i ω)` when each model output
`Y i` on `A` is measurable. -/
theorem measurable_weightedMajorityVote {Ω ι : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M]
    (A : Finset ι) (w : ι → ℝ) {Y : ι → Ω → Fin M} (hY : ∀ i ∈ A, Measurable (Y i)) :
    Measurable (fun ω ↦ weightedMajorityVote A w (fun i ↦ Y i ω)) := by
  refine measurable_to_countable' fun m ↦ ?_
  change MeasurableSet {ω | weightedMajorityVote A w (fun i ↦ Y i ω) = m}
  simp only [weightedMajorityVote_eq_iff, isWeightedMajorityWinner_iff, Set.ofPred_and,
    Set.ofPred_forall]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun m' ↦
      measurableSet_le (measurable_voteWeight A w hY m') (measurable_voteWeight A w hY m))
    (MeasurableSet.iInter fun m' ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_voteWeight A w hY m') (measurable_voteWeight A w hY m))

/-! ### Subset joint probability and subset confidence -/

/-- Joint probability `∏_{i ∈ S} L_i ∏_{j ∈ A \ S} (1 - L_j)` that within `A`, exactly the
models in `S` produce the correct label under independent per-model correctness parameters `L`. -/
noncomputable def subsetJointProb {ι : Type*} [DecidableEq ι] (A S : Finset ι)
    (L : ι → ℝ) : ℝ :=
  (∏ i ∈ S, L i) * (∏ j ∈ A \ S, (1 - L j))

/-- Unfolding equation for `subsetJointProb`. -/
theorem subsetJointProb_def {ι : Type*} [DecidableEq ι] (A S : Finset ι) (L : ι → ℝ) :
    subsetJointProb A S L = (∏ i ∈ S, L i) * (∏ j ∈ A \ S, (1 - L j)) := by rfl

/-- For `S ⊆ A`, `subsetJointProb A S L` rewrites as a single product over `A`. -/
theorem subsetJointProb_eq_prod {ι : Type*} [DecidableEq ι] {A S : Finset ι}
    (hSA : S ⊆ A) (L : ι → ℝ) :
    subsetJointProb A S L = ∏ i ∈ A, if i ∈ S then L i else 1 - L i := by
  conv_rhs => rw [← Finset.union_sdiff_of_subset hSA]
  rw [Finset.prod_union Finset.disjoint_sdiff, subsetJointProb_def]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]

/-- `subsetJointProb A S L` is nonnegative whenever `S ⊆ A` and `L i ∈ [0, 1]` on `A`. -/
theorem subsetJointProb_nonneg {ι : Type*} [DecidableEq ι] {A S : Finset ι}
    (hSA : S ⊆ A) {L : ι → ℝ} (hL : ∀ i ∈ A, L i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ subsetJointProb A S L := by
  rw [subsetJointProb_eq_prod hSA]
  refine Finset.prod_nonneg fun i hi ↦ ?_
  split_ifs
  · exact (hL i hi).1
  · linarith [(hL i hi).2]

/-- Summing `subsetJointProb A S L` over all subsets `S ⊆ A` yields `1`. -/
@[simp]
theorem sum_subsetJointProb_eq_one {ι : Type*} [DecidableEq ι] (A : Finset ι) (L : ι → ℝ) :
    ∑ S ∈ A.powerset, subsetJointProb A S L = 1 := by
  simp only [subsetJointProb_def, ← Finset.prod_add]
  simp

/-- Subset confidence `δ_A(L, w)`: total joint probability of subsets `S ⊆ A` whose cumulative
weight exceeds half of `totalWeight A w`. -/
noncomputable def subsetConfidence {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (L w : ι → ℝ) : ℝ :=
  ∑ S ∈ A.powerset.filter (fun S ↦ totalWeight A w / 2 < totalWeight S w),
    subsetJointProb A S L

/-- Unfolding equation for `subsetConfidence`. -/
theorem subsetConfidence_def {ι : Type*} [DecidableEq ι] (A : Finset ι) (L w : ι → ℝ) :
    subsetConfidence A L w =
      ∑ S ∈ A.powerset.filter (fun S ↦ totalWeight A w / 2 < totalWeight S w),
        subsetJointProb A S L := by rfl

/-- `subsetConfidence A L w` depends on `L` only through its restriction to `A`. -/
theorem subsetConfidence_congr_left {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {L₁ L₂ : ι → ℝ} (hL : ∀ i ∈ A, L₁ i = L₂ i) (w : ι → ℝ) :
    subsetConfidence A L₁ w = subsetConfidence A L₂ w := by
  rw [subsetConfidence_def, subsetConfidence_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSA := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [subsetJointProb_eq_prod hSA, subsetJointProb_eq_prod hSA]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hL i hi]

/-- `subsetConfidence` is nonnegative when `L i ∈ [0, 1]` for all `i ∈ A`. -/
theorem subsetConfidence_nonneg {ι : Type*} [DecidableEq ι] {A : Finset ι} {L : ι → ℝ}
    (hL : ∀ i ∈ A, L i ∈ Set.Icc (0 : ℝ) 1) (w : ι → ℝ) :
    0 ≤ subsetConfidence A L w := by
  rw [subsetConfidence_def]
  exact Finset.sum_nonneg fun S hS ↦
    subsetJointProb_nonneg (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hL

/-- `subsetConfidence` is at most `1` when `L i ∈ [0, 1]` for all `i ∈ A`. -/
theorem subsetConfidence_le_one {ι : Type*} [DecidableEq ι] {A : Finset ι} {L : ι → ℝ}
    (hL : ∀ i ∈ A, L i ∈ Set.Icc (0 : ℝ) 1) (w : ι → ℝ) :
    subsetConfidence A L w ≤ 1 := by
  rw [subsetConfidence_def, ← sum_subsetJointProb_eq_one A L]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ ↦
    subsetJointProb_nonneg (Finset.mem_powerset.mp hS) hL

/-- Subset confidence of the empty model set is zero. -/
@[simp]
theorem subsetConfidence_empty {ι : Type*} [DecidableEq ι] (L w : ι → ℝ) :
    subsetConfidence (∅ : Finset ι) L w = 0 := by
  simp [subsetConfidence_def, Finset.filter_singleton]

/-- Subset confidence of a singleton `{i}` with positive weight equals `L i`. -/
theorem subsetConfidence_singleton_of_pos {ι : Type*} [DecidableEq ι] {i : ι}
    {w : ι → ℝ} (hw : 0 < w i) (L : ι → ℝ) :
    subsetConfidence ({i} : Finset ι) L w = L i := by
  have hp : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext S; simp [Finset.subset_singleton_iff]
  have h0 : ¬ w i / 2 < 0 := by linarith
  have h1 : w i / 2 < w i := by linarith
  rw [subsetConfidence_def, hp, Finset.filter_insert, Finset.filter_singleton]
  simp [h0, h1, subsetJointProb_def]

/-- Decomposing `subsetConfidence A (Function.update L i₀ x) w` along `i₀ ∈ A`. -/
private theorem subsetConfidence_update_eq {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {i₀ : ι} (hi₀ : i₀ ∈ A) (L w : ι → ℝ) (x : ℝ) :
    subsetConfidence A (Function.update L i₀ x) w =
      ∑ T ∈ (A.erase i₀).powerset,
        ((if totalWeight A w / 2 < totalWeight T w then (1 - x) else 0) +
          (if totalWeight A w / 2 < totalWeight (insert i₀ T) w then x else 0)) *
          subsetJointProb (A.erase i₀) T L := by
  rw [subsetConfidence_def, ← Finset.insert_erase hi₀, Finset.powerset_insert,
    Finset.filter_union, Finset.sum_union]
  · rw [Finset.insert_erase hi₀, Finset.sum_filter, Finset.sum_filter, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTsub : T ⊆ A.erase i₀ := Finset.mem_powerset.mp hT
      have hi₀T : i₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
      have hTA : T ⊆ A := hTsub.trans (Finset.erase_subset i₀ A)
      have hinsSub : insert i₀ T ⊆ A := Finset.insert_subset hi₀ hTA
      have h1 : subsetJointProb A T (Function.update L i₀ x) =
          (1 - x) * subsetJointProb (A.erase i₀) T L := by
        rw [subsetJointProb_eq_prod hTA, subsetJointProb_eq_prod hTsub,
          ← Finset.prod_erase_mul _ _ hi₀, mul_comm]
        congr 1
        · simp [hi₀T]
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      have h2 : subsetJointProb A (insert i₀ T) (Function.update L i₀ x) =
          x * subsetJointProb (A.erase i₀) T L := by
        rw [subsetJointProb_eq_prod hinsSub, subsetJointProb_eq_prod hTsub,
          ← Finset.prod_erase_mul _ _ hi₀, mul_comm]
        congr 1
        · simp
        · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [h1, h2]
      split_ifs <;> ring
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : i₀ ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have h2 : i₀ ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun S ↦ S.erase i₀) heq
  · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      (Finset.mem_insert_self i₀ T))).1 rfl

/-- Single-coordinate monotonicity of `subsetConfidence`. -/
private theorem subsetConfidence_mono_update {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {i₀ : ι} (hi₀ : i₀ ∈ A) {L w : ι → ℝ} (hw : 0 ≤ w i₀)
    (hL : ∀ j ∈ A.erase i₀, L j ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ} (hab : a ≤ b) :
    subsetConfidence A (Function.update L i₀ a) w ≤
      subsetConfidence A (Function.update L i₀ b) w := by
  rw [subsetConfidence_update_eq hi₀ L w a, subsetConfidence_update_eq hi₀ L w b]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hTsub : T ⊆ A.erase i₀ := Finset.mem_powerset.mp hT
  have hi₀T : i₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
  refine mul_le_mul_of_nonneg_right ?_ (subsetJointProb_nonneg hTsub hL)
  have hwt : totalWeight T w ≤ totalWeight (insert i₀ T) w := by
    rw [totalWeight_def, totalWeight_def, Finset.sum_insert hi₀T]; linarith
  by_cases h1 : totalWeight A w / 2 < totalWeight T w
  · simp [h1, h1.trans_le hwt]
  · by_cases h2 : totalWeight A w / 2 < totalWeight (insert i₀ T) w <;> simp [h1, h2, hab]

/-- Subset confidence `subsetConfidence A L w` is monotone nondecreasing in the per-model
correctness lower bounds `L` whenever all weights on `A` are nonnegative and `0 ≤ L_i ≤ p_i ≤ 1`
on `A`. -/
theorem subsetConfidence_mono {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {L p w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (hL_nonneg : ∀ i ∈ A, 0 ≤ L i)
    (hLp : ∀ i ∈ A, L i ≤ p i) (hp_le : ∀ i ∈ A, p i ≤ 1) :
    subsetConfidence A L w ≤ subsetConfidence A p w := by
  let mix : Finset ι → ι → ℝ := fun U j ↦ if j ∈ U then p j else L j
  have hmix_mem : ∀ U j, j ∈ A → mix U j ∈ Set.Icc (0 : ℝ) 1 := fun U j hj ↦ by
    dsimp [mix]
    split_ifs
    · exact ⟨(hL_nonneg j hj).trans (hLp j hj), hp_le j hj⟩
    · exact ⟨hL_nonneg j hj, (hLp j hj).trans (hp_le j hj)⟩
  have hstep : ∀ U ⊆ A, subsetConfidence A L w ≤ subsetConfidence A (mix U) w := by
    intro U
    induction U using Finset.induction with
    | empty =>
      exact fun _ ↦ le_of_eq (subsetConfidence_congr_left A (fun j _ ↦ by simp [mix]) w)
    | insert i₀ U hi₀U ih =>
      intro hUA
      have hi₀A : i₀ ∈ A := hUA (Finset.mem_insert_self i₀ U)
      refine (ih ((Finset.subset_insert i₀ U).trans hUA)).trans ?_
      have hupd1 : subsetConfidence A (mix U) w =
          subsetConfidence A (Function.update (mix U) i₀ (L i₀)) w :=
        subsetConfidence_congr_left A
          (fun j _ ↦ by by_cases hji : j = i₀ <;> simp [mix, hji, hi₀U]) w
      have hupd2 : subsetConfidence A (mix (insert i₀ U)) w =
          subsetConfidence A (Function.update (mix U) i₀ (p i₀)) w :=
        subsetConfidence_congr_left A
          (fun j _ ↦ by by_cases hji : j = i₀ <;> simp [mix, hji]) w
      rw [hupd1, hupd2]
      exact subsetConfidence_mono_update hi₀A (hw i₀ hi₀A)
        (fun j hj ↦ hmix_mem U j (Finset.erase_subset i₀ A hj)) (hLp i₀ hi₀A)
  exact (hstep A Finset.Subset.rfl).trans_eq
    (subsetConfidence_congr_left A (fun j hj ↦ by simp [mix, hj]) w)

/-! ### Exact Bernoulli weighted-sum formula and majority-vote lower bound -/

/-- Exact Bernoulli weighted-sum identity: for independent indicator variables `(Z i)_{i ∈ A}`
with `HasLaw (Z i) (bernoulliMeasure 1 0 (L i)) P`, the probability that the weighted correctness
sum `∑ i ∈ A, w i * Z i ω` exceeds `totalWeight A w / 2` equals `subsetConfidence A L w`. -/
theorem prob_weightedCorrectSum_gt_half_eq_subsetConfidence
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DecidableEq ι] (A : Finset ι) (w : ι → ℝ) (L : ι → unitInterval) (Z : ι → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : A ↦ Z i.1) P)
    (hLaw : ∀ i ∈ A, ProbabilityTheory.HasLaw (Z i)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (L i)) P) :
    P.real {ω | totalWeight A w / 2 < ∑ i ∈ A, w i * Z i ω} =
      subsetConfidence A (fun i ↦ (L i : ℝ)) w := by
  let μ : A → Measure ℝ := fun i ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (L i.1)
  let Q : Measure (A → ℝ) := Measure.pi μ
  have hPi : ProbabilityTheory.HasLaw (fun ω (i : A) ↦ Z i.1 ω) Q P :=
    hIndep.hasLaw_pi fun i ↦ hLaw i.1 i.2
  let G : Set (A → ℝ) := {x | totalWeight A w / 2 < ∑ i : A, w i.1 * x i}
  have hG_meas : MeasurableSet G :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hEvent : {ω | totalWeight A w / 2 < ∑ i ∈ A, w i * Z i ω} =
      {ω | (fun i : A ↦ Z i.1 ω) ∈ G} := by
    ext ω; dsimp [G]; rw [← Finset.sum_attach A]
  rw [hEvent, hPi.measureReal_eq (p := (· ∈ G)) hG_meas]
  let B : Set (A → ℝ) := Set.univ.pi fun _ : A ↦ ({1, 0} : Set ℝ)
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton (1 : ℝ)).union
      (measurableSet_singleton (0 : ℝ))
  have hQB : Q B = 1 := by
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ ↦
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_mem (L i.1)
        ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (0 : ℝ)))
        (Set.mem_insert 1 {0}) (Set.mem_insert_of_mem 1 (Set.mem_singleton 0))
  have hB_compl : Q Bᶜ = 0 := by
    rw [measure_compl hB_meas (measure_ne_top Q B), measure_univ, hQB, tsub_self]
  have hG_eq_inter : Q.real G = Q.real (G ∩ B) := by
    have hdiff : Q (G \ B) = 0 := measure_mono_null (Set.sdiff_subset_compl G B) hB_compl
    conv_lhs => rw [(Set.inter_union_sdiff G B).symm]
    rw [measureReal_def, measure_union'
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hG_meas.inter hB_meas),
      hdiff, add_zero, ← measureReal_def]
  change Q.real G = _
  rw [hG_eq_inter]
  let F : Finset (Finset ι) :=
    A.powerset.filter fun S ↦ totalWeight A w / 2 < totalWeight S w
  let R : Finset ι → Set (A → ℝ) := fun S ↦
    Set.univ.pi fun i : A ↦ {if i.1 ∈ S then (1 : ℝ) else 0}
  have hR_sum : ∀ S ⊆ A, ∀ x ∈ R S, ∑ i : A, w i.1 * x i = totalWeight S w := by
    intro S hSA x hx
    have h1 : (∑ i : A, w i.1 * x i) = ∑ i : A, if i.1 ∈ S then w i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Set.mem_singleton_iff.mp (hx i (Set.mem_univ i))]
      split_ifs <;> ring
    have h2 : (∑ i : A, if i.1 ∈ S then w i.1 else 0) =
        ∑ j ∈ A, if j ∈ S then w j else 0 :=
      Finset.sum_attach A fun j ↦ if j ∈ S then w j else 0
    rw [h1, h2, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA, totalWeight_def]
  have hGB_union : G ∩ B = ⋃ S ∈ F, R S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxG, hxB⟩
      let S : Finset ι := (A.attach.filter fun i : A ↦ x i = 1).image Subtype.val
      have hSA : S ⊆ A := fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact i.2
      have hmemS : ∀ i : A, i.1 ∈ S ↔ x i = 1 := fun i ↦ by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        exact ⟨fun ⟨i', hi'1, hval⟩ ↦ Subtype.ext hval ▸ hi'1, fun hx1 ↦ ⟨i, hx1, rfl⟩⟩
      have hxR : x ∈ R S := by
        intro i _
        rw [Set.mem_singleton_iff]
        rcases hxB i (Set.mem_univ i) with hx1 | hx0
        · simp [(hmemS i).mpr hx1, hx1]
        · have hx0' : x i = 0 := Set.mem_singleton_iff.mp hx0
          have hnot : i.1 ∉ S := by rw [hmemS, hx0']; norm_num
          simp [hnot, hx0']
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, ?_⟩, hxR⟩
      rwa [← hR_sum S hSA x hxR]
    · rintro ⟨S, hSF, hxR⟩
      have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hSF).1
      refine ⟨?_, fun i _ ↦ ?_⟩
      · change totalWeight A w / 2 < ∑ i : A, w i.1 * x i
        rw [hR_sum S hSA x hxR]
        exact (Finset.mem_filter.mp hSF).2
      · rw [Set.mem_singleton_iff.mp (hxR i (Set.mem_univ i))]
        split_ifs
        · exact Set.mem_insert 1 {0}
        · exact Set.mem_insert_of_mem 1 (Set.mem_singleton 0)
  have hDisj : Set.PairwiseDisjoint (F : Set (Finset ι)) R := by
    intro S₁ hS₁ S₂ hS₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hSA₁ : S₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hSA₂ : S₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext j
    by_cases hjA : j ∈ A
    · let i : A := ⟨j, hjA⟩
      have heq : (if j ∈ S₁ then (1 : ℝ) else 0) = if j ∈ S₂ then (1 : ℝ) else 0 := by
        rw [← Set.mem_singleton_iff.mp (hx₁ i (Set.mem_univ i)),
          ← Set.mem_singleton_iff.mp (hx₂ i (Set.mem_univ i))]
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all
    · exact iff_of_false (fun h ↦ hjA (hSA₁ h)) (fun h ↦ hjA (hSA₂ h))
  have hR_meas : ∀ S ∈ F, MeasurableSet (R S) := fun S _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [hGB_union, measureReal_biUnion_finset hDisj hR_meas, subsetConfidence_def]
  refine Finset.sum_congr rfl fun S hSF ↦ ?_
  have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hSF).1
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, subsetJointProb_eq_prod hSA,
    ← Finset.prod_attach A]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def]
  by_cases hiS : i.1 ∈ S <;> simp only [hiS, ↓reduceIte]
  · exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (L i.1)
      (measurableSet_singleton (1 : ℝ)) (Set.mem_singleton 1) (by simp)
  · exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (L i.1)
      (measurableSet_singleton (0 : ℝ)) (by simp) (Set.mem_singleton 0)

/-- Coordinate-independent majority-vote confidence lower bound: for independent model outputs
`(Y i)_{i ∈ A}` in any measurable label space `α` with measurable singletons, nonnegative
weights `w`, and per-model correctness lower bounds `0 ≤ L i ≤ P.real {ω | Y i ω = yStar}`,
`subsetConfidence A L w` bounds from below the probability that `yStar` is a strict weighted
majority winner. -/
theorem subsetConfidence_le_prob_isStrictWeightedMajorityWinner
    {Ω ι α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq ι] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Finset ι) (w L : ι → ℝ) (Y : ι → Ω → α) (yStar : α)
    (hY_meas : ∀ i ∈ A, Measurable (Y i))
    (hIndep : ProbabilityTheory.iIndepFun (fun i : A ↦ Y i.1) P)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hL_nonneg : ∀ i ∈ A, 0 ≤ L i)
    (hL_le : ∀ i ∈ A, L i ≤ P.real {ω | Y i ω = yStar}) :
    subsetConfidence A L w ≤
      P.real {ω | IsStrictWeightedMajorityWinner A w (fun i ↦ Y i ω) yStar} := by
  let g : α → ℝ := ({yStar} : Set α).indicator 1
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_singleton yStar)
  let Z : ι → Ω → ℝ := fun i ω ↦ g (Y i ω)
  let p : ι → unitInterval := fun i ↦
    ⟨P.real {ω | Y i ω = yStar}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hZ_indep : ProbabilityTheory.iIndepFun (fun i : A ↦ Z i.1) P :=
    hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_law : ∀ i ∈ A, ProbabilityTheory.HasLaw (Z i)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (p i)) P := by
    intro i hi
    have hs : MeasurableSet {ω | Y i ω = yStar} :=
      hY_meas i hi (measurableSet_singleton yStar)
    have hZ_eq : Z i = ({ω | Y i ω = yStar} : Set Ω).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h : Y i ω = yStar <;> simp [Z, g, h]
    rw [hZ_eq]
    exact ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure hs.nullMeasurableSet
  have hmono : subsetConfidence A L w ≤ subsetConfidence A (fun i ↦ (p i : ℝ)) w :=
    subsetConfidence_mono hw hL_nonneg hL_le (fun _ _ ↦ measureReal_le_one)
  have hexact := prob_weightedCorrectSum_gt_half_eq_subsetConfidence A w p Z hZ_indep hZ_law
  refine hmono.trans (hexact.symm.trans_le (measureReal_mono fun ω hω ↦ ?_))
  refine isStrictWeightedMajorityWinner_of_gt_half hw (fun i ↦ Y i ω) ?_
  have hsum : (∑ i ∈ A, w i * Z i ω) = voteWeight A w (fun i ↦ Y i ω) yStar := by
    rw [voteWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : Y i ω = yStar <;> simp [Z, g, h]
  rwa [← hsum]

/-- Probabilistic lower bound on weighted majority-vote accuracy: when model predictions `Y i`
are conditionally independent, weights on `A` are nonnegative, and `L i` lower-bounds each
model's probability of predicting the ground-truth label `yStar`, the subset confidence
`subsetConfidence A L w` lower-bounds the probability that `weightedMajorityVote` recovers
`yStar`. -/
theorem subsetConfidence_le_prob_weightedMajorityVote
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq ι] {M : ℕ} [NeZero M]
    (A : Finset ι) (w L : ι → ℝ) (Y : ι → Ω → Fin M) (yStar : Fin M)
    (hY_meas : ∀ i ∈ A, Measurable (Y i))
    (hIndep : ProbabilityTheory.iIndepFun Y P)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hL_nonneg : ∀ i ∈ A, 0 ≤ L i)
    (hL_le : ∀ i ∈ A, L i ≤ P.real {ω | Y i ω = yStar}) :
    subsetConfidence A L w ≤
      P.real {ω | weightedMajorityVote A w (fun i ↦ Y i ω) = yStar} := by
  have hstrict := subsetConfidence_le_prob_isStrictWeightedMajorityWinner A w L Y yStar
    hY_meas (hIndep.precomp Subtype.val_injective) hw hL_nonneg hL_le
  exact hstrict.trans (measureReal_mono fun _ hω ↦ weightedMajorityVote_eq_of_strictWinner hω)

/-! ### Practical Beta-CDF confidence approximation -/

/-- Weighted lower-confidence sum `W_{L, A} = ∑ i ∈ A, w i * L i` serving as the first shape
parameter of the Beta approximation to `subsetConfidence`. -/
noncomputable def weightedLowerSum {ι : Type*} (A : Finset ι) (L w : ι → ℝ) : ℝ :=
  ∑ i ∈ A, w i * L i

/-- Unfolding equation for `weightedLowerSum`. -/
theorem weightedLowerSum_def {ι : Type*} (A : Finset ι) (L w : ι → ℝ) :
    weightedLowerSum A L w = ∑ i ∈ A, w i * L i := by rfl

/-- `weightedLowerSum A L w` is nonnegative when weights and confidence bounds on `A` are
nonnegative. -/
theorem weightedLowerSum_nonneg {ι : Type*} {A : Finset ι} {L w : ι → ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i) (hL : ∀ i ∈ A, 0 ≤ L i) :
    0 ≤ weightedLowerSum A L w := by
  rw [weightedLowerSum_def]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hL i hi)

/-- `weightedLowerSum A L w` is at most `totalWeight A w` when `0 ≤ w i` and `L i ≤ 1` on `A`. -/
theorem weightedLowerSum_le_totalWeight {ι : Type*} {A : Finset ι} {L w : ι → ℝ}
    (hw : ∀ i ∈ A, 0 ≤ w i) (hL : ∀ i ∈ A, L i ≤ 1) :
    weightedLowerSum A L w ≤ totalWeight A w := by
  rw [weightedLowerSum_def, totalWeight_def]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_of_le_one_right (hw i hi) (hL i hi)

/-- Regularized incomplete Beta approximation
`1 - I_{1/2}(W_{L, A}, W_A - W_{L, A})` to `subsetConfidence A L w`. -/
noncomputable def betaCdfConfidenceApprox {ι : Type*} (A : Finset ι) (L w : ι → ℝ) : ℝ :=
  1 - TauCeti.regularizedIncompleteBeta (weightedLowerSum A L w)
    (totalWeight A w - weightedLowerSum A L w) (1 / 2)

/-- Unfolding equation for `betaCdfConfidenceApprox`. -/
theorem betaCdfConfidenceApprox_def {ι : Type*} (A : Finset ι) (L w : ι → ℝ) :
    betaCdfConfidenceApprox A L w =
      1 - TauCeti.regularizedIncompleteBeta (weightedLowerSum A L w)
        (totalWeight A w - weightedLowerSum A L w) (1 / 2) := by rfl

/-- `betaCdfConfidenceApprox` always takes values in the unit interval `[0, 1]`. -/
theorem betaCdfConfidenceApprox_mem_Icc {ι : Type*} (A : Finset ι) (L w : ι → ℝ) :
    betaCdfConfidenceApprox A L w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [betaCdfConfidenceApprox_def, Set.mem_Icc]
  have h0 := TauCeti.regularizedIncompleteBeta_nonneg (weightedLowerSum A L w)
    (totalWeight A w - weightedLowerSum A L w) (1 / 2)
  have h1 := TauCeti.regularizedIncompleteBeta_le_one (weightedLowerSum A L w)
    (totalWeight A w - weightedLowerSum A L w) (1 / 2)
  constructor <;> linarith

/-- When `0 < weightedLowerSum A L w` and `weightedLowerSum A L w < totalWeight A w`,
`betaCdfConfidenceApprox A L w` equals `1 - cdf (betaMeasure W_L (W - W_L)) (1 / 2)`. -/
theorem betaCdfConfidenceApprox_eq_one_sub_cdf {ι : Type*} {A : Finset ι} {L w : ι → ℝ}
    (hWL_pos : 0 < weightedLowerSum A L w) (hWL_lt : weightedLowerSum A L w < totalWeight A w) :
    betaCdfConfidenceApprox A L w =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure (weightedLowerSum A L w)
        (totalWeight A w - weightedLowerSum A L w)) (1 / 2) := by
  rw [betaCdfConfidenceApprox_def,
    TauCeti.Probability.cdf_betaMeasure_eq hWL_pos (sub_pos.mpr hWL_lt)]

/-- When `0 < weightedLowerSum A L w` and `weightedLowerSum A L w < totalWeight A w`,
`betaCdfConfidenceApprox A L w` equals the upper-tail probability
`(betaMeasure W_L (W - W_L)).real (Set.Ioi (1 / 2))`. -/
theorem betaCdfConfidenceApprox_eq_measureReal_Ioi {ι : Type*} {A : Finset ι} {L w : ι → ℝ}
    (hWL_pos : 0 < weightedLowerSum A L w) (hWL_lt : weightedLowerSum A L w < totalWeight A w) :
    betaCdfConfidenceApprox A L w =
      (ProbabilityTheory.betaMeasure (weightedLowerSum A L w)
        (totalWeight A w - weightedLowerSum A L w)).real (Set.Ioi (1 / 2)) := by
  rw [betaCdfConfidenceApprox_def,
    TauCeti.Probability.measureReal_Ioi_betaMeasure hWL_pos (sub_pos.mpr hWL_lt)]

/-! ### Concrete three-model ensemble verification -/

/-- For a uniform-weight three-model ensemble (`Fin 3`, `w = 1`) where each model has accuracy
lower bound `3 / 4`, the subset confidence equals `27 / 32`, strictly amplifying the per-model
bound `3 / 4`. -/
theorem subsetConfidence_fin_three_const :
    subsetConfidence (Finset.univ : Finset (Fin 3)) (fun _ ↦ (3 / 4 : ℝ)) (fun _ ↦ 1) =
      27 / 32 ∧ (3 / 4 : ℝ) < 27 / 32 := by
  refine ⟨?_, by norm_num⟩
  have huniv : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hcards :
      (∅ : Finset (Fin 3)).card = 0 ∧
      ({0} : Finset (Fin 3)).card = 1 ∧ ({1} : Finset (Fin 3)).card = 1 ∧
      ({2} : Finset (Fin 3)).card = 1 ∧ ({0, 1} : Finset (Fin 3)).card = 2 ∧
      ({0, 2} : Finset (Fin 3)).card = 2 ∧ ({1, 2} : Finset (Fin 3)).card = 2 ∧
      ({0, 1, 2} : Finset (Fin 3)).card = 3 ∧
      (Finset.univ : Finset (Fin 3)).card = 3 ∧
      (Finset.univ \ ({0, 1} : Finset (Fin 3))).card = 1 ∧
      (Finset.univ \ ({0, 2} : Finset (Fin 3))).card = 1 ∧
      (Finset.univ \ ({1, 2} : Finset (Fin 3))).card = 1 ∧
      (Finset.univ \ ({0, 1, 2} : Finset (Fin 3))).card = 0 := by decide
  rcases hcards with ⟨c0, c1, c2, c3, c01, c02, c12, c012, cu, d01, d02, d12, d012⟩
  rw [subsetConfidence_def, huniv]
  repeat rw [Finset.filter_insert]
  rw [Finset.filter_singleton]
  simp only [totalWeight_def, subsetJointProb_def, Finset.sum_const, Finset.prod_const]
  norm_num [c0, c1, c2, c3, c01, c02, c12, c012, cu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [c01, c02, c12, c012, d01, d02, d12, d012]

end Papers.arxiv_2505_15101
