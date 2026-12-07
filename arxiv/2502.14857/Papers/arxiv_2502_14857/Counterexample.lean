module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "A Correlation Inequality on
   Three Functions", arXiv:2502.14857, https://arxiv.org/abs/2502.14857v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2502_14857.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Hypercube $Q_n(p)$, Dyadic Block Pullbacks, and the $Q_{21}$ Counterexample

This module formalizes the weighted Bernoulli hypercube $Q_n(p)$, its FKG correlation inequality,
measure-preserving dyadic block-projection maps $Q_{m v} \to Q_m(|I|/2^v)$, the general $(n, l)$
trimmed-threshold construction and binomial measure identity in $Q_n(p)$, the specialization at
$(n, l, p) = (7, 3, 3/8)$, the maximal-element cardinality-increment principle for upward-closed set
systems, and the explicit $21$-dimensional counterexample refuting Kahn's conjecture in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2502_14857.bernoulliCubeProb`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_singleton`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_eq_sum`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_half`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_mul_le_inter_of_isUpperSet`: Weighted hypercube
  probability measure $Q_n(p)$ backed by `ProbabilityTheory.setBernoulli`, singleton and sum
  formulas, uniform specialization at $p = 1/2$, and the FKG correlation inequality.
* `Papers.arxiv_2502_14857.blockSlice`, `Papers.arxiv_2502_14857.dyadicBlockMap`,
  `Papers.arxiv_2502_14857.dyadicPullback`, `Papers.arxiv_2502_14857.dyadicProb`,
  `Papers.arxiv_2502_14857.card_dyadicPullback_div_two_pow`,
  `Papers.arxiv_2502_14857.measurePreserving_setDyadicBlockMap`: General dyadic block-projection
  map $Q_{m v} \to Q_m(|I|/2^v)$, monotonicity, exact cardinality scaling, and measure preservation
  on `ProbabilityTheory.setBernoulli`.
* `Papers.arxiv_2502_14857.coordUpper`, `Papers.arxiv_2502_14857.qX`,
  `Papers.arxiv_2502_14857.qY`, `Papers.arxiv_2502_14857.thresholdTrimmed`,
  `Papers.arxiv_2502_14857.qFormula`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_exactlyOne_eq_qFormula`,
  `Papers.arxiv_2502_14857.binomial_split_sum_eq_one`,
  `Papers.arxiv_2502_14857.qFormula_one_third`: General $(n, l)$ construction in $Q_n(p)$, slice
  binomial counts, exact `exactlyOne` measure formula, split binomial identity, and evaluation
  $q(1/3) = 4/9$.
* `Papers.arxiv_2502_14857.threeEighths`, `Papers.arxiv_2502_14857.q7X`,
  `Papers.arxiv_2502_14857.q7Y`, `Papers.arxiv_2502_14857.q7Z`,
  `Papers.arxiv_2502_14857.q7ZBoosted`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_exactlyOne_q7`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_q7Z`,
  `Papers.arxiv_2502_14857.bernoulliCubeProb_q7ZBoosted`,
  `Papers.arxiv_2502_14857.exactlyOne_eq_of_subset_union_inter`: Specialization at
  $(n, l, p) = (7, 3, 3/8)$ achieving measure $468975/1048576 > 0.447 > 4/9$ and invariance of
  `exactlyOne` under adding subsets from $X \cap Y$.
* `Papers.arxiv_2502_14857.isUpperSet_insert_of_maximal_sdiff`,
  `Papers.arxiv_2502_14857.exists_isUpperSet_card_eq_between`,
  `Papers.arxiv_2502_14857.gadgetI`, `Papers.arxiv_2502_14857.q21X`,
  `Papers.arxiv_2502_14857.q21Y`, `Papers.arxiv_2502_14857.q21ZBase`,
  `Papers.arxiv_2502_14857.q21ZBoosted`, `Papers.arxiv_2502_14857.kahnCounterexampleZ`,
  `Papers.arxiv_2502_14857.not_kahnConjectureAt_twentyOne`,
  `Papers.arxiv_2502_14857.not_kahnConjecture`: Maximal-element increment theorem, explicit
  $Q_{21}$ equal-cardinality upward-closed triple of cardinality $786432$ with
  $|S_1| = 937950$ (density $468975/1048576 > 0.447 > 4/9$), and refutation of Kahn's conjecture.

## Source correspondence

* `arXiv:2502.14857v2` (`main.tex`), Section 1, Conjecture 4 (`\label{Kahn}`, lines 69–74):
  Statement of Kahn's conjecture and $n = 21$ counterexample announcement.
* `arXiv:2502.14857v2` (`main.tex`), Section 4 (lines 95–110): Weighted hypercube $Q_n(p)$ and FKG
  inequality (line 97), general $(n, l)$ construction, exact measure $q$, split binomial identity,
  and $q(1/3) = 4/9$ (lines 99–104), specialization at $n = 7, l = 3, p = 3/8$ (lines 105–106),
  dyadic block map $f : Q_{21} \to Q_7(3/8)$ via $I \subset Q_3$ (line 107), and maximal-element
  cardinality increment in $Q_{21}$ refuting Conjecture 4 (lines 109–110).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14857

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Weighted hypercube $Q_n(p)$ and the FKG inequality -/

private theorem measurableSet_of_fin_set {n : ℕ} (S : Set (Set (Fin n))) : MeasurableSet S :=
  S.to_countable.measurableSet

/-- Probability of a set system `X` in the weighted Bernoulli hypercube $Q_n(p)$, defined directly
as the real measure of its image in `Set (Fin n)` under Mathlib's `setBer(Set.univ, p)`. -/
noncomputable def bernoulliCubeProb (n : ℕ) (p : unitInterval)
    (X : Finset (Finset (Fin n))) : ℝ :=
  (setBer((Set.univ : Set (Fin n)), p)).real ((↑) '' (X : Set (Finset (Fin n))))

/-- Definitional unfolding of `bernoulliCubeProb`. -/
theorem bernoulliCubeProb_def (n : ℕ) (p : unitInterval) (X : Finset (Finset (Fin n))) :
    bernoulliCubeProb n p X =
      (setBer((Set.univ : Set (Fin n)), p)).real ((↑) '' (X : Set (Finset (Fin n)))) := by
  rfl

/-- Half-density parameter `1 / 2` in `unitInterval`. -/
noncomputable def halfUnitInterval : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion of `halfUnitInterval` to `ℝ` is `1 / 2`. -/
@[simp]
theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by
  rfl

/-- The empty set system in $Q_n(p)$ has probability `0`. -/
@[simp]
theorem bernoulliCubeProb_empty (n : ℕ) (p : unitInterval) :
    bernoulliCubeProb n p ∅ = 0 := by
  simp [bernoulliCubeProb]

/-- Every set system in $Q_n(p)$ has nonnegative probability. -/
theorem bernoulliCubeProb_nonneg (n : ℕ) (p : unitInterval) (X : Finset (Finset (Fin n))) :
    0 ≤ bernoulliCubeProb n p X :=
  measureReal_nonneg

private theorem coe_image_eq_univ_finset (n : ℕ) :
    ((↑) '' ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :
      Set (Set (Fin n))) = Set.univ := by
  ext S
  refine ⟨fun _ ↦ Set.mem_univ S, fun _ ↦ ⟨S.toFinite.toFinset, Finset.mem_univ _, ?_⟩⟩
  exact S.toFinite.coe_toFinset

/-- The full power set `Finset.univ` in $Q_n(p)$ has probability `1`. -/
@[simp]
theorem bernoulliCubeProb_univ (n : ℕ) (p : unitInterval) :
    bernoulliCubeProb n p Finset.univ = 1 := by
  rw [bernoulliCubeProb_def, coe_image_eq_univ_finset, probReal_univ]

/-- Singleton probability formula in $Q_n(p)$: a subset `A` of cardinality `#A` has measure
`p ^ #A * (1 - p) ^ (n - #A)`. -/
@[simp]
theorem bernoulliCubeProb_singleton (n : ℕ) (p : unitInterval) (A : Finset (Fin n)) :
    bernoulliCubeProb n p {A} = (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (n - #A) := by
  rw [bernoulliCubeProb_def, Finset.coe_singleton, Set.image_singleton]
  have hcyl : ({(A : Set (Fin n))} : Set (Set (Fin n))) =
      {S : Set (Fin n) |
        (A : Set (Fin n)) ⊆ S ∧ Disjoint ((Aᶜ : Finset (Fin n)) : Set (Fin n)) S} := by
    ext S
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.coe_compl,
      Set.disjoint_compl_left_iff_subset]
    exact ⟨fun h ↦ ⟨h.symm.subset, h.subset⟩, fun ⟨h1, h2⟩ ↦ Set.Subset.antisymm h2 h1⟩
  rw [hcyl, setBernoulli_real_subset_inter_disjoint_finset p (Set.subset_univ _)
    (Set.subset_univ _) disjoint_compl_right, Finset.card_compl, Fintype.card_fin]

/-- Finite-sum expansion of `bernoulliCubeProb` over the elements of `X`. -/
theorem bernoulliCubeProb_eq_sum (n : ℕ) (p : unitInterval) (X : Finset (Finset (Fin n))) :
    bernoulliCubeProb n p X =
      ∑ A ∈ X, (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (n - #A) := by
  have himg : ((↑) '' (X : Set (Finset (Fin n))) : Set (Set (Fin n))) =
      ⋃ A ∈ X, ({(A : Set (Fin n))} : Set (Set (Fin n))) := by
    ext S
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨A, hA, hAS⟩ ↦ ⟨A, hA, hAS.symm⟩, fun ⟨A, hA, hSA⟩ ↦ ⟨A, hA, hSA.symm⟩⟩
  rw [bernoulliCubeProb_def, himg, measureReal_biUnion_finset
    (fun A _ B _ hne ↦ Set.disjoint_singleton.mpr (Finset.coe_inj.not.mpr hne))
    (fun A _ ↦ measurableSet_of_fin_set _)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hsing := bernoulliCubeProb_singleton n p A
  rwa [bernoulliCubeProb_def, Finset.coe_singleton, Set.image_singleton] at hsing

/-- Disjoint additivity of `bernoulliCubeProb` on $Q_n(p)$. -/
theorem bernoulliCubeProb_union_of_disjoint {n : ℕ} {p : unitInterval}
    {X Y : Finset (Finset (Fin n))} (hXY : Disjoint X Y) :
    bernoulliCubeProb n p (X ∪ Y) = bernoulliCubeProb n p X + bernoulliCubeProb n p Y := by
  rw [bernoulliCubeProb_eq_sum, bernoulliCubeProb_eq_sum, bernoulliCubeProb_eq_sum,
    Finset.sum_union hXY]

/-- Monotonicity of `bernoulliCubeProb` with respect to family inclusion. -/
theorem bernoulliCubeProb_mono {n : ℕ} {p : unitInterval}
    {X Y : Finset (Finset (Fin n))} (hXY : X ⊆ Y) :
    bernoulliCubeProb n p X ≤ bernoulliCubeProb n p Y := by
  rw [bernoulliCubeProb_def, bernoulliCubeProb_def]
  exact measureReal_mono (Set.image_mono (Finset.coe_subset.mpr hXY)) (measure_ne_top _ _)

/-- Complement rule `bernoulliCubeProb n p Xᶜ = 1 - bernoulliCubeProb n p X`. -/
@[simp]
theorem bernoulliCubeProb_compl (n : ℕ) (p : unitInterval) (X : Finset (Finset (Fin n))) :
    bernoulliCubeProb n p Xᶜ = 1 - bernoulliCubeProb n p X := by
  have hdisj : Disjoint X Xᶜ := disjoint_compl_right
  have hunion : X ∪ Xᶜ = Finset.univ := Finset.union_compl X
  have hsum := bernoulliCubeProb_union_of_disjoint (p := p) hdisj
  rw [hunion, bernoulliCubeProb_univ] at hsum
  linarith

/-- At `p = 1 / 2`, `bernoulliCubeProb` coincides with uniform normalized cardinality
`#X / 2 ^ n`. -/
theorem bernoulliCubeProb_half (n : ℕ) (X : Finset (Finset (Fin n))) :
    bernoulliCubeProb n halfUnitInterval X = (#X : ℝ) / 2 ^ n := by
  rw [bernoulliCubeProb_eq_sum]
  have hterm : ∀ A ∈ X,
      (halfUnitInterval : ℝ) ^ #A * (1 - (halfUnitInterval : ℝ)) ^ (n - #A) = (1 / 2 : ℝ) ^ n := by
    intro A _
    have hle : #A ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ A
    rw [coe_halfUnitInterval]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, ← pow_add, Nat.add_sub_of_le hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, one_div_pow]
  ring

private theorem isUpperSet_coe_image_finset {n : ℕ} {X : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n)))) :
    IsUpperSet (((↑) '' (X : Set (Finset (Fin n))) : Set (Set (Fin n)))) := by
  rintro S T hST ⟨A, hAX, rfl⟩
  refine ⟨T.toFinite.toFinset, ?_, T.toFinite.coe_toFinset⟩
  have hAT : A ≤ T.toFinite.toFinset := by
    intro x hx
    exact T.toFinite.mem_toFinset.mpr (hST hx)
  exact hX hAT hAX

/-- **FKG inequality on the weighted hypercube $Q_n(p)$**: for upward-closed set systems `X` and
`Y`, the measure of `X ∩ Y` is at least the product of the measures of `X` and `Y`. -/
theorem bernoulliCubeProb_mul_le_inter_of_isUpperSet {n : ℕ} (p : unitInterval)
    {X Y : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n)))) :
    bernoulliCubeProb n p X * bernoulliCubeProb n p Y ≤ bernoulliCubeProb n p (X ∩ Y) := by
  rw [bernoulliCubeProb_def, bernoulliCubeProb_def, bernoulliCubeProb_def, Finset.coe_inter,
    Set.image_inter Finset.coe_injective]
  exact setBernoulli_real_mul_le_inter_of_isUpperSet (Set.univ : Set (Fin n)) p
    (isUpperSet_coe_image_finset hX) (isUpperSet_coe_image_finset hY)
    (measurableSet_of_fin_set _) (measurableSet_of_fin_set _)

/-- Exact `bernoulliCubeProb` decomposition for `exactlyOne X Y Z` into the sum of the probabilities
of its three disjoint solitary-membership components. -/
theorem bernoulliCubeProb_exactlyOne {n : ℕ} (p : unitInterval)
    (X Y Z : Finset (Finset (Fin n))) :
    bernoulliCubeProb n p (exactlyOne X Y Z) =
      bernoulliCubeProb n p (X ∩ Yᶜ ∩ Zᶜ) +
        bernoulliCubeProb n p (Xᶜ ∩ Y ∩ Zᶜ) +
        bernoulliCubeProb n p (Xᶜ ∩ Yᶜ ∩ Z) := by
  have hd : Disjoint ((X ∩ Yᶜ ∩ Zᶜ) ∪ (Xᶜ ∩ Y ∩ Zᶜ)) (Xᶜ ∩ Yᶜ ∩ Z) :=
    Finset.disjoint_union_left.2
      ⟨disjoint_exactlyOne_fst_thd X Y Z, disjoint_exactlyOne_snd_thd X Y Z⟩
  rw [exactlyOne_def, bernoulliCubeProb_union_of_disjoint hd,
    bernoulliCubeProb_union_of_disjoint (disjoint_exactlyOne_fst_snd X Y Z)]

/-! ### 2. General dyadic block-projection map $Q_{m v} \to Q_m(|I| / 2^v)$ -/

/-- Coordinate slice of `A ⊆ Fin (m * v)` on the `i`-th block of length `v`, corresponding to the
canonical bijection `finProdFinEquiv : Fin m × Fin v ≃ Fin (m * v)`. -/
def blockSlice {m v : ℕ} (A : Finset (Fin (m * v))) (i : Fin m) : Finset (Fin v) :=
  Finset.univ.filter fun j ↦ finProdFinEquiv (i, j) ∈ A

/-- Definitional unfolding of `blockSlice`. -/
theorem blockSlice_def {m v : ℕ} (A : Finset (Fin (m * v))) (i : Fin m) :
    blockSlice A i = Finset.univ.filter fun j ↦ finProdFinEquiv (i, j) ∈ A := by
  rfl

/-- Membership characterization for `blockSlice`. -/
@[simp, grind =]
theorem mem_blockSlice {m v : ℕ} {A : Finset (Fin (m * v))} {i : Fin m} {j : Fin v} :
    j ∈ blockSlice A i ↔ finProdFinEquiv (i, j) ∈ A := by
  simp [blockSlice]

/-- Monotonicity of `blockSlice` in the subset `A`. -/
theorem blockSlice_mono {m v : ℕ} {A B : Finset (Fin (m * v))} (hAB : A ⊆ B) (i : Fin m) :
    blockSlice A i ⊆ blockSlice B i := fun _ hj ↦
  mem_blockSlice.2 (hAB (mem_blockSlice.1 hj))

private def blockReassemble {m v : ℕ} (g : Fin m → Finset (Fin v)) : Finset (Fin (m * v)) :=
  Finset.univ.filter fun k ↦ (finProdFinEquiv.symm k).2 ∈ g (finProdFinEquiv.symm k).1

private theorem blockSlice_blockReassemble {m v : ℕ} (g : Fin m → Finset (Fin v)) (i : Fin m) :
    blockSlice (blockReassemble g) i = g i := by
  ext j
  simp only [mem_blockSlice, blockReassemble, Finset.mem_filter, Finset.mem_univ, true_and,
    finProdFinEquiv.symm_apply_apply]

private theorem blockReassemble_blockSlice {m v : ℕ} (A : Finset (Fin (m * v))) :
    blockReassemble (blockSlice A) = A := by
  ext k
  simp only [blockReassemble, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSlice,
    Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Canonical bijection $Q_{m v} \simeq (Q_v)^m$ decomposing subsets of `Fin (m * v)` into `m`
blocks of length `v`. -/
def blockSplitEquiv (m v : ℕ) : Finset (Fin (m * v)) ≃ (Fin m → Finset (Fin v)) where
  toFun := blockSlice
  invFun := blockReassemble
  left_inv := blockReassemble_blockSlice
  right_inv g := funext (blockSlice_blockReassemble g)

/-- Forward evaluation of `blockSplitEquiv`. -/
@[simp]
theorem blockSplitEquiv_apply (m v : ℕ) (A : Finset (Fin (m * v))) (i : Fin m) :
    blockSplitEquiv m v A i = blockSlice A i := by
  rfl

/-- Dyadic block-projection map $f : Q_{m v} \to Q_m$ induced by a gadget family
`I ⊆ Q_v`, sending `A` to the set of block indices `i` whose slice `blockSlice A i` lies in `I`. -/
def dyadicBlockMap {m v : ℕ} (I : Finset (Finset (Fin v)))
    (A : Finset (Fin (m * v))) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ blockSlice A i ∈ I

/-- Definitional unfolding of `dyadicBlockMap`. -/
theorem dyadicBlockMap_def {m v : ℕ} (I : Finset (Finset (Fin v)))
    (A : Finset (Fin (m * v))) :
    dyadicBlockMap I A = Finset.univ.filter fun i ↦ blockSlice A i ∈ I := by
  rfl

/-- Membership characterization for `dyadicBlockMap`. -/
@[simp, grind =]
theorem mem_dyadicBlockMap {m v : ℕ} {I : Finset (Finset (Fin v))}
    {A : Finset (Fin (m * v))} {i : Fin m} :
    i ∈ dyadicBlockMap I A ↔ blockSlice A i ∈ I := by
  simp [dyadicBlockMap]

/-- If the gadget family `I` is upward closed in $Q_v$, then `dyadicBlockMap I` is monotone with
respect to subset inclusion. -/
theorem dyadicBlockMap_mono {m v : ℕ} {I : Finset (Finset (Fin v))}
    (hI : IsUpperSet (I : Set (Finset (Fin v)))) :
    Monotone (dyadicBlockMap (m := m) I) := by
  intro A B hAB i hi
  rw [mem_dyadicBlockMap] at hi ⊢
  exact hI (blockSlice_mono hAB i) hi

/-- Pullback family $f^{-1}(X) \subseteq Q_{m v}$ of a set system `X ⊆ Q_m` along
`dyadicBlockMap I`. -/
def dyadicPullback {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X : Finset (Finset (Fin m))) : Finset (Finset (Fin (m * v))) :=
  Finset.univ.filter fun A ↦ dyadicBlockMap I A ∈ X

/-- Definitional unfolding of `dyadicPullback`. -/
theorem dyadicPullback_def {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X : Finset (Finset (Fin m))) :
    dyadicPullback I X = Finset.univ.filter fun A ↦ dyadicBlockMap I A ∈ X := by
  rfl

/-- Membership characterization for `dyadicPullback`. -/
@[simp, grind =]
theorem mem_dyadicPullback {m v : ℕ} {I : Finset (Finset (Fin v))}
    {X : Finset (Finset (Fin m))} {A : Finset (Fin (m * v))} :
    A ∈ dyadicPullback I X ↔ dyadicBlockMap I A ∈ X := by
  simp [dyadicPullback]

/-- Monotonicity of `dyadicPullback` in the target set system `X`. -/
theorem dyadicPullback_mono {m v : ℕ} (I : Finset (Finset (Fin v)))
    {X Y : Finset (Finset (Fin m))} (hXY : X ⊆ Y) :
    dyadicPullback I X ⊆ dyadicPullback I Y := fun _ hA ↦
  mem_dyadicPullback.2 (hXY (mem_dyadicPullback.1 hA))

/-- `dyadicPullback` preserves intersections. -/
@[simp]
theorem dyadicPullback_inter {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X Y : Finset (Finset (Fin m))) :
    dyadicPullback I (X ∩ Y) = dyadicPullback I X ∩ dyadicPullback I Y := by
  ext A; simp

/-- `dyadicPullback` preserves unions. -/
@[simp]
theorem dyadicPullback_union {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X Y : Finset (Finset (Fin m))) :
    dyadicPullback I (X ∪ Y) = dyadicPullback I X ∪ dyadicPullback I Y := by
  ext A; simp

/-- `dyadicPullback` commutes with complements. -/
@[simp]
theorem dyadicPullback_compl {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X : Finset (Finset (Fin m))) :
    dyadicPullback I Xᶜ = (dyadicPullback I X)ᶜ := by
  ext A; simp

/-- `dyadicPullback` commutes with `exactlyOne`. -/
@[simp]
theorem dyadicPullback_exactlyOne {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X Y Z : Finset (Finset (Fin m))) :
    dyadicPullback I (exactlyOne X Y Z) =
      exactlyOne (dyadicPullback I X) (dyadicPullback I Y) (dyadicPullback I Z) := by
  ext A
  simp only [mem_dyadicPullback, mem_exactlyOne]

/-- If both `I ⊆ Q_v` and `X ⊆ Q_m` are upward closed, then the pullback `dyadicPullback I X` is
upward closed in $Q_{m v}$. -/
theorem isUpperSet_dyadicPullback {m v : ℕ} {I : Finset (Finset (Fin v))}
    {X : Finset (Finset (Fin m))}
    (hI : IsUpperSet (I : Set (Finset (Fin v))))
    (hX : IsUpperSet (X : Set (Finset (Fin m)))) :
    IsUpperSet ((dyadicPullback I X : Finset (Finset (Fin (m * v)))) :
      Set (Finset (Fin (m * v)))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_dyadicPullback] at hA ⊢
  exact hX (dyadicBlockMap_mono hI hAB) hA

/-- Dyadic probability parameter `#I / 2 ^ v ∈ [0, 1]` associated with a gadget family
`I ⊆ Q_v`. -/
noncomputable def dyadicProb {v : ℕ} (I : Finset (Finset (Fin v))) : unitInterval :=
  ⟨(#I : ℝ) / 2 ^ v, by positivity, by
    have hle_nat : #I ≤ 2 ^ v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ I
    have hle : (#I : ℝ) ≤ 2 ^ v := by exact_mod_cast hle_nat
    have hpos : (0 : ℝ) < 2 ^ v := by positivity
    exact (div_le_one hpos).2 hle⟩

/-- Coercion of `dyadicProb I` to `ℝ` is `#I / 2 ^ v`. -/
@[simp]
theorem coe_dyadicProb {v : ℕ} (I : Finset (Finset (Fin v))) :
    (dyadicProb I : ℝ) = (#I : ℝ) / 2 ^ v := by
  rfl

/-- Exact fiber cardinality of `dyadicPullback I {B}`: there are `#I ^ #B * (2 ^ v - #I) ^ (m - #B)`
subsets of `Fin (m * v)` mapping to `B`. -/
theorem card_dyadicPullback_singleton {m v : ℕ} (I : Finset (Finset (Fin v)))
    (B : Finset (Fin m)) :
    #(dyadicPullback I {B}) = #I ^ #B * (2 ^ v - #I) ^ (m - #B) := by
  let choices : Fin m → Finset (Finset (Fin v)) := fun i ↦ if i ∈ B then I else Iᶜ
  have hbij : #(dyadicPullback I {B}) = #(Fintype.piFinset choices) := by
    refine Finset.card_bij (fun A _ ↦ blockSplitEquiv m v A) ?_ ?_ ?_
    · intro A hA
      simp only [mem_dyadicPullback, Finset.mem_singleton] at hA
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ B
      · have hmem : i ∈ dyadicBlockMap I A := hA ▸ hi
        simpa [choices, hi] using mem_dyadicBlockMap.1 hmem
      · have hnot : i ∉ dyadicBlockMap I A := hA ▸ hi
        simpa [choices, hi] using mem_dyadicBlockMap.not.1 hnot
    · intro A₁ _ A₂ _ hEq
      exact (blockSplitEquiv m v).injective hEq
    · intro g hg
      rw [Fintype.mem_piFinset] at hg
      refine ⟨(blockSplitEquiv m v).symm g, ?_, (blockSplitEquiv m v).apply_symm_apply g⟩
      simp only [mem_dyadicPullback, Finset.mem_singleton]
      ext i
      rw [mem_dyadicBlockMap]
      have hgi : blockSlice ((blockSplitEquiv m v).symm g) i = g i :=
        congrFun ((blockSplitEquiv m v).apply_symm_apply g) i
      rw [hgi]
      specialize hg i
      by_cases hi : i ∈ B <;> simp_all [choices]
  rw [hbij, Fintype.card_piFinset]
  have hcard : ∀ i : Fin m, #(choices i) = if i ∈ B then #I else 2 ^ v - #I := by
    intro i
    by_cases hi : i ∈ B
    · simp [choices, hi]
    · simp [choices, hi, Finset.card_compl, Fintype.card_fin]
  simp_rw [hcard, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have hnot_eq : (Finset.univ.filter fun x : Fin m ↦ x ∉ B) = Bᶜ := by
    ext x; simp
  rw [hnot_eq, Finset.card_compl, Fintype.card_fin]

/-- Exact cardinality scaling of `dyadicPullback`: the uniform density of `dyadicPullback I X` in
$Q_{m v}$ equals the weighted Bernoulli measure of `X` in $Q_m(|I| / 2^v)$. -/
theorem card_dyadicPullback_div_two_pow {m v : ℕ} (I : Finset (Finset (Fin v)))
    (X : Finset (Finset (Fin m))) :
    (#(dyadicPullback I X) : ℝ) / 2 ^ (m * v) = bernoulliCubeProb m (dyadicProb I) X := by
  have hpart : dyadicPullback I X = X.biUnion (fun B ↦ dyadicPullback I {B}) := by
    ext A; simp
  have hdisj : (X : Set (Finset (Fin m))).PairwiseDisjoint (fun B ↦ dyadicPullback I {B}) := by
    intro B₁ _ B₂ _ hne
    change Disjoint (dyadicPullback I {B₁}) (dyadicPullback I {B₂})
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [mem_dyadicPullback, Finset.mem_singleton] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div, bernoulliCubeProb_eq_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [card_dyadicPullback_singleton, coe_dyadicProb]
  have hle_I : #I ≤ 2 ^ v := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hle_B : #B ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ B
  have hsub : ((2 ^ v - #I : ℕ) : ℝ) = (2 : ℝ) ^ v - (#I : ℝ) := by
    rw [Nat.cast_sub hle_I, Nat.cast_pow, Nat.cast_ofNat]
  have h1sub : 1 - (#I : ℝ) / 2 ^ v = ((2 : ℝ) ^ v - (#I : ℝ)) / 2 ^ v := by
    have h2v : (2 : ℝ) ^ v ≠ 0 := by positivity
    field_simp [h2v]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub, h1sub, div_pow, div_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hle_B, ← pow_mul, Nat.mul_comm v m]

/-- Set-level dyadic block-projection map `Set (Fin (m * v)) → Set (Fin m)` lifting
`dyadicBlockMap I` to `Set` carriers for `setBernoulli`. -/
noncomputable def setDyadicBlockMap {m v : ℕ} (I : Finset (Finset (Fin v)))
    (S : Set (Fin (m * v))) : Set (Fin m) :=
  (dyadicBlockMap I S.toFinite.toFinset : Set (Fin m))

/-- Definitional unfolding of `setDyadicBlockMap`. -/
theorem setDyadicBlockMap_def {m v : ℕ} (I : Finset (Finset (Fin v)))
    (S : Set (Fin (m * v))) :
    setDyadicBlockMap I S = (dyadicBlockMap I S.toFinite.toFinset : Set (Fin m)) := by
  rfl

/-- Evaluating `setDyadicBlockMap` on the coercion of `A : Finset (Fin (m * v))` agrees with
`dyadicBlockMap`. -/
@[simp]
theorem setDyadicBlockMap_coe {m v : ℕ} (I : Finset (Finset (Fin v)))
    (A : Finset (Fin (m * v))) :
    setDyadicBlockMap I (A : Set (Fin (m * v))) = (dyadicBlockMap I A : Set (Fin m)) := by
  rw [setDyadicBlockMap_def]
  congr 2
  ext x
  simp

/-- `setDyadicBlockMap I` is measure-preserving from the uniform Bernoulli measure
`setBer(Set.univ, 1/2)` on `Set (Fin (m * v))` to `setBer(Set.univ, |I| / 2^v)` on
`Set (Fin m)`. -/
theorem measurePreserving_setDyadicBlockMap {m v : ℕ} (I : Finset (Finset (Fin v))) :
    MeasurePreserving (setDyadicBlockMap (m := m) I)
      (setBer((Set.univ : Set (Fin (m * v))), halfUnitInterval))
      (setBer((Set.univ : Set (Fin m)), dyadicProb I)) := by
  classical
  have hm : Measurable (setDyadicBlockMap (m := m) I) :=
    fun E _ ↦ measurableSet_of_fin_set (setDyadicBlockMap I ⁻¹' E)
  refine ⟨hm, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hm hE]
  let X : Finset (Finset (Fin m)) := Finset.univ.filter fun B ↦ (B : Set (Fin m)) ∈ E
  have hE_eq : E = ((↑) '' (X : Set (Finset (Fin m))) : Set (Set (Fin m))) := by
    ext T
    simp only [X, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hT ↦ ⟨T.toFinite.toFinset, by simpa only [T.toFinite.coe_toFinset] using hT,
      T.toFinite.coe_toFinset⟩, fun ⟨B, hB, hBT⟩ ↦ hBT ▸ hB⟩
  have hpre_eq : setDyadicBlockMap I ⁻¹' E =
      ((↑) '' ((dyadicPullback I X : Finset (Finset (Fin (m * v)))) :
        Set (Finset (Fin (m * v)))) : Set (Set (Fin (m * v)))) := by
    ext S
    simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, mem_dyadicPullback, X,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hS ↦ ⟨S.toFinite.toFinset, hS, S.toFinite.coe_toFinset⟩, ?_⟩
    rintro ⟨A, hA, rfl⟩
    simpa [setDyadicBlockMap_coe] using hA
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, hpre_eq, hE_eq, ← bernoulliCubeProb_def,
    ← bernoulliCubeProb_def, bernoulliCubeProb_half, card_dyadicPullback_div_two_pow]

/-! ### 3. General $(n, l)$ construction and binomial identity in $Q_n(p)$ -/

/-- Principal upward-closed filter of subsets of `Fin n` containing coordinate `i`. -/
def coordUpper (n : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (i ∈ ·)

/-- Definitional unfolding of `coordUpper`. -/
theorem coordUpper_def (n : ℕ) (i : Fin n) :
    coordUpper n i = Finset.univ.filter (i ∈ ·) := by
  rfl

/-- Membership characterization for `coordUpper`. -/
@[simp, grind =]
theorem mem_coordUpper {n : ℕ} {i : Fin n} {A : Finset (Fin n)} :
    A ∈ coordUpper n i ↔ i ∈ A := by
  simp [coordUpper]

/-- `coordUpper n i` is upward closed in $Q_n$. -/
theorem isUpperSet_coordUpper (n : ℕ) (i : Fin n) :
    IsUpperSet ((coordUpper n i : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_coordUpper] at hA ⊢
  exact hAB hA

/-- In $Q_n(p)$, the principal coordinate filter `coordUpper n i` has measure `p`. -/
@[simp]
theorem bernoulliCubeProb_coordUpper (n : ℕ) (p : unitInterval) (i : Fin n) :
    bernoulliCubeProb n p (coordUpper n i) = (p : ℝ) := by
  rw [bernoulliCubeProb_def]
  have himg : ((↑) '' ((coordUpper n i : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :
      Set (Set (Fin n))) = {S : Set (Fin n) | (({i} : Finset (Fin n)) : Set (Fin n)) ⊆ S} := by
    ext S
    simp only [Set.mem_image, Finset.mem_coe, mem_coordUpper, Set.mem_ofPred_eq,
      Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨fun ⟨A, hiA, hAS⟩ ↦ hAS ▸ hiA,
      fun hiS ↦ ⟨S.toFinite.toFinset, S.toFinite.mem_toFinset.mpr hiS, S.toFinite.coe_toFinset⟩⟩
  rw [himg, setBernoulli_real_subset_finset p (Set.subset_univ _), Finset.card_singleton, pow_one]

/-- First coordinate system `X` in $Q_n$ for `2 ≤ n` (subsets containing element `0`, representing
`1 ∈ [n]`). -/
def qX (n : ℕ) (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  coordUpper n ⟨0, by omega⟩

/-- Second coordinate system `Y` in $Q_n$ for `2 ≤ n` (subsets containing element `1`, representing
`2 ∈ [n]`). -/
def qY (n : ℕ) (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  coordUpper n ⟨1, by omega⟩

/-- Trimmed-threshold set system `Z` in $Q_n$ for `2 ≤ n` and parameter `l`: subsets of size at
least `l + 1`, together with subsets of size `l` avoiding coordinates `0` and `1`. -/
def thresholdTrimmed (n l : ℕ) (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A ↦
    l + 1 ≤ #A ∨ (#A = l ∧ (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A)

/-- Definitional unfolding of `qX`. -/
theorem qX_def (n : ℕ) (hn : 2 ≤ n) : qX n hn = coordUpper n ⟨0, by omega⟩ := by rfl

/-- Definitional unfolding of `qY`. -/
theorem qY_def (n : ℕ) (hn : 2 ≤ n) : qY n hn = coordUpper n ⟨1, by omega⟩ := by rfl

/-- Definitional unfolding of `thresholdTrimmed`. -/
theorem thresholdTrimmed_def (n l : ℕ) (hn : 2 ≤ n) :
    thresholdTrimmed n l hn =
      Finset.univ.filter fun A ↦
        l + 1 ≤ #A ∨ (#A = l ∧ (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A) := by
  rfl

/-- Membership characterization for `qX`. -/
@[simp, grind =]
theorem mem_qX {n : ℕ} {hn : 2 ≤ n} {A : Finset (Fin n)} :
    A ∈ qX n hn ↔ (⟨0, by omega⟩ : Fin n) ∈ A := by
  simp [qX]

/-- Membership characterization for `qY`. -/
@[simp, grind =]
theorem mem_qY {n : ℕ} {hn : 2 ≤ n} {A : Finset (Fin n)} :
    A ∈ qY n hn ↔ (⟨1, by omega⟩ : Fin n) ∈ A := by
  simp [qY]

/-- Membership characterization for `thresholdTrimmed`. -/
@[simp, grind =]
theorem mem_thresholdTrimmed {n l : ℕ} {hn : 2 ≤ n} {A : Finset (Fin n)} :
    A ∈ thresholdTrimmed n l hn ↔
      l + 1 ≤ #A ∨ (#A = l ∧ (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A) := by
  simp [thresholdTrimmed]

/-- `qX n hn` is upward closed in $Q_n$. -/
theorem isUpperSet_qX (n : ℕ) (hn : 2 ≤ n) :
    IsUpperSet ((qX n hn : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
  isUpperSet_coordUpper n ⟨0, by omega⟩

/-- `qY n hn` is upward closed in $Q_n$. -/
theorem isUpperSet_qY (n : ℕ) (hn : 2 ≤ n) :
    IsUpperSet ((qY n hn : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
  isUpperSet_coordUpper n ⟨1, by omega⟩

/-- `thresholdTrimmed n l hn` is upward closed in $Q_n$. -/
theorem isUpperSet_thresholdTrimmed (n l : ℕ) (hn : 2 ≤ n) :
    IsUpperSet ((thresholdTrimmed n l hn : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_thresholdTrimmed] at hA ⊢
  rcases hA with hcard | ⟨hcard, h0, h1⟩
  · exact Or.inl (hcard.trans (Finset.card_le_card hAB))
  · by_cases hEq : A = B
    · exact hEq ▸ Or.inr ⟨hcard, h0, h1⟩
    · have hlt : #A < #B := Finset.card_lt_card (ssubset_of_subset_of_ne hAB hEq)
      exact Or.inl (by omega)

private def tailCoords (n : ℕ) (hn : 2 ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ |>.erase ⟨1, by omega⟩

private theorem card_tailCoords (n : ℕ) (hn : 2 ≤ n) : #(tailCoords n hn) = n - 2 := by
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [tailCoords, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

private theorem mem_tailCoords {n : ℕ} {hn : 2 ≤ n} {x : Fin n} :
    x ∈ tailCoords n hn ↔ x ≠ ⟨0, by omega⟩ ∧ x ≠ ⟨1, by omega⟩ := by
  simp only [tailCoords, Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

/-- Number of subsets of `Fin n` of size `k` avoiding both `0` and `1` is `(n - 2).choose k`. -/
private theorem card_avoiding_zero_one (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    #(Finset.univ.filter fun A : Finset (Fin n) ↦
        (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A ∧ #A = k) =
      (n - 2).choose k := by
  have heq : (Finset.univ.filter fun A : Finset (Fin n) ↦
      (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A ∧ #A = k) =
      (tailCoords n hn).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_iff, mem_tailCoords]
    refine ⟨fun ⟨h0, h1, hk⟩ ↦
        ⟨fun x hx ↦ ⟨fun hx0 ↦ h0 (hx0 ▸ hx), fun hx1 ↦ h1 (hx1 ▸ hx)⟩, hk⟩,
      fun ⟨hsub, hk⟩ ↦ ⟨fun h0 ↦ (hsub h0).1 rfl, fun h1 ↦ (hsub h1).2 rfl, hk⟩⟩
  rw [heq, Finset.card_powersetCard, card_tailCoords]

/-- Number of subsets of `Fin n` of size `k ≥ 1` containing `i` and avoiding `j ≠ i` is
`(n - 2).choose (k - 1)`. -/
private theorem card_containing_one_avoiding_other {n : ℕ} (hn : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) {k : ℕ} (hk1 : 1 ≤ k) :
    #(Finset.univ.filter fun A : Finset (Fin n) ↦ i ∈ A ∧ j ∉ A ∧ #A = k) =
      (n - 2).choose (k - 1) := by
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hcard_rest : #rest = n - 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : #(Finset.univ.filter fun A : Finset (Fin n) ↦ i ∈ A ∧ j ∉ A ∧ #A = k) =
      #(rest.powersetCard (k - 1)) := by
    refine Finset.card_bij (fun A _ ↦ A.erase i) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hxj : x ≠ j := fun hEq ↦ hA.2.1 (hEq ▸ hxA)
        exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hA.1, hA.2.2]
    · intro A₁ hA₁ A₂ hA₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.1, ← Finset.insert_erase hA₂.1, hEq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hiB : i ∉ B := fun hi ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 hi)).2).1 rfl
      have hjB : j ∉ B := fun hj ↦ (Finset.mem_erase.mp (hB.1 hj)).1 rfl
      refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self]
      refine ⟨?_, ?_⟩
      · intro hj_in
        rcases Finset.mem_insert.mp hj_in with hji | hjB'
        · exact hij hji.symm
        · exact hjB hjB'
      · rw [Finset.card_insert_of_notMem hiB, hB.2]
        omega
  rw [hbij, Finset.card_powersetCard, hcard_rest]

/-- Exact slice count for `qX ∩ qYᶜ ∩ (thresholdTrimmed n l hn)ᶜ`: there are
`(n - 2).choose (k - 1)` sets of size `k` for `1 ≤ k ≤ l` (and `0` outside that range). -/
theorem card_qX_only_slice (n l : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    #((qX n hn ∩ (qY n hn)ᶜ ∩ (thresholdTrimmed n l hn)ᶜ).filter fun A ↦ #A = k) =
      if 1 ≤ k ∧ k ≤ l then (n - 2).choose (k - 1) else 0 := by
  split_ifs with hk
  · have heq : ((qX n hn ∩ (qY n hn)ᶜ ∩ (thresholdTrimmed n l hn)ᶜ).filter fun A ↦ #A = k) =
        Finset.univ.filter fun A : Finset (Fin n) ↦
          (⟨0, by omega⟩ : Fin n) ∈ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A ∧ #A = k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY,
        mem_thresholdTrimmed, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨h0, h1⟩, _⟩, hcard⟩ ↦ ⟨h0, h1, hcard⟩,
        fun ⟨h0, h1, hcard⟩ ↦ ⟨⟨⟨h0, h1⟩, ?_⟩, hcard⟩⟩
      rintro (hge | ⟨_, h0', _⟩)
      · omega
      · exact h0' h0
    rw [heq]
    exact card_containing_one_avoiding_other hn (by simp [Fin.ext_iff]) hk.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA rfl
    simp only [Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY, mem_thresholdTrimmed] at hA
    have hpos : 1 ≤ #A := Finset.card_pos.mpr ⟨⟨0, by omega⟩, hA.1.1⟩
    have hle : #A ≤ l := by
      by_contra hgt
      exact hA.2 (Or.inl (by omega))
    exact hk ⟨hpos, hle⟩

/-- Exact slice count for `qXᶜ ∩ qY ∩ (thresholdTrimmed n l hn)ᶜ`: by coordinate symmetry, there are
`(n - 2).choose (k - 1)` sets of size `k` for `1 ≤ k ≤ l` (and `0` outside that range). -/
theorem card_qY_only_slice (n l : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    #(((qX n hn)ᶜ ∩ qY n hn ∩ (thresholdTrimmed n l hn)ᶜ).filter fun A ↦ #A = k) =
      if 1 ≤ k ∧ k ≤ l then (n - 2).choose (k - 1) else 0 := by
  split_ifs with hk
  · have heq : (((qX n hn)ᶜ ∩ qY n hn ∩ (thresholdTrimmed n l hn)ᶜ).filter fun A ↦ #A = k) =
        Finset.univ.filter fun A : Finset (Fin n) ↦
          (⟨1, by omega⟩ : Fin n) ∈ A ∧ (⟨0, by omega⟩ : Fin n) ∉ A ∧ #A = k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY,
        mem_thresholdTrimmed, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨h0, h1⟩, _⟩, hcard⟩ ↦ ⟨h1, h0, hcard⟩,
        fun ⟨h1, h0, hcard⟩ ↦ ⟨⟨⟨h0, h1⟩, ?_⟩, hcard⟩⟩
      rintro (hge | ⟨_, _, h1'⟩)
      · omega
      · exact h1' h1
    rw [heq]
    exact card_containing_one_avoiding_other hn (by simp [Fin.ext_iff]) hk.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA rfl
    simp only [Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY, mem_thresholdTrimmed] at hA
    have hpos : 1 ≤ #A := Finset.card_pos.mpr ⟨⟨1, by omega⟩, hA.1.2⟩
    have hle : #A ≤ l := by
      by_contra hgt
      exact hA.2 (Or.inl (by omega))
    exact hk ⟨hpos, hle⟩

/-- Exact slice count for `qXᶜ ∩ qYᶜ ∩ thresholdTrimmed n l hn`: there are `(n - 2).choose k` sets
of size `k` for `l ≤ k ≤ n - 2` (and `0` outside that range). -/
theorem card_thresholdTrimmed_only_slice (n l : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    #(((qX n hn)ᶜ ∩ (qY n hn)ᶜ ∩ thresholdTrimmed n l hn).filter fun A ↦ #A = k) =
      if l ≤ k ∧ k ≤ n - 2 then (n - 2).choose k else 0 := by
  split_ifs with hk
  · have heq : (((qX n hn)ᶜ ∩ (qY n hn)ᶜ ∩ thresholdTrimmed n l hn).filter fun A ↦ #A = k) =
        Finset.univ.filter fun A : Finset (Fin n) ↦
          (⟨0, by omega⟩ : Fin n) ∉ A ∧ (⟨1, by omega⟩ : Fin n) ∉ A ∧ #A = k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY,
        mem_thresholdTrimmed, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨h0, h1⟩, _⟩, hcard⟩ ↦ ⟨h0, h1, hcard⟩,
        fun ⟨h0, h1, hcard⟩ ↦ ⟨⟨⟨h0, h1⟩, ?_⟩, hcard⟩⟩
      by_cases hkl : k = l
      · exact Or.inr ⟨hcard.trans hkl, h0, h1⟩
      · exact Or.inl (by omega)
    rw [heq]
    exact card_avoiding_zero_one n hn k
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA rfl
    simp only [Finset.mem_inter, Finset.mem_compl, mem_qX, mem_qY, mem_thresholdTrimmed] at hA
    have hsub : A ⊆ tailCoords n hn := fun x hx ↦
      mem_tailCoords.mpr ⟨fun hx0 ↦ hA.1.1 (hx0 ▸ hx), fun hx1 ↦ hA.1.2 (hx1 ▸ hx)⟩
    have hle : #A ≤ n - 2 := by
      simpa only [card_tailCoords n hn] using Finset.card_le_card hsub
    have hge : l ≤ #A := by
      rcases hA.2 with h1 | ⟨h2, _, _⟩ <;> omega
    exact hk ⟨hge, hle⟩

private theorem bernoulliCubeProb_eq_sum_slice (n : ℕ) (p : unitInterval)
    (X : Finset (Finset (Fin n))) :
    bernoulliCubeProb n p X =
      ∑ k ∈ Finset.range (n + 1),
        (#(X.filter fun A ↦ #A = k) : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [bernoulliCubeProb_eq_sum]
  have hmaps : (X : Set (Finset (Fin n))).MapsTo Finset.card (Finset.range (n + 1)) := by
    intro A _
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : #A ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ A ∈ X.filter (fun A ↦ #A = k),
      (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (n - #A) = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
    intro A hA
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Closed-form polynomial $q(p)$ for the `bernoulliCubeProb` measure of `exactlyOne` on the
general $(n, l)$ construction in $Q_n(p)$. -/
def qFormula (n l : ℕ) (p : ℝ) : ℝ :=
  2 * (∑ k ∈ Finset.Icc 1 l, ((n - 2).choose (k - 1) : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
    ∑ k ∈ Finset.Icc l (n - 2), ((n - 2).choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Definitional unfolding of `qFormula`. -/
theorem qFormula_def (n l : ℕ) (p : ℝ) :
    qFormula n l p =
      2 * (∑ k ∈ Finset.Icc 1 l, ((n - 2).choose (k - 1) : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
        ∑ k ∈ Finset.Icc l (n - 2), ((n - 2).choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  rfl

private theorem sum_slice_eq_sum_Icc {n a b : ℕ} (p : unitInterval)
    {W : Finset (Finset (Fin n))} {c : ℕ → ℕ} (hb : b ≤ n)
    (hcard : ∀ k, #(W.filter fun A ↦ #A = k) = if a ≤ k ∧ k ≤ b then c k else 0) :
    bernoulliCubeProb n p W =
      ∑ k ∈ Finset.Icc a b, (c k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [bernoulliCubeProb_eq_sum_slice]
  simp_rw [hcard]
  have hsub : Finset.Icc a b ⊆ Finset.range (n + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [hk.1, hk.2]
  · intro k _ hk_not
    rw [Finset.mem_Icc] at hk_not
    simp [hk_not]

/-- Exact `bernoulliCubeProb` formula for `exactlyOne (qX n hn) (qY n hn) (thresholdTrimmed n l hn)`
whenever `2 ≤ n` and `l ≤ n - 1`. -/
theorem bernoulliCubeProb_exactlyOne_eq_qFormula {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ n - 1)
    (p : unitInterval) :
    bernoulliCubeProb n p (exactlyOne (qX n hn) (qY n hn) (thresholdTrimmed n l hn)) =
      qFormula n l (p : ℝ) := by
  rw [bernoulliCubeProb_exactlyOne, qFormula_def,
    sum_slice_eq_sum_Icc p (by omega) (card_qX_only_slice n l hn),
    sum_slice_eq_sum_Icc p (by omega) (card_qY_only_slice n l hn),
    sum_slice_eq_sum_Icc p (by omega) (card_thresholdTrimmed_only_slice n l hn)]
  ring

/-- Split binomial expansion of `(p + (1 - p)) ^ (n - 2) = 1` separating indices below `l` (shifted
by `1`) and indices from `l` to `n - 2`. -/
theorem binomial_split_sum_eq_one {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ n - 1) (p : ℝ) :
    (∑ k ∈ Finset.Icc 1 l, ((n - 2).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k - 1)) +
      (∑ k ∈ Finset.Icc l (n - 2), ((n - 2).choose k : ℝ) * p ^ k * (1 - p) ^ (n - k - 2)) = 1 := by
  let f : ℕ → ℝ := fun j ↦ ((n - 2).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 2 - j)
  have hfirst : (∑ k ∈ Finset.Icc 1 l,
        ((n - 2).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k - 1)) =
      ∑ j ∈ Finset.range l, f j := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ hEq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      have hsub : n - k - 1 = n - 2 - (k - 1) := by omega
      simp only [f, hsub]
  have hsecond : (∑ k ∈ Finset.Icc l (n - 2),
        ((n - 2).choose k : ℝ) * p ^ k * (1 - p) ^ (n - k - 2)) =
      ∑ j ∈ Finset.Ico l (n - 2 + 1), f j := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : n - k - 2 = n - 2 - k := by omega
    simp only [f, hsub]
  have hl_le : l ≤ n - 2 + 1 := by omega
  rw [hfirst, hsecond, Finset.sum_range_add_sum_Ico f hl_le]
  have hbinom := add_pow p (1 - p) (n - 2)
  have hp1 : p + (1 - p) = 1 := by ring
  rw [hp1, one_pow] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]
  ring

/-- Weighted-summand decomposition of `qFormula n l p` with multipliers `2 * p * (1 - p)` on the
lower binomial sum and `(1 - p) ^ 2` on the upper binomial sum. -/
theorem qFormula_eq_weighted_binomial {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ n - 1) (p : ℝ) :
    qFormula n l p =
      2 * p * (1 - p) *
        (∑ k ∈ Finset.Icc 1 l, ((n - 2).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k - 1)) +
      (1 - p) ^ 2 *
        (∑ k ∈ Finset.Icc l (n - 2), ((n - 2).choose k : ℝ) * p ^ k * (1 - p) ^ (n - k - 2)) := by
  rw [qFormula_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
    have hnk : (1 - p) ^ (n - k) = (1 - p) ^ (n - k - 1) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpk, hnk]
    ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hnk : (1 - p) ^ (n - k) = (1 - p) ^ (n - k - 2) * (1 - p) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hnk]
    ring

/-- At `p = 1 / 3`, both multipliers `2 * p * (1 - p)` and `(1 - p) ^ 2` equal `4 / 9`, so
`qFormula n l (1 / 3) = 4 / 9` for all `2 ≤ n` and `l ≤ n - 1`. -/
theorem qFormula_one_third {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ n - 1) :
    qFormula n l (1 / 3) = 4 / 9 := by
  rw [qFormula_eq_weighted_binomial hn hl (1 / 3)]
  have h1 : (2 : ℝ) * (1 / 3) * (1 - 1 / 3) = 4 / 9 := by norm_num
  have h2 : ((1 : ℝ) - 1 / 3) ^ 2 = 4 / 9 := by norm_num
  rw [h1, h2, ← mul_add, binomial_split_sum_eq_one hn hl (1 / 3), mul_one]

/-! ### 4. Specialization at $(n, l, p) = (7, 3, 3/8)$ and `exactlyOne` invariance -/

/-- Dyadic probability parameter `3 / 8` in `unitInterval`. -/
noncomputable def threeEighths : unitInterval :=
  ⟨3 / 8, by norm_num, by norm_num⟩

/-- Coercion of `threeEighths` to `ℝ` is `3 / 8`. -/
@[simp]
theorem coe_threeEighths : (threeEighths : ℝ) = 3 / 8 := by
  rfl

/-- First coordinate filter `X` in $Q_7$. -/
def q7X : Finset (Finset (Fin 7)) := qX 7 (by decide)

/-- Second coordinate filter `Y` in $Q_7$. -/
def q7Y : Finset (Finset (Fin 7)) := qY 7 (by decide)

/-- Trimmed-threshold family `Z` in $Q_7$ at parameter `l = 3`. -/
def q7Z : Finset (Finset (Fin 7)) := thresholdTrimmed 7 3 (by decide)

/-- Boosted upward-closed family `Z ∪ (X ∩ Y)` in $Q_7$ obtained by adjoining all supersets of
`{0, 1}` (representing `{1, 2}`) to `q7Z`. -/
def q7ZBoosted : Finset (Finset (Fin 7)) := q7Z ∪ (q7X ∩ q7Y)

/-- Definitional unfolding of `q7X`. -/
theorem q7X_def : q7X = qX 7 (by decide) := by rfl

/-- Definitional unfolding of `q7Y`. -/
theorem q7Y_def : q7Y = qY 7 (by decide) := by rfl

/-- Definitional unfolding of `q7Z`. -/
theorem q7Z_def : q7Z = thresholdTrimmed 7 3 (by decide) := by rfl

/-- Definitional unfolding of `q7ZBoosted`. -/
theorem q7ZBoosted_def : q7ZBoosted = q7Z ∪ (q7X ∩ q7Y) := by rfl

/-- `q7X` is upward closed in $Q_7$. -/
theorem isUpperSet_q7X : IsUpperSet (q7X : Set (Finset (Fin 7))) :=
  isUpperSet_qX 7 (by decide)

/-- `q7Y` is upward closed in $Q_7$. -/
theorem isUpperSet_q7Y : IsUpperSet (q7Y : Set (Finset (Fin 7))) :=
  isUpperSet_qY 7 (by decide)

/-- `q7Z` is upward closed in $Q_7$. -/
theorem isUpperSet_q7Z : IsUpperSet (q7Z : Set (Finset (Fin 7))) :=
  isUpperSet_thresholdTrimmed 7 3 (by decide)

/-- `q7ZBoosted` is upward closed in $Q_7$. -/
theorem isUpperSet_q7ZBoosted : IsUpperSet (q7ZBoosted : Set (Finset (Fin 7))) := by
  rw [q7ZBoosted_def, Finset.coe_union]
  exact isUpperSet_q7Z.union (isUpperSet_inter_finset isUpperSet_q7X isUpperSet_q7Y)

/-- Exact measure of `q7X` in $Q_7(3/8)$ is `3 / 8`. -/
@[simp]
theorem bernoulliCubeProb_q7X : bernoulliCubeProb 7 threeEighths q7X = 3 / 8 := by
  simp [q7X, qX]

/-- Exact measure of `q7Y` in $Q_7(3/8)$ is `3 / 8`. -/
@[simp]
theorem bernoulliCubeProb_q7Y : bernoulliCubeProb 7 threeEighths q7Y = 3 / 8 := by
  simp [q7Y, qY]

/-- Exact measure of `exactlyOne q7X q7Y q7Z` in $Q_7(3/8)$ is `468975 / 1048576`. -/
theorem bernoulliCubeProb_exactlyOne_q7 :
    bernoulliCubeProb 7 threeEighths (exactlyOne q7X q7Y q7Z) = 468975 / 1048576 := by
  rw [q7X_def, q7Y_def, q7Z_def, bernoulliCubeProb_exactlyOne_eq_qFormula (by decide) (by decide),
    qFormula_def, coe_threeEighths]
  have hIcc1 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 3 (7 - 2) = {3, 4, 5} := by decide
  rw [hIcc1, hIcc2]
  norm_num [Nat.choose]

/-- In $Q_7(3/8)$, the measure of `exactlyOne q7X q7Y q7Z` strictly exceeds `0.447 = 447 / 1000`. -/
theorem bernoulliCubeProb_exactlyOne_q7_gt :
    447 / 1000 < bernoulliCubeProb 7 threeEighths (exactlyOne q7X q7Y q7Z) := by
  rw [bernoulliCubeProb_exactlyOne_q7]
  norm_num

/-- `4 / 9` is strictly less than `447 / 1000`. -/
theorem four_ninths_lt_447_div_1000 : (4 : ℝ) / 9 < 447 / 1000 := by
  norm_num

private theorem card_q7Z_slice (k : ℕ) :
    #(q7Z.filter fun A ↦ #A = k) =
      if 4 ≤ k ∧ k ≤ 7 then Nat.choose 7 k else if k = 3 then 10 else 0 := by
  by_cases h47 : 4 ≤ k ∧ k ≤ 7
  · rw [ite_eq_left h47]
    have heq : (q7Z.filter fun A ↦ #A = k) = (Finset.univ : Finset (Fin 7)).powersetCard k := by
      ext A
      simp only [Finset.mem_filter, q7Z, mem_thresholdTrimmed, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨Or.inl (by omega), hk⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h47]
    by_cases hk3 : k = 3
    · subst hk3
      rw [ite_eq_left rfl]
      have heq : (q7Z.filter fun A ↦ #A = 3) =
          Finset.univ.filter fun A : Finset (Fin 7) ↦
            (⟨0, by decide⟩ : Fin 7) ∉ A ∧ (⟨1, by decide⟩ : Fin 7) ∉ A ∧ #A = 3 := by
        ext A
        simp only [Finset.mem_filter, q7Z, mem_thresholdTrimmed, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hZ, hk⟩ ↦ ?_, fun ⟨h0, h1, hk⟩ ↦ ⟨Or.inr ⟨hk, h0, h1⟩, hk⟩⟩
        rcases hZ with hge | ⟨_, h0, h1⟩
        · omega
        · exact ⟨h0, h1, hk⟩
      rw [heq, card_avoiding_zero_one 7 (by decide) 3]
      decide
    · rw [ite_eq_right hk3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA rfl
      simp only [q7Z, mem_thresholdTrimmed] at hA
      have hle7 : #A ≤ 7 := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      rcases hA with hge | ⟨hk, _, _⟩
      · exact h47 ⟨hge, hle7⟩
      · exact hk3 hk

/-- Exact measure of `q7Z` in $Q_7(3/8)$ is `339201 / 1048576` ($\approx 0.3235$). -/
theorem bernoulliCubeProb_q7Z :
    bernoulliCubeProb 7 threeEighths q7Z = 339201 / 1048576 := by
  rw [bernoulliCubeProb_eq_sum_slice, coe_threeEighths]
  simp_rw [card_q7Z_slice]
  have hr : Finset.range 8 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hr]
  norm_num [Nat.choose]

/-- Bounds `0.323 < bernoulliCubeProb 7 threeEighths q7Z < 0.324` in $Q_7(3/8)$. -/
theorem bernoulliCubeProb_q7Z_bounds :
    323 / 1000 < bernoulliCubeProb 7 threeEighths q7Z ∧
      bernoulliCubeProb 7 threeEighths q7Z < 324 / 1000 := by
  rw [bernoulliCubeProb_q7Z]
  constructor <;> norm_num

private theorem card_q7ZBoosted_sdiff_slice (k : ℕ) :
    #((q7ZBoosted \ q7Z).filter fun A ↦ #A = k) =
      if k = 2 then 1 else if k = 3 then 5 else 0 := by
  let e0 : Fin 7 := ⟨0, by decide⟩
  let e1 : Fin 7 := ⟨1, by decide⟩
  let s01 : Finset (Fin 7) := {e0, e1}
  have hs01_card : #s01 = 2 := by decide
  have hmem_sdiff : ∀ A : Finset (Fin 7),
      A ∈ q7ZBoosted \ q7Z ↔ s01 ⊆ A ∧ #A ≤ 3 := by
    intro A
    simp only [Finset.mem_sdiff, q7ZBoosted, Finset.mem_union, Finset.mem_inter,
      q7X, q7Y, q7Z, mem_qX, mem_qY, mem_thresholdTrimmed, s01, e0, e1, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    refine ⟨fun ⟨hU, hnot⟩ ↦ ?_, fun ⟨⟨h0, h1⟩, hle⟩ ↦ ⟨Or.inr ⟨h0, h1⟩, ?_⟩⟩
    · rcases hU with hZ | ⟨h0, h1⟩
      · exact False.elim (hnot hZ)
      · refine ⟨⟨h0, h1⟩, ?_⟩
        by_contra hgt
        exact hnot (Or.inl (by omega))
    · rintro (hge | ⟨_, h0', _⟩)
      · omega
      · exact h0' h0
  by_cases hk2 : k = 2
  · subst hk2
    rw [ite_eq_left rfl]
    have heq : ((q7ZBoosted \ q7Z).filter fun A ↦ #A = 2) =
        ((Finset.univ : Finset (Fin 7)).powersetCard 2).filter (s01 ⊆ ·) := by
      ext A
      simp only [Finset.mem_filter, hmem_sdiff, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      exact ⟨fun ⟨⟨hs, _⟩, hk⟩ ↦ ⟨hk, hs⟩, fun ⟨hk, hs⟩ ↦ ⟨⟨hs, by omega⟩, hk⟩⟩
    rw [heq, Finset.card_filter_powersetCard_subset s01 Finset.univ 2 (Finset.subset_univ _)
      (by rw [hs01_card])]
    simp [hs01_card]
  · rw [ite_eq_right hk2]
    by_cases hk3 : k = 3
    · subst hk3
      rw [ite_eq_left rfl]
      have heq : ((q7ZBoosted \ q7Z).filter fun A ↦ #A = 3) =
          ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter (s01 ⊆ ·) := by
        ext A
        simp only [Finset.mem_filter, hmem_sdiff, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        exact ⟨fun ⟨⟨hs, _⟩, hk⟩ ↦ ⟨hk, hs⟩, fun ⟨hk, hs⟩ ↦ ⟨⟨hs, by omega⟩, hk⟩⟩
      rw [heq, Finset.card_filter_powersetCard_subset s01 Finset.univ 3 (Finset.subset_univ _)
        (by rw [hs01_card]; decide), hs01_card, Finset.card_univ, Fintype.card_fin]
      decide
    · rw [ite_eq_right hk3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA rfl
      rw [hmem_sdiff] at hA
      have hge2 : 2 ≤ #A := by
        simpa only [hs01_card] using Finset.card_le_card hA.1
      have hle3 : #A ≤ 3 := hA.2
      omega

/-- Exact measure of `q7ZBoosted` in $Q_7(3/8)$ is `395451 / 1048576` ($\approx 0.3771$). -/
theorem bernoulliCubeProb_q7ZBoosted :
    bernoulliCubeProb 7 threeEighths q7ZBoosted = 395451 / 1048576 := by
  have hunion : q7ZBoosted = q7Z ∪ (q7ZBoosted \ q7Z) := by
    ext A; simp [q7ZBoosted]
  have hdisj : Disjoint q7Z (q7ZBoosted \ q7Z) := disjoint_sdiff_self_right
  rw [hunion, bernoulliCubeProb_union_of_disjoint hdisj, bernoulliCubeProb_q7Z,
    bernoulliCubeProb_eq_sum_slice, coe_threeEighths]
  simp_rw [card_q7ZBoosted_sdiff_slice]
  have hr : Finset.range 8 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hr]
  norm_num

/-- In $Q_7(3/8)$, the boosted upward-closed family `q7ZBoosted` has measure strictly greater than
`0.377 > 3 / 8`. -/
theorem bernoulliCubeProb_q7ZBoosted_gt :
    377 / 1000 < bernoulliCubeProb 7 threeEighths q7ZBoosted ∧
      (3 : ℝ) / 8 < 377 / 1000 := by
  rw [bernoulliCubeProb_q7ZBoosted]
  constructor <;> norm_num

/-- **Invariance of `exactlyOne` under adding elements from `X₀ ∩ Y₀`**: for any family `W` with
`Z₀ ⊆ W ⊆ Z₀ ∪ (X₀ ∩ Y₀)`, `exactlyOne X₀ Y₀ W = exactlyOne X₀ Y₀ Z₀`, since elements of
`X₀ ∩ Y₀` already belong to at least two of the three systems. -/
theorem exactlyOne_eq_of_subset_union_inter {α : Type*} [DecidableEq α] [Fintype α]
    {X₀ Y₀ Z₀ W : Finset (Finset α)} (hZW : Z₀ ⊆ W) (hWU : W ⊆ Z₀ ∪ (X₀ ∩ Y₀)) :
    exactlyOne X₀ Y₀ W = exactlyOne X₀ Y₀ Z₀ := by
  ext A
  simp only [mem_exactlyOne]
  have hAZ : A ∈ W → A ∈ Z₀ ∨ (A ∈ X₀ ∧ A ∈ Y₀) := fun hAW ↦ by
    simpa only [Finset.mem_union, Finset.mem_inter] using hWU hAW
  constructor
  · rintro (⟨hX, hY, hW⟩ | ⟨hX, hY, hW⟩ | ⟨hX, hY, hW⟩)
    · exact Or.inl ⟨hX, hY, fun hZ ↦ hW (hZW hZ)⟩
    · exact Or.inr (Or.inl ⟨hX, hY, fun hZ ↦ hW (hZW hZ)⟩)
    · rcases hAZ hW with hZ | ⟨hX', _⟩
      · exact Or.inr (Or.inr ⟨hX, hY, hZ⟩)
      · exact False.elim (hX hX')
  · rintro (⟨hX, hY, hZ⟩ | ⟨hX, hY, hZ⟩ | ⟨hX, hY, hZ⟩)
    · refine Or.inl ⟨hX, hY, fun hW ↦ ?_⟩
      rcases hAZ hW with hZ' | ⟨_, hY'⟩
      · exact hZ hZ'
      · exact hY hY'
    · refine Or.inr (Or.inl ⟨hX, hY, fun hW ↦ ?_⟩)
      rcases hAZ hW with hZ' | ⟨hX', _⟩
      · exact hZ hZ'
      · exact hX hX'
    · exact Or.inr (Or.inr ⟨hX, hY, hZW hZ⟩)

/-! ### 5. Maximal-element increment and the explicit $Q_{21}$ counterexample -/

/-- Adjoining a maximal element `x` of `V \ U` to an upward-closed subset `U ⊆ V` inside an
upward-closed `V` yields an upward-closed subset `insert x U ⊆ V` of cardinality `#U + 1`. -/
theorem isUpperSet_insert_of_maximal_sdiff {P : Type*} [PartialOrder P] [DecidableEq P]
    {U V : Finset P} {x : P}
    (hU : IsUpperSet (U : Set P)) (hV : IsUpperSet (V : Set P)) (hUV : U ⊆ V)
    (hx : Maximal (· ∈ V \ U) x) :
    IsUpperSet ((insert x U : Finset P) : Set P) ∧ insert x U ⊆ V ∧ #(insert x U) = #U + 1 := by
  have hx_mem : x ∈ V \ U := hx.prop
  rw [Finset.mem_sdiff] at hx_mem
  refine ⟨?_, Finset.insert_subset hx_mem.1 hUV, Finset.card_insert_of_notMem hx_mem.2⟩
  intro a b hab ha
  simp only [Finset.mem_coe, Finset.mem_insert] at ha ⊢
  rcases ha with rfl | haU
  · by_cases hbU : b ∈ U
    · exact Or.inr hbU
    · have hbV : b ∈ V := hV hab hx_mem.1
      have hba : b ≤ a := hx.2 (Finset.mem_sdiff.mpr ⟨hbV, hbU⟩) hab
      exact Or.inl (le_antisymm hba hab)
  · exact Or.inr (hU hab haU)

/-- **Intermediate-cardinality upward-closed interpolation**: for any upward-closed finite subsets
`U ⊆ V` of a poset `P` and any `k` with `#U ≤ k ≤ #V`, there exists an upward-closed `W` satisfying
`U ⊆ W ⊆ V` and `#W = k`. -/
theorem exists_isUpperSet_card_eq_between {P : Type*} [PartialOrder P]
    {U V : Finset P} (hU : IsUpperSet (U : Set P)) (hV : IsUpperSet (V : Set P)) (hUV : U ⊆ V)
    {k : ℕ} (hk1 : #U ≤ k) (hk2 : k ≤ #V) :
    ∃ W : Finset P, IsUpperSet (W : Set P) ∧ U ⊆ W ∧ W ⊆ V ∧ #W = k := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  clear hk1
  induction d generalizing U with
  | zero => exact ⟨U, hU, Finset.Subset.refl U, hUV, by simp⟩
  | succ d ih =>
    have hlt : #U < #V := by omega
    have hne : (V \ U).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact (lt_irrefl #V) (lt_of_le_of_lt (Finset.card_le_card hsub) hlt)
    obtain ⟨x, hx⟩ := (V \ U).exists_maximal hne
    obtain ⟨hUx, hUxV, hcard_x⟩ := isUpperSet_insert_of_maximal_sdiff hU hV hUV hx
    obtain ⟨W, hW, hUxW, hWV, hW_card⟩ := ih hUx hUxV (by omega)
    exact ⟨W, hW, (Finset.subset_insert x U).trans hUxW, hWV, by omega⟩

/-- Three-element upward-closed gadget $I = \{\{0, 1\}, \{0, 2\}, \{0, 1, 2\}\} \subseteq Q_3$
(representing $\{\{1, 2\}, \{1, 3\}, \{1, 2, 3\}\} \subseteq \mathcal{P}([3])$) of density
`3 / 8`. -/
def gadgetI : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {0, 1, 2}}

/-- Definitional unfolding of `gadgetI`. -/
theorem gadgetI_def : gadgetI = ({{0, 1}, {0, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
  rfl

/-- `gadgetI` has cardinality `3`. -/
@[simp]
theorem card_gadgetI : #gadgetI = 3 := by
  decide

/-- `gadgetI` is upward closed in $Q_3$. -/
theorem isUpperSet_gadgetI : IsUpperSet (gadgetI : Set (Finset (Fin 3))) := by
  intro A B hAB hA
  have hB_sub : B ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun x _ ↦ by
    fin_cases x <;> simp
  simp only [Finset.mem_coe, gadgetI, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
  rcases hA with rfl | rfl | rfl
  · by_cases hEq : ({0, 1} : Finset (Fin 3)) = B
    · exact Or.inl hEq.symm
    · have hlt : #({0, 1} : Finset (Fin 3)) < #B :=
        Finset.card_lt_card (ssubset_of_subset_of_ne hAB hEq)
      have hc2 : #({0, 1} : Finset (Fin 3)) = 2 := by decide
      have hc3 : #({0, 1, 2} : Finset (Fin 3)) = 3 := by decide
      exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hB_sub (by omega)))
  · by_cases hEq : ({0, 2} : Finset (Fin 3)) = B
    · exact Or.inr (Or.inl hEq.symm)
    · have hlt : #({0, 2} : Finset (Fin 3)) < #B :=
        Finset.card_lt_card (ssubset_of_subset_of_ne hAB hEq)
      have hc2 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
      have hc3 : #({0, 1, 2} : Finset (Fin 3)) = 3 := by decide
      exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hB_sub (by omega)))
  · exact Or.inr (Or.inr (Finset.Subset.antisymm hB_sub hAB))

/-- The dyadic probability parameter `dyadicProb gadgetI` equals `threeEighths`. -/
@[simp]
theorem dyadicProb_gadgetI : dyadicProb gadgetI = threeEighths := by
  ext
  rw [coe_dyadicProb, card_gadgetI, coe_threeEighths]
  norm_num

/-- First upward-closed family $f^{-1}(X)$ in $Q_{21}$ obtained by pulling back `q7X` along
`dyadicBlockMap gadgetI`. -/
def q21X : Finset (Finset (Fin 21)) := dyadicPullback gadgetI q7X

/-- Second upward-closed family $f^{-1}(Y)$ in $Q_{21}$ obtained by pulling back `q7Y` along
`dyadicBlockMap gadgetI`. -/
def q21Y : Finset (Finset (Fin 21)) := dyadicPullback gadgetI q7Y

/-- Base upward-closed family $f^{-1}(Z)$ in $Q_{21}$ obtained by pulling back `q7Z` along
`dyadicBlockMap gadgetI`. -/
def q21ZBase : Finset (Finset (Fin 21)) := dyadicPullback gadgetI q7Z

/-- Boosted upward-closed family $f^{-1}(Z \cup (X \cap Y))$ in $Q_{21}$ obtained by pulling back
`q7ZBoosted` along `dyadicBlockMap gadgetI`. -/
def q21ZBoosted : Finset (Finset (Fin 21)) := dyadicPullback gadgetI q7ZBoosted

/-- `q21X` is upward closed in $Q_{21}$. -/
theorem isUpperSet_q21X : IsUpperSet (q21X : Set (Finset (Fin 21))) :=
  isUpperSet_dyadicPullback isUpperSet_gadgetI isUpperSet_q7X

/-- `q21Y` is upward closed in $Q_{21}$. -/
theorem isUpperSet_q21Y : IsUpperSet (q21Y : Set (Finset (Fin 21))) :=
  isUpperSet_dyadicPullback isUpperSet_gadgetI isUpperSet_q7Y

/-- `q21ZBase` is upward closed in $Q_{21}$. -/
theorem isUpperSet_q21ZBase : IsUpperSet (q21ZBase : Set (Finset (Fin 21))) :=
  isUpperSet_dyadicPullback isUpperSet_gadgetI isUpperSet_q7Z

/-- `q21ZBoosted` is upward closed in $Q_{21}$. -/
theorem isUpperSet_q21ZBoosted : IsUpperSet (q21ZBoosted : Set (Finset (Fin 21))) :=
  isUpperSet_dyadicPullback isUpperSet_gadgetI isUpperSet_q7ZBoosted

/-- `q21ZBase` is contained in `q21ZBoosted`. -/
theorem q21ZBase_subset_q21ZBoosted : q21ZBase ⊆ q21ZBoosted :=
  dyadicPullback_mono gadgetI Finset.subset_union_left

/-- `q21ZBoosted` equals `q21ZBase ∪ (q21X ∩ q21Y)`. -/
theorem q21ZBoosted_eq_union : q21ZBoosted = q21ZBase ∪ (q21X ∩ q21Y) := by
  simp [q21ZBoosted, q7ZBoosted, q21ZBase, q21X, q21Y]

private theorem card_eq_of_dyadicPullback_prob {X : Finset (Finset (Fin 7))} {k : ℕ}
    (h : bernoulliCubeProb 7 threeEighths X = (k : ℝ) / 2 ^ 21) :
    #(dyadicPullback gadgetI X) = k := by
  have hscale := card_dyadicPullback_div_two_pow gadgetI X
  rw [dyadicProb_gadgetI, h] at hscale
  have hreal : (#(dyadicPullback gadgetI X) : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast hreal

/-- Exact cardinality `#q21X = 786432` ($= \frac{3}{8} \cdot 2^{21}$). -/
@[simp]
theorem card_q21X : #q21X = 786432 :=
  card_eq_of_dyadicPullback_prob (by rw [bernoulliCubeProb_q7X]; norm_num)

/-- Exact cardinality `#q21Y = 786432` ($= \frac{3}{8} \cdot 2^{21}$). -/
@[simp]
theorem card_q21Y : #q21Y = 786432 :=
  card_eq_of_dyadicPullback_prob (by rw [bernoulliCubeProb_q7Y]; norm_num)

/-- Exact cardinality `#q21ZBase = 678402`. -/
@[simp]
theorem card_q21ZBase : #q21ZBase = 678402 :=
  card_eq_of_dyadicPullback_prob (by rw [bernoulliCubeProb_q7Z]; norm_num)

/-- Exact cardinality `#q21ZBoosted = 790902`. -/
@[simp]
theorem card_q21ZBoosted : #q21ZBoosted = 790902 :=
  card_eq_of_dyadicPullback_prob (by rw [bernoulliCubeProb_q7ZBoosted]; norm_num)

/-- Exact cardinality `#(exactlyOne q21X q21Y q21ZBase) = 937950`. -/
theorem card_exactlyOne_q21ZBase : #(exactlyOne q21X q21Y q21ZBase) = 937950 := by
  have hpull : dyadicPullback gadgetI (exactlyOne q7X q7Y q7Z) =
      exactlyOne q21X q21Y q21ZBase := dyadicPullback_exactlyOne gadgetI q7X q7Y q7Z
  rw [← hpull]
  exact card_eq_of_dyadicPullback_prob (by rw [bernoulliCubeProb_exactlyOne_q7]; norm_num)

private theorem exists_kahnCounterexampleZ :
    ∃ W : Finset (Finset (Fin 21)),
      IsUpperSet (W : Set (Finset (Fin 21))) ∧
        q21ZBase ⊆ W ∧ W ⊆ q21ZBoosted ∧ #W = 786432 :=
  exists_isUpperSet_card_eq_between isUpperSet_q21ZBase isUpperSet_q21ZBoosted
    q21ZBase_subset_q21ZBoosted (by rw [card_q21ZBase]; decide) (by rw [card_q21ZBoosted]; decide)

/-- Third upward-closed set system `Z` in $Q_{21}$ of exact cardinality `786432` ($= \frac{3}{8}
\cdot 2^{21}$), obtained by incrementing `q21ZBase` inside `q21ZBoosted` one maximal element at a
time. -/
noncomputable def kahnCounterexampleZ : Finset (Finset (Fin 21)) :=
  exists_kahnCounterexampleZ.choose

/-- Full specification of `kahnCounterexampleZ`: upward closedness, sandwiching between `q21ZBase`
and `q21ZBoosted`, and exact cardinality `786432`. -/
theorem kahnCounterexampleZ_spec :
    IsUpperSet (kahnCounterexampleZ : Set (Finset (Fin 21))) ∧
      q21ZBase ⊆ kahnCounterexampleZ ∧
      kahnCounterexampleZ ⊆ q21ZBoosted ∧
      #kahnCounterexampleZ = 786432 :=
  exists_kahnCounterexampleZ.choose_spec

/-- `kahnCounterexampleZ` is upward closed in $Q_{21}$. -/
theorem isUpperSet_kahnCounterexampleZ :
    IsUpperSet (kahnCounterexampleZ : Set (Finset (Fin 21))) :=
  kahnCounterexampleZ_spec.1

/-- `kahnCounterexampleZ` has exact cardinality `786432`, matching `#q21X` and `#q21Y`. -/
@[simp]
theorem card_kahnCounterexampleZ : #kahnCounterexampleZ = 786432 :=
  kahnCounterexampleZ_spec.2.2.2

/-- Exact cardinality `#(exactlyOne q21X q21Y kahnCounterexampleZ) = 937950` in $Q_{21}$. -/
theorem card_exactlyOne_kahnCounterexample :
    #(exactlyOne q21X q21Y kahnCounterexampleZ) = 937950 := by
  have heq : exactlyOne q21X q21Y kahnCounterexampleZ = exactlyOne q21X q21Y q21ZBase :=
    exactlyOne_eq_of_subset_union_inter kahnCounterexampleZ_spec.2.1
      (q21ZBoosted_eq_union ▸ kahnCounterexampleZ_spec.2.2.1)
  rw [heq, card_exactlyOne_q21ZBase]

/-- Exact uniform density of `exactlyOne q21X q21Y kahnCounterexampleZ` in $Q_{21}$ is
`468975 / 1048576` ($> 0.447 > 4 / 9$). -/
theorem density_exactlyOne_kahnCounterexample :
    (#(exactlyOne q21X q21Y kahnCounterexampleZ) : ℝ) / 2 ^ 21 = 468975 / 1048576 := by
  rw [card_exactlyOne_kahnCounterexample]
  norm_num

/-- The $Q_{21}$ counterexample achieves solitary-membership density strictly exceeding `0.447` and
`4 / 9`. -/
theorem density_exactlyOne_kahnCounterexample_gt :
    447 / 1000 < (#(exactlyOne q21X q21Y kahnCounterexampleZ) : ℝ) / 2 ^ 21 ∧
      (4 : ℝ) / 9 < (#(exactlyOne q21X q21Y kahnCounterexampleZ) : ℝ) / 2 ^ 21 := by
  rw [density_exactlyOne_kahnCounterexample]
  constructor <;> norm_num

/-- Refutation of Kahn's conjecture in dimension `21`: the equal-cardinality upward-closed set
systems `q21X`, `q21Y`, `kahnCounterexampleZ` in $Q_{21}$ have `#(exactlyOne ...) / 2 ^ 21 =
468975 / 1048576 > 4 / 9`. -/
theorem not_kahnConjectureAt_twentyOne : ¬ KahnConjectureAt 21 := by
  rw [kahnConjectureAt_iff]
  intro h
  have hle := h q21X q21Y kahnCounterexampleZ
    isUpperSet_q21X isUpperSet_q21Y isUpperSet_kahnCounterexampleZ
    (by rw [card_q21X, card_q21Y]) (by rw [card_q21Y, card_kahnCounterexampleZ])
  rw [density_exactlyOne_kahnCounterexample] at hle
  norm_num at hle

/-- **Refutation of Kahn's conjecture**: there exist equal-cardinality upward-closed set systems
`X`, `Y`, `Z` in $Q_n$ (specifically at `n = 21`) whose solitary-membership family `S₁` has density
strictly greater than `4 / 9`. -/
theorem not_kahnConjecture : ¬ KahnConjecture := by
  rw [kahnConjecture_iff]
  exact fun h ↦ not_kahnConjectureAt_twentyOne (h 21)

end Papers.arxiv_2502_14857
