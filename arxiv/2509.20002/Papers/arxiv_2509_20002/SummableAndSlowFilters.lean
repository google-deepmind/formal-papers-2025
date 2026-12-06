module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, M. Manskova, "Norms of partial
   sums operators for a basis with respect to a filter", arXiv:2509.20002 (v1),
   https://arxiv.org/abs/2509.20002v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.PisierProjection
public import PaperLib.Analysis.NormedSpace.FilterBasis
public import Papers.arxiv_2509_20002.FilterAcceptability

import Mathlib.Analysis.PSeries
import Papers.arxiv_2509_20002.PartialSumOperators

/-!
# Summable Filters and Slow Filters

Formalization of Section 5 of V. Kadets and M. Manskova, *Norms of partial sums operators for a
basis with respect to a filter* (`arXiv:2509.20002`, `Norms_partial_sums_for_F-basis.tex`): the
`(F^s, 1)`-admissibility criterion for summable filters, dominance by `F^s`, the global
characterization of sequences realizable as partial sum operator norms, slow filters with
power-series witnesses, and non-existence of slow-filter bases in Pisier's separable Banach space
together with the Kadec–Snobar sharpness remark.

## Main declarations

- `Papers.arxiv_2509_20002.summableFilter`: 1:1 recall of `Filter.summableFilter`.
- `Papers.arxiv_2509_20002.isPAdmissible_one_summableFilter_iff`,
  `Papers.arxiv_2509_20002.isPAdmissible_one_summableFilter_iff_bddAbove`: equivalence between
  `(Filter.summableFilter s, 1)`-admissibility of `a` and boundedness of `n ↦ a n * s n` along
  `Filter.summableFilter s` for `s : ℕ → [0, 1]`.
- `Papers.arxiv_2509_20002.isPAdmissible_one_iff_le_summableFilter`,
  `Papers.arxiv_2509_20002.le_summableFilter_inv_norm_partialSumCLM`: dominance characterization
  `F ≤ Filter.summableFilter (fun n ↦ (a n)⁻¹)` for `(F, 1)`-admissibility and partial sum
  operator norms of free-filter bases in real Banach spaces.
- `Papers.arxiv_2509_20002.isFree_summableFilter_inv_of_not_summable`,
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_tfae`: 3-way TFAE
  characterization of sequences `a : ℕ → (1, ∞)` with `∑ (a n)⁻¹ = ∞` as partial sum operator
  norms of free-filter bases in infinite-dimensional real Banach spaces and of `F^s`-bases in
  `ℓ₁(ℕ, ℝ)`.
- `Papers.arxiv_2509_20002.IsSlowFilter`, `Papers.arxiv_2509_20002.isSlowFilter_def`,
  `Papers.arxiv_2509_20002.isSlowFilter_iff`,
  `Papers.arxiv_2509_20002.isSlowFilter_iff_iInf_eq_zero`,
  `Papers.arxiv_2509_20002.IsSlowFilter.isFree`,
  `Papers.arxiv_2509_20002.IsSlowFilter.isAnalytic`,
  `Papers.arxiv_2509_20002.IsSlowFilter.exists_div_sqrt_lt`: slow filters on `ℕ` and their core
  API.
- `Papers.arxiv_2509_20002.isSlowFilter_summableFilter_nat_rpow_neg`,
  `Papers.arxiv_2509_20002.isSlowFilter_summableFilter_nat_rpow_neg_third`,
  `Papers.arxiv_2509_20002.isSlowFilter_cofinite`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_summableFilter_nat_rpow_neg`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_summableFilter_harmonic`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_hyperfilter_nat`: positive and negative witnesses for
  `Papers.arxiv_2509_20002.IsSlowFilter`.
- `Papers.arxiv_2509_20002.no_isSlowFilter_basis_of_hasSqrtProjectionLowerBound`,
  `Papers.arxiv_2509_20002.exists_separable_banach_no_isSlowFilter_basis`: non-existence of
  slow-filter bases in any Banach space with square-root projection lower bounds and in Pisier's
  separable Banach space.
- `Papers.arxiv_2509_20002.exists_finiteRank_idempotent_norm_le_sqrt_finrank`,
  `Papers.arxiv_2509_20002.not_exists_projection_lower_bound_gt_sqrt`,
  `Papers.arxiv_2509_20002.not_exists_rpow_gt_half_projection_lower_bound`,
  `Papers.arxiv_2509_20002.exists_isSlowFilter_and_isFilterBasis_lp_one`,
  `Papers.arxiv_2509_20002.exists_isSlowFilter_and_isFilterBasis_lp_two`,
  `Papers.arxiv_2509_20002.not_isFilterBasis_norm_partialSumCLM_nat_add_two_of_isSlowFilter`:
  Kadec–Snobar sharpness for arbitrary super-`√n` growth and standard Lean axioms `ℓ₁` / `ℓ₂`
  slow-filter basis realization and separation witnesses.

## Source correspondence

`Norms_partial_sums_for_F-basis.tex` (Section 5):
- `\label{defsum-fil}`: `Papers.arxiv_2509_20002.summableFilter` (1:1 recall of
  `Filter.summableFilter` from `PaperLib.Order.Filter.Summable`).
- `\label{prop-sum-acc}`: `Papers.arxiv_2509_20002.isPAdmissible_one_summableFilter_iff`,
  `Papers.arxiv_2509_20002.isPAdmissible_one_summableFilter_iff_bddAbove`.
- `\label{prop-sum-fil++}`: `Papers.arxiv_2509_20002.isPAdmissible_one_iff_le_summableFilter`,
  `Papers.arxiv_2509_20002.le_summableFilter_inv_norm_partialSumCLM`.
- `\label{thm-sum-fil1}`: `Papers.arxiv_2509_20002.isFree_summableFilter_inv_of_not_summable`,
  `Papers.arxiv_2509_20002.exists_isFilterBasis_norm_partialSumCLM_tfae`.
- `\label{defslowfil}` and Remark (line 738): `Papers.arxiv_2509_20002.IsSlowFilter`,
  `Papers.arxiv_2509_20002.isSlowFilter_def`, `Papers.arxiv_2509_20002.isSlowFilter_iff`,
  `Papers.arxiv_2509_20002.isSlowFilter_iff_iInf_eq_zero`,
  `Papers.arxiv_2509_20002.isSlowFilter_summableFilter_nat_rpow_neg`,
  `Papers.arxiv_2509_20002.isSlowFilter_summableFilter_nat_rpow_neg_third`,
  `Papers.arxiv_2509_20002.isSlowFilter_cofinite`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_summableFilter_nat_rpow_neg`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_summableFilter_harmonic`,
  `Papers.arxiv_2509_20002.not_isSlowFilter_hyperfilter_nat`.
- `\label{thm-slowfil}`:
  `Papers.arxiv_2509_20002.no_isSlowFilter_basis_of_hasSqrtProjectionLowerBound`,
  `Papers.arxiv_2509_20002.exists_separable_banach_no_isSlowFilter_basis`.
- Kadec–Snobar sharpness remark (line 758):
  `Papers.arxiv_2509_20002.exists_finiteRank_idempotent_norm_le_sqrt_finrank`,
  `Papers.arxiv_2509_20002.not_exists_projection_lower_bound_gt_sqrt`,
  `Papers.arxiv_2509_20002.not_exists_rpow_gt_half_projection_lower_bound`.

## Implementation notes

- The paper indexes sequences starting at `n = 1`, whereas Lean's `ℕ` starts at `0`; accordingly,
  `n ^ (-α)` and `√n` in the paper appear as `((n : ℝ) + 1) ^ (-α)` and `Real.sqrt ((n : ℝ) + 1)`,
  matching `NormedSpace.IsFilterBasis.finrank_range_partialSumCLM` (`= n + 1`).
- `isPAdmissible_one_summableFilter_iff` omits the redundant `¬ Summable s` hypothesis (when
  `Summable s`, `Filter.summableFilter s = ⊥` and both sides hold trivially), and
  `isPAdmissible_one_iff_le_summableFilter` omits the redundant `F.IsFree` and
  `¬ Summable (fun n ↦ (a n)⁻¹)` hypotheses.
- `Filter.cofinite` (`s ≡ 1`) is slow because every `(Filter.cofinite, 1)`-admissible sequence is
  bounded; conversely, `Filter.summableFilter (fun n ↦ ((n : ℝ) + 1) ^ (-α))` for `1 / 2 ≤ α`
  (in particular the harmonic summable filter at `α = 1`, which is free and analytic) is not slow,
  witnessed by `a n = (n : ℝ) + 1`. Similarly, for `F = Filter.summableFilter (fun n ↦
  ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ)))`, `((n : ℝ) + 2) ^ (1 / 3 : ℝ)` is realized as partial sum
  norms in `ℓ₁`, whereas `(n : ℝ) + 2` cannot be realized for any slow filter.
-/

@[expose] public section

namespace Papers.arxiv_2509_20002

open Filter Set Topology
open scoped ENNReal

/-- **Summable filter**: 1:1 recall of `Filter.summableFilter` for a
nonnegative sequence `s : ℕ → ℝ`. -/
public abbrev summableFilter {α : Type*} (s : α → ℝ) : Filter α := Filter.summableFilter s

/-! ### 1. `(F^s, 1)`-admissibility and summable-filter dominance (`\label{prop-sum-acc}`, etc.) -/

section SummableFilterCriteria

private lemma exists_finset_disjoint_sum_Icc {s : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hs1 : ∀ k, s k ≤ 1) {I : Set ℕ} (hI : ¬ Summable (fun n : ↥I ↦ s n)) (K : Finset ℕ) :
    ∃ D : Finset ℕ, (D : Set ℕ) ⊆ I ∧ Disjoint D K ∧
      1 ≤ ∑ n ∈ D, s n ∧ ∑ n ∈ D, s n ≤ 2 := by
  classical
  have hIK_div : ¬ Summable (fun n : ↥(I \ (K : Set ℕ)) ↦ s n) := by
    intro hsum
    have hsum_ind : Summable ((I \ (K : Set ℕ)).indicator s) :=
      summable_subtype_iff_indicator.mp hsum
    have hK_sum : Summable ((K : Set ℕ).indicator s) :=
      summable_subtype_iff_indicator.mp (K.finite_toSet.summable _)
    have hI_le : ∀ n : ℕ,
        0 ≤ I.indicator s n ∧
          I.indicator s n ≤ (I \ (K : Set ℕ)).indicator s n + (K : Set ℕ).indicator s n := by
      intro n
      refine ⟨Set.indicator_nonneg (fun k _ ↦ hs0 k) n, ?_⟩
      by_cases hnI : n ∈ I <;> by_cases hnK : n ∈ K <;> simp [hnI, hnK, hs0 n]
    have hI_sum : Summable (I.indicator s) :=
      (hsum_ind.add hK_sum).of_nonneg_of_le (fun n ↦ (hI_le n).1) (fun n ↦ (hI_le n).2)
    exact hI (summable_subtype_iff_indicator.mpr hI_sum)
  have hex : ∃ N : ℕ, 1 ≤ ∑ n ∈ (Finset.range N).filter (· ∈ I \ (K : Set ℕ)), s n := by
    by_contra hnot
    push Not at hnot
    have hbdd : ∀ t : Finset ℕ, ∑ n ∈ t, (I \ (K : Set ℕ)).indicator s n ≤ 1 := by
      intro t
      let N : ℕ := t.sup id + 1
      have hsub : t.filter (· ∈ I \ (K : Set ℕ)) ⊆
          (Finset.range N).filter (· ∈ I \ (K : Set ℕ)) := fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hn.1), hn.2⟩
      have hsum_eq : ∑ n ∈ t, (I \ (K : Set ℕ)).indicator s n =
          ∑ n ∈ t.filter (· ∈ I \ (K : Set ℕ)), s n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n ∈ I \ (K : Set ℕ) <;> simp [hn]
      rw [hsum_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hs0 n).trans
        (hnot N).le
    have hsum_ind : Summable ((I \ (K : Set ℕ)).indicator s) :=
      summable_of_sum_le (fun n ↦ Set.indicator_nonneg (fun k _ ↦ hs0 k) n) hbdd
    exact hIK_div (summable_subtype_iff_indicator.mpr hsum_ind)
  let N₀ : ℕ := Nat.find hex
  let D : Finset ℕ := (Finset.range N₀).filter (· ∈ I \ (K : Set ℕ))
  have hD_ge : 1 ≤ ∑ n ∈ D, s n := Nat.find_spec hex
  have hN₀_pos : 0 < N₀ := by
    by_contra hle
    have hzero : N₀ = 0 := Nat.eq_zero_of_not_pos hle
    have hD_empty : D = ∅ := by simp [D, hzero]
    rw [hD_empty, Finset.sum_empty] at hD_ge
    linarith
  have hlt : ∑ n ∈ (Finset.range (N₀ - 1)).filter (· ∈ I \ (K : Set ℕ)), s n < 1 :=
    not_le.mp (Nat.find_min hex (Nat.sub_lt hN₀_pos zero_lt_one))
  have hD_le : ∑ n ∈ D, s n ≤ 2 := by
    have hN₀_eq : N₀ = (N₀ - 1) + 1 := (Nat.sub_add_cancel hN₀_pos).symm
    let D' : Finset ℕ := (Finset.range (N₀ - 1)).filter (· ∈ I \ (K : Set ℕ))
    have hD_sub : D ⊆ insert (N₀ - 1) D' := fun n hn ↦ by
      simp only [D, D', Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hn ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hN₀_eq ▸ hn.1) with hlt' | heq
      · exact Or.inr ⟨hlt', hn.2⟩
      · exact Or.inl heq
    calc ∑ n ∈ D, s n
        ≤ ∑ n ∈ insert (N₀ - 1) D', s n :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun n _ _ ↦ hs0 n
      _ ≤ (∑ n ∈ D', s n) + s (N₀ - 1) := by
          by_cases hm : N₀ - 1 ∈ D'
          · rw [Finset.insert_eq_of_mem hm]
            linarith [hs0 (N₀ - 1)]
          · rw [Finset.sum_insert hm, add_comm]
      _ ≤ 1 + 1 := add_le_add hlt.le (hs1 (N₀ - 1))
      _ = 2 := by norm_num
  refine ⟨D, fun n hn ↦ ?_, Finset.disjoint_left.mpr fun n hn ↦ ?_, hD_ge, hD_le⟩
  · simp only [Finset.mem_coe, D, Finset.mem_filter] at hn
    exact hn.2.1
  · simp only [D, Finset.mem_filter] at hn
    exact hn.2.2

private noncomputable def disjointSummandPair {s : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hs1 : ∀ k, s k ≤ 1) {B : ℕ → Set ℕ} (hB : ∀ m, ¬ Summable (fun n : ↥(B m) ↦ s n)) :
    ℕ → Finset ℕ × Finset ℕ
  | 0 =>
    let d := Classical.choose (exists_finset_disjoint_sum_Icc hs0 hs1 (hB 0) ∅)
    (d, d)
  | m + 1 =>
    let K := (disjointSummandPair hs0 hs1 hB m).2
    let d := Classical.choose (exists_finset_disjoint_sum_Icc hs0 hs1 (hB (m + 1)) K)
    (d, K ∪ d)

/-- **Admissibility characterization for summable filters**: for
`s : ℕ → [0, 1]` and positive reals `a : ℕ → ℝ`, `a` is `(Filter.summableFilter s, 1)`-admissible
if and only if `n ↦ a n * s n` is bounded above on some member of `Filter.summableFilter s`. -/
theorem isPAdmissible_one_summableFilter_iff {s a : ℕ → ℝ}
    (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ k, 0 < a k) :
    IsPAdmissible (Filter.summableFilter s) 1 a ↔
      ∃ A ∈ Filter.summableFilter s, ∃ M : ℝ, ∀ n ∈ A, a n * s n ≤ M := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (hs k).1
  have hs1 : ∀ k, s k ≤ 1 := fun k ↦ (hs k).2
  constructor
  · intro hadm
    by_contra hno
    let B : ℕ → Set ℕ := fun m ↦ {n : ℕ | (2 : ℝ) ^ (m + 1) < a n * s n}
    have hB : ∀ m : ℕ, ¬ Summable (fun n : ↥(B m) ↦ s n) := by
      intro m
      rw [← Filter.isPositiveSet_summableFilter_iff]
      intro hBc
      apply hno
      refine ⟨(B m)ᶜ, hBc, (2 : ℝ) ^ (m + 1), fun n hn ↦ ?_⟩
      simpa only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using hn
    let D : ℕ → Finset ℕ := fun m ↦ (disjointSummandPair hs0 hs1 hB m).1
    have hD_spec : ∀ m : ℕ, (D m : Set ℕ) ⊆ B m ∧
        (∀ i ≤ m, D i ⊆ (disjointSummandPair hs0 hs1 hB m).2) ∧
        1 ≤ ∑ n ∈ D m, s n ∧ ∑ n ∈ D m, s n ≤ 2 := by
      intro m
      induction m with
      | zero =>
        have hch := Classical.choose_spec (exists_finset_disjoint_sum_Icc hs0 hs1 (hB 0) ∅)
        refine ⟨hch.1, fun i hi ↦ ?_, hch.2.2.1, hch.2.2.2⟩
        obtain rfl : i = 0 := Nat.le_zero.mp hi
        exact Subset.rfl
      | succ m ih =>
        have hch := Classical.choose_spec
          (exists_finset_disjoint_sum_Icc hs0 hs1 (hB (m + 1)) (disjointSummandPair hs0 hs1 hB m).2)
        refine ⟨hch.1, fun i hi ↦ ?_, hch.2.2.1, hch.2.2.2⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact (ih.2.1 i (Nat.lt_succ_iff.mp hlt)).trans Finset.subset_union_left
        · exact Finset.subset_union_right
    have hD_disj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
      rcases j with _ | k
      · omega
      have hk : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hdisj_k : Disjoint (D (k + 1)) (disjointSummandPair hs0 hs1 hB k).2 :=
        (Classical.choose_spec
          (exists_finset_disjoint_sum_Icc hs0 hs1 (hB (k + 1))
            (disjointSummandPair hs0 hs1 hB k).2)).2.1
      exact (hdisj_k.mono_right ((hD_spec k).2.1 i hk)).symm
    let U : Set ℕ := ⋃ m : ℕ, (D m : Set ℕ)
    have hU_pos : (Filter.summableFilter s).IsPositiveSet U := by
      rw [Filter.isPositiveSet_summableFilter_iff]
      intro hsum
      have hsum_ind : Summable (U.indicator s) := summable_subtype_iff_indicator.mp hsum
      let M : ℕ := Nat.floor (∑' n : ℕ, U.indicator s n) + 1
      have hM_gt : ∑' n : ℕ, U.indicator s n < (M : ℝ) := by
        simpa [M] using Nat.lt_floor_add_one (∑' n : ℕ, U.indicator s n)
      let FM : Finset ℕ := (Finset.range M).biUnion D
      have hFM_sub : (FM : Set ℕ) ⊆ U := fun n hn ↦ by
        simp only [FM, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range] at hn
        obtain ⟨m, _, hnm⟩ := hn
        exact Set.mem_iUnion.mpr ⟨m, hnm⟩
      have hsum_le : ∑ n ∈ FM, s n ≤ ∑' n : ℕ, U.indicator s n := by
        have heq : ∑ n ∈ FM, s n = ∑ n ∈ FM, U.indicator s n :=
          Finset.sum_congr rfl fun n hn ↦
            (Set.indicator_of_mem (hFM_sub (Finset.mem_coe.mpr hn)) s).symm
        rw [heq]
        exact hsum_ind.sum_le_tsum FM fun n _ ↦ Set.indicator_nonneg (fun k _ ↦ hs0 k) n
      have hsum_ge : (M : ℝ) ≤ ∑ n ∈ FM, s n := by
        rw [Finset.sum_biUnion fun i _ j _ hij ↦ hD_disj hij]
        calc (M : ℝ) = ∑ _m ∈ Finset.range M, (1 : ℝ) := by simp
          _ ≤ ∑ m ∈ Finset.range M, ∑ n ∈ D m, s n :=
              Finset.sum_le_sum fun m _ ↦ (hD_spec m).2.2.1
      linarith
    have hU_inv_sum : Summable (fun n : ↥U ↦ (a n)⁻¹) := by
      refine summable_of_sum_le (c := 2) (fun n ↦ inv_nonneg.mpr (ha n).le) fun t ↦ ?_
      have hex_m : ∀ x : ↥U, ∃ m : ℕ, (x : ℕ) ∈ D m := fun x ↦ by
        have hx := x.2
        simp only [U, mem_iUnion, Finset.mem_coe] at hx
        exact hx
      choose m_of hm_of using hex_m
      let M : ℕ := t.sup m_of + 1
      let t_nat : Finset ℕ := t.image Subtype.val
      have ht_sub : t_nat ⊆ (Finset.range M).biUnion D := fun n hn ↦ by
        rw [Finset.mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        refine Finset.mem_biUnion.mpr ⟨m_of x, ?_, hm_of x⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := m_of) hx))
      have hsum_nat : ∑ n ∈ t, (a (n : ℕ))⁻¹ = ∑ n ∈ t_nat, (a n)⁻¹ := by
        dsimp only [t_nat]
        exact (Finset.sum_image (f := fun n ↦ (a n)⁻¹) fun _ _ _ _ h ↦ Subtype.ext h).symm
      have hstep_m : ∀ m : ℕ, ∑ n ∈ D m, (a n)⁻¹ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
        have hle_n : ∀ n ∈ D m, (a n)⁻¹ ≤ s n / (2 : ℝ) ^ (m + 1) := fun n hn ↦ by
          have hnB : (2 : ℝ) ^ (m + 1) < a n * s n := (hD_spec m).1 hn
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
          rw [le_div_iff₀ hpow_pos, inv_mul_le_iff₀ (ha n)]
          linarith
        calc ∑ n ∈ D m, (a n)⁻¹
            ≤ ∑ n ∈ D m, s n / (2 : ℝ) ^ (m + 1) := Finset.sum_le_sum hle_n
          _ = (∑ n ∈ D m, s n) / (2 : ℝ) ^ (m + 1) := (Finset.sum_div _ _ _).symm
          _ ≤ 2 / (2 : ℝ) ^ (m + 1) :=
              div_le_div_of_nonneg_right (hD_spec m).2.2.2 (by positivity)
          _ = (1 / 2 : ℝ) ^ m := by rw [pow_succ', one_div, inv_pow]; ring
      calc ∑ n ∈ t, (a (n : ℕ))⁻¹
          = ∑ n ∈ t_nat, (a n)⁻¹ := hsum_nat
        _ ≤ ∑ n ∈ (Finset.range M).biUnion D, (a n)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg ht_sub fun n _ _ ↦ inv_nonneg.mpr (ha n).le
        _ = ∑ m ∈ Finset.range M, ∑ n ∈ D m, (a n)⁻¹ :=
            Finset.sum_biUnion fun i _ j _ hij ↦ hD_disj hij
        _ ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m :=
            Finset.sum_le_sum fun m _ ↦ hstep_m m
        _ ≤ 2 := sum_geometric_two_le M
    exact (isPAdmissible_one_iff.mp hadm).2 U hU_pos hU_inv_sum
  · rintro ⟨A, hA, M, hM⟩
    refine isPAdmissible_one_iff.mpr ⟨ha, fun I hI hsum_inv ↦ ?_⟩
    rw [Filter.isPositiveSet_summableFilter_iff] at hI
    apply hI
    let M' : ℝ := max M 1
    have hIA_sum : Summable ((I ∩ A).indicator s) := by
      rw [← summable_subtype_iff_indicator]
      have hI_sum' : Summable (fun n : ↥(I ∩ A) ↦ (a n)⁻¹) :=
        hsum_inv.comp_injective (Set.inclusion_injective Set.inter_subset_left)
      refine (hI_sum'.mul_left M').of_nonneg_of_le (fun n ↦ hs0 n) fun n ↦ ?_
      have hle_M : a n * s n ≤ M' := (hM n n.2.2).trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hle_M (inv_pos.mpr (ha n)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (ha n).ne', one_mul, mul_comm (a (n : ℕ))⁻¹ M'] at hmul
    have hAc_sum : Summable ((I \ A).indicator s) := by
      rw [← summable_subtype_iff_indicator]
      exact (Filter.mem_summableFilter_iff.mp hA).comp_injective
        (Set.inclusion_injective (s := I \ A) (t := Aᶜ) fun _ hn ↦ hn.2)
    have hI_le : ∀ n : ℕ,
        0 ≤ I.indicator s n ∧
          I.indicator s n ≤ (I ∩ A).indicator s n + (I \ A).indicator s n := by
      intro n
      refine ⟨Set.indicator_nonneg (fun k _ ↦ hs0 k) n, ?_⟩
      by_cases hnI : n ∈ I <;> by_cases hnA : n ∈ A <;> simp [hnI, hnA]
    exact summable_subtype_iff_indicator.mpr
      ((hIA_sum.add hAc_sum).of_nonneg_of_le (fun n ↦ (hI_le n).1) (fun n ↦ (hI_le n).2))

/-- Bounded-above formulation of `isPAdmissible_one_summableFilter_iff`. -/
theorem isPAdmissible_one_summableFilter_iff_bddAbove {s a : ℕ → ℝ}
    (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ k, 0 < a k) :
    IsPAdmissible (Filter.summableFilter s) 1 a ↔
      ∃ A ∈ Filter.summableFilter s, BddAbove ((fun n ↦ a n * s n) '' A) := by
  rw [isPAdmissible_one_summableFilter_iff hs ha]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  simp [BddAbove, upperBounds, Set.Nonempty]

/-- **Dominance by `Filter.summableFilter` for `(F, 1)`-admissibility**: for positive reals
`a : ℕ → ℝ`, `a` is `(F, 1)`-admissible if and only if
`F ≤ Filter.summableFilter (fun n ↦ (a n)⁻¹)`. -/
theorem isPAdmissible_one_iff_le_summableFilter {F : Filter ℕ} {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) :
    IsPAdmissible F 1 a ↔ F ≤ Filter.summableFilter (fun n ↦ (a n)⁻¹) := by
  rw [isPAdmissible_iff_le_summableFilter]
  simp [ha, Real.rpow_neg_one]

/-- When `∑ (a n)⁻¹ = ∞`, the summable filter `Filter.summableFilter (fun n ↦ (a n)⁻¹)` is
free. -/
theorem isFree_summableFilter_inv_of_not_summable {a : ℕ → ℝ}
    (hdiv : ¬ Summable (fun n : ℕ ↦ (a n)⁻¹)) :
    (Filter.summableFilter (fun n ↦ (a n)⁻¹)).IsFree :=
  Filter.isFree_summableFilter_iff.mpr hdiv

/-- **Dominance consequence for filter bases**: if `u` is an
`F`-basis of a real Banach space `X` with continuous coordinate functionals for a free filter `F`,
then `F ≤ Filter.summableFilter (fun n ↦ ‖hu.partialSumCLM hcont n‖⁻¹)`. -/
theorem le_summableFilter_inv_norm_partialSumCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Filter ℕ} (hF : F.IsFree) {u : ℕ → X} (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ) F u)
    (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)) :
    F ≤ Filter.summableFilter (fun n ↦ ‖hu.partialSumCLM hcont n‖⁻¹) :=
  (isPAdmissible_one_iff_le_summableFilter
    (fun n ↦ zero_lt_one.trans_le (hu.one_le_norm_partialSumCLM hF hcont n))).mp
    (isPAdmissible_one_norm_partialSumCLM hF hu hcont)

end SummableFilterCriteria

/-! ### 2. Abstract characterization of partial-sum operator norms -/

section AbstractNormRealization

/-- **Global characterization of realizable partial-sum operator norms**:
for a sequence `a : ℕ → ℝ` with `1 < a n` for all `n`, the following are equivalent:
1. `∑ (a n)⁻¹` diverges;
2. there exist a free filter `F`, an infinite-dimensional real Banach space `X`, and an `F`-basis
   of `X` with continuous coordinate functionals and partial sum norms `a n`;
3. for `s n = (a n)⁻¹`, there exists an `F^s`-basis of `ℓ₁(ℕ, ℝ)` with continuous coordinate
   functionals and partial sum norms `a n`. -/
theorem exists_isFilterBasis_norm_partialSumCLM_tfae (a : ℕ → ℝ) (ha : ∀ n, 1 < a n) :
    List.TFAE
      [¬ Summable (fun n : ℕ ↦ (a n)⁻¹),
       ∃ (F : Filter ℕ), F.IsFree ∧
         ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
           CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
           ∃ (u : ℕ → X) (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ) F u)
             (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
             ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n,
       ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1)
         (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ)
           (Filter.summableFilter (fun n ↦ (a n)⁻¹)) u)
         (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
         ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = a n] := by
  tfae_have 3 → 2 := by
    rintro ⟨u, hu, hcont, hnorm⟩
    have hNeBot : (Filter.summableFilter (fun n ↦ (a n)⁻¹)).NeBot := by
      refine Filter.neBot_iff.mpr fun hbot ↦ ?_
      have ht0 : Filter.Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (0 : ℝ) • u k)
          (Filter.summableFilter (fun n ↦ (a n)⁻¹)) (𝓝 0) := by
        rw [hbot]; exact tendsto_bot
      have ht1 : Filter.Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (1 : ℝ) • u k)
          (Filter.summableFilter (fun n ↦ (a n)⁻¹)) (𝓝 0) := by
        rw [hbot]; exact tendsto_bot
      have h01 := congrFun ((hu.coordFun_unique ht0).trans (hu.coordFun_unique ht1).symm) 0
      exact zero_ne_one h01
    have hF : (Filter.summableFilter (fun n ↦ (a n)⁻¹)).IsFree :=
      Filter.isFree_iff.mpr ⟨hNeBot, Filter.summableFilter_le_cofinite _⟩
    exact ⟨Filter.summableFilter (fun n ↦ (a n)⁻¹), hF, lp (fun _ : ℕ ↦ ℝ) 1, inferInstance,
      inferInstance, inferInstance, hu.not_finiteDimensional hF, u, hu, hcont, hnorm⟩
  tfae_have 2 → 1 := by
    rintro ⟨F, hF, X, _, _, hComp, _, u, hu, hcont, hnorm⟩
    have hadm : IsPAdmissible F 1 a := by
      simpa only [hnorm] using isPAdmissible_one_norm_partialSumCLM hF hu hcont
    have : F.NeBot := hF.neBot
    have hdiv_univ :=
      (isPAdmissible_one_iff.mp hadm).2 Set.univ (Filter.isPositiveSet_univ F)
    intro hsum
    exact hdiv_univ (hsum.comp_injective Subtype.coe_injective)
  tfae_have 1 → 3 := fun hdiv ↦ by
    have hF := isFree_summableFilter_inv_of_not_summable hdiv
    have hadm : IsPAdmissible (Filter.summableFilter (fun n ↦ (a n)⁻¹)) 1 a :=
      (isPAdmissible_one_iff_le_summableFilter
        (fun n ↦ zero_lt_one.trans (ha n))).mpr le_rfl
    exact exists_isFilterBasis_norm_partialSumCLM_lp (p := 1) ENNReal.one_ne_top hF ha
      (by simpa using hadm)
  tfae_finish

end AbstractNormRealization

/-! ### 3. Slow filters and concrete witnesses -/

section SlowFilters

/-- A filter `F` on `ℕ` is *slow* (`IsSlowFilter`) if it is free and analytic, and for every
`(F, 1)`-admissible sequence `a : ℕ → ℝ` bounded below by `1`, `a n / √(n + 1)` comes arbitrarily
close to `0`. -/
def IsSlowFilter (F : Filter ℕ) : Prop :=
  F.IsFree ∧ F.IsAnalytic ∧
    ∀ a : ℕ → ℝ, (∀ n, 1 ≤ a n) → IsPAdmissible F 1 a →
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1) < ε

/-- Definitional unfolding of `IsSlowFilter`. -/
lemma isSlowFilter_def (F : Filter ℕ) :
    IsSlowFilter F = (F.IsFree ∧ F.IsAnalytic ∧
      ∀ a : ℕ → ℝ, (∀ n, 1 ≤ a n) → IsPAdmissible F 1 a →
        ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1) < ε) :=
  rfl

/-- Logical equivalence unfolding `IsSlowFilter`. -/
@[simp, grind =]
lemma isSlowFilter_iff {F : Filter ℕ} :
    IsSlowFilter F ↔ F.IsFree ∧ F.IsAnalytic ∧
      ∀ a : ℕ → ℝ, (∀ n, 1 ≤ a n) → IsPAdmissible F 1 a →
        ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1) < ε :=
  Iff.rfl

/-- Infimum formulation of `IsSlowFilter`: `F` is slow iff it is free and analytic, and for every
`(F, 1)`-admissible sequence `a ≥ 1`, `⨅ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1) = 0`. -/
theorem isSlowFilter_iff_iInf_eq_zero {F : Filter ℕ} :
    IsSlowFilter F ↔ F.IsFree ∧ F.IsAnalytic ∧
      ∀ a : ℕ → ℝ, (∀ n, 1 ≤ a n) → IsPAdmissible F 1 a →
        (⨅ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1)) = 0 := by
  rw [isSlowFilter_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun a ha1 _ ↦ ?_
  have hnonneg : ∀ n : ℕ, 0 ≤ a n / Real.sqrt ((n : ℝ) + 1) := fun n ↦
    div_nonneg (zero_le_one.trans (ha1 n)) (Real.sqrt_nonneg _)
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ a n / Real.sqrt ((n : ℝ) + 1))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  constructor
  · intro h
    refine le_antisymm ?_ (le_ciInf hnonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := h ε hε
    exact (ciInf_le hbdd n).trans (by linarith)
  · intro hiInf ε hε
    exact exists_lt_of_ciInf_lt (hiInf.symm ▸ hε)

/-- Every slow filter is free. -/
lemma IsSlowFilter.isFree {F : Filter ℕ} (hF : IsSlowFilter F) : F.IsFree :=
  hF.1

/-- Every slow filter is analytic. -/
lemma IsSlowFilter.isAnalytic {F : Filter ℕ} (hF : IsSlowFilter F) : F.IsAnalytic :=
  hF.2.1

/-- Extracting arbitrarily small ratios `a n / Real.sqrt ((n : ℝ) + 1) < ε` from a slow filter
and an `(F, 1)`-admissible sequence `a ≥ 1`. -/
lemma IsSlowFilter.exists_div_sqrt_lt {F : Filter ℕ} (hF : IsSlowFilter F)
    {a : ℕ → ℝ} (ha1 : ∀ n, 1 ≤ a n) (hadm : IsPAdmissible F 1 a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, a n / Real.sqrt ((n : ℝ) + 1) < ε :=
  hF.2.2 a ha1 hadm ε hε

/-- **Power-series slow filters**: for `0 < α < 1 / 2`, the summable filter
`Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))` is slow. -/
theorem isSlowFilter_summableFilter_nat_rpow_neg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    IsSlowFilter (Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))) := by
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-α)
  have hF : (Filter.summableFilter s).IsFree :=
    Filter.summableFilter_nat_rpow_neg_isFree hα₀ (by linarith)
  refine isSlowFilter_iff.mpr ⟨hF, Filter.isAnalytic_summableFilter s, fun a ha1 hadm ε hε ↦ ?_⟩
  have hs : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)⟩
  obtain ⟨A, hA, M, hM⟩ :=
    (isPAdmissible_one_summableFilter_iff hs (fun n ↦ zero_lt_one.trans_le (ha1 n))).mp hadm
  let M' : ℝ := max M 1
  have hβ : 0 < 1 / 2 - α := by linarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M' * ((n : ℝ) + 1) ^ (-(1 / 2 - α)))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := M')).mul
      ((tendsto_rpow_neg_atTop hβ).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hmem_atTop : {n : ℕ | M' * ((n : ℝ) + 1) ^ (-(1 / 2 - α)) < ε} ∈ Filter.atTop :=
    hlim.eventually (Iio_mem_nhds hε)
  have hmem_inter : A ∩ {n : ℕ | M' * ((n : ℝ) + 1) ^ (-(1 / 2 - α)) < ε} ∈
      Filter.summableFilter s :=
    Filter.inter_mem hA (hF.le_atTop hmem_atTop)
  have : (Filter.summableFilter s).NeBot := hF.neBot
  obtain ⟨n, hnA, hn_lt⟩ := Filter.nonempty_of_mem hmem_inter
  refine ⟨n, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha_le : a n ≤ M' * ((n : ℝ) + 1) ^ α := by
    have hmul : a n * s n ≤ M' := (hM n hnA).trans (le_max_left _ _)
    have hmul' := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le α)
    rwa [mul_assoc, show s n * ((n : ℝ) + 1) ^ α = 1 from by
      dsimp only [s]
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero], mul_one] at hmul'
  have hdiv_le : a n / Real.sqrt ((n : ℝ) + 1) ≤ M' * ((n : ℝ) + 1) ^ (-(1 / 2 - α)) := by
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn_pos
    calc a n / Real.sqrt ((n : ℝ) + 1)
        ≤ (M' * ((n : ℝ) + 1) ^ α) / Real.sqrt ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right ha_le hsqrt_pos.le
      _ = M' * (((n : ℝ) + 1) ^ α * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hn_pos.le, mul_assoc]
      _ = M' * ((n : ℝ) + 1) ^ (-(1 / 2 - α)) := by
          rw [← Real.rpow_add hn_pos]
          congr 2
          ring
  exact hdiv_le.trans_lt hn_lt

/-- Positive concrete witness: `Filter.summableFilter (fun n ↦ (n + 1) ^ (-(1 / 3)))` is slow. -/
theorem isSlowFilter_summableFilter_nat_rpow_neg_third :
    IsSlowFilter (Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ)))) :=
  isSlowFilter_summableFilter_nat_rpow_neg (by norm_num) (by norm_num)

/-- Positive concrete witness: `Filter.cofinite` on `ℕ` is a slow filter. -/
theorem isSlowFilter_cofinite : IsSlowFilter (Filter.cofinite : Filter ℕ) := by
  refine isSlowFilter_iff.mpr
    ⟨Filter.isFree_cofinite, Filter.isAnalytic_cofinite, fun a ha1 hadm ε hε ↦ ?_⟩
  rw [← Filter.summableFilter_const_one_eq_cofinite] at hadm
  obtain ⟨A, hA, M, hM⟩ := (isPAdmissible_one_summableFilter_iff
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun n ↦ zero_lt_one.trans_le (ha1 n))).mp hadm
  rw [Filter.summableFilter_const_one_eq_cofinite, Nat.cofinite_eq_atTop,
    Filter.mem_atTop_sets] at hA
  obtain ⟨N, hN⟩ := hA
  let M' : ℝ := max M 1
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M' / Real.sqrt ((n : ℝ) + 1))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
      (tendsto_const_nhds (x := M')).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max N k, ?_⟩
  have han : a (max N k) ≤ M' := by
    have h1 := hM (max N k) (hN (max N k) (le_max_left _ _))
    rw [mul_one] at h1
    exact h1.trans (le_max_left _ _)
  have hsqrt_pos : 0 < Real.sqrt (((max N k : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact (div_le_div_of_nonneg_right han hsqrt_pos.le).trans_lt (hk (max N k) (le_max_right _ _))

/-- Negative sharpness witness: for `1 / 2 ≤ α`,
`Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))` is not slow, witnessed by
`a n = ((n : ℝ) + 1) ^ α`. -/
theorem not_isSlowFilter_summableFilter_nat_rpow_neg {α : ℝ} (hα₀ : 1 / 2 ≤ α) :
    ¬ IsSlowFilter (Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))) := by
  intro hslow
  let F := Filter.summableFilter (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α))
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ α
  have ha1 : ∀ n : ℕ, 1 ≤ a n := fun n ↦
    Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by linarith)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ zero_lt_one.trans_le (ha1 n)
  have hadm : IsPAdmissible F 1 a := by
    refine (isPAdmissible_one_iff_le_summableFilter ha_pos).mpr ?_
    have heq : (fun n : ℕ ↦ (a n)⁻¹) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α) := by
      ext n
      exact (Real.rpow_neg (by positivity) α).symm
    rw [heq]
  obtain ⟨n, hn⟩ := hslow.exists_div_sqrt_lt ha1 hadm (by norm_num : (0 : ℝ) < 1 / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hge : 1 ≤ a n / Real.sqrt ((n : ℝ) + 1) := by
    have hdiv : a n / Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (α - 1 / 2) := by
      dsimp only [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    rw [hdiv]
    exact Real.one_le_rpow hn1 (by linarith)
  linarith

/-- Negative witness: the harmonic summable filter on `ℕ` is not slow (`a n = n + 1`). -/
theorem not_isSlowFilter_summableFilter_harmonic :
    ¬ IsSlowFilter (Filter.summableFilter (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) := by
  have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 : ℝ) := by
    ext n
    rw [Real.rpow_neg_one, one_div]
  rw [heq]
  exact not_isSlowFilter_summableFilter_nat_rpow_neg (by norm_num)

/-- Negative non-analyticity witness: `Filter.hyperfilter ℕ` is not slow. -/
theorem not_isSlowFilter_hyperfilter_nat :
    ¬ IsSlowFilter ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) :=
  fun h ↦ Filter.not_isAnalytic_hyperfilter_nat h.isAnalytic

end SlowFilters

/-! ### 4. Pisier's space has no slow-filter basis & sharpness -/

section PisierAndSharpness

/-- **Non-existence for slow-filter bases (under standard Lean axioms)**: any real Banach space `X`
satisfying a square-root projection lower bound
(`PaperLib.NormedSpace.HasSqrtProjectionLowerBound ℝ X`) admits no `F`-basis for any slow filter `F`
on `ℕ`. -/
theorem no_isSlowFilter_basis_of_hasSqrtProjectionLowerBound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : PaperLib.NormedSpace.HasSqrtProjectionLowerBound ℝ X) {F : Filter ℕ} (hF : IsSlowFilter F)
    (u : ℕ → X) : ¬ NormedSpace.IsFilterBasis (𝕜 := ℝ) F u := by
  intro hu
  obtain ⟨δ, hδ_pos, hδ⟩ := PaperLib.NormedSpace.hasSqrtProjectionLowerBound_iff.mp hX
  have hcont : ∀ k : ℕ, Continuous (hu.coordLinear k) :=
    hu.continuous_coordLinear_of_isAnalytic hF.isFree hF.isAnalytic
  let a : ℕ → ℝ := fun n ↦ ‖hu.partialSumCLM hcont n‖
  have ha1 : ∀ n : ℕ, 1 ≤ a n := fun n ↦ hu.one_le_norm_partialSumCLM hF.isFree hcont n
  have hadm : IsPAdmissible F 1 a := isPAdmissible_one_norm_partialSumCLM hF.isFree hu hcont
  obtain ⟨n, hn⟩ := hF.exists_div_sqrt_lt ha1 hadm hδ_pos
  have hproj := hδ (hu.partialSumCLM hcont n)
    (hu.isIdempotentElem_partialSumCLM hF.isFree hcont n)
    (hu.finiteDimensional_range_partialSumCLM hF.isFree hcont n)
  rw [hu.finrank_range_partialSumCLM hF.isFree hcont n, Nat.cast_add, Nat.cast_one] at hproj
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlt : a n < δ * Real.sqrt ((n : ℝ) + 1) := (div_lt_iff₀ hsqrt_pos).mp hn
  linarith

/-- **Non-existence of slow-filter bases**: there exists an
infinite-dimensional separable real Banach space `X` admitting no `F`-basis for any slow filter
`F` on `ℕ`. -/
theorem exists_separable_banach_no_isSlowFilter_basis :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        ∀ (F : Filter ℕ), IsSlowFilter F → ∀ (u : ℕ → X),
          ¬ NormedSpace.IsFilterBasis (𝕜 := ℝ) F u := by
  obtain ⟨X, _, _, hComp, hSep, hInf, hHas⟩ :=
    PaperLib.NormedSpace.pisier_exists_separable_banach_sqrt_projection_lower_bound
  exact ⟨X, inferInstance, inferInstance, hComp, hSep, hInf, fun F hF u ↦
    no_isSlowFilter_basis_of_hasSqrtProjectionLowerBound
      (PaperLib.NormedSpace.hasSqrtProjectionLowerBound_iff.mpr hHas) hF u⟩

/-- **Kadec–Snobar projection bound** (Section 5 remark): every infinite-dimensional real
normed space `X` admits, for every `n : ℕ`, a continuous idempotent linear projection
`P : X →L[ℝ] X` onto an `n`-dimensional subspace with `‖P‖ ≤ √n`. -/
theorem exists_finiteRank_idempotent_norm_le_sqrt_finrank
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X)
    (n : ℕ) :
    ∃ P : X →L[ℝ] X, IsIdempotentElem P ∧
      FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) ∧
      Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) = n ∧
      ‖P‖ ≤ Real.sqrt n :=
  PaperLib.NormedSpace.exists_finiteRank_idempotent_norm_le_sqrt_finrank hX n

/-- **Kadec–Snobar sharpness for arbitrary super-`√n` growth** (Section 5 remark): for any
function `g : ℕ → ℝ` dominating every positive scalar multiple of `√n` at some `n`
(`∀ C > 0, ∃ n, C * √n < g n`), no infinite-dimensional real normed space admits `δ > 0`
satisfying `δ * g (finrank ℝ (range ↑P)) ≤ ‖P‖` for all finite-rank projections `P`. -/
theorem not_exists_projection_lower_bound_gt_sqrt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X)
    {g : ℕ → ℝ} (hg : ∀ C : ℝ, 0 < C → ∃ n : ℕ, C * Real.sqrt n < g n) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ P : X →L[ℝ] X, IsIdempotentElem P →
        FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) →
        δ * g (Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X))) ≤ ‖P‖ :=
  PaperLib.NormedSpace.not_exists_pos_mul_finiteRank_idempotent_growth_gt_sqrt hX hg

/-- **Kadec–Snobar sharpness** (Section 5 remark): for any `α > 1 / 2`, no infinite-dimensional
real normed space admits `δ > 0` such that `δ * (finrank ℝ (range ↑P)) ^ α ≤ ‖P‖` for all
finite-rank continuous idempotent projections `P`. -/
theorem not_exists_rpow_gt_half_projection_lower_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X)
    {α : ℝ} (hα : 1 / 2 < α) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ P : X →L[ℝ] X, IsIdempotentElem P →
        FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) →
        δ * ((Module.finrank ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) : ℝ) ^ α) ≤ ‖P‖ := by
  refine PaperLib.NormedSpace.not_exists_pos_mul_finiteRank_idempotent_growth_gt_sqrt
    (g := fun n ↦ (n : ℝ) ^ α) hX fun C hC ↦ ?_
  have hβ : 0 < α - 1 / 2 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hnC⟩ :=
    ((Filter.eventually_ge_atTop (1 : ℕ)).and (htend.eventually_gt_atTop C)).exists
  refine ⟨n, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow : (n : ℝ) ^ (α - 1 / 2) * Real.sqrt (n : ℝ) = (n : ℝ) ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1
    ring
  calc C * Real.sqrt (n : ℝ)
      < (n : ℝ) ^ (α - 1 / 2) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hnC hsqrt_pos
    _ = (n : ℝ) ^ α := hrpow

/-- **`ℓ₁` slow-filter basis realization witness (under standard Lean axioms)**: the slow filter
`F = Filter.summableFilter (fun n ↦ (n + 1) ^ (-(1 / 3)))` admits an `F`-basis of `ℓ₁(ℕ, ℝ)`
with continuous coordinate functionals and partial sum norms `((n : ℝ) + 2) ^ (1 / 3 : ℝ)`. -/
theorem exists_isSlowFilter_and_isFilterBasis_lp_one :
    ∃ (F : Filter ℕ), IsSlowFilter F ∧
      ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = ((n : ℝ) + 2) ^ ((1 : ℝ) / 3) := by
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))
  let F : Filter ℕ := Filter.summableFilter s
  have hF_slow : IsSlowFilter F := isSlowFilter_summableFilter_nat_rpow_neg_third
  have hF_free : F.IsFree := hF_slow.isFree
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) ^ ((1 : ℝ) / 3)
  have ha1 : ∀ n : ℕ, 1 < a n := fun n ↦
    Real.one_lt_rpow (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by norm_num)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ zero_lt_one.trans (ha1 n)
  have hs : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)⟩
  have hadm : IsPAdmissible F 1 a := by
    refine (isPAdmissible_one_summableFilter_iff hs ha_pos).mpr
      ⟨Set.univ, Filter.univ_mem, (2 : ℝ) ^ ((1 : ℝ) / 3), fun n _ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hrpow_le : a n ≤ (2 * ((n : ℝ) + 1)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at hrpow_le
    calc a n * s n
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 3)) * s n :=
          mul_le_mul_of_nonneg_right hrpow_le (hs n).1
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (((n : ℝ) + 1) ^ ((1 : ℝ) / 3) * s n) := mul_assoc _ _ _
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
          dsimp only [s]
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  refine ⟨F, hF_slow, ?_⟩
  have hadm' : IsPAdmissible F (1 : ℝ≥0∞).toReal a := by simpa using hadm
  exact exists_isFilterBasis_norm_partialSumCLM_lp (p := 1) ENNReal.one_ne_top hF_free ha1 hadm'

/-- **`ℓ₂` slow-filter basis witness (under standard Lean axioms)**: `Filter.cofinite` is slow and
admits an `F`-basis of `ℓ₂(ℕ, ℝ)` with continuous coordinate functionals and partial sum norms
`1`. -/
theorem exists_isSlowFilter_and_isFilterBasis_lp_two :
    ∃ (F : Filter ℕ), IsSlowFilter F ∧
      ∃ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ) F u)
        (hcont : ∀ k : ℕ, Continuous (hu.coordLinear k)),
        ∀ n : ℕ, ‖hu.partialSumCLM hcont n‖ = 1 :=
  ⟨Filter.cofinite, isSlowFilter_cofinite, by
    rw [Nat.cofinite_eq_atTop]
    exact NormedSpace.exists_isFilterBasis_atTop_lp_two⟩

/-- **Slow-filter norm growth obstruction (under standard Lean axioms)**: no slow filter admits an
`F`-basis in any real Banach space `X` with partial sum operator norms `‖S_n‖ = n + 2`. -/
theorem not_isFilterBasis_norm_partialSumCLM_nat_add_two_of_isSlowFilter
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Filter ℕ} (hF : IsSlowFilter F) (u : ℕ → X) (hu : NormedSpace.IsFilterBasis (𝕜 := ℝ) F u) :
    ¬ ∀ n : ℕ, ‖hu.partialSumCLM
        (hu.continuous_coordLinear_of_isAnalytic hF.isFree hF.isAnalytic) n‖ = (n : ℝ) + 2 := by
  intro hnorm
  have hcont := hu.continuous_coordLinear_of_isAnalytic hF.isFree hF.isAnalytic
  have hadm : IsPAdmissible F 1 (fun n : ℕ ↦ (n : ℝ) + 2) := by
    simpa only [hnorm] using isPAdmissible_one_norm_partialSumCLM hF.isFree hu hcont
  obtain ⟨n, hn⟩ := hF.exists_div_sqrt_lt
    (a := fun n : ℕ ↦ (n : ℝ) + 2)
    (fun n ↦ by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    hadm one_pos
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hle : (n : ℝ) + 2 < Real.sqrt ((n : ℝ) + 1) := (div_lt_one hsqrt_pos).mp hn
  have hsq : ((n : ℝ) + 2) ^ 2 < (n : ℝ) + 1 := by
    have hpow := pow_lt_pow_left₀ hle (by positivity) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hpow
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

end PisierAndSharpness

end Papers.arxiv_2509_20002
