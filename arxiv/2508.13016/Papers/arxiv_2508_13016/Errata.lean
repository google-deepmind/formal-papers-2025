module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.Defs
public import Papers.arxiv_2508_13016.AchievementTopology
public import Papers.arxiv_2508_13016.Dyadic
import Papers.arxiv_2508_13016.General
import Papers.arxiv_2508_13016.CardinalityInvariant

/-!
# Boundary Counterexamples for Omitted Hypotheses

This module records machine-checked boundary examples on the canonical sequence and range carriers
for the three hypotheses omitted in the compiled statements of `arXiv:2508.13016v1`
(`Bounded-ranges-of-cardinal-functions-FIN.tex`):

## Main declarations

- `counterexample_unrepaired_sec5_example`: `consSeq (4 / 3) dyadicSeq` satisfies
  `IsPositiveAntitone` and `¬ isDyadicReal (4 / 3)`, yet `1 ∉ cis (consSeq (4 / 3) dyadicSeq)`.
- `not_forall_unrepaired_sec5_example`: refutation of the universal claim of the Section 5 Example
  without `a < 1`.
- `counterexample_unrepaired_niematrojkitojestszostka`: `dyadicSeq` witnesses that `M = {1, 2}`
  belongs to `I1Class`, is bounded, and excludes `3, …, m` for every `m ≥ 3`, yet contains no
  element `≥ 2m`.
- `not_forall_unrepaired_niematrojkitojestszostka`: refutation of the universal quantification
  without `M ≠ {1, 2}` at `m = 3`.
- `counterexample_unrepaired_niematrojkitojestszostka_m2`: `{1, 2, 3} ∈ I1Class` at `m = 2`,
  showing `3 ≤ m` is also required in `exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`.
- `not_forall_unrepaired_thm_one_union_A`: refutation of `{1} ∪ A ∉ FClass` when `A = ∅` is allowed
  at `k = 4`.
- `counterexample_unrepaired_subset_notMem_FClass_cor`: `{1}` satisfies all three subset conditions
  of the finite-range exclusion corollary yet belongs to `FClass`.

## Source correspondence

- Section 5, Example 5.4 (`Bounded-ranges-of-cardinal-functions-FIN.tex:635`, unlabelled in TeX);
  repaired in `Papers.arxiv_2508_13016.CardinalityInvariant`
  (`one_mem_cis_consSeq_dyadicSeq_of_not_dyadic`).
- Section 6, Corollary 6.12 (`Bounded-ranges-of-cardinal-functions-FIN.tex:985`); repaired in
  `Papers.arxiv_2508_13016.IntervalUnions` (`exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`).
- Section 8, Theorem 8.2 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1449`) and Corollary 8.3
  (`Bounded-ranges-of-cardinal-functions-FIN.tex:1473`); repaired in
  `Papers.arxiv_2508_13016.FiniteCantor` (`insert_one_notMem_FClass_of_subset_Icc`,
  `notMem_FClass_of_subset_insert_Icc`, `subset_notMem_FClass_cor`).
-/

namespace Papers.arxiv_2508_13016

public section

/-- Boundary example for the unrepaired statement of the Section 5 Example (TeX line 635): taking
`a = 4 / 3` gives a positive nonincreasing summable sequence `consSeq (4 / 3) dyadicSeq` with
non-dyadic first term `4 / 3` and tail `1 / 2 ^ (n + 1)`, yet `1 ∉ cis (consSeq (4 / 3) dyadicSeq)`
because `cardinalRange (consSeq (4 / 3) dyadicSeq) = {1, 2}` while
`cardinalFun (consSeq 1 (consSeq (4 / 3) dyadicSeq)) (3 / 2) = 3`. -/
theorem counterexample_unrepaired_sec5_example :
    IsPositiveAntitone (consSeq (4 / 3 : ℝ) dyadicSeq) ∧
      ¬ isDyadicReal (4 / 3 : ℝ) ∧
      (1 : ℝ) ∉ cis (consSeq (4 / 3 : ℝ) dyadicSeq) := by
  refine ⟨?_, ?_, ?_⟩
  · refine isPositiveAntitone_iff.mpr ⟨fun n ↦ ?_, ?_, summable_consSeq_iff.mpr summable_dyadicSeq⟩
    · cases n with
      | zero => rw [consSeq_zero]; norm_num
      | succ k => rw [consSeq_succ]; exact dyadicSeq_pos k
    · refine antitone_nat_of_succ_le fun n ↦ ?_
      cases n with
      | zero => rw [consSeq_zero, consSeq_succ, dyadicSeq_apply]; norm_num
      | succ k => rw [consSeq_succ, consSeq_succ]; exact dyadicSeq_antitone (Nat.le_succ k)
  · intro hd
    have h13 : isDyadicReal (1 / 3 : ℝ) := by
      have hsub := isDyadicReal_sub hd isDyadicReal_one
      rwa [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at hsub
    exact not_isDyadicReal_one_third h13
  · intro hmem
    have hrng_eq := (mem_cis_iff.mp hmem).2
    have hgt : ∑' n, dyadicSeq n < (4 / 3 : ℝ) := by rw [tsum_dyadicSeq]; norm_num
    have hx0 : ∀ n, 0 ≤ consSeq (4 / 3 : ℝ) dyadicSeq n := fun n ↦ by
      cases n with
      | zero => rw [consSeq_zero]; norm_num
      | succ k => rw [consSeq_succ]; exact dyadicSeq_nonneg k
    have hrng_base : cardinalRange (consSeq (4 / 3 : ℝ) dyadicSeq) = ({1, 2} : Set Cardinal) := by
      rw [cardinalRange_consSeq_eq_of_gt_tsum dyadicSeq_nonneg summable_dyadicSeq hgt,
        cardinalRange_dyadicSeq]
    have hcf : cardinalFun (consSeq 1 (consSeq (4 / 3 : ℝ) dyadicSeq)) (3 / 2 : ℝ) = 3 := by
      have hxs : Summable (consSeq (4 / 3 : ℝ) dyadicSeq) :=
        summable_consSeq_iff.mpr summable_dyadicSeq
      rw [cardinalFun_consSeq one_ne_zero hxs,
        cardinalFun_consSeq (by norm_num) summable_dyadicSeq,
        cardinalFun_consSeq (by norm_num) summable_dyadicSeq]
      have h0 : cardinalFun dyadicSeq (3 / 2 : ℝ) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        rw [achievementSet_dyadicSeq] at hm; linarith [hm.2]
      have h1 : cardinalFun dyadicSeq ((3 / 2 : ℝ) - 4 / 3) = 1 := by
        have hnd : ¬ isDyadicReal ((3 / 2 : ℝ) - 4 / 3) := by
          intro hd
          have hd2 : isDyadicReal (2 * ((3 / 2 : ℝ) - 4 / 3)) := isDyadicReal_mul_two hd
          have hsub : isDyadicReal (1 - 2 * ((3 / 2 : ℝ) - 4 / 3)) :=
            isDyadicReal_sub isDyadicReal_one hd2
          rw [show (1 : ℝ) - 2 * (3 / 2 - 4 / 3) = 2 / 3 by norm_num] at hsub
          exact not_isDyadicReal_one_third (by
            simpa [show (2 / 3 : ℝ) / 2 = 1 / 3 by norm_num] using isDyadicReal_div_two hsub)
        exact cardinalFun_dyadicSeq_of_not_dyadic ⟨by norm_num, by norm_num⟩ hnd
      have h2 : cardinalFun dyadicSeq ((3 / 2 : ℝ) - 1) = 2 := by
        have hd : isDyadicReal ((3 / 2 : ℝ) - 1) := by
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
          exact isDyadicReal_div_two isDyadicReal_one
        exact cardinalFun_dyadicSeq_of_dyadic ⟨by norm_num, by norm_num⟩ hd
      have h3 : cardinalFun dyadicSeq ((3 / 2 : ℝ) - 1 - 4 / 3) = 0 :=
        cardinalFun_eq_zero_of_notMem fun hm ↦ by
          rw [achievementSet_dyadicSeq] at hm; linarith [hm.1]
      rw [h0, h1, h2, h3]; norm_num
    have hach : (3 / 2 : ℝ) ∈ achievementSet (consSeq 1 (consSeq (4 / 3 : ℝ) dyadicSeq)) := by
      rw [achievementSet_consSeq one_ne_zero (summable_consSeq_iff.mpr summable_dyadicSeq)]
      refine Or.inr ⟨1 / 2, ?_, by norm_num⟩
      rw [achievementSet_consSeq (by norm_num) summable_dyadicSeq]
      exact Or.inl (achievementSet_dyadicSeq ▸ ⟨by norm_num, by norm_num⟩)
    have h3mem : (3 : Cardinal) ∈ cardinalRange (consSeq 1 (consSeq (4 / 3 : ℝ) dyadicSeq)) :=
      hcf ▸ mem_cardinalRange_iff.mpr ⟨3 / 2, hach, rfl⟩
    rw [hrng_eq, hrng_base, Set.mem_insert_iff, Set.mem_singleton_iff] at h3mem
    rcases h3mem with h31 | h32
    · norm_num at h31
    · norm_num at h32

/-- Without the hypothesis `a < 1`, it is not true that every positive nonincreasing sequence
`consSeq a dyadicSeq` with non-dyadic `a` satisfies `1 ∈ cis (consSeq a dyadicSeq)`. -/
theorem not_forall_unrepaired_sec5_example :
    ¬ ∀ a : ℝ, IsPositiveAntitone (consSeq a dyadicSeq) → ¬ isDyadicReal a →
      (1 : ℝ) ∈ cis (consSeq a dyadicSeq) := by
  intro hall
  have hce := counterexample_unrepaired_sec5_example
  exact hce.2.2 (hall (4 / 3) hce.1 hce.2.1)

/-- For every `m ≥ 3`, `dyadicSeq` is a positive nonincreasing summable interval-filling sequence
whose cardinal range `{1, 2}` belongs to `I1Class`, is bounded, and omits every integer in
`[3, m]`, yet contains no element `≥ 2m`. -/
theorem counterexample_unrepaired_niematrojkitojestszostka {m : ℕ} (hm : 3 ≤ m) :
    IsIntervalFilling dyadicSeq ∧
      cardinalRange dyadicSeq ∈ I1Class ∧
      IsBoundedRange (cardinalRange dyadicSeq) ∧
      (∀ j : ℕ, 3 ≤ j → j ≤ m → (j : Cardinal) ∉ cardinalRange dyadicSeq) ∧
      ¬ ∃ c ∈ cardinalRange dyadicSeq, ((2 * m : ℕ) : Cardinal) ≤ c := by
  refine ⟨isIntervalFilling_dyadicSeq, ?_, ?_, ?_, ?_⟩
  · rw [cardinalRange_dyadicSeq]
    exact one_two_mem_I1Class
  · rw [cardinalRange_dyadicSeq, isBoundedRange_iff]
    refine ⟨2, ?_⟩
    rintro c (rfl | rfl) <;> norm_num
  · intro j hj3 _ hmem
    rw [cardinalRange_dyadicSeq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hj1 | hj2
    · have h1 : j = 1 := by exact_mod_cast hj1
      omega
    · have h2 : j = 2 := by exact_mod_cast hj2
      omega
  · rintro ⟨c, hc_mem, hc_ge⟩
    rw [cardinalRange_dyadicSeq, Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
    rcases hc_mem with rfl | rfl
    · have h1 : 2 * m ≤ 1 := by exact_mod_cast hc_ge
      omega
    · have h2 : 2 * m ≤ 2 := by exact_mod_cast hc_ge
      omega

/-- Without the hypothesis `M ≠ {1, 2}`, it is not true that every bounded `M ∈ I1Class` omitting
`3, …, m` (for `m ≥ 3`) contains an element `≥ 2m`. -/
theorem not_forall_unrepaired_niematrojkitojestszostka :
    ¬ ∀ (m : ℕ), 3 ≤ m → ∀ M ∈ I1Class, IsBoundedRange M →
      (∀ j : ℕ, 3 ≤ j → j ≤ m → (j : Cardinal) ∉ M) →
      ∃ c ∈ M, ((2 * m : ℕ) : Cardinal) ≤ c := by
  intro hall
  have hce := counterexample_unrepaired_niematrojkitojestszostka (m := 3) (by omega)
  exact hce.2.2.2.2 (hall 3 (by omega) (cardinalRange dyadicSeq)
    hce.2.1 hce.2.2.1 hce.2.2.2.1)

/-- At `m = 2`, `{1, 2, 3} ∈ I1Class` is bounded, satisfies `M ≠ {1, 2}`, and vacuously omits all
integers `j` with `3 ≤ j ≤ 2`, yet contains no element `≥ 2 * 2 = 4`, showing `3 ≤ m` is also
required in `exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`. -/
theorem counterexample_unrepaired_niematrojkitojestszostka_m2 :
    ({1, 2, 3} : Set Cardinal) ∈ I1Class ∧
      IsBoundedRange ({1, 2, 3} : Set Cardinal) ∧
      ({1, 2, 3} : Set Cardinal) ≠ {1, 2} ∧
      (∀ j : ℕ, 3 ≤ j → j ≤ 2 → (j : Cardinal) ∉ ({1, 2, 3} : Set Cardinal)) ∧
      ¬ ∃ c ∈ ({1, 2, 3} : Set Cardinal), ((2 * 2 : ℕ) : Cardinal) ≤ c := by
  refine ⟨one_two_three_mem_I1Class, isBoundedRange_iff.mpr ⟨3, ?_⟩, ?_, ?_, ?_⟩
  · rintro c (rfl | rfl | rfl) <;> norm_num
  · intro h
    have h3 : (3 : Cardinal) ∈ ({1, 2} : Set Cardinal) := h ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
    norm_num at h3
  · intro j hj3 hj2
    omega
  · rintro ⟨c, hc_mem, hc_ge⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
    rcases hc_mem with rfl | rfl | rfl <;> norm_num at hc_ge

/-- Without the nonemptiness hypothesis `A.Nonempty`, it is not true that `{1} ∪ A ∉ FClass` for
every `k ≥ 4` and every `A ⊆ {k, …, Nat.choose k (k / 2) - 1}`: taking `k = 4` and `A = ∅` gives
`{1} ∈ FClass`. -/
theorem not_forall_unrepaired_thm_one_union_A :
    ¬ ∀ k : ℕ, 4 ≤ k → ∀ A : Set Cardinal,
      A ⊆ {c : Cardinal | ∃ m : ℕ, k ≤ m ∧ m < Nat.choose k (k / 2) ∧ c = m} →
      ({1} ∪ A) ∉ FClass := by
  intro hall
  have h1 : (({1} : Set Cardinal) ∪ ∅) ∈ FClass := by
    rw [Set.union_empty]
    exact singleton_one_mem_FClass
  exact hall 4 le_rfl ∅ (Set.empty_subset _) h1

/-- Without the hypothesis `A ≠ {1}`, the singleton `{1}` is a subset of `{1, 4, 5}`,
`{1, 5, 6, 7, 8, 9}`, and `{1, 6, …, 19}` that belongs to `FClass`. -/
theorem counterexample_unrepaired_subset_notMem_FClass_cor :
    ({1} : Set Cardinal) ⊆ ({1, 4, 5} : Set Cardinal) ∧
      ({1} : Set Cardinal) ⊆ ({1, 5, 6, 7, 8, 9} : Set Cardinal) ∧
      ({1} : Set Cardinal) ⊆ insert (1 : Cardinal)
        {c : Cardinal | ∃ m : ℕ, 6 ≤ m ∧ m ≤ 19 ∧ c = m} ∧
      ({1} : Set Cardinal) ∈ FClass := by
  refine ⟨?_, ?_, ?_, singleton_one_mem_FClass⟩
  · intro c hc; rw [Set.mem_singleton_iff] at hc; simp [hc]
  · intro c hc; rw [Set.mem_singleton_iff] at hc; simp [hc]
  · intro c hc; rw [Set.mem_singleton_iff] at hc; simp [hc]

end

end Papers.arxiv_2508_13016
