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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Papers.arxiv_2508_13016.CardinalityInvariant
import Papers.arxiv_2508_13016.Dyadic
import Papers.arxiv_2508_13016.FiniteCantor
import Papers.arxiv_2508_13016.General
import Papers.arxiv_2508_13016.Kakeya
import Papers.arxiv_2508_13016.Lockers

/-!
# Intervals and Finite Sums of Closed Intervals

This module formalizes Section 6 of Jacek Marchwicki and Błażej Żmija's *Bounded ranges of
cardinal functions* (`arXiv:2508.13016`, lines 726–1011), inside
`namespace Papers.arxiv_2508_13016`:

1. **Superset reduction and presence of `2` in `IClass`**: every set in `IClass` contains a subset
   belonging to `I1Class` (`IClass_subset_supersets_I1Class`), so every bounded set in `IClass`
   contains `2` (`two_mem_or_not_isBoundedRange_of_mem_IClass`,
   `two_mem_of_mem_IClass_of_isBoundedRange`) and `{1, m} ∉ IClass` for `m ≥ 3`
   (`pair_notMem_IClass_of_three_le`).
2. **Products `FClass · I1Class ⊆ IClass`**: `mulFamily_FClass_I1Class_subset_IClass`, giving
   `{1, 2, 4}, {1, 2, 3, 6}, {1, 2, 3, 4, 6} ∈ IClass` and `M ∪ {𝔠} ∈ IClass` for `M ∈ FClass`
   (`union_continuum_mem_IClass_of_mem_FClass`).
3. **Open problem `IClass = FClass · I1Class` and prime sets**: `ProblemIClassEqMulFClassI1Class`,
   primality of `{1}`, `{1, m}` (`m ≥ 2`), `{1, 2, 3}`, `{1, 3, 4}`, `{1, 2, 3, 4}`, non-primality
   of `{1, 2, 4}`, and the prime-set consequence `mem_I1Class_of_isPrimeSet_of_mem_mulFamily` /
   `mem_I1Class_of_problem_of_isPrimeSet`.
4. **Equality `IGt1Class = IClass`**: `IClass_eq_IGt1Class_union_I1Class`,
   `I1Class_subset_IGt1Class`, and `IGt1Class_eq_IClass`.
5. **Separation `IClass ≠ I1Class` and the `2m` lower bound**: repaired general bound
   `exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`, `{1, 2, 4} ∈ IClass \ I1Class`
   (`one_two_four_mem_IClass_diff_I1Class`, `IClass_ne_I1Class`), and exclusion of `{1, 2, 5}`,
   `{1, 2, 6}`, `{1, 2, 4, 5}`, `{1, 2, 5, 6}`, `{1, 2, 5, 7}`, and `{1, 2, 5, 6, 7}` from
   `I1Class`.

## Main declarations

- `Papers.arxiv_2508_13016.exists_antitone_pos_of_mem_IClass`
- `Papers.arxiv_2508_13016.IClass_subset_supersets_I1Class`
- `Papers.arxiv_2508_13016.two_mem_or_not_isBoundedRange_of_mem_IClass`
- `Papers.arxiv_2508_13016.pair_notMem_IClass_of_three_le`
- `Papers.arxiv_2508_13016.two_mem_of_mem_IClass_of_isBoundedRange`
- `Papers.arxiv_2508_13016.mulFamily_FClass_I1Class_subset_IClass`
- `Papers.arxiv_2508_13016.one_two_four_mem_IClass`
- `Papers.arxiv_2508_13016.one_two_three_six_mem_IClass`
- `Papers.arxiv_2508_13016.one_two_three_four_six_mem_IClass`
- `Papers.arxiv_2508_13016.union_continuum_mem_IClass_of_mem_FClass`
- `Papers.arxiv_2508_13016.ProblemIClassEqMulFClassI1Class`
- `Papers.arxiv_2508_13016.mem_I1Class_of_isPrimeSet_of_mem_mulFamily`
- `Papers.arxiv_2508_13016.mem_I1Class_of_problem_of_isPrimeSet`
- `Papers.arxiv_2508_13016.IClass_eq_IGt1Class_union_I1Class`
- `Papers.arxiv_2508_13016.I1Class_subset_IGt1Class`
- `Papers.arxiv_2508_13016.IGt1Class_eq_IClass`
- `Papers.arxiv_2508_13016.exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`
- `Papers.arxiv_2508_13016.one_two_four_notMem_I1Class`
- `Papers.arxiv_2508_13016.one_two_four_mem_IClass_diff_I1Class`
- `Papers.arxiv_2508_13016.IClass_ne_I1Class`

## Source correspondence

- `arXiv:2508.13016`, Section 6 (`ThmMusibycdwojka2`, `CorManyCors`, `CorFI1inI`,
  `ProblemI=FI_1`, `IsPrimeSet` examples and proposition, `CorBasedOnProblem`, `IGt1Class` lemma
  and corollary, `sumaprzedzialowalenieprzedzial`, `niematrojkitojestszostka`, and final
  exclusion corollary).

## Formalization Notes

- Corollary 6.12 (`Bounded-ranges-of-cardinal-functions-FIN.tex:985`, `arXiv:2508.13016v1`)
  requires both the non-geometric assumption `M ≠ {1, 2}` (`M = {1, 2} ∈ I1Class` is bounded and
  disjoint from `{3, ..., m}` for every `m ≥ 3`, yet `max M = 2 < 2m`) and `3 ≤ m` (at `m = 2`,
  `M = {1, 2, 3} ∈ I1Class` satisfies `M ≠ {1, 2}` and vacuously omits `3 ≤ j ≤ 2`, yet
  `max M = 3 < 4`). Formalized with `M ≠ {1, 2}` and `3 ≤ m` in
  `exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc`; see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Positive antitone rearrangement and tail-prefix helpers -/

/-- Every set in `IClass` is realized by a strictly positive, nonincreasing, summable sequence
whose achievement set is a finite union of closed intervals. -/
theorem exists_antitone_pos_of_mem_IClass {M : Set Cardinal} (hM : M ∈ IClass) :
    ∃ x : ℕ → ℝ, IsPositiveAntitone x ∧ IsFiniteUnionIntervals (achievementSet x) ∧
      cardinalRange x = M := by
  obtain ⟨x₀, hx₀0, hx₀s, hI, rfl⟩ := mem_IClass_iff.mp hM
  obtain ⟨s, ⟨p₀, hp₀⟩, hs_lt, hA⟩ := (isFiniteUnionIntervals_def _).mp hI
  have hsub : Set.Icc p₀.1 p₀.2 ⊆ achievementSet x₀ := by
    rw [hA]
    exact Set.subset_biUnion_of_mem (u := fun q : ℝ × ℝ ↦ Set.Icc q.1 q.2) hp₀
  have hinf_A : (achievementSet x₀).Infinite := (Set.Icc_infinite (hs_lt p₀ hp₀)).mono hsub
  have hinf_supp : {n : ℕ | x₀ n ≠ 0}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have : Finite {n : ℕ // x₀ n ≠ 0} := hfin.to_subtype
    rw [achievementSet_def] at hinf_A
    exact hinf_A (Set.finite_range _)
  obtain ⟨y, hy_pos, hy_anti, hy_sum, hy_A, hy_R⟩ :=
    exists_antitone_pos_rearrangement hx₀0 hx₀s hinf_supp
  exact ⟨y, isPositiveAntitone_iff.mpr ⟨hy_pos, hy_anti, hy_sum⟩, hy_A ▸ hI, hy_R⟩

private lemma eq_prependFin_tailSeq (x : ℕ → ℝ) (k : ℕ) :
    x = prependFin (fun i : Fin k ↦ x i.1) (tailSeq k x) := by
  ext n
  by_cases hn : n < k
  · simp [hn]
  · rw [prependFin_ge _ _ (not_lt.mp hn), tailSeq_apply, Nat.sub_add_cancel (not_lt.mp hn)]

private lemma cardinalFun_tailSeq_le {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (k : ℕ) (t : ℝ) :
    cardinalFun (tailSeq k x) t ≤ cardinalFun x t := by
  let v : Fin k → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i : Fin k, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  conv_rhs => rw [eq_prependFin_tailSeq x k]
  rw [cardinalFun_prependFin hv_ne (summable_tailSeq hx.summable) t]
  have hsingle := Finset.single_le_sum
    (f := fun ε : Fin k → Bool ↦ cardinalFun (tailSeq k x)
      (t - ∑ i : Fin k, if ε i then v i else 0))
    (fun _ _ ↦ zero_le) (Finset.mem_univ (fun _ : Fin k ↦ false))
  simpa using hsingle

private lemma cardinalFun_eq_tailSeq_of_lt_prefix {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (k : ℕ) {t : ℝ} (ht : ∀ i < k, t < x i) :
    cardinalFun x t = cardinalFun (tailSeq k x) t := by
  let v : Fin k → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i : Fin k, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  conv_lhs => rw [eq_prependFin_tailSeq x k]
  rw [cardinalFun_prependFin hv_ne (summable_tailSeq hx.summable) t]
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
  · simp
  · intro ε _ hε
    have hex : ∃ i : Fin k, ε i = true := by
      by_contra hall
      push Not at hall
      exact hε (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum_ge : x i₀.1 ≤ ∑ i : Fin k, if ε i then v i else 0 := by
      have hle := Finset.single_le_sum (f := fun i : Fin k ↦ if ε i then v i else 0)
        (fun i _ ↦ by cases ε i <;> simp [v, hx.nonneg]) (Finset.mem_univ i₀)
      simpa [hi₀, v] using hle
    exact cardinalFun_eq_zero_of_notMem fun hmem ↦ by
      have h0 := (achievementSet_subset_Icc (hx.tailSeq k).nonneg (hx.tailSeq k).summable hmem).1
      linarith [ht i₀.1 i₀.2]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### Superset reduction and presence of `2` in bounded ranges of `IClass` -/

/-- Every set in `IClass` is a superset of some set in `I1Class`. -/
theorem IClass_subset_supersets_I1Class :
    IClass ⊆ {M | ∃ M₀ ∈ I1Class, M₀ ⊆ M} := by
  classical
  intro M hM
  obtain ⟨x, hx, hI, rfl⟩ := exists_antitone_pos_of_mem_IClass hM
  obtain ⟨N, hN⟩ := (isFiniteUnionIntervals_iff_eventually_le_tailSum hx).mp hI
  by_cases hall : ∀ n, x n ≤ tailSum x n
  · have hIF : IsIntervalFilling x := isIntervalFilling_iff_le_tailSum.mpr ⟨hx, hall⟩
    exact ⟨cardinalRange x,
      mem_I1Class_iff.mpr ⟨x, hx.nonneg, hx.summable, (isIntervalFilling_iff.mp hIF).2, rfl⟩,
      Set.Subset.rfl⟩
  · push Not at hall
    obtain ⟨n₀, hn₀⟩ := hall
    let bad : Finset ℕ := (Finset.range N).filter fun n ↦ tailSum x n < x n
    have hn₀_lt : n₀ < N := by
      by_contra hge
      exact not_le_of_gt hn₀ (hN n₀ (not_lt.mp hge))
    have hbad_ne : bad.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn₀_lt, hn₀⟩⟩
    let k : ℕ := bad.max' hbad_ne
    have hk_lt : tailSum x k < x k := (Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)).2
    have hgt_k : ∀ n > k, x n ≤ tailSum x n := fun n hn ↦ by
      by_cases hnN : n < N
      · by_contra hnot
        have hmem : n ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, lt_of_not_ge hnot⟩
        exact not_le_of_gt hn (Finset.le_max' bad n hmem)
      · exact hN n (not_lt.mp hnN)
    let y : ℕ → ℝ := tailSeq (k + 1) x
    have hyPA : IsPositiveAntitone y := hx.tailSeq (k + 1)
    have hyIF : IsIntervalFilling y := by
      rw [isIntervalFilling_iff_le_tailSum]
      refine ⟨hyPA, fun m ↦ ?_⟩
      have htail : tailSum y m = tailSum x (m + (k + 1)) := by
        rw [tailSum_def, tailSum_def]
        exact tsum_congr fun j ↦ by simp only [y, tailSeq_apply]; congr 1; omega
      rw [htail]
      simp only [y, tailSeq_apply]
      exact hgt_k (m + (k + 1)) (by omega)
    have hyI1 : cardinalRange y ∈ I1Class :=
      mem_I1Class_iff.mpr ⟨y, hyPA.nonneg, hyPA.summable, (isIntervalFilling_iff.mp hyIF).2, rfl⟩
    refine ⟨cardinalRange y, hyI1, fun c hc ↦ ?_⟩
    obtain ⟨t, ht_mem, rfl⟩ := mem_cardinalRange_iff.mp hc
    have ht_Icc : t ∈ Set.Icc 0 (tailSum x k) := by
      rwa [hyIF.achievementSet_eq, ← tailSum_eq_tsum_tailSeq] at ht_mem
    have ht_lt : ∀ i < k + 1, t < x i := fun i hi ↦
      lt_of_le_of_lt ht_Icc.2 (lt_of_lt_of_le hk_lt (hx.antitone (Nat.lt_succ_iff.mp hi)))
    have hcf_eq : cardinalFun x t = cardinalFun y t :=
      cardinalFun_eq_tailSeq_of_lt_prefix hx (k + 1) ht_lt
    have ht_mem_x : t ∈ achievementSet x :=
      cardinalFun_ne_zero_iff.mp (hcf_eq ▸ cardinalFun_ne_zero_iff.mpr ht_mem)
    exact mem_cardinalRange_iff.mpr ⟨t, ht_mem_x, hcf_eq⟩

/-- For any `M ∈ IClass`, either `2 ∈ M` or `M` is unbounded. -/
theorem two_mem_or_not_isBoundedRange_of_mem_IClass {M : Set Cardinal} (hM : M ∈ IClass) :
    (2 : Cardinal) ∈ M ∨ ¬ IsBoundedRange M := by
  by_cases hB : IsBoundedRange M
  · left
    obtain ⟨M₀, hM₀, hsub⟩ := IClass_subset_supersets_I1Class hM
    obtain ⟨B, hB₀⟩ := isBoundedRange_iff.mp hB
    have hBM₀ : IsBoundedRange M₀ := isBoundedRange_iff.mpr ⟨B, fun c hc ↦ hB₀ c (hsub hc)⟩
    exact hsub (two_mem_of_mem_I1Class_of_isBoundedRange hM₀ hBM₀)
  · exact Or.inr hB

/-- For every natural number `m ≥ 3`, the two-element set `{1, m}` does not belong to `IClass`. -/
theorem pair_notMem_IClass_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ({1, (m : Cardinal)} : Set Cardinal) ∉ IClass := by
  intro hI
  have hB : IsBoundedRange ({1, (m : Cardinal)} : Set Cardinal) := by
    rw [isBoundedRange_iff]
    refine ⟨m, fun c hc ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc'
    · exact_mod_cast (by omega : 1 ≤ m)
    · rw [Set.mem_singleton_iff.mp hc']
  rcases two_mem_or_not_isBoundedRange_of_mem_IClass hI with h2 | hnb
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with h21 | h2m
    · norm_num at h21
    · have : 2 = m := by exact_mod_cast h2m
      omega
  · exact hnb hB

/-- Every bounded set in `IClass` contains `2`. -/
theorem two_mem_of_mem_IClass_of_isBoundedRange {M : Set Cardinal} (hM : M ∈ IClass)
    (hB : IsBoundedRange M) : (2 : Cardinal) ∈ M :=
  (two_mem_or_not_isBoundedRange_of_mem_IClass hM).resolve_right (not_not.mpr hB)

/-- If a nonnegative summable sequence `x` has achievement set a finite union of closed intervals
and its cardinal range is bounded, then `2 ∈ cardinalRange x`. -/
theorem two_mem_cardinalRange_of_isFiniteUnionIntervals_of_isBoundedRange {x : ℕ → ℝ}
    (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x) (hI : IsFiniteUnionIntervals (achievementSet x))
    (hB : IsBoundedRange (cardinalRange x)) : (2 : Cardinal) ∈ cardinalRange x :=
  two_mem_of_mem_IClass_of_isBoundedRange (mem_IClass_iff.mpr ⟨x, hx0, hxs, hI, rfl⟩) hB

/-! ### Products `FClass · I1Class ⊆ IClass` and explicit ranges in `IClass` -/

/-- The family product `FClass · I1Class` is contained in `IClass`. -/
theorem mulFamily_FClass_I1Class_subset_IClass :
    mulFamily FClass I1Class ⊆ IClass := by
  intro M hM
  rw [← mulFamily_FClass_IClass]
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_mulFamily_iff.mp hM
  exact mem_mulFamily_iff.mpr ⟨A, hA, B, I1Class_subset_IClass hB, rfl⟩

private lemma mulSet_one_two_self :
    mulSet ({1, 2} : Set Cardinal) {1, 2} = {1, 2, 4} := by
  ext c
  simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, 2, Or.inr rfl, by norm_num⟩
    · exact ⟨2, Or.inr rfl, 2, Or.inr rfl, by norm_num⟩

/-- `{1, 2, 4}` belongs to `IClass`. -/
theorem one_two_four_mem_IClass : ({1, 2, 4} : Set Cardinal) ∈ IClass :=
  mulFamily_FClass_I1Class_subset_IClass
    (mem_mulFamily_iff.mpr ⟨{1, 2}, one_two_mem_FClass, {1, 2}, one_two_mem_I1Class,
      mulSet_one_two_self.symm⟩)

/-- `{1, 2, 3, 6}` belongs to `IClass`. -/
theorem one_two_three_six_mem_IClass : ({1, 2, 3, 6} : Set Cardinal) ∈ IClass := by
  refine mulFamily_FClass_I1Class_subset_IClass
    (mem_mulFamily_iff.mpr ⟨{1, 3}, one_three_mem_FClass, {1, 2}, one_two_mem_I1Class, ?_⟩)
  ext c
  simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, 2, Or.inr rfl, by norm_num⟩
    · exact ⟨3, Or.inr rfl, 1, Or.inl rfl, by norm_num⟩
    · exact ⟨3, Or.inr rfl, 2, Or.inr rfl, by norm_num⟩
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> norm_num

/-- `{1, 2, 3, 4, 6}` belongs to `IClass`. -/
theorem one_two_three_four_six_mem_IClass : ({1, 2, 3, 4, 6} : Set Cardinal) ∈ IClass := by
  refine mulFamily_FClass_I1Class_subset_IClass
    (mem_mulFamily_iff.mpr ⟨{1, 2, 3}, one_two_three_mem_FClass, {1, 2}, one_two_mem_I1Class, ?_⟩)
  ext c
  simp only [mem_mulSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, 2, Or.inr rfl, by norm_num⟩
    · exact ⟨3, Or.inr (Or.inr rfl), 1, Or.inl rfl, by norm_num⟩
    · exact ⟨2, Or.inr (Or.inl rfl), 2, Or.inr rfl, by norm_num⟩
    · exact ⟨3, Or.inr (Or.inr rfl), 2, Or.inr rfl, by norm_num⟩
  · rintro ⟨a, rfl | rfl | rfl, b, rfl | rfl, rfl⟩ <;> norm_num

/-- Adjoining `𝔠` to any set `M ∈ FClass` produces a set `M ∪ {𝔠} ∈ IClass`. -/
theorem union_continuum_mem_IClass_of_mem_FClass {M : Set Cardinal} (hM : M ∈ FClass) :
    M ∪ {𝔠} ∈ IClass := by
  have h1_mem : (1 : Cardinal) ∈ M :=
    one_mem_of_mem_RClass (mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr hM))))
  have hpos_nat : ∀ a ∈ M, ∃ n : ℕ, 1 ≤ n ∧ a = n := by
    obtain ⟨x, _, _, _, hxR⟩ := mem_FClass_iff.mp hM
    intro a ha
    obtain ⟨n, rfl⟩ := (FClass_subset_fin hM).2 a ha
    rw [← hxR, mem_cardinalRange_iff] at ha
    obtain ⟨t, ht, hct⟩ := ha
    have hne : (n : Cardinal) ≠ 0 := hct ▸ cardinalFun_ne_zero_iff.mpr ht
    have hn0 : n ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, rfl⟩
  have hmul_cont : ∀ n : ℕ, 1 ≤ n → (n : Cardinal) * 𝔠 = 𝔠 := fun n hn ↦ by
    refine le_antisymm ?_ ?_
    · calc
        (n : Cardinal) * 𝔠 ≤ 𝔠 * 𝔠 :=
          mul_le_mul' (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum).le le_rfl
        _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    · calc
        𝔠 = 1 * 𝔠 := (one_mul 𝔠).symm
        _ ≤ (n : Cardinal) * 𝔠 := mul_le_mul' (by exact_mod_cast hn) le_rfl
  refine mulFamily_FClass_I1Class_subset_IClass
    (mem_mulFamily_iff.mpr ⟨M, hM, {1, 𝔠}, one_continuum_mem_I1Class, ?_⟩)
  ext c
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_mulSet_iff, Set.mem_insert_iff]
  constructor
  · rintro (hcM | rfl)
    · exact ⟨c, hcM, 1, Or.inl rfl, (mul_one c).symm⟩
    · exact ⟨1, h1_mem, 𝔠, Or.inr rfl, (one_mul 𝔠).symm⟩
  · rintro ⟨a, haM, b, rfl | rfl, rfl⟩
    · exact Or.inl (by simp [haM])
    · obtain ⟨n, hn1, rfl⟩ := hpos_nat a haM
      exact Or.inr (hmul_cont n hn1)

/-! ### Open problem `IClass = FClass · I1Class` and prime sets -/

/-- Open problem asking whether `IClass` equals the product family `mulFamily FClass I1Class`. -/
def ProblemIClassEqMulFClassI1Class : Prop :=
  IClass = mulFamily FClass I1Class

/-- Definitional unfolding of `ProblemIClassEqMulFClassI1Class`. -/
theorem problemIClassEqMulFClassI1Class_def :
    ProblemIClassEqMulFClassI1Class ↔ IClass = mulFamily FClass I1Class :=
  Iff.rfl

private lemma cardinal_mul_eq_one_iff {a b : Cardinal} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have ha0 : a ≠ 0 := fun ha ↦ by simp [ha] at h
    have hb0 : b ≠ 0 := fun hb ↦ by simp [hb] at h
    have ha1 : 1 ≤ a := Cardinal.one_le_iff_ne_zero.mpr ha0
    have hb1 : 1 ≤ b := Cardinal.one_le_iff_ne_zero.mpr hb0
    have ha_le : a ≤ 1 := by
      calc
        a = a * 1 := (mul_one a).symm
        _ ≤ a * b := mul_le_mul' le_rfl hb1
        _ = 1 := h
    have ha_eq : a = 1 := le_antisymm ha_le ha1
    rw [ha_eq, one_mul] at h
    exact ⟨ha_eq, h⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma one_mem_and_subset_of_eq_mulSet {P A B : Set Cardinal} (h1 : (1 : Cardinal) ∈ P)
    (hEq : P = mulSet A B) :
    (1 : Cardinal) ∈ A ∧ (1 : Cardinal) ∈ B ∧ A ⊆ P ∧ B ⊆ P := by
  have h1_mul : (1 : Cardinal) ∈ mulSet A B := hEq ▸ h1
  obtain ⟨a₀, ha₀, b₀, hb₀, hprod⟩ := mem_mulSet_iff.mp h1_mul
  obtain ⟨rfl, rfl⟩ := cardinal_mul_eq_one_iff.mp hprod.symm
  refine ⟨ha₀, hb₀, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hEq]
    exact mem_mulSet_iff.mpr ⟨a, ha, 1, hb₀, (mul_one a).symm⟩
  · rw [hEq]
    exact mem_mulSet_iff.mpr ⟨1, ha₀, b, hb, (one_mul b).symm⟩

/-- `{1}` is a prime set of cardinals. -/
theorem isPrimeSet_singleton_one : IsPrimeSet ({1} : Set Cardinal) := by
  rw [isPrimeSet_def]
  intro A _ hEq
  obtain ⟨h1A, _, hAsub, _⟩ :=
    one_mem_and_subset_of_eq_mulSet (Set.mem_singleton (1 : Cardinal)) hEq
  exact Or.inl (Set.Subset.antisymm hAsub (Set.singleton_subset_iff.mpr h1A))

/-- For every natural number `m ≥ 2`, the pair `{1, m}` is a prime set of cardinals. -/
theorem isPrimeSet_pair_one_nat {m : ℕ} (hm : 2 ≤ m) :
    IsPrimeSet ({1, (m : Cardinal)} : Set Cardinal) := by
  rw [isPrimeSet_def]
  intro A B hEq
  obtain ⟨h1A, h1B, hAsub, hBsub⟩ :=
    one_mem_and_subset_of_eq_mulSet (Set.mem_insert (1 : Cardinal) _) hEq
  by_contra hnot
  push Not at hnot
  obtain ⟨hAne, hBne⟩ := hnot
  have hmA : (m : Cardinal) ∈ A := by
    by_contra hm_not
    refine hAne (Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr h1A))
    rcases Set.mem_insert_iff.mp (hAsub hx) with rfl | hxm
    · exact Set.mem_singleton 1
    · exact False.elim (hm_not (Set.mem_singleton_iff.mp hxm ▸ hx))
  have hmB : (m : Cardinal) ∈ B := by
    by_contra hm_not
    refine hBne (Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr h1B))
    rcases Set.mem_insert_iff.mp (hBsub hx) with rfl | hxm
    · exact Set.mem_singleton 1
    · exact False.elim (hm_not (Set.mem_singleton_iff.mp hxm ▸ hx))
  have hprod : (m : Cardinal) * (m : Cardinal) ∈ ({1, (m : Cardinal)} : Set Cardinal) := by
    rw [hEq]
    exact mem_mulSet_iff.mpr ⟨m, hmA, m, hmB, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hprod
  rcases hprod with h1 | hm_eq
  · have hnat : m * m = 1 := by exact_mod_cast h1
    nlinarith
  · have hnat : m * m = m := by exact_mod_cast hm_eq
    nlinarith

/-- `{1, 2}` is a prime set of cardinals. -/
theorem isPrimeSet_one_two : IsPrimeSet ({1, 2} : Set Cardinal) := by
  simpa using isPrimeSet_pair_one_nat (m := 2) (by omega)

/-- `{1, 3}` is a prime set of cardinals. -/
theorem isPrimeSet_one_three : IsPrimeSet ({1, 3} : Set Cardinal) := by
  simpa using isPrimeSet_pair_one_nat (m := 3) (by omega)

/-- For every natural number `m ≥ 4`, `{1, m}` is a prime set of cardinals. -/
theorem isPrimeSet_pair_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    IsPrimeSet ({1, (m : Cardinal)} : Set Cardinal) :=
  isPrimeSet_pair_one_nat (by omega)

private lemma isPrimeSet_of_one_three_subset_one_to_four {P : Set Cardinal}
    (h1 : (1 : Cardinal) ∈ P) (h3 : (3 : Cardinal) ∈ P)
    (hsub : P ⊆ ({1, 2, 3, 4} : Set Cardinal)) : IsPrimeSet P := by
  rw [isPrimeSet_def]
  intro A B hEq
  obtain ⟨h1A, h1B, hAsub, hBsub⟩ := one_mem_and_subset_of_eq_mulSet h1 hEq
  by_contra hnot
  push Not at hnot
  obtain ⟨hAne, hBne⟩ := hnot
  have h3_mul : (3 : Cardinal) ∈ mulSet A B := hEq ▸ h3
  obtain ⟨x, hxA, y, hyB, hxy⟩ := mem_mulSet_iff.mp h3_mul
  have hx4 : x ∈ ({1, 2, 3, 4} : Set Cardinal) := hsub (hAsub hxA)
  have hy4 : y ∈ ({1, 2, 3, 4} : Set Cardinal) := hsub (hBsub hyB)
  have h3AB : (3 : Cardinal) ∈ A ∨ (3 : Cardinal) ∈ B := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx4 hy4
    rcases hx4 with rfl | rfl | rfl | rfl <;> rcases hy4 with rfl | rfl | rfl | rfl <;>
      norm_num at hxy
    · exact Or.inr hyB
    · exact Or.inl hxA
  rcases h3AB with h3A | h3B
  · have hexB : ∃ b ∈ B, b ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hBne (Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr (hall b hb))
        (Set.singleton_subset_iff.mpr h1B))
    obtain ⟨b, hbB, hb1⟩ := hexB
    have hb4 : b ∈ ({1, 2, 3, 4} : Set Cardinal) := hsub (hBsub hbB)
    have h3b : (3 : Cardinal) * b ∈ ({1, 2, 3, 4} : Set Cardinal) :=
      hsub (hEq ▸ mem_mulSet_iff.mpr ⟨3, h3A, b, hbB, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb4 h3b
    rcases hb4 with rfl | rfl | rfl | rfl
    · exact hb1 rfl
    · norm_num at h3b
    · norm_num at h3b
    · norm_num at h3b
  · have hexA : ∃ a ∈ A, a ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hAne (Set.Subset.antisymm (fun a ha ↦ Set.mem_singleton_iff.mpr (hall a ha))
        (Set.singleton_subset_iff.mpr h1A))
    obtain ⟨a, haA, ha1⟩ := hexA
    have ha4 : a ∈ ({1, 2, 3, 4} : Set Cardinal) := hsub (hAsub haA)
    have ha3 : a * (3 : Cardinal) ∈ ({1, 2, 3, 4} : Set Cardinal) :=
      hsub (hEq ▸ mem_mulSet_iff.mpr ⟨a, haA, 3, h3B, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha4 ha3
    rcases ha4 with rfl | rfl | rfl | rfl
    · exact ha1 rfl
    · norm_num at ha3
    · norm_num at ha3
    · norm_num at ha3

/-- `{1, 2, 3}` is a prime set of cardinals. -/
theorem isPrimeSet_one_two_three : IsPrimeSet ({1, 2, 3} : Set Cardinal) :=
  isPrimeSet_of_one_three_subset_one_to_four (by simp) (by simp) fun c hc ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
    tauto

/-- `{1, 3, 4}` is a prime set of cardinals. -/
theorem isPrimeSet_one_three_four : IsPrimeSet ({1, 3, 4} : Set Cardinal) :=
  isPrimeSet_of_one_three_subset_one_to_four (by simp) (by simp) fun c hc ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
    tauto

/-- `{1, 2, 3, 4}` is a prime set of cardinals. -/
theorem isPrimeSet_one_two_three_four : IsPrimeSet ({1, 2, 3, 4} : Set Cardinal) :=
  isPrimeSet_of_one_three_subset_one_to_four (by simp) (by simp) Set.Subset.rfl

/-- `{1, 2, 4}` is not a prime set of cardinals, since `{1, 2, 4} = {1, 2} · {1, 2}`. -/
theorem not_isPrimeSet_one_two_four : ¬ IsPrimeSet ({1, 2, 4} : Set Cardinal) := by
  rw [isPrimeSet_def]
  intro h
  have h12_ne : ({1, 2} : Set Cardinal) ≠ {1} := fun hEq ↦ by
    have hmem : (2 : Cardinal) ∈ ({1, 2} : Set Cardinal) := by simp
    rw [hEq, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  rcases h {1, 2} {1, 2} mulSet_one_two_self.symm with h1 | h2 <;> exact h12_ne (by assumption)

/-- Every prime set belonging to `mulFamily FClass I1Class` already belongs to `I1Class`. -/
theorem mem_I1Class_of_isPrimeSet_of_mem_mulFamily {P : Set Cardinal} (hP : IsPrimeSet P)
    (hM : P ∈ mulFamily FClass I1Class) : P ∈ I1Class := by
  obtain ⟨A, _, B, hB, hEq⟩ := mem_mulFamily_iff.mp hM
  rcases (isPrimeSet_def P).mp hP A B hEq with rfl | rfl
  · rwa [hEq, singleton_one_mulSet]
  · exact False.elim (singleton_one_notMem_IClass (I1Class_subset_IClass hB))

/-- Assuming an affirmative answer to `ProblemIClassEqMulFClassI1Class`, every prime set in
`IClass` belongs to `I1Class`. -/
theorem mem_I1Class_of_problem_of_isPrimeSet (hProb : ProblemIClassEqMulFClassI1Class)
    {P : Set Cardinal} (hP : IsPrimeSet P) (hI : P ∈ IClass) : P ∈ I1Class := by
  rw [problemIClassEqMulFClassI1Class_def] at hProb
  exact mem_I1Class_of_isPrimeSet_of_mem_mulFamily hP (hProb ▸ hI)

/-! ### Comparison of `IGt1Class` and `IClass` -/

private lemma Icc_union_Icc_of_not_disjoint {a₁ b₁ a₂ b₂ : ℝ}
    (hnd : ¬ Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) :
    Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ = Set.Icc (min a₁ a₂) (max b₁ b₂) := by
  obtain ⟨x₀, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hnd
  ext y
  simp only [Set.mem_union, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · rintro ⟨hmin, hmax⟩
    rcases le_total y x₀ with hyx | hxy
    · rcases min_le_iff.mp hmin with ha₁ | ha₂
      · exact Or.inl ⟨ha₁, le_trans hyx hx₁.2⟩
      · exact Or.inr ⟨ha₂, le_trans hyx hx₂.2⟩
    · rcases le_max_iff.mp hmax with hb₁ | hb₂
      · exact Or.inl ⟨le_trans hx₁.1 hxy, hb₁⟩
      · exact Or.inr ⟨le_trans hx₂.1 hxy, hb₂⟩

private lemma isSingleInterval_or_isMultiUnionIntervals_of_isFiniteUnionIntervals {K : Set ℝ}
    (hK : IsFiniteUnionIntervals K) : IsSingleInterval K ∨ IsMultiUnionIntervals K := by
  classical
  obtain ⟨s₀, hs₀_ne, hs₀_lt, hK_eq⟩ := (isFiniteUnionIntervals_def _).mp hK
  suffices h : ∀ n : ℕ, ∀ s : Finset (ℝ × ℝ), s.card = n → s.Nonempty →
      (∀ p ∈ s, p.1 < p.2) → K = (⋃ p ∈ s, Set.Icc p.1 p.2) →
      IsSingleInterval K ∨ IsMultiUnionIntervals K from
    h s₀.card s₀ rfl hs₀_ne hs₀_lt hK_eq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hs_ne hs_lt hK_s
    by_cases hdisj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2)
    · have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
      rcases eq_or_lt_of_le hpos with h1 | h2
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1.symm
        left
        rw [isSingleInterval_def]
        refine ⟨p.1, p.2, hs_lt p (Finset.mem_singleton_self p), ?_⟩
        simpa using hK_s
      · right
        rw [isMultiUnionIntervals_def]
        exact ⟨s, h2, hs_lt, hdisj, hK_s⟩
    · push Not at hdisj
      obtain ⟨p, hp, q, hq, hpq, hnd⟩ := hdisj
      let r : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
      let rest : Finset (ℝ × ℝ) := (s.erase p).erase q
      let s' : Finset (ℝ × ℝ) := insert r rest
      have hqp : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
      have h2le : 2 ≤ s.card :=
        Finset.one_lt_card_iff.mpr ⟨p, q, hp, hq, hpq⟩
      have hcard_rest : rest.card = s.card - 2 := by
        dsimp [rest]
        rw [Finset.card_erase_of_mem hqp, Finset.card_erase_of_mem hp]
        omega
      have hcard_lt : s'.card < n := by
        have hle : s'.card ≤ rest.card + 1 := Finset.card_insert_le r rest
        omega
      have hs'_lt : ∀ u ∈ s', u.1 < u.2 := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu_rest
        · exact lt_of_le_of_lt (min_le_left p.1 q.1)
            (lt_of_lt_of_le (hs_lt p hp) (le_max_left p.2 q.2))
        · exact hs_lt u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_rest))
      have hs_decomp : s = insert p (insert q rest) := by
        dsimp [rest]
        rw [Finset.insert_erase hqp, Finset.insert_erase hp]
      have hK_s' : K = ⋃ u ∈ s', Set.Icc u.1 u.2 := by
        rw [hK_s, hs_decomp]
        dsimp [s']
        rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Finset.set_biUnion_insert,
          ← Set.union_assoc, Icc_union_Icc_of_not_disjoint hnd]
      exact ih s'.card hcard_lt s' rfl (Finset.insert_nonempty r rest) hs'_lt hK_s'

/-- `IClass` decomposes as `IGt1Class ∪ I1Class`. -/
theorem IClass_eq_IGt1Class_union_I1Class :
    IClass = IGt1Class ∪ I1Class := by
  refine Set.Subset.antisymm (fun M hM ↦ ?_)
    (Set.union_subset IGt1Class_subset_IClass I1Class_subset_IClass)
  obtain ⟨x, hx0, hxs, hI, rfl⟩ := mem_IClass_iff.mp hM
  rcases isSingleInterval_or_isMultiUnionIntervals_of_isFiniteUnionIntervals hI with h1 | hm
  · exact Or.inr (mem_I1Class_iff.mpr ⟨x, hx0, hxs, h1, rfl⟩)
  · exact Or.inl (mem_IGt1Class_iff.mpr ⟨x, hx0, hxs, hm, rfl⟩)

/-- Every cardinal range in `I1Class` also belongs to `IGt1Class` (by prepending a term larger
than the total sum of an interval-filling sequence). -/
theorem I1Class_subset_IGt1Class : I1Class ⊆ IGt1Class := by
  classical
  intro M hM
  obtain ⟨x, hx_pos, _, hx_sum, hx_I, rfl⟩ := exists_antitone_pos_of_mem_I1Class hM
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ (hx_pos n).le
  let S : ℝ := ∑' n, x n
  have hS_pos : 0 < S := lt_of_lt_of_le (hx_pos 0) (hx_sum.le_tsum 0 fun k _ ↦ hx0 k)
  have hAx : achievementSet x = Set.Icc 0 S :=
    achievementSet_eq_Icc_of_isSingleInterval hx0 hx_sum hx_I
  let c : ℝ := S + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let y : ℕ → ℝ := consSeq c x
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ by
    cases n with
    | zero => simp [y, hc_pos.le]
    | succ k => simp [y, hx0 k]
  have hys : Summable y := summable_consSeq_iff.mpr hx_sum
  have hAy : achievementSet y = Set.Icc 0 S ∪ Set.Icc c (c + S) := by
    rw [achievementSet_consSeq hc_pos.ne' hx_sum, hAx]
    ext t
    simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro (ht | ⟨u, ⟨hu0, huS⟩, rfl⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (ht | ⟨ht1, ht2⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨t - c, ⟨by linarith, by linarith⟩, by ring⟩
  have hy_multi : IsMultiUnionIntervals (achievementSet y) := by
    rw [isMultiUnionIntervals_def]
    let p₁ : ℝ × ℝ := (0, S)
    let p₂ : ℝ × ℝ := (c, c + S)
    have hp12 : p₁ ≠ p₂ := fun hEq ↦ by
      have : (0 : ℝ) = c := congrArg Prod.fst hEq
      linarith
    refine ⟨{p₁, p₂}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_pair hp12]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hS_pos
      · rw [Finset.mem_singleton.mp hp']
        dsimp [p₂]
        linarith
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact False.elim (hpq rfl)
      · rw [Finset.mem_singleton.mp hq']
        refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        dsimp [p₁, p₂, c] at ht1 ht2
        linarith [ht1.2, ht2.1]
      · rw [Finset.mem_singleton.mp hp']
        refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        dsimp [p₁, p₂, c] at ht1 ht2
        linarith [ht1.1, ht2.2]
      · exact False.elim (hpq ((Finset.mem_singleton.mp hp').trans
          (Finset.mem_singleton.mp hq').symm))
    · rw [hAy]
      ext t
      simp [p₁, p₂]
  have hy_rng : cardinalRange y = cardinalRange x := by
    have hcf := cardinalFun_consSeq hc_pos.ne' hx_sum
    have hcf_left : ∀ t ∈ Set.Icc 0 S, cardinalFun y t = cardinalFun x t := fun t ht ↦ by
      have h0 : cardinalFun x (t - c) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        rw [hAx] at hm; dsimp [c] at hm; linarith [ht.2, hm.1]
      rw [hcf, h0, add_zero]
    have hcf_right : ∀ u ∈ Set.Icc 0 S, cardinalFun y (c + u) = cardinalFun x u := fun u hu ↦ by
      have h0 : cardinalFun x (c + u) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        rw [hAx] at hm; dsimp [c] at hm; linarith [hu.1, hm.2]
      rw [hcf, h0, zero_add, add_sub_cancel_left]
    ext m
    simp only [mem_cardinalRange_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hAy] at ht
      rcases ht with ht1 | ht2
      · exact ⟨t, hAx ▸ ht1, (hcf_left t ht1).symm⟩
      · have hu : t - c ∈ Set.Icc 0 S := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
        refine ⟨t - c, hAx ▸ hu, ?_⟩
        have heq : c + (t - c) = t := by ring
        rw [← hcf_right (t - c) hu, heq]
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Set.Icc 0 S := hAx ▸ ht
      exact ⟨t, hAy ▸ Or.inl ht', hcf_left t ht'⟩
  exact mem_IGt1Class_iff.mpr ⟨y, hy0, hys, hy_multi, hy_rng⟩

/-- `IGt1Class` coincides with `IClass`. -/
theorem IGt1Class_eq_IClass : IGt1Class = IClass := by
  rw [IClass_eq_IGt1Class_union_I1Class, Set.union_eq_left.mpr I1Class_subset_IGt1Class]

/-! ### Separation `IClass ≠ I1Class` and the `2m` lower bound on `I1Class` -/

private noncomputable def repDyadicSeq (a : ℝ) : ℕ → ℕ → ℝ
  | 0 => dyadicSeq
  | r + 1 => consSeq a (repDyadicSeq a r)

private lemma repDyadicSeq_nonneg {a : ℝ} (ha : 0 ≤ a) (r n : ℕ) :
    0 ≤ repDyadicSeq a r n := by
  induction r generalizing n with
  | zero => exact dyadicSeq_nonneg n
  | succ r ih =>
    cases n with
    | zero => simp [repDyadicSeq, ha]
    | succ k => simp [repDyadicSeq, ih k]

private lemma summable_repDyadicSeq (a : ℝ) (r : ℕ) :
    Summable (repDyadicSeq a r) := by
  induction r with
  | zero => exact summable_dyadicSeq
  | succ r ih => exact summable_consSeq_iff.mpr ih

private lemma cardinalFun_repDyadicSeq_eq_zero_of_lt_zero {a : ℝ} (ha : 0 ≤ a) (r : ℕ)
    {u : ℝ} (hu : u < 0) :
    cardinalFun (repDyadicSeq a r) u = 0 :=
  cardinalFun_eq_zero_of_notMem fun hmem ↦ by
    have h0 := (achievementSet_subset_Icc (repDyadicSeq_nonneg ha r)
      (summable_repDyadicSeq a r) hmem).1
    linarith

private lemma cardinalFun_repDyadicSeq_self {a : ℝ} (ha0 : 0 < a) (r : ℕ) :
    cardinalFun (repDyadicSeq a r) a = cardinalFun dyadicSeq a + (r : Cardinal) := by
  induction r with
  | zero => simp [repDyadicSeq]
  | succ r ih =>
    change cardinalFun (consSeq a (repDyadicSeq a r)) a = _
    rw [cardinalFun_consSeq ha0.ne' (summable_repDyadicSeq a r) a, sub_self,
      cardinalFun_zero_eq_one (repDyadicSeq_nonneg ha0.le r) (summable_repDyadicSeq a r), ih]
    push_cast
    ring

private lemma cardinalFun_repDyadicSeq_dyadic_lt {a d : ℝ} (ha0 : 0 < a) {r : ℕ}
    (hd0 : 0 < d) (hd1 : d < 1) (hda : d < a) (hdd : isDyadicReal d) :
    cardinalFun (repDyadicSeq a r) d = 2 := by
  induction r with
  | zero => exact cardinalFun_dyadicSeq_of_dyadic ⟨hd0, hd1⟩ hdd
  | succ r ih =>
    change cardinalFun (consSeq a (repDyadicSeq a r)) d = 2
    rw [cardinalFun_consSeq ha0.ne' (summable_repDyadicSeq a r) d, ih,
      cardinalFun_repDyadicSeq_eq_zero_of_lt_zero ha0.le r (by linarith), add_zero]

private lemma cardinalFun_repDyadicSeq_add_dyadic {a d : ℝ} (ha_half : 1 / 2 ≤ a) (r : ℕ)
    (hd0 : 0 < d) (had1 : a + d < 1) (hdd : isDyadicReal d) :
    cardinalFun (repDyadicSeq a r) (a + d) =
      cardinalFun dyadicSeq (a + d) + ((2 * r : ℕ) : Cardinal) := by
  have ha0 : 0 < a := by linarith
  have hd1 : d < 1 := by linarith
  have hda : d < a := by linarith
  induction r with
  | zero => simp [repDyadicSeq]
  | succ r ih =>
    change cardinalFun (consSeq a (repDyadicSeq a r)) (a + d) = _
    rw [cardinalFun_consSeq ha0.ne' (summable_repDyadicSeq a r) (a + d), ih,
      add_sub_cancel_left, cardinalFun_repDyadicSeq_dyadic_lt ha0 hd0 hd1 hda hdd]
    push_cast
    ring

private lemma exists_small_dyadic_inv_two_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ isDyadicReal d := by
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨1 / (2 : ℝ) ^ p, by positivity, ?_, isDyadicReal_inv_two_pow p⟩
  simpa [one_div_pow] using hp

private lemma step_repDyadicSeq_of_self_notMem {y : ℕ → ℝ} (hy : IsPositiveAntitone y)
    {k r : ℕ} {a : ℝ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (ha_eq : y (k - 1) = a) (htail : tailSeq (k - r) y = repDyadicSeq a r)
    {j : ℕ} (hj1 : 1 ≤ j) (hcf : cardinalFun (repDyadicSeq a r) a = (j : Cardinal))
    (hnotMem : (j : Cardinal) ∉ cardinalRange y) :
    r + 1 ≤ k ∧ tailSeq (k - (r + 1)) y = repDyadicSeq a (r + 1) := by
  have hj_ne : (j : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_lt_k : r < k := by
    by_contra hge
    have hr_eq : r = k := by omega
    have hy_eq : y = repDyadicSeq a r := by
      have h0 : tailSeq 0 y = repDyadicSeq a r := by simpa [hr_eq] using htail
      simpa using h0
    have ha_mem : a ∈ achievementSet y :=
      cardinalFun_ne_zero_iff.mp (by rw [hy_eq, hcf]; exact hj_ne)
    exact hnotMem (mem_cardinalRange_iff.mpr ⟨a, ha_mem, by rw [hy_eq, hcf]⟩)
  have ha_le : a ≤ y (k - r - 1) := by
    rw [← ha_eq]
    exact hy.antitone (by omega)
  have hy_prev_eq : y (k - r - 1) = a := by
    refine le_antisymm ?_ ha_le
    by_contra hlt
    have ha_lt : a < y (k - r - 1) := lt_of_not_ge hlt
    have hlt_pref : ∀ i < k - r, a < y i := fun i hi ↦
      lt_of_lt_of_le ha_lt (hy.antitone (by omega))
    have hcf_y : cardinalFun y a = (j : Cardinal) := by
      rw [cardinalFun_eq_tailSeq_of_lt_prefix hy (k - r) hlt_pref, htail, hcf]
    have ha_mem : a ∈ achievementSet y := cardinalFun_ne_zero_iff.mp (hcf_y ▸ hj_ne)
    exact hnotMem (mem_cardinalRange_iff.mpr ⟨a, ha_mem, hcf_y⟩)
  refine ⟨by omega, ?_⟩
  have hsub : k - (r + 1) = k - r - 1 := by omega
  have hsucc : (k - r - 1) + 1 = k - r := by omega
  rw [hsub, tailSeq_succ, hy_prev_eq, hsucc, htail]
  rfl

/-- Repaired general lower bound for bounded non-geometric sets in `I1Class`: if `M ∈ I1Class` is
bounded, `M ≠ {1, 2}`, `m ≥ 3`, and none of `3, 4, ..., m` belongs to `M`, then `M` contains a
cardinal at least `2 * m`. -/
theorem exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc {M : Set Cardinal} (hM : M ∈ I1Class)
    (hB : IsBoundedRange M) (hne : M ≠ {1, 2}) {m : ℕ} (hm : 3 ≤ m)
    (hdisj : ∀ j : ℕ, 3 ≤ j → j ≤ m → (j : Cardinal) ∉ M) :
    ∃ c ∈ M, ((2 * m : ℕ) : Cardinal) ≤ c := by
  classical
  obtain ⟨x, hx_pos, hx_anti, hx_sum, hx_I, hxR⟩ := exists_antitone_pos_of_mem_I1Class hM
  have hxPA : IsPositiveAntitone x := isPositiveAntitone_iff.mpr ⟨hx_pos, hx_anti, hx_sum⟩
  have hxIF : IsIntervalFilling x := isIntervalFilling_iff.mpr ⟨hxPA, hx_I⟩
  have hex : ∃ k₀ : ℕ, ∃ s : ℝ, 0 < s ∧ tailSeq k₀ x = fun j ↦ s * dyadicSeq j := by
    obtain ⟨k₀, c₀, _, hgeom⟩ := (isBoundedRange_iff_eventually_geometric hxIF).mp (hxR ▸ hB)
    have hc₀_pos : 0 < c₀ := by
      have hxk := hgeom k₀ le_rfl
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (k₀ + 1) := by positivity
      exact (div_pos_iff_of_pos_right hpow).mp (hxk ▸ hx_pos k₀)
    refine ⟨k₀, c₀ / (2 : ℝ) ^ k₀, by positivity, ?_⟩
    ext j
    rw [tailSeq_apply, hgeom (j + k₀) (Nat.le_add_left k₀ j), dyadicSeq_apply,
      show j + k₀ + 1 = k₀ + (j + 1) by omega, pow_add]
    ring
  let k : ℕ := Nat.find hex
  obtain ⟨s, hs_pos, hs_tail⟩ := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    have htail_k : tailSeq k x = fun j ↦ s * dyadicSeq j := hs_tail
    rw [hk_zero, tailSeq_zero] at htail_k
    have h12 : M = {1, 2} := by
      rw [← hxR, htail_k, cardinalRange_smul hs_pos.ne', cardinalRange_dyadicSeq]
    exact hne h12
  let y : ℕ → ℝ := fun n ↦ s⁻¹ * x n
  have hyPA : IsPositiveAntitone y := isPositiveAntitone_iff.mpr
    ⟨fun n ↦ mul_pos (inv_pos.mpr hs_pos) (hx_pos n),
     fun i j hij ↦ mul_le_mul_of_nonneg_left (hx_anti hij) (inv_pos.mpr hs_pos).le,
     hx_sum.mul_left s⁻¹⟩
  have hyR : cardinalRange y = M := by
    rw [cardinalRange_smul (inv_ne_zero hs_pos.ne'), hxR]
  have hy_tail : tailSeq k y = dyadicSeq := by
    ext j
    have hj := congrFun hs_tail j
    simp only [tailSeq_apply] at hj ⊢
    dsimp [y]
    rw [hj, inv_mul_cancel_left₀ hs_pos.ne']
  let a : ℝ := y (k - 1)
  have ha_half : 1 / 2 ≤ a := by
    have hle : y k ≤ y (k - 1) := hyPA.antitone (by omega)
    have hyk : y k = 1 / 2 := by
      have h0 := congrFun hy_tail 0
      simpa [dyadicSeq_apply] using h0
    linarith
  have ha_le_one : a ≤ 1 := by
    have hx_le := (isIntervalFilling_iff_le_tailSum.mp hxIF).2 (k - 1)
    have htail_y : tailSum y (k - 1) = s⁻¹ * tailSum x (k - 1) := by
      rw [tailSum_def, tailSum_def, ← tsum_mul_left]
    have hy_le : y (k - 1) ≤ tailSum y (k - 1) := by
      rw [htail_y]
      exact mul_le_mul_of_nonneg_left hx_le (inv_pos.mpr hs_pos).le
    have hsum1 : tailSum y (k - 1) = 1 := by
      rw [tailSum_eq_tsum_tailSeq, show k - 1 + 1 = k by omega, hy_tail, tsum_dyadicSeq]
    linarith
  have ha_ne_one : a ≠ 1 := fun ha1 ↦ by
    have hprev : tailSeq (k - 1) x = fun j ↦ (2 * s) * dyadicSeq j := by
      ext j
      cases j with
      | zero =>
        simp only [tailSeq_apply, zero_add, dyadicSeq_apply, pow_one]
        have hyk1 : s⁻¹ * x (k - 1) = 1 := ha1
        have hxk1 : x (k - 1) = s := by
          calc
            x (k - 1) = s * (s⁻¹ * x (k - 1)) := by rw [mul_inv_cancel_left₀ hs_pos.ne']
            _ = s := by rw [hyk1, mul_one]
        linarith
      | succ n =>
        have hidx : n + 1 + (k - 1) = n + k := by omega
        have hn := congrFun hs_tail n
        simp only [tailSeq_apply] at hn ⊢
        rw [hidx, hn, dyadicSeq_apply, dyadicSeq_apply, pow_succ]
        ring
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨2 * s, by positivity, hprev⟩
  have ha_lt_one : a < 1 := lt_of_le_of_ne ha_le_one ha_ne_one
  have ha_pos : 0 < a := by linarith
  have htail1 : tailSeq (k - 1) y = repDyadicSeq a 1 := by
    rw [tailSeq_succ, show k - 1 + 1 = k by omega, hy_tail]
    rfl
  by_cases had : isDyadicReal a
  · have hind : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
        r ≤ k ∧ tailSeq (k - r) y = repDyadicSeq a r := by
      intro r hr1 hrm
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr1
      induction q with
      | zero => exact ⟨hk1, htail1⟩
      | succ q ih =>
        have hq1 : 1 ≤ 1 + q := by omega
        have hqm : 1 + q ≤ m - 1 := by omega
        obtain ⟨hqk, hqtail⟩ := ih hq1 hqm
        have hcf_self :
            cardinalFun (repDyadicSeq a (1 + q)) a = ((2 + (1 + q) : ℕ) : Cardinal) := by
          rw [cardinalFun_repDyadicSeq_self ha_pos (1 + q),
            cardinalFun_dyadicSeq_of_dyadic ⟨ha_pos, ha_lt_one⟩ had]
          push_cast
          ring
        have hnot : ((2 + (1 + q) : ℕ) : Cardinal) ∉ cardinalRange y := by
          rw [hyR]
          exact hdisj (2 + (1 + q)) (by omega) (by omega)
        have hstep := step_repDyadicSeq_of_self_notMem hyPA hq1 hqk rfl hqtail (by omega)
          hcf_self hnot
        simpa [Nat.add_assoc] using hstep
    obtain ⟨hmk, hmtail⟩ := hind (m - 1) (by omega) le_rfl
    obtain ⟨d, hd0, hd_lt, hdd⟩ := exists_small_dyadic_inv_two_pow (sub_pos.mpr ha_lt_one)
    have had1 : a + d < 1 := by linarith
    have had_dyad : isDyadicReal (a + d) := isDyadicReal_add had hdd
    have hcf_rep : cardinalFun (repDyadicSeq a (m - 1)) (a + d) = ((2 * m : ℕ) : Cardinal) := by
      rw [cardinalFun_repDyadicSeq_add_dyadic ha_half (m - 1) hd0 had1 hdd,
        cardinalFun_dyadicSeq_of_dyadic ⟨by linarith, had1⟩ had_dyad]
      have hnat : 2 + 2 * (m - 1) = 2 * m := by omega
      exact_mod_cast hnat
    have hge : ((2 * m : ℕ) : Cardinal) ≤ cardinalFun y (a + d) := by
      rw [← hcf_rep, ← hmtail]
      exact cardinalFun_tailSeq_le hyPA (k - (m - 1)) (a + d)
    have hne0 : cardinalFun y (a + d) ≠ 0 := by
      intro h0
      rw [h0] at hge
      have : 2 * m ≤ 0 := by exact_mod_cast hge
      omega
    exact ⟨cardinalFun y (a + d),
      hyR ▸ mem_cardinalRange_iff.mpr ⟨a + d, cardinalFun_ne_zero_iff.mp hne0, rfl⟩, hge⟩
  · have h3_notMem : (3 : Cardinal) ∉ cardinalRange y := by
      rw [hyR]
      exact hdisj 3 le_rfl hm
    have hk2_step : 2 ≤ k ∧ tailSeq (k - 2) y = repDyadicSeq a 2 := by
      have hk_gt1 : 1 < k := by
        by_contra hle1
        have hk_eq1 : k = 1 := by omega
        have hy_eq : y = consSeq a dyadicSeq := by
          have h1 : tailSeq (k - 1) y = repDyadicSeq a 1 := htail1
          have hk0 : k - 1 = 0 := by omega
          rw [hk0, tailSeq_zero] at h1
          exact h1
        have hrng3 : cardinalRange y = {1, 2, 3} := by
          rw [hy_eq]
          exact cardinalRange_consSeq_dyadicSeq_of_not_dyadic ha_pos ha_lt_one had
        exact h3_notMem (by rw [hrng3]; simp)
      have ha_le : a ≤ y (k - 2) := hyPA.antitone (by omega)
      have hy_k2 : y (k - 2) = a := by
        refine le_antisymm ?_ ha_le
        by_contra hlt
        have ha_lt : a < y (k - 2) := lt_of_not_ge hlt
        obtain ⟨d, hd0, hd_lt, hdd⟩ :=
          exists_small_dyadic_inv_two_pow (lt_min (sub_pos.mpr ha_lt_one) (sub_pos.mpr ha_lt))
        have had1 : a + d < 1 := by linarith [(lt_min_iff.mp hd_lt).1]
        have had_lt_y : a + d < y (k - 2) := by linarith [(lt_min_iff.mp hd_lt).2]
        have had_nd : ¬ isDyadicReal (a + d) := fun hsum ↦
          had (by simpa using isDyadicReal_sub hsum hdd)
        have hlt_pref : ∀ i < k - 1, a + d < y i := fun i hi ↦
          lt_of_lt_of_le had_lt_y (hyPA.antitone (by omega))
        have hcf3 : cardinalFun y (a + d) = 3 := by
          rw [cardinalFun_eq_tailSeq_of_lt_prefix hyPA (k - 1) hlt_pref, htail1,
            cardinalFun_repDyadicSeq_add_dyadic ha_half 1 hd0 had1 hdd,
            cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith, had1⟩ had_nd]
          norm_num
        have hmem_ad : a + d ∈ achievementSet y :=
          cardinalFun_ne_zero_iff.mp (by rw [hcf3]; norm_num)
        exact h3_notMem (mem_cardinalRange_iff.mpr ⟨a + d, hmem_ad, hcf3⟩)
      refine ⟨by omega, ?_⟩
      rw [tailSeq_succ, hy_k2, show k - 2 + 1 = k - 1 by omega, htail1]
      rfl
    have hind : ∀ r : ℕ, 2 ≤ r → r ≤ m →
        r ≤ k ∧ tailSeq (k - r) y = repDyadicSeq a r := by
      intro r hr2 hrm
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr2
      induction q with
      | zero => exact hk2_step
      | succ q ih =>
        have hq2 : 2 ≤ 2 + q := by omega
        have hqm : 2 + q ≤ m := by omega
        obtain ⟨hqk, hqtail⟩ := ih hq2 hqm
        have hcf_self :
            cardinalFun (repDyadicSeq a (2 + q)) a = ((1 + (2 + q) : ℕ) : Cardinal) := by
          rw [cardinalFun_repDyadicSeq_self ha_pos (2 + q),
            cardinalFun_dyadicSeq_of_not_dyadic ⟨ha_pos, ha_lt_one⟩ had]
          push_cast
          ring
        have hnot : ((1 + (2 + q) : ℕ) : Cardinal) ∉ cardinalRange y := by
          rw [hyR]
          exact hdisj (1 + (2 + q)) (by omega) (by omega)
        have hstep := step_repDyadicSeq_of_self_notMem hyPA (by omega) hqk rfl hqtail (by omega)
          hcf_self hnot
        simpa [Nat.add_assoc] using hstep
    obtain ⟨hmk, hmtail⟩ := hind m (by omega) le_rfl
    obtain ⟨d, hd0, hd_lt, hdd⟩ := exists_small_dyadic_inv_two_pow (sub_pos.mpr ha_lt_one)
    have had1 : a + d < 1 := by linarith
    have had_nd : ¬ isDyadicReal (a + d) := fun hsum ↦
      had (by simpa using isDyadicReal_sub hsum hdd)
    have hcf_rep : cardinalFun (repDyadicSeq a m) (a + d) = ((1 + 2 * m : ℕ) : Cardinal) := by
      rw [cardinalFun_repDyadicSeq_add_dyadic ha_half m hd0 had1 hdd,
        cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith, had1⟩ had_nd]
      push_cast
      ring
    have hle_rep : ((2 * m : ℕ) : Cardinal) ≤ cardinalFun (repDyadicSeq a m) (a + d) := by
      rw [hcf_rep]
      exact_mod_cast (by omega : 2 * m ≤ 1 + 2 * m)
    have hge : ((2 * m : ℕ) : Cardinal) ≤ cardinalFun y (a + d) :=
      hle_rep.trans (hmtail ▸ cardinalFun_tailSeq_le hyPA (k - m) (a + d))
    have hne0 : cardinalFun y (a + d) ≠ 0 := by
      intro h0
      rw [h0] at hge
      have : 2 * m ≤ 0 := by exact_mod_cast hge
      omega
    exact ⟨cardinalFun y (a + d),
      hyR ▸ mem_cardinalRange_iff.mpr ⟨a + d, cardinalFun_ne_zero_iff.mp hne0, rfl⟩, hge⟩

private lemma finset_notMem_I1Class_of_disjoint_Icc {s : Finset ℕ} {m : ℕ}
    (hcheck : 3 ≤ m ∧ (∃ k ∈ s, 3 ≤ k) ∧ (∀ j ∈ Finset.Icc 3 m, j ∉ s) ∧ (∀ k ∈ s, k < 2 * m))
    {M : Set Cardinal} (hM : M = (s : Set ℕ).image Nat.cast) : M ∉ I1Class := by
  intro hI
  obtain ⟨hm, ⟨k₀, hk₀_s, hk₀3⟩, hdisj_s, hub_s⟩ := hcheck
  have hB : IsBoundedRange M := by
    rw [hM, isBoundedRange_iff]
    refine ⟨s.sup id, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast Finset.le_sup (f := id) hn
  have hne : M ≠ {1, 2} := fun hEq ↦ by
    have hmem : (k₀ : Cardinal) ∈ M := by
      rw [hM]
      exact ⟨k₀, hk₀_s, rfl⟩
    rw [hEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · have : k₀ = 1 := by exact_mod_cast h1
      omega
    · have : k₀ = 2 := by exact_mod_cast h2
      omega
  have hdisj : ∀ j : ℕ, 3 ≤ j → j ≤ m → (j : Cardinal) ∉ M := by
    intro j hj3 hjm hjM
    rw [hM] at hjM
    obtain ⟨n, hn_s, hnj⟩ := hjM
    have hEq : n = j := by exact_mod_cast hnj
    exact hdisj_s j (Finset.mem_Icc.mpr ⟨hj3, hjm⟩) (hEq ▸ hn_s)
  obtain ⟨c, hcM, hge⟩ :=
    exists_ge_two_mul_of_mem_I1Class_of_disjoint_Icc hI hB hne hm hdisj
  rw [hM] at hcM
  obtain ⟨n, hn_s, rfl⟩ := hcM
  have hle : 2 * m ≤ n := by exact_mod_cast hge
  exact not_lt_of_ge hle (hub_s n hn_s)

/-- `{1, 2, 4}` does not belong to `I1Class`. -/
theorem one_two_four_notMem_I1Class : ({1, 2, 4} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 4}) (m := 3) (by decide) (by ext c; simp)

/-- `{1, 2, 4}` belongs to `IClass \ I1Class`. -/
theorem one_two_four_mem_IClass_diff_I1Class :
    ({1, 2, 4} : Set Cardinal) ∈ IClass \ I1Class :=
  ⟨one_two_four_mem_IClass, one_two_four_notMem_I1Class⟩

/-- The classes `IClass` and `I1Class` are distinct. -/
theorem IClass_ne_I1Class : IClass ≠ I1Class :=
  fun h ↦ one_two_four_notMem_I1Class (h ▸ one_two_four_mem_IClass)

/-- `{1, 2, 5}` does not belong to `I1Class`. -/
theorem set_125_notMem_I1Class : ({1, 2, 5} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 5}) (m := 4) (by decide) (by ext c; simp)

/-- `{1, 2, 6}` does not belong to `I1Class`. -/
theorem set_126_notMem_I1Class : ({1, 2, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 6}) (m := 5) (by decide) (by ext c; simp)

/-- `{1, 2, 4, 5}` does not belong to `I1Class`. -/
theorem set_1245_notMem_I1Class : ({1, 2, 4, 5} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 4, 5}) (m := 3) (by decide) (by ext c; simp)

/-- `{1, 2, 5, 6}` does not belong to `I1Class`. -/
theorem set_1256_notMem_I1Class : ({1, 2, 5, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 5, 6}) (m := 4) (by decide) (by ext c; simp)

/-- `{1, 2, 5, 7}` does not belong to `I1Class`. -/
theorem set_1257_notMem_I1Class : ({1, 2, 5, 7} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 5, 7}) (m := 4) (by decide) (by ext c; simp)

/-- `{1, 2, 5, 6, 7}` does not belong to `I1Class`. -/
theorem set_12567_notMem_I1Class : ({1, 2, 5, 6, 7} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_disjoint_Icc (s := {1, 2, 5, 6, 7}) (m := 4) (by decide)
    (by ext c; simp)

end Papers.arxiv_2508_13016
