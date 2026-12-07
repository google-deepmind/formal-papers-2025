module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22635.FirstAppearance
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Operational New-Denominator Sieve and Asymptotic Density

Formalization of the operational new-denominator sieve (Section 2), the Section 8.3
interleaved arithmetic progressions and asymptotic density $\rho(i) \sim \frac{3}{\sqrt{2}}
i^{-1/2} = \Theta(i^{-1/2})$, and the "New Denominator?" column of Appendix A in Paul
Alexander Bilokon, *A Sieve on Rational Imbalances and the First Appearance of Denominators*
(`arXiv:2510.22635v2`).

## Main declarations

* `Papers.arxiv_2510_22635.isNewDenominatorAt`,
  `Papers.arxiv_2510_22635.nth_isNewDenominatorAt`,
  `Papers.arxiv_2510_22635.sieve_newDenominator_eq_firstAppearanceSeq`:
  operational new-denominator sieve predicate and its exact `Nat.nth` correspondence with
  `firstAppearanceSeq`.
* `Papers.arxiv_2510_22635.count_isNewDenominatorAt_firstAppearanceSeq`,
  `Papers.arxiv_2510_22635.count_isNewDenominatorAt_block_end`,
  `Papers.arxiv_2510_22635.count_isNewDenominatorAt_block_bounds`,
  `Papers.arxiv_2510_22635.existsUnique_block_of_six_le`:
  exact cumulative count of new denominators at first appearances and block ends, general
  block-sandwich bounds, and unique block decomposition for `i ≥ 6`.
* `Papers.arxiv_2510_22635.firstAppearanceSeq_even_subseq`,
  `Papers.arxiv_2510_22635.firstAppearanceSeq_odd_subseq`:
  Section 8.3 interleaved arithmetic progressions in `firstAppearanceSeq`.
* `Papers.arxiv_2510_22635.tendsto_count_isNewDenominatorAt_div_sqrt`,
  `Papers.arxiv_2510_22635.tendsto_density_isNewDenominatorAt_mul_sqrt`,
  `Papers.arxiv_2510_22635.isTheta_density_isNewDenominatorAt`:
  Section 8.3 asymptotic limit $\mathrm{count}(i) / \sqrt{i} \to 3 / \sqrt{2}$ and exact
  order $\rho(i) = \Theta(i^{-1/2})$.
* `Papers.arxiv_2510_22635.appendixA_newDenominator`:
  verification of the "New Denominator?" column (`i = 0 .. 14`) in Appendix A.

## Source correspondence

* Section 2, Operational sieve recording new denominators, `main__8_.tex:86-87`.
* Section 8.3, Analytical structure (interleaved progressions and density), `main__8_.tex:256-265`.
* Appendix A, Sample Table of the Imbalance Sieve, `main__8_.tex:297-327`.
-/

public section

namespace Papers.arxiv_2510_22635

/-- Operational sieve predicate: `isNewDenominatorAt k` holds when the reduced denominator at
iteration index `k` has not appeared at any earlier iteration index `j < k`. -/
def isNewDenominatorAt (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k →
    reducedDenominator ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
      reducedDenominator ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)

theorem isNewDenominatorAt_def (k : ℕ) :
    isNewDenominatorAt k =
      (∀ j : ℕ, j < k →
        reducedDenominator ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
          reducedDenominator ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)) := by
  unfold isNewDenominatorAt; rfl

theorem isNewDenominatorAt_iff (k : ℕ) :
    isNewDenominatorAt k ↔
      ∀ j : ℕ, j < k →
        reducedDenominator ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
          reducedDenominator ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ) := by
  unfold isNewDenominatorAt; rfl

/-- Computable decidability of `isNewDenominatorAt` via bounded quantification over `j < k`. -/
instance instDecidablePredIsNewDenominatorAt : DecidablePred isNewDenominatorAt :=
  fun k ↦ decidable_of_iff' _ (isNewDenominatorAt_iff k)

private theorem reducedDenominator_sievePairOfIndex_firstAppearanceIndex
    {d : ℕ} (hd : 2 ≤ d) :
    reducedDenominator
      ((sievePairOfIndex (firstAppearanceIndex d)).1 : ℤ)
      ((sievePairOfIndex (firstAppearanceIndex d)).2 : ℤ) = d := by
  have hspec := firstWitnessPair_spec hd
  have hidx : firstAppearanceIndex d =
      iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 := by
    rw [firstAppearanceIndex_eq hd, hspec.2.2.2.2.2, oddFirstIndex_def, evenFirstIndex_def]
  rw [hidx, sievePairOfIndex_iterationIndex hspec.1 hspec.2.1 hspec.2.2.1]
  exact hspec.2.2.2.2.1

/-- An iteration index `k` records a new denominator if and only if `k` equals the first
appearance index of the reduced denominator at `k`. -/
theorem isNewDenominatorAt_iff_eq_firstAppearanceIndex (k : ℕ) :
    isNewDenominatorAt k ↔
      k = firstAppearanceIndex
        (reducedDenominator ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)) := by
  have hadm := sievePairOfIndex_admissible k
  have hiter := iterationIndex_sievePairOfIndex k
  set d := reducedDenominator ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)
  have hle : firstAppearanceIndex d ≤ k := by
    have h := firstAppearanceIndex_le hadm.1 hadm.2.1 hadm.2.2 (rfl : _ = d)
    rwa [hiter] at h
  constructor
  · intro hnew
    refine le_antisymm ?_ hle
    rw [firstAppearanceIndex_def]
    refine le_csInf ⟨k, mem_denominatorIndices_iff.mpr
      ⟨(sievePairOfIndex k).1, (sievePairOfIndex k).2,
        hadm.1, hadm.2.1, hadm.2.2, hiter, rfl⟩⟩ ?_
    intro m hm
    rcases mem_denominatorIndices_iff.mp hm with ⟨p, q, hp, hq, hqp, rfl, hden⟩
    by_contra! hlt
    have hneq := hnew (iterationIndex p q) hlt
    rw [sievePairOfIndex_iterationIndex hp hq hqp] at hneq
    exact hneq hden
  · intro hk j hj hden
    have hadm_j := sievePairOfIndex_admissible j
    have hle_j := firstAppearanceIndex_le hadm_j.1 hadm_j.2.1 hadm_j.2.2 hden
    rw [iterationIndex_sievePairOfIndex j, ← hk] at hle_j
    omega

/-- An iteration index `k` records a new denominator if and only if `k` lies in the range of
`fun n ↦ firstAppearanceIndex (firstAppearanceSeq n)`. -/
theorem isNewDenominatorAt_iff_mem_range (k : ℕ) :
    isNewDenominatorAt k ↔ ∃ n : ℕ, firstAppearanceIndex (firstAppearanceSeq n) = k := by
  rw [isNewDenominatorAt_iff_eq_firstAppearanceIndex]
  constructor
  · intro hk
    have hadm := sievePairOfIndex_admissible k
    have hd2 : 2 ≤ reducedDenominator ((sievePairOfIndex k).1 : ℤ)
        ((sievePairOfIndex k).2 : ℤ) :=
      two_le_reducedDenominator (by exact_mod_cast hadm.2.1) (by exact_mod_cast hadm.2.2)
    rcases firstAppearanceSeq_bijOn.surjOn hd2 with ⟨n, -, hn⟩
    exact ⟨n, by rw [hn, ← hk]⟩
  · rintro ⟨n, rfl⟩
    rw [reducedDenominator_sievePairOfIndex_firstAppearanceIndex (two_le_firstAppearanceSeq n)]

private theorem infinite_setOf_isNewDenominatorAt :
    (Set.ofPred isNewDenominatorAt).Infinite := by
  refine (Set.infinite_range_of_injective firstAppearanceSeq_strictMono_index.injective).mono ?_
  rintro k ⟨n, rfl⟩
  exact (isNewDenominatorAt_iff_mem_range _).mpr ⟨n, rfl⟩

/-- The `n`-th iteration index at which a new denominator appears equals
`firstAppearanceIndex (firstAppearanceSeq n)`. -/
theorem nth_isNewDenominatorAt (n : ℕ) :
    Nat.nth isNewDenominatorAt n = firstAppearanceIndex (firstAppearanceSeq n) := by
  have hinf := infinite_setOf_isNewDenominatorAt
  let f : ℕ → ℕ := fun m ↦ firstAppearanceIndex (firstAppearanceSeq m)
  have hmem : ∀ m, m ∈ {k : ℕ | ∀ hf : Set.Finite (Set.ofPred isNewDenominatorAt),
      k < hf.toFinset.card} :=
    fun _ hf ↦ absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun k hk ↦ by
      rcases (isNewDenominatorAt_iff_mem_range k).mp hk with ⟨m, hm⟩
      exact ⟨m, hmem m, hm⟩)
    (fun m _ ↦ (isNewDenominatorAt_iff_mem_range (f m)).mpr ⟨m, rfl⟩)
    (firstAppearanceSeq_strictMono_index.strictMonoOn _)
  exact (heq (hmem n)).symm

/-- The reduced denominator at the `n`-th new-denominator sieve index equals
`firstAppearanceSeq n`. -/
theorem sieve_newDenominator_eq_firstAppearanceSeq (n : ℕ) :
    let pq := sievePairOfIndex (Nat.nth isNewDenominatorAt n)
    reducedDenominator (pq.1 : ℤ) (pq.2 : ℤ) = firstAppearanceSeq n := by
  dsimp only
  rw [nth_isNewDenominatorAt n]
  exact reducedDenominator_sievePairOfIndex_firstAppearanceIndex (two_le_firstAppearanceSeq n)

/-- Cumulative count of new denominators up to the `n`-th first appearance inclusive. -/
theorem count_isNewDenominatorAt_firstAppearanceSeq (n : ℕ) :
    Nat.count isNewDenominatorAt (firstAppearanceIndex (firstAppearanceSeq n) + 1) = n + 1 := by
  rw [← nth_isNewDenominatorAt n]
  exact Nat.count_nth_succ_of_infinite infinite_setOf_isNewDenominatorAt n

/-- Cumulative count of new denominators at the end of block `m`. -/
theorem count_isNewDenominatorAt_block_end (m : ℕ) :
    Nat.count isNewDenominatorAt (2 * m ^ 2 + 7 * m + 6) = 3 * m + 4 := by
  have h1 : firstAppearanceIndex (firstAppearanceSeq (3 * m + 3)) + 1 =
      2 * m ^ 2 + 7 * m + 6 := by
    rw [firstAppearanceSeq_three_mul_add_three m,
      (firstAppearanceIndex_firstAppearanceSeq_blocks m).2.2.2]
  have h2 : (3 * m + 3) + 1 = 3 * m + 4 := by ring
  rw [← h1, ← h2]
  exact count_isNewDenominatorAt_firstAppearanceSeq (3 * m + 3)

/-- Verification of the "New Denominator?" column (`i = 0 .. 14`) in Appendix A
(`main__8_.tex:303-317`). -/
theorem appendixA_newDenominator :
    (List.range 15).map (fun i ↦ decide (isNewDenominatorAt i)) =
      [true, true, true, false, false, true, false, false, true, true,
       false, false, false, false, true] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  have hd : ∀ i : ℕ, decide (isNewDenominatorAt i) =
      decide (∀ j ∈ List.range i,
        reducedDenominator ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
          reducedDenominator ((sievePairOfIndex i).1 : ℤ) ((sievePairOfIndex i).2 : ℤ)) := by
    intro i
    apply decide_eq_decide.mpr
    simp [isNewDenominatorAt_iff, List.mem_range]
  simp only [hd, List.range_succ, List.range_zero, List.not_mem_nil]
  norm_num [sievePairOfIndex_zero, sievePairOfIndex_succ,
    reducedDenominator_eq_div_gcd, Int.gcd_def]

/-- Even-indexed subsequence of `firstAppearanceSeq` (Section 8.3, `main__8_.tex:262`):
at indices `3 * m + 1`, the sequence enumerates the even arithmetic progression `2 * m + 2`. -/
theorem firstAppearanceSeq_even_subseq (m : ℕ) :
    firstAppearanceSeq (3 * m + 1) = 2 * m + 2 := by
  rw [firstAppearanceSeq_three_mul_add_one]
  ring

/-- Odd-indexed subsequences of `firstAppearanceSeq` (Section 8.3, `main__8_.tex:262`):
at indices `3 * m + 2` and `3 * m + 3`, the sequence enumerates `4 * m + 5` and `4 * m + 7`
(which together with `firstAppearanceSeq 0 = 3` cover all odd integers `≥ 3`). -/
theorem firstAppearanceSeq_odd_subseq (m : ℕ) :
    firstAppearanceSeq (3 * m + 2) = 4 * m + 5 ∧
      firstAppearanceSeq (3 * m + 3) = 4 * m + 7 :=
  ⟨firstAppearanceSeq_three_mul_add_two m, firstAppearanceSeq_three_mul_add_three m⟩

/-- Block-sandwich bounds for `Nat.count isNewDenominatorAt i`: whenever
`2 * m ^ 2 + 7 * m + 6 ≤ i` and `i < 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6`, the cumulative count
satisfies `3 * m + 4 ≤ Nat.count isNewDenominatorAt i ≤ 3 * m + 7`. -/
theorem count_isNewDenominatorAt_block_bounds {m i : ℕ}
    (hlo : 2 * m ^ 2 + 7 * m + 6 ≤ i)
    (hhi : i < 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6) :
    3 * m + 4 ≤ Nat.count isNewDenominatorAt i ∧
      Nat.count isNewDenominatorAt i ≤ 3 * m + 7 := by
  refine ⟨?_, ?_⟩
  · rw [← count_isNewDenominatorAt_block_end m]
    exact Nat.count_monotone isNewDenominatorAt hlo
  · have hle : i ≤ 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6 := Nat.le_of_lt hhi
    have hcnt := Nat.count_monotone isNewDenominatorAt hle
    rw [count_isNewDenominatorAt_block_end (m + 1)] at hcnt
    omega

private theorem blockEnd_strictMono :
    StrictMono (fun m : ℕ ↦ 2 * m ^ 2 + 7 * m + 6) := by
  refine strictMono_nat_of_lt_succ ?_
  intro m
  nlinarith

private theorem exists_block_of_six_le {i : ℕ} (hi : 6 ≤ i) :
    ∃ m : ℕ, 2 * m ^ 2 + 7 * m + 6 ≤ i ∧ i < 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 6 := ⟨i - 6, by omega⟩
  clear hi
  induction k with
  | zero =>
    exact ⟨0, by norm_num, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨m, hlo, hhi⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
    · exact ⟨m, Nat.le_succ_of_le hlo, hlt⟩
    · refine ⟨m + 1, by omega, ?_⟩
      nlinarith

/-- Every `i ≥ 6` lies in a unique block
`[2 * m ^ 2 + 7 * m + 6, 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6)`. -/
theorem existsUnique_block_of_six_le {i : ℕ} (hi : 6 ≤ i) :
    ∃! m : ℕ, 2 * m ^ 2 + 7 * m + 6 ≤ i ∧ i < 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6 := by
  rcases exists_block_of_six_le hi with ⟨m, hlo, hhi⟩
  refine ⟨m, ⟨hlo, hhi⟩, ?_⟩
  rintro m' ⟨hlo', hhi'⟩
  by_contra hne
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · have hle : 2 * (m' + 1) ^ 2 + 7 * (m' + 1) + 6 ≤ 2 * m ^ 2 + 7 * m + 6 :=
      blockEnd_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · exact hne rfl
  · have hle : 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6 ≤ 2 * m' ^ 2 + 7 * m' + 6 :=
      blockEnd_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- Asymptotic ratio of the cumulative count of new denominators to $\sqrt{i}$
(Section 8.3, `main__8_.tex:263`):
$\mathrm{count}(i) / \sqrt{i} \to 3 / \sqrt{2}$ as $i \to \infty$. -/
theorem tendsto_count_isNewDenominatorAt_div_sqrt :
    Filter.Tendsto
      (fun i : ℕ ↦ (Nat.count isNewDenominatorAt i : ℝ) / Real.sqrt (i : ℝ))
      Filter.atTop (nhds (3 / Real.sqrt 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  refine ⟨max 6 (2 * (N + 2) ^ 2), ?_⟩
  intro i hi
  have hi6 : 6 ≤ i := le_trans (le_max_left _ _) hi
  have hiN : 2 * (N + 2) ^ 2 ≤ i := le_trans (le_max_right _ _) hi
  rcases exists_block_of_six_le hi6 with ⟨m, hlo, hhi⟩
  have hNm : N ≤ m := by
    by_contra! hm
    have h1 : m + 3 ≤ N + 2 := by omega
    have h2 : 2 * (m + 1) ^ 2 + 7 * (m + 1) + 6 < 2 * (m + 3) ^ 2 := by nlinarith
    have h3 : 2 * (m + 3) ^ 2 ≤ 2 * (N + 2) ^ 2 := by nlinarith
    omega
  obtain ⟨hc_lo, hc_hi⟩ := count_isNewDenominatorAt_block_bounds hlo hhi
  set c : ℝ := (Nat.count isNewDenominatorAt i : ℝ)
  have hc_lo_r : 3 * (m : ℝ) + 4 ≤ c := by
    have h := Nat.cast_le (α := ℝ).mpr hc_lo
    push_cast at h
    exact h
  have hc_hi_r : c ≤ 3 * (m : ℝ) + 7 := by
    have h := Nat.cast_le (α := ℝ).mpr hc_hi
    push_cast at h
    exact h
  have hi_lo_nat : 2 * (m + 1) ^ 2 ≤ i := by nlinarith
  have hi_hi_nat : i ≤ 2 * (m + 3) ^ 2 := by nlinarith
  have hi_lo_r : 2 * ((m : ℝ) + 1) ^ 2 ≤ (i : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hi_lo_nat
    push_cast at h
    exact h
  have hi_hi_r : (i : ℝ) ≤ 2 * ((m : ℝ) + 3) ^ 2 := by
    have h := Nat.cast_le (α := ℝ).mpr hi_hi_nat
    push_cast at h
    exact h
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_lo : Real.sqrt 2 * ((m : ℝ) + 1) ≤ Real.sqrt (i : ℝ) := by
    calc Real.sqrt 2 * ((m : ℝ) + 1)
        = Real.sqrt 2 * Real.sqrt (((m : ℝ) + 1) ^ 2) := by
          rw [Real.sqrt_sq hm1_pos.le]
      _ = Real.sqrt (2 * ((m : ℝ) + 1) ^ 2) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt (i : ℝ) := Real.sqrt_le_sqrt hi_lo_r
  have hsqrt_hi : Real.sqrt (i : ℝ) ≤ Real.sqrt 2 * ((m : ℝ) + 3) := by
    calc Real.sqrt (i : ℝ)
        ≤ Real.sqrt (2 * ((m : ℝ) + 3) ^ 2) := Real.sqrt_le_sqrt hi_hi_r
      _ = Real.sqrt 2 * Real.sqrt (((m : ℝ) + 3) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 * ((m : ℝ) + 3) := by
          rw [Real.sqrt_sq hm3_pos.le]
  have hsqrt_i_pos : (0 : ℝ) < Real.sqrt (i : ℝ) := lt_of_lt_of_le (by positivity) hsqrt_lo
  have h_upper : c / Real.sqrt (i : ℝ) - 3 / Real.sqrt 2 ≤ 5 / ((m : ℝ) + 1) := by
    have h1 : c / Real.sqrt (i : ℝ) ≤ (3 * (m : ℝ) + 7) / (Real.sqrt 2 * ((m : ℝ) + 1)) :=
      div_le_div₀ (by positivity) hc_hi_r (by positivity) hsqrt_lo
    have h2 : (3 * (m : ℝ) + 7) / (Real.sqrt 2 * ((m : ℝ) + 1)) - 3 / Real.sqrt 2 =
        4 / (Real.sqrt 2 * ((m : ℝ) + 1)) := by
      field_simp
      ring
    have h3 : 4 / (Real.sqrt 2 * ((m : ℝ) + 1)) ≤ 5 / ((m : ℝ) + 1) :=
      div_le_div₀ (by norm_num) (by norm_num) hm1_pos
        (le_mul_of_one_le_left hm1_pos.le hsqrt2_ge1)
    linarith
  have h_lower : 3 / Real.sqrt 2 - c / Real.sqrt (i : ℝ) ≤ 5 / ((m : ℝ) + 1) := by
    have h1 : (3 * (m : ℝ) + 4) / (Real.sqrt 2 * ((m : ℝ) + 3)) ≤ c / Real.sqrt (i : ℝ) :=
      div_le_div₀ (by positivity) hc_lo_r hsqrt_i_pos hsqrt_hi
    have h2 : 3 / Real.sqrt 2 - (3 * (m : ℝ) + 4) / (Real.sqrt 2 * ((m : ℝ) + 3)) =
        5 / (Real.sqrt 2 * ((m : ℝ) + 3)) := by
      field_simp
      ring
    have h3 : 5 / (Real.sqrt 2 * ((m : ℝ) + 3)) ≤ 5 / ((m : ℝ) + 1) := by
      refine div_le_div₀ (by norm_num) le_rfl hm1_pos ?_
      calc (m : ℝ) + 1
          ≤ (m : ℝ) + 3 := by linarith
        _ ≤ Real.sqrt 2 * ((m : ℝ) + 3) := le_mul_of_one_le_left hm3_pos.le hsqrt2_ge1
    linarith
  have habs : |c / Real.sqrt (i : ℝ) - 3 / Real.sqrt 2| ≤ 5 / ((m : ℝ) + 1) :=
    abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩
  have hmN_r : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have h := Nat.cast_le (α := ℝ).mpr hNm
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h5_lt : 5 / ((m : ℝ) + 1) < ε := by
    have hle : 5 / ((m : ℝ) + 1) ≤ 5 / ((N : ℝ) + 1) :=
      div_le_div₀ (by norm_num) le_rfl hN_pos hmN_r
    have hlt : 5 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have h5 : 5 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt hle hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt habs h5_lt

/-- Rescaled asymptotic limit of the empirical density $\rho(i) = \mathrm{count}(i)/i$
(Section 8.3, `main__8_.tex:263`):
$\rho(i) \sqrt{i} \to 3 / \sqrt{2}$ as $i \to \infty$. -/
theorem tendsto_density_isNewDenominatorAt_mul_sqrt :
    Filter.Tendsto
      (fun i : ℕ ↦ ((Nat.count isNewDenominatorAt i : ℝ) / (i : ℝ)) * Real.sqrt (i : ℝ))
      Filter.atTop (nhds (3 / Real.sqrt 2)) := by
  refine tendsto_count_isNewDenominatorAt_div_sqrt.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici 1, Filter.mem_atTop 1, fun i (hi : 1 ≤ i) ↦ ?_⟩
  dsimp only
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hsqrt_ne : Real.sqrt (i : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hi_pos
  have hmul : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) = (i : ℝ) :=
    Real.mul_self_sqrt hi_pos.le
  calc (Nat.count isNewDenominatorAt i : ℝ) / Real.sqrt (i : ℝ)
      = ((Nat.count isNewDenominatorAt i : ℝ) /
          (Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ))) * Real.sqrt (i : ℝ) := by
        field_simp
    _ = ((Nat.count isNewDenominatorAt i : ℝ) / (i : ℝ)) * Real.sqrt (i : ℝ) := by
        rw [hmul]

/-- Exact asymptotic order $\rho(i) = \Theta(i^{-1/2})$ of the new-denominator density
(Section 8.3, `main__8_.tex:263`). -/
theorem isTheta_density_isNewDenominatorAt :
    Asymptotics.IsTheta Filter.atTop
      (fun i : ℕ ↦ (Nat.count isNewDenominatorAt i : ℝ) / (i : ℝ))
      (fun i : ℕ ↦ ((i : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hne : (3 : ℝ) / Real.sqrt 2 ≠ 0 := by positivity
  have hdiv : Filter.Tendsto
      (fun i : ℕ ↦
        ((Nat.count isNewDenominatorAt i : ℝ) / (i : ℝ)) /
          ((i : ℝ) ^ (-(1 / 2 : ℝ))))
      Filter.atTop (nhds (3 / Real.sqrt 2)) := by
    refine tendsto_density_isNewDenominatorAt_mul_sqrt.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici 1, Filter.mem_atTop 1, fun i (_ : 1 ≤ i) ↦ ?_⟩
    dsimp only
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [Real.rpow_neg hi_nonneg (1 / 2), ← Real.sqrt_eq_rpow (i : ℝ), div_inv_eq_mul]
  exact (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero hdiv hne).symm

end Papers.arxiv_2510_22635
