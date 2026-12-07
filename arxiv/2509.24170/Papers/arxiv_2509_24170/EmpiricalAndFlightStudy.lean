module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Meyer, "Sign and signed rank tests
   for paired functions", arXiv:2509.24170 (v2), https://arxiv.org/abs/2509.24170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2509_24170.EmpiricalStudy
public import Papers.arxiv_2509_24170.FunctionalSignTests
public import Papers.arxiv_2509_24170.SignedDoublyRanked

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Crossover Flight Study Reanalysis and Joint Continuous-Curve Witness

This module formalizes Section 6 of Mark J. Meyer, *Sign and signed rank tests for paired
functions* (`arXiv:2509.24170v2`, `signed_drt.tex`, lines 467–495)
and re-exports Section 5 (`EmpiricalStudy`) under standard Lean axioms:

1. **Flight study design and null moments (lines 467–495)**:
   the crossover sample size $n = 34$ (`flightStudySampleSize`), the 5-minute grid count
   $S = 79$ (`flightStudyGridCount`, `odd_flightStudyGridCount`, `evenGridPosProb_flightStudy`),
   and exact null means and variances for the Wilcoxon signed-rank and functional sign tests
   (`flightStudy_wilcoxonPlus_null_mean`, `flightStudy_wilcoxon_null_variance`,
   `flightStudy_wilcoxonPlus_null_variance`, `flightStudy_fst_null_mean`,
   `flightStudy_fst_null_variance`).
2. **Exact two-sided $\mathrm{Bin}(n, 1/2)$ and Wilcoxon signed-rank $p$-values (Table 3,
   lines 474–490)**:
   closed-form two-sided binomial tail probability (`twoSidedBinomialHalfPValue`,
   `binomial_half_twoSidedTail_eq`), dynamic-programming subset-sum table for the one-sided
   Wilcoxon signed-rank null law (`wilcoxonStep`, `wilcoxonDPTable`, `twoSidedWilcoxonPValue`,
   `wilcoxonPlusNullLaw_eq_sum_dirac`, `wilcoxonPlusNullLaw_twoSidedTail_eq`), and exact
   rational evaluations and 4-decimal-place brackets for all nine test results in Table 3
   across HR, rMSSD, SDNN, HF, and LF (`flightStudy_fst_hr_pvalue`,
   `flightStudy_fst_rmssd_int_pvalue`, `flightStudy_fst_thirteen_pvalue`,
   `flightStudy_fst_twelve_pvalue`, `flightStudy_sdrt_hr_pvalue`,
   `flightStudy_sdrt_rmssd_pvalue`, `flightStudy_sdrt_sdnn_pvalue`,
   `flightStudy_sdrt_hf_pvalue`, `flightStudy_sdrt_lf_pvalue`).
3. **Joint intended-domain non-vacuity witness on continuous Karhunen–Loève paired curves**:
   an explicit continuous-curve paired functional process `X` built from `klBasisFun 0` and
   `klBasisFun 1` on `[0, 1]` and an odd evaluation grid `![1 / 4, 1 / 2, 3 / 4]` under the
   product Rademacher law, simultaneously realizing pathwise continuity and the exact finite-sample
   null laws of `fstSuffStat`, `fstIntStat`, `sdrtStatNoZero`, and `sdrtStatPlusNoZero`
   (`flightStudy_paired_curves_joint_witness`).

## Main declarations

- **Flight study design & null moments**: `flightStudySampleSize`, `flightStudySampleSize_def`,
  `flightStudyGridCount`, `flightStudyGridCount_def`, `odd_flightStudyGridCount`,
  `evenGridPosProb_flightStudy`, `flightStudy_wilcoxonPlus_null_mean`,
  `flightStudy_wilcoxon_null_variance`, `flightStudy_wilcoxonPlus_null_variance`,
  `flightStudy_fst_null_mean`, `flightStudy_fst_null_variance`.
- **Exact Table 3 binomial & Wilcoxon $p$-values**: `twoSidedBinomialHalfPValue`,
  `twoSidedBinomialHalfPValue_def`, `binomial_half_twoSidedTail_eq`, `flightStudy_fst_hr_pvalue`,
  `flightStudy_fst_rmssd_int_pvalue`, `flightStudy_fst_thirteen_pvalue`,
  `flightStudy_fst_twelve_pvalue`, `wilcoxonStep`, `wilcoxonStep_def`, `wilcoxonDPTable`,
  `wilcoxonDPTable_def`, `twoSidedWilcoxonPValue`, `twoSidedWilcoxonPValue_def`,
  `wilcoxonPlusNullLaw_eq_sum_dirac`, `wilcoxonPlusNullLaw_twoSidedTail_eq`,
  `flightStudy_sdrt_hr_pvalue`, `flightStudy_sdrt_rmssd_pvalue`, `flightStudy_sdrt_sdnn_pvalue`,
  `flightStudy_sdrt_hf_pvalue`, `flightStudy_sdrt_lf_pvalue`.
- **Joint continuous-curve witness**: `flightStudy_paired_curves_joint_witness`.

## Source correspondence

From `signed_drt.tex` (`arXiv:2509.24170v2`, lines 467–495):

- Section 6 (`\label{s:data}`, lines 467–495): `flightStudySampleSize`, `flightStudyGridCount`,
  `odd_flightStudyGridCount`, `evenGridPosProb_flightStudy`, `flightStudy_wilcoxonPlus_null_mean`,
  `flightStudy_wilcoxon_null_variance`, `flightStudy_wilcoxonPlus_null_variance`,
  `flightStudy_fst_null_mean`, `flightStudy_fst_null_variance`.
- Table 3 (`\label{t:results}`, lines 474–490): `twoSidedBinomialHalfPValue`,
  `binomial_half_twoSidedTail_eq`, `flightStudy_fst_hr_pvalue`,
  `flightStudy_fst_rmssd_int_pvalue`, `flightStudy_fst_thirteen_pvalue`,
  `flightStudy_fst_twelve_pvalue`, `wilcoxonStep`, `wilcoxonDPTable`, `twoSidedWilcoxonPValue`,
  `wilcoxonPlusNullLaw_twoSidedTail_eq`, `flightStudy_sdrt_hr_pvalue`,
  `flightStudy_sdrt_rmssd_pvalue`, `flightStudy_sdrt_sdnn_pvalue`, `flightStudy_sdrt_hf_pvalue`,
  `flightStudy_sdrt_lf_pvalue`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2509_24170

/-! ### Section 6: Crossover Flight Study Design and Null Moments -/

section FlightStudyDesignAndMoments

/-- Sample size $n = 34$ of subjects with paired observations on both flight and control days
in the crossover flight study reanalysis. -/
def flightStudySampleSize : ℕ :=
  34

/-- Definitional unfolding of `flightStudySampleSize`. -/
lemma flightStudySampleSize_def : flightStudySampleSize = 34 :=
  rfl

/-- Number of five-minute post-chamber-activation grid observations $S = 79$ in the flight
study reanalysis. -/
def flightStudyGridCount : ℕ :=
  79

/-- Definitional unfolding of `flightStudyGridCount`. -/
lemma flightStudyGridCount_def : flightStudyGridCount = 79 :=
  rfl

/-- The flight study grid count $S = 79$ is odd. -/
theorem odd_flightStudyGridCount : Odd flightStudyGridCount :=
  ⟨39, rfl⟩

/-- Because the flight study grid count $S = 79$ is odd, `evenGridPosProb 79 = 1 / 2`. -/
theorem evenGridPosProb_flightStudy :
    evenGridPosProb flightStudyGridCount = 1 / 2 := by
  rw [flightStudyGridCount_def, evenGridPosProb_def, ite_eq_left ⟨39, rfl⟩]

/-- Null expectation $n(n + 1)/4 = 297.5$ of the one-sided Wilcoxon signed-rank law at $n = 34$. -/
theorem flightStudy_wilcoxonPlus_null_mean :
    ∫ t : ℝ, t ∂ProbabilityTheory.wilcoxonPlusNullLaw 34 = 297.5 :=
  wilcoxonPlusNullLaw_mean_thirty_four

/-- Null variance $n(n + 1)(2n + 1)/24 = 3421.25$ of `wilcoxonNullLaw 34`. -/
theorem flightStudy_wilcoxon_null_variance :
    Var[id; ProbabilityTheory.wilcoxonNullLaw 34] = 3421.25 := by
  rw [ProbabilityTheory.variance_id_wilcoxonNullLaw 34]
  norm_num

/-- Null variance $n(n + 1)(2n + 1)/24 = 3421.25$ of `wilcoxonPlusNullLaw 34`. -/
theorem flightStudy_wilcoxonPlus_null_variance :
    Var[id; ProbabilityTheory.wilcoxonPlusNullLaw 34] = 3421.25 := by
  rw [ProbabilityTheory.variance_id_wilcoxonPlusNullLaw 34]
  norm_num

/-- Null expectation $34 \times (1/2) = 17$ of the functional sign test under
$\mathrm{Bin}(34, 1/2)$. -/
theorem flightStudy_fst_null_mean :
    ∫ x : ℝ, x ∂Bin(ℝ, 34, ⟨1 / 2, by norm_num⟩) = 17 := by
  change ∫ x : ℝ, id x ∂Bin(ℝ, 34, ⟨1 / 2, by norm_num⟩) = 17
  rw [ProbabilityTheory.integral_of_hasLaw_binomial
    (HasLaw.id (μ := Bin(ℝ, 34, ⟨1 / 2, by norm_num⟩)))]
  norm_num

/-- Null variance $34 \times (1/2) \times (1/2) = 8.5$ of the functional sign test under
$\mathrm{Bin}(34, 1/2)$. -/
theorem flightStudy_fst_null_variance :
    Var[id; Bin(ℝ, 34, ⟨1 / 2, by norm_num⟩)] = 8.5 := by
  rw [TauCeti.Probability.variance_id_map_cast_binomial 34 ⟨1 / 2, by norm_num⟩]
  norm_num

end FlightStudyDesignAndMoments

/-! ### Section 6: Exact Table 3 Binomial and Wilcoxon Signed-Rank $p$-Values -/

section FlightStudyPValues

/-- Exact two-sided $p$-value for an observed count `u` under $\mathrm{Bin}(n, 1/2)$ when
$2\min(u, n - u) < n$:
$p = 2^{1 - n} \sum_{j = 0}^{\min(u, n - u)} \binom{n}{j}$. -/
def twoSidedBinomialHalfPValue (n u : ℕ) : ℚ :=
  (2 * ∑ j ∈ Finset.range (min u (n - u) + 1), n.choose j : ℚ) / (2 ^ n : ℚ)

/-- Definitional unfolding of `twoSidedBinomialHalfPValue`. -/
lemma twoSidedBinomialHalfPValue_def (n u : ℕ) :
    twoSidedBinomialHalfPValue n u =
      (2 * ∑ j ∈ Finset.range (min u (n - u) + 1), n.choose j : ℚ) / (2 ^ n : ℚ) :=
  rfl

private lemma finset_measureReal_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  simp only [measureReal_def]
  rw [← sum_measure_singleton, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]

/-- Exact two-sided tail probability identity for $\mathrm{Bin}(n, 1/2)$: for `u ≤ n` with
`2 * min u (n - u) < n`, the two-sided tail mass
$\mathbb{P}(X \le m \text{ or } X \ge n - m)$ ($m = \min(u, n - u)$) equals
`twoSidedBinomialHalfPValue n u`. -/
theorem binomial_half_twoSidedTail_eq {n u : ℕ} (hu : u ≤ n) (hlt : 2 * min u (n - u) < n) :
    (Bin(n, ⟨1 / 2, by norm_num⟩)).real
        (Set.Iic (min u (n - u)) ∪ Set.Ici (n - min u (n - u))) =
      (twoSidedBinomialHalfPValue n u : ℝ) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ : Measure ℕ := Bin(n, pHalf)
  let m : ℕ := min u (n - u)
  have hm_le : m ≤ n := min_le_of_left_le hu
  have hm_lt : m < n - m := by omega
  have hdisj : Disjoint (Set.Iic m) (Set.Ici (n - m)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ici] at hx1 hx2
    omega
  have hsingle (k : ℕ) (hk : k ≤ n) : μ.real {k} = (n.choose k : ℝ) / (2 : ℝ) ^ n := by
    rw [ProbabilityTheory.binomial_real_singleton]
    have hp : (pHalf : ℝ) = 1 / 2 := rfl
    have h1p : (1 - (pHalf : ℝ)) = 1 / 2 := by rw [hp]; norm_num
    rw [hp, h1p, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, one_div, inv_pow, div_eq_mul_inv]
  have hIic_eq : Set.Iic m = ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := by ext k; simp
  have hlower : μ.real (Set.Iic m) =
      (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ)) / (2 : ℝ) ^ n := by
    rw [hIic_eq, finset_measureReal_eq_sum_singleton, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦
      hsingle j (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hm_le)
  have hIci_split : Set.Ici (n - m) = ((Finset.Icc (n - m) n : Finset ℕ) : Set ℕ) ∪ Set.Ioi n := by
    ext k
    simp only [Set.mem_Ici, Set.mem_union, Finset.mem_coe, Finset.mem_Icc, Set.mem_Ioi]
    omega
  have hIoi_null : μ (Set.Ioi n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := μ))] with k hk
    exact not_lt.mpr hk
  have hIoi_real : μ.real (Set.Ioi n) = 0 := by
    rw [measureReal_def, hIoi_null, ENNReal.toReal_zero]
  have hbij : ∑ k ∈ Finset.Icc (n - m) n, (n.choose k : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n j⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Nat.choose_symm hk.2]
  have hdisj2 : Disjoint ((Finset.Icc (n - m) n : Finset ℕ) : Set ℕ) (Set.Ioi n) := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_Ioi] at hk1 hk2
    omega
  have hupper : μ.real (Set.Ici (n - m)) =
      (∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ)) / (2 : ℝ) ^ n := by
    rw [hIci_split, measureReal_union hdisj2 MeasurableSet.of_discrete, hIoi_real, add_zero,
      finset_measureReal_eq_sum_singleton]
    have hsum : ∑ k ∈ Finset.Icc (n - m) n, μ.real {k} =
        (∑ k ∈ Finset.Icc (n - m) n, (n.choose k : ℝ)) / (2 : ℝ) ^ n := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k hk ↦ hsingle k (Finset.mem_Icc.mp hk).2
    rw [hsum, hbij]
  change μ.real (Set.Iic m ∪ Set.Ici (n - m)) = (twoSidedBinomialHalfPValue n u : ℝ)
  rw [measureReal_union hdisj (MeasurableSet.of_discrete), hlower, hupper,
    twoSidedBinomialHalfPValue_def]
  push_cast
  ring

private def pascalRowStep (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

private def pascalRow (n : ℕ) : List ℕ :=
  Nat.repeat pascalRowStep n [1]

private lemma pascalRow_length (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pascalRowStep (pascalRow n)).length = n + 2
    dsimp [pascalRowStep]
    simp [ih]

private lemma list_getD_zipWith_add (l₁ l₂ : List ℕ) (k : ℕ)
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).getD k 0 = l₁.getD k 0 + l₂.getD k 0 := by
  induction l₁ generalizing l₂ k with
  | nil => simp at hk₁
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hk₂
    | cons b l₂ =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih l₂ k (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)

private lemma list_getD_append_single_zero (l : List ℕ) (k : ℕ) :
    (l ++ [0]).getD k 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih k

private lemma pascalRow_getD (n k : ℕ) :
    (pascalRow n).getD k 0 = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    change (pascalRowStep (pascalRow n)).getD k 0 = (n + 1).choose k
    dsimp [pascalRowStep]
    have hlen1 : k < (0 :: pascalRow n).length ↔ k < n + 2 := by
      rw [List.length_cons, pascalRow_length]
    have hlen2 : k < (pascalRow n ++ [0]).length ↔ k < n + 2 := by
      rw [List.length_append, List.length_singleton, pascalRow_length]
    by_cases hk : k < n + 2
    · rw [list_getD_zipWith_add _ _ k (hlen1.mpr hk) (hlen2.mpr hk)]
      cases k with
      | zero =>
        change 0 + (pascalRow n ++ [0]).getD 0 0 = 1
        rw [list_getD_append_single_zero, ih 0, Nat.choose_zero_right]
      | succ k =>
        rw [List.getD_cons_succ, list_getD_append_single_zero, ih k, ih (k + 1),
          Nat.choose_succ_succ]
    · have hk_ge : n + 1 < k := by omega
      have hlen_step : (List.zipWith (· + ·) (0 :: pascalRow n) (pascalRow n ++ [0])).length =
          n + 2 := by
        simp [pascalRow_length]
      rw [List.getD_eq_default _ _ (by omega), Nat.choose_eq_zero_of_lt hk_ge]

private lemma list_sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ k ∈ Finset.range l.length, l.getD k 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

private lemma sum_choose_range_eq_pascalRow_take_sum (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.range (m + 1), n.choose j = ((pascalRow n).take (m + 1)).sum := by
  have hlen : ((pascalRow n).take (m + 1)).length = m + 1 := by
    rw [List.length_take, pascalRow_length]; omega
  rw [list_sum_eq_sum_range, hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m + 1 := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj_lt,
    ← List.getD_eq_getElem?_getD, pascalRow_getD]

/-- Exact two-sided $\mathrm{Bin}(34, 1/2)$ $p$-value for HR ($U = 23$) in Table 3:
`123722273 / 2147483648` ($\approx 0.057613$, reported as `0.0576`, with $0.05 < p < 0.10$). -/
theorem flightStudy_fst_hr_pvalue :
    twoSidedBinomialHalfPValue 34 23 = 123722273 / 2147483648 ∧
      (576 / 10000 < twoSidedBinomialHalfPValue 34 23 ∧
        twoSidedBinomialHalfPValue 34 23 < 577 / 10000) ∧
      |twoSidedBinomialHalfPValue 34 23 - 576 / 10000| < 5 / 100000 ∧
      (1 / 20 < twoSidedBinomialHalfPValue 34 23 ∧
        twoSidedBinomialHalfPValue 34 23 < 1 / 10) := by
  have hsum : ∑ j ∈ Finset.range (min 23 (34 - 23) + 1), (34 : ℕ).choose j = 494889092 := by
    rw [(by decide : min 23 (34 - 23) = 11),
      sum_choose_range_eq_pascalRow_take_sum 34 11 (by omega)]
    decide
  have hval : twoSidedBinomialHalfPValue 34 23 = 123722273 / 2147483648 := by
    rw [twoSidedBinomialHalfPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided $\mathrm{Bin}(34, 1/2)$ $p$-value for rMSSD (Int.) ($U = 14$) in Table 3:
`840800633 / 2147483648` ($\approx 0.391528$, reported as `0.3915`). -/
theorem flightStudy_fst_rmssd_int_pvalue :
    twoSidedBinomialHalfPValue 34 14 = 840800633 / 2147483648 ∧
      (3915 / 10000 < twoSidedBinomialHalfPValue 34 14 ∧
        twoSidedBinomialHalfPValue 34 14 < 3916 / 10000) ∧
      |twoSidedBinomialHalfPValue 34 14 - 3915 / 10000| < 5 / 100000 := by
  have hsum : ∑ j ∈ Finset.range (min 14 (34 - 14) + 1), (34 : ℕ).choose j = 3363202532 := by
    rw [(by decide : min 14 (34 - 14) = 14),
      sum_choose_range_eq_pascalRow_take_sum 34 14 (by omega)]
    decide
  have hval : twoSidedBinomialHalfPValue 34 14 = 840800633 / 2147483648 := by
    rw [twoSidedBinomialHalfPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided $\mathrm{Bin}(34, 1/2)$ $p$-value for $U = 13$ (rMSSD Suff., SDNN Suff.,
HF Int., and LF Int./Suff.) in Table 3:
`492806723 / 2147483648` ($\approx 0.229481$, reported as `0.2295`). -/
theorem flightStudy_fst_thirteen_pvalue :
    twoSidedBinomialHalfPValue 34 13 = 492806723 / 2147483648 ∧
      (2294 / 10000 < twoSidedBinomialHalfPValue 34 13 ∧
        twoSidedBinomialHalfPValue 34 13 < 2295 / 10000) ∧
      |twoSidedBinomialHalfPValue 34 13 - 2295 / 10000| < 5 / 100000 := by
  have hsum : ∑ j ∈ Finset.range (min 13 (34 - 13) + 1), (34 : ℕ).choose j = 1971226892 := by
    rw [(by decide : min 13 (34 - 13) = 13),
      sum_choose_range_eq_pascalRow_take_sum 34 13 (by omega)]
    decide
  have hval : twoSidedBinomialHalfPValue 34 13 = 492806723 / 2147483648 := by
    rw [twoSidedBinomialHalfPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided $\mathrm{Bin}(34, 1/2)$ $p$-value for $U = 12$ (SDNN Int. and HF Suff.)
in Table 3: `260810783 / 2147483648` ($\approx 0.121449$, reported as `0.1214`). -/
theorem flightStudy_fst_twelve_pvalue :
    twoSidedBinomialHalfPValue 34 12 = 260810783 / 2147483648 ∧
      (1214 / 10000 < twoSidedBinomialHalfPValue 34 12 ∧
        twoSidedBinomialHalfPValue 34 12 < 1215 / 10000) ∧
      |twoSidedBinomialHalfPValue 34 12 - 1214 / 10000| < 5 / 100000 := by
  have hsum : ∑ j ∈ Finset.range (min 12 (34 - 12) + 1), (34 : ℕ).choose j = 1043243132 := by
    rw [(by decide : min 12 (34 - 12) = 12),
      sum_choose_range_eq_pascalRow_take_sum 34 12 (by omega)]
    decide
  have hval : twoSidedBinomialHalfPValue 34 12 = 260810783 / 2147483648 := by
    rw [twoSidedBinomialHalfPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- One dynamic-programming update step for subset rank-sum counts truncated to `0, ..., M`. -/
def wilcoxonStep (M : ℕ) (dp : List ℕ) (w : ℕ) : List ℕ :=
  (List.zipWith (· + ·) dp (List.replicate w 0 ++ dp)).take (M + 1)

/-- Definitional unfolding of `wilcoxonStep`. -/
lemma wilcoxonStep_def (M : ℕ) (dp : List ℕ) (w : ℕ) :
    wilcoxonStep M dp w = (List.zipWith (· + ·) dp (List.replicate w 0 ++ dp)).take (M + 1) :=
  rfl

/-- Dynamic-programming table of length `M + 1` whose `j`-th entry is the number of subsets of
`{1, ..., n}` with sum equal to `j` (`0 ≤ j ≤ M`). -/
def wilcoxonDPTable (n M : ℕ) : List ℕ :=
  (List.range n).foldl (fun dp k ↦ wilcoxonStep M dp (k + 1)) (1 :: List.replicate M 0)

/-- Definitional unfolding of `wilcoxonDPTable`. -/
lemma wilcoxonDPTable_def (n M : ℕ) :
    wilcoxonDPTable n M =
      (List.range n).foldl (fun dp k ↦ wilcoxonStep M dp (k + 1)) (1 :: List.replicate M 0) :=
  rfl

/-- Exact two-sided $p$-value for an observed positive Wilcoxon signed-rank statistic `w` at
sample size `n`:
$p = 2^{1 - n}\#\{S \subseteq \{1,\dots,n\} :
\sum_{k \in S} k \le \min(w, \tfrac{n(n+1)}{2} - w)\}$. -/
def twoSidedWilcoxonPValue (n w : ℕ) : ℚ :=
  (2 * (wilcoxonDPTable n (min w (n * (n + 1) / 2 - w))).sum : ℚ) / (2 ^ n : ℚ)

/-- Definitional unfolding of `twoSidedWilcoxonPValue`. -/
lemma twoSidedWilcoxonPValue_def (n w : ℕ) :
    twoSidedWilcoxonPValue n w =
      (2 * (wilcoxonDPTable n (min w (n * (n + 1) / 2 - w))).sum : ℚ) / (2 ^ n : ℚ) :=
  rfl

private def rankSubsetSum (n : ℕ) (s : Finset (Fin n)) : ℕ :=
  ∑ k ∈ s, (k.1 + 1)

private lemma rankSubsetSum_cast (n : ℕ) (s : Finset (Fin n)) :
    ((rankSubsetSum n s : ℕ) : ℝ) = ∑ k ∈ s, ((k : ℝ) + 1) := by
  dsimp [rankSubsetSum]; push_cast; rfl

private lemma rankSubsetSum_univ (n : ℕ) :
    rankSubsetSum n Finset.univ = n * (n + 1) / 2 := by
  have h2 : 2 * rankSubsetSum n Finset.univ = n * (n + 1) := by
    dsimp [rankSubsetSum]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1) n]
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  omega

private lemma rankSubsetSum_le (n : ℕ) (s : Finset (Fin n)) :
    rankSubsetSum n s ≤ n * (n + 1) / 2 := by
  rw [← rankSubsetSum_univ n]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)

private lemma rankSubsetSum_compl (n : ℕ) (s : Finset (Fin n)) :
    rankSubsetSum n (Finset.univ \ s) = n * (n + 1) / 2 - rankSubsetSum n s := by
  have hadd : rankSubsetSum n (Finset.univ \ s) + rankSubsetSum n s =
      rankSubsetSum n Finset.univ := by
    dsimp [rankSubsetSum]
    rw [← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ s)]
  rw [rankSubsetSum_univ n] at hadd
  omega

private lemma rankSubsetSum_map_castSucc (n : ℕ) (s : Finset (Fin n)) :
    rankSubsetSum (n + 1) (s.map Fin.castSuccEmb) = rankSubsetSum n s := by
  dsimp [rankSubsetSum]; rw [Finset.sum_map]; rfl

private lemma rankSubsetSum_insert_last (n : ℕ) (s : Finset (Fin n)) :
    rankSubsetSum (n + 1) (insert (Fin.last n) (s.map Fin.castSuccEmb)) =
      rankSubsetSum n s + (n + 1) := by
  have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
      exists_false, not_false_eq_true]
  dsimp [rankSubsetSum]
  rw [Finset.sum_insert hnot, Finset.sum_map]
  simp only [Fin.val_last, Fin.castSuccEmb_apply, Fin.val_castSucc, add_comm]

private lemma sum_finset_fin_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : Finset (Fin (n + 1)) → M) :
    ∑ s' : Finset (Fin (n + 1)), F s' =
      (∑ s : Finset (Fin n), F (insert (Fin.last n) (s.map Fin.castSuccEmb))) +
        (∑ s : Finset (Fin n), F (s.map Fin.castSuccEmb)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun s' ↦ Fin.last n ∈ s')]
  congr 1
  · refine Finset.sum_bij (fun s' _ ↦ (s'.erase (Fin.last n)).preimage Fin.castSuccEmb
        (Fin.castSuccEmb.injective.injOn)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      have hm₁ : Fin.last n ∈ s₁ := (Finset.mem_filter.mp hs₁).2
      have hm₂ : Fin.last n ∈ s₂ := (Finset.mem_filter.mp hs₂).2
      have hmap : ∀ s' : Finset (Fin (n + 1)),
          ((s'.erase (Fin.last n)).preimage Fin.castSuccEmb
            (Fin.castSuccEmb.injective.injOn)).map Fin.castSuccEmb = s'.erase (Fin.last n) := by
        intro s'; ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.castSuccEmb_apply]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨hy1, hy2⟩
        · rintro ⟨hx1, hx2⟩
          obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hx1
          exact ⟨y, ⟨hx1, hx2⟩, rfl⟩
      rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, ← hmap s₁, ← hmap s₂, heq]
    · intro s _
      have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      refine ⟨insert (Fin.last n) (s.map Fin.castSuccEmb),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      ext y; simp [Finset.erase_insert hnot]
    · intro s' hs'
      have hm : Fin.last n ∈ s' := (Finset.mem_filter.mp hs').2
      congr 1; ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
        Fin.castSuccEmb_apply]
      refine ⟨?_, ?_⟩
      · intro hx
        by_cases hlast : x = Fin.last n
        · exact Or.inl hlast
        · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          exact Or.inr ⟨y, ⟨hlast, hx⟩, rfl⟩
      · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩); exacts [hm, hy]
  · refine Finset.sum_bij (fun s' _ ↦ s'.preimage Fin.castSuccEmb
        (Fin.castSuccEmb.injective.injOn)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      have hm₁ : Fin.last n ∉ s₁ := (Finset.mem_filter.mp hs₁).2
      have hm₂ : Fin.last n ∉ s₂ := (Finset.mem_filter.mp hs₂).2
      ext x
      by_cases hlast : x = Fin.last n
      · subst hlast; simp [hm₁, hm₂]
      · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
        simpa using Finset.ext_iff.mp heq y
    · intro s _
      refine ⟨s.map Fin.castSuccEmb,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_ne_last]⟩, ?_⟩
      ext y; simp
    · intro s' hs'
      have hm : Fin.last n ∉ s' := (Finset.mem_filter.mp hs').2
      congr 1; ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      refine ⟨?_, ?_⟩
      · intro hx
        obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hm (h ▸ hx))
        exact ⟨y, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy

private lemma map_prod_bernoulli_mul_add (c : ℝ) (μ : Measure ℝ) [SigmaFinite μ] :
    ((Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num⟩)).prod μ).map (fun p : ℝ × ℝ ↦ p.1 * c + p.2) =
      (2 : ℝ≥0∞)⁻¹ • (μ.map (fun y ↦ y + c) + μ) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hber : Ber((1 : ℝ), 0, pHalf) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 := by
    simp only [bernoulliMeasure_def, ← Measure.coe_nnreal_smul, ENNReal.coe_nnreal_eq]
    have h1 : (unitInterval.toNNReal pHalf : ℝ) = 1 / 2 := rfl
    have h2 : (unitInterval.toNNReal (unitInterval.symm pHalf) : ℝ) = 1 / 2 := by
      simp [pHalf]; norm_num
    have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h1, h2, hhalf]
  ext A hA
  have hA_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * c + p.2) ⁻¹' A) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ p.1 * c + p.2)) hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply hA_pre,
    hber, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_measure_prodMk_left hA_pre),
    lintegral_dirac' _ (measurable_measure_prodMk_left hA_pre)]
  have h1 : Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * c + p.2) ⁻¹' A) =
      (fun y : ℝ ↦ y + c) ⁻¹' A := by ext y; simp [add_comm]
  have h0 : Prod.mk (0 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * c + p.2) ⁻¹' A) = A := by ext y; simp
  rw [h1, h0, smul_apply, add_apply, Measure.map_apply (measurable_add_const c) hA]
  simp only [smul_eq_mul, mul_add]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Exact discrete uniform subset-sum representation of `ProbabilityTheory.wilcoxonPlusNullLaw n`:
the uniform mixture of point masses at $\sum_{k \in S} (k + 1)$ over all $2^n$ subsets
$S \subseteq \{0, \dots, n - 1\}$. -/
theorem wilcoxonPlusNullLaw_eq_sum_dirac (n : ℕ) :
    ProbabilityTheory.wilcoxonPlusNullLaw n =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ s : Finset (Fin n),
        Measure.dirac (∑ k ∈ s, ((k : ℝ) + 1)) := by
  induction n with
  | zero =>
    rw [ProbabilityTheory.wilcoxonPlusNullLaw_zero]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim s ∅
    rw [huniv, Finset.sum_singleton]; simp
  | succ n ih =>
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let μBer : ∀ k : ℕ, Measure (Fin k → ℝ) :=
      fun k ↦ Measure.pi (fun _ : Fin k ↦ Ber((1 : ℝ), 0, pHalf))
    let f : ∀ k : ℕ, (Fin k → ℝ) → ℝ := fun k b ↦ ∑ i : Fin k, ((i : ℝ) + 1) * b i
    have hf_meas (k : ℕ) : Measurable (f k) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp : MeasurePreserving e.symm ((Ber((1 : ℝ), 0, pHalf)).prod (μBer n)) (μBer (n + 1)) :=
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ Ber((1 : ℝ), 0, pHalf)) (Fin.last n)).symm
    let g₁ : ℝ × (Fin n → ℝ) → ℝ × ℝ := fun q ↦ (q.1, f n q.2)
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 * ((n : ℝ) + 1) + p.2
    have hg₁ : Measurable g₁ := measurable_fst.prodMk ((hf_meas n).comp measurable_snd)
    have hg₂ : Measurable g₂ := by fun_prop
    have hcomp_f : f (n + 1) ∘ e.symm = g₂ ∘ g₁ := by
      ext ⟨x, b'⟩
      simp only [Function.comp_apply]
      dsimp only [f, e, g₁, g₂]
      rw [Fin.sum_univ_castSucc, MeasurableEquiv.piFinSuccAbove_symm_apply]
      dsimp only [Fin.insertNthEquiv]
      simp only [Equiv.coe_fn_mk]
      have hlast : (Fin.last n).insertNth (α := fun _ ↦ ℝ) x b' (Fin.last n) = x :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last n) x b'
      have hcast (i : Fin n) : (Fin.last n).insertNth (α := fun _ ↦ ℝ) x b' i.castSucc = b' i := by
        have h := Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last n) x b' i
        rwa [Fin.succAbove_last] at h
      rw [hlast, Fin.val_last]
      have hsum_eq :
          (∑ i : Fin n, ((i.castSucc : ℝ) + 1) *
            (Fin.last n).insertNth (α := fun _ ↦ ℝ) x b' i.castSucc) =
          ∑ i : Fin n, ((i : ℝ) + 1) * b' i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcast i, Fin.val_castSucc]
      rw [hsum_eq]
      ring
    have hprod_map :
        ((Ber((1 : ℝ), 0, pHalf)).prod (μBer n)).map g₁ =
          (Ber((1 : ℝ), 0, pHalf)).prod (ProbabilityTheory.wilcoxonPlusNullLaw n) :=
      ((MeasurePreserving.id _).prod ⟨hf_meas n, rfl⟩).map_eq
    have hstep : ProbabilityTheory.wilcoxonPlusNullLaw (n + 1) =
        (2 : ℝ≥0∞)⁻¹ •
          ((ProbabilityTheory.wilcoxonPlusNullLaw n).map (fun y ↦ y + ((n : ℝ) + 1)) +
            ProbabilityTheory.wilcoxonPlusNullLaw n) := by
      rw [ProbabilityTheory.wilcoxonPlusNullLaw_def]
      change (μBer (n + 1)).map (f (n + 1)) = _
      rw [← hmp.map_eq, Measure.map_map (hf_meas (n + 1)) e.symm.measurable, hcomp_f,
        ← Measure.map_map hg₂ hg₁, hprod_map,
        map_prod_bernoulli_mul_add ((n : ℝ) + 1) (ProbabilityTheory.wilcoxonPlusNullLaw n)]
    rw [hstep, ih]
    have hmap_sum :
        (((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ s : Finset (Fin n), Measure.dirac (∑ k ∈ s, ((k : ℝ) + 1))).map
          (fun y ↦ y + ((n : ℝ) + 1)) =
        ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ s : Finset (Fin n),
          Measure.dirac (∑ k ∈ insert (Fin.last n) (s.map Fin.castSuccEmb), ((k : ℝ) + 1)) := by
      rw [Measure.map_smul _ (by fun_prop), Measure.map_finset_sum (by fun_prop)]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Measure.map_dirac' (by fun_prop), ← rankSubsetSum_cast n s, ← rankSubsetSum_cast (n + 1),
        rankSubsetSum_insert_last]
      push_cast; rfl
    have hcast_sum :
        (∑ s : Finset (Fin n), Measure.dirac (∑ k ∈ s, ((k : ℝ) + 1))) =
          ∑ s : Finset (Fin n), Measure.dirac (∑ k ∈ s.map Fin.castSuccEmb, ((k : ℝ) + 1)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← rankSubsetSum_cast n s, ← rankSubsetSum_cast (n + 1), rankSubsetSum_map_castSucc]
    rw [hmap_sum, ← smul_add, smul_smul, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
      pow_succ', hcast_sum, sum_finset_fin_succ n
        (fun s' ↦ Measure.dirac (∑ k ∈ s', ((k : ℝ) + 1)))]

private def subsetRankCount (n m : ℕ) : ℕ :=
  #{s : Finset (Fin n) | rankSubsetSum n s = m}

private lemma subsetRankCount_zero (m : ℕ) :
    subsetRankCount 0 m = if m = 0 then 1 else 0 := by
  dsimp [subsetRankCount]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim s ∅
  rw [Finset.card_filter, huniv, Finset.sum_singleton]
  have h0 : rankSubsetSum 0 ∅ = 0 := rfl
  rw [h0]
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : (0 : ℕ) ≠ m := Ne.symm hm
    simp [hm, hne]

private lemma subsetRankCount_succ (n m : ℕ) :
    subsetRankCount (n + 1) m =
      subsetRankCount n m + if n + 1 ≤ m then subsetRankCount n (m - (n + 1)) else 0 := by
  dsimp [subsetRankCount]
  rw [Finset.card_filter, sum_finset_fin_succ n
    (fun s' ↦ if rankSubsetSum (n + 1) s' = m then (1 : ℕ) else 0)]
  simp_rw [rankSubsetSum_insert_last, rankSubsetSum_map_castSucc]
  rw [add_comm]
  congr 1
  · rw [Finset.card_filter]
  · split_ifs with hm
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : rankSubsetSum n s + (n + 1) = m
      · have h' : rankSubsetSum n s = m - (n + 1) := by omega
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : rankSubsetSum n s ≠ m - (n + 1) := by omega
        rw [ite_eq_right (fun he ↦ absurd he h), ite_eq_right (fun he ↦ absurd he h')]
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : rankSubsetSum n s + (n + 1) ≠ m := by omega
      exact ite_eq_right (fun he ↦ absurd he hne)

private lemma list_getD_replicate_zero_append (w m : ℕ) (dp : List ℕ) :
    (List.replicate w 0 ++ dp).getD m 0 = if w ≤ m then dp.getD (m - w) 0 else 0 := by
  induction w generalizing m with
  | zero => simp
  | succ w ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih m,
        Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma wilcoxonDPTable_succ (n M : ℕ) :
    wilcoxonDPTable (n + 1) M = wilcoxonStep M (wilcoxonDPTable n M) (n + 1) := by
  rw [wilcoxonDPTable_def, wilcoxonDPTable_def, List.range_succ, List.foldl_append]; rfl

private lemma wilcoxonDPTable_length (n M : ℕ) :
    (wilcoxonDPTable n M).length = M + 1 := by
  induction n with
  | zero => rw [wilcoxonDPTable_def]; simp
  | succ n ih =>
    rw [wilcoxonDPTable_succ, wilcoxonStep_def, List.length_take, List.length_zipWith,
      List.length_append, List.length_replicate, ih]
    omega

private lemma wilcoxonDPTable_getD (n M m : ℕ) (hm : m ≤ M) :
    (wilcoxonDPTable n M).getD m 0 = subsetRankCount n m := by
  induction n generalizing m with
  | zero =>
    rw [wilcoxonDPTable_def, subsetRankCount_zero]
    simp only [List.range_zero, List.foldl_nil]
    cases m with
    | zero => rfl
    | succ k => simp [List.getD_eq_getElem?_getD, Nat.lt_of_succ_le hm]
  | succ n ih =>
    rw [wilcoxonDPTable_succ, wilcoxonStep_def, subsetRankCount_succ]
    have hm_lt : m < M + 1 := Nat.lt_succ_of_le hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left hm_lt, ← List.getD_eq_getElem?_getD]
    have hlen1 : m < (wilcoxonDPTable n M).length := by rw [wilcoxonDPTable_length]; exact hm_lt
    have hlen2 : m < (List.replicate (n + 1) 0 ++ wilcoxonDPTable n M).length := by
      rw [List.length_append, List.length_replicate, wilcoxonDPTable_length]; omega
    rw [list_getD_zipWith_add _ _ m hlen1 hlen2, list_getD_replicate_zero_append, ih m hm]
    congr 1
    split_ifs with hle
    · exact ih (m - (n + 1)) (by omega)
    · rfl

private lemma wilcoxonDPTable_sum (n M : ℕ) :
    (wilcoxonDPTable n M).sum = #{s : Finset (Fin n) | rankSubsetSum n s ≤ M} := by
  rw [list_sum_eq_sum_range, wilcoxonDPTable_length]
  have hcongr : ∑ k ∈ Finset.range (M + 1), (wilcoxonDPTable n M).getD k 0 =
      ∑ k ∈ Finset.range (M + 1), subsetRankCount n k :=
    Finset.sum_congr rfl fun k hk ↦
      wilcoxonDPTable_getD n M k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hcongr, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun s : Finset (Fin n) ↦ rankSubsetSum n s ≤ M))
    (t := Finset.range (M + 1)) (f := fun s ↦ rankSubsetSum n s)
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp [subsetRankCount]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hk_le, h⟩, fun h ↦ h.2⟩

/-- Exact two-sided tail probability identity for `ProbabilityTheory.wilcoxonPlusNullLaw n`:
for `w ≤ n * (n + 1) / 2` with `2 * min w (n * (n + 1) / 2 - w) < n * (n + 1) / 2`, the
two-sided tail mass $\mathbb{P}(W^+ \le m \text{ or } W^+ \ge \tfrac{n(n+1)}{2} - m)$
($m = \min(w, \tfrac{n(n+1)}{2} - w)$) equals `twoSidedWilcoxonPValue n w`. -/
theorem wilcoxonPlusNullLaw_twoSidedTail_eq {n w : ℕ} (hw : w ≤ n * (n + 1) / 2)
    (hlt : 2 * min w (n * (n + 1) / 2 - w) < n * (n + 1) / 2) :
    (ProbabilityTheory.wilcoxonPlusNullLaw n).real
        (Set.Iic ((min w (n * (n + 1) / 2 - w) : ℕ) : ℝ) ∪
          Set.Ici ((n * (n + 1) / 2 - min w (n * (n + 1) / 2 - w) : ℕ) : ℝ)) =
      (twoSidedWilcoxonPValue n w : ℝ) := by
  let N : ℕ := n * (n + 1) / 2
  let m : ℕ := min w (N - w)
  let A : Set ℝ := Set.Iic (m : ℝ) ∪ Set.Ici ((N - m : ℕ) : ℝ)
  have hm_lt : m < N - m := by omega
  have hA_meas : MeasurableSet A := measurableSet_Iic.union measurableSet_Ici
  have hmem_iff (s : Finset (Fin n)) :
      ((rankSubsetSum n s : ℕ) : ℝ) ∈ A ↔ rankSubsetSum n s ≤ m ∨ N - m ≤ rankSubsetSum n s := by
    simp only [A, Set.mem_union, Set.mem_Iic, Set.mem_Ici, Nat.cast_le]
  have hdisj : Disjoint
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ rankSubsetSum n s ≤ m))
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ N - m ≤ rankSubsetSum n s)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
  have hunion :
      (Finset.univ.filter
        (fun s : Finset (Fin n) ↦ rankSubsetSum n s ≤ m ∨ N - m ≤ rankSubsetSum n s)) =
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ rankSubsetSum n s ≤ m)) ∪
          (Finset.univ.filter (fun s : Finset (Fin n) ↦ N - m ≤ rankSubsetSum n s)) := by
    ext s; simp
  have hcompl_card :
      #(Finset.univ.filter (fun s : Finset (Fin n) ↦ N - m ≤ rankSubsetSum n s)) =
        #(Finset.univ.filter (fun s : Finset (Fin n) ↦ rankSubsetSum n s ≤ m)) := by
    refine Finset.card_bij (fun s _ ↦ Finset.univ \ s) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [rankSubsetSum_compl]; change N - rankSubsetSum n s ≤ m
      have hle : rankSubsetSum n s ≤ N := rankSubsetSum_le n s; omega
    · intro s₁ _ s₂ _ heq
      rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₂), heq]
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Finset.univ \ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ s)⟩
      rw [rankSubsetSum_compl]; change N - m ≤ N - rankSubsetSum n s; omega
  have henn : (ProbabilityTheory.wilcoxonPlusNullLaw n) A =
      ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 * (wilcoxonDPTable n m).sum : ℕ) : ℝ≥0∞) := by
    rw [wilcoxonPlusNullLaw_eq_sum_dirac, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    congr 1
    have hdir : ∑ s : Finset (Fin n), Measure.dirac (∑ k ∈ s, ((k : ℝ) + 1)) A =
        ((#(Finset.univ.filter
          (fun s : Finset (Fin n) ↦
            rankSubsetSum n s ≤ m ∨ N - m ≤ rankSubsetSum n s)) : ℕ) : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Measure.dirac_apply' _ hA_meas, ← rankSubsetSum_cast n s]
      simp only [Set.indicator_apply, Pi.one_apply]
      by_cases h : ((rankSubsetSum n s : ℕ) : ℝ) ∈ A
      · have h' := (hmem_iff s).mp h
        rw [ite_eq_left h, ite_eq_left h', Nat.cast_one]
      · have h' := mt (hmem_iff s).mpr h
        rw [ite_eq_right (fun he ↦ absurd he h), ite_eq_right (fun he ↦ absurd he h'),
          Nat.cast_zero]
    rw [hdir, hunion, Finset.card_union_of_disjoint hdisj, hcompl_card, ← two_mul,
      wilcoxonDPTable_sum]
  change (ProbabilityTheory.wilcoxonPlusNullLaw n).real A = (twoSidedWilcoxonPValue n w : ℝ)
  rw [measureReal_def, henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, twoSidedWilcoxonPValue_def]
  simp only [ENNReal.toReal_ofNat, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  change ((2 : ℝ) ^ n)⁻¹ * (2 * ((wilcoxonDPTable n m).sum : ℝ)) =
    (2 * ((wilcoxonDPTable n m).sum : ℝ)) / (2 : ℝ) ^ n
  ring

private def packStep (M w x : ℕ) : ℕ :=
  match x with
  | 0 => 0
  | _ => (x + (x <<< (40 * w))) % (1 <<< (40 * (M + 1)))

private def packDP : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, M => packStep M (n + 1) (packDP n M)

private def geomSum (m : ℕ) (x : ℕ) : ℕ :=
  match x with
  | 0 => 0
  | _ =>
    let y := x % (1 <<< (40 * (m + 1)))
    let g := ((1 <<< (40 * (m + 1))) - 1) / ((1 <<< 40) - 1)
    ((y * g) >>> (40 * m)) % (1 <<< 40)

private lemma shiftLeft_one_forty_mul (k : ℕ) : (1 <<< (40 * k)) = (2 ^ 40) ^ k := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]

private lemma base_poly_lt_pow (B K : ℕ) (c : ℕ → ℕ) (hc : ∀ k < K, c k < B) :
    ∑ k ∈ Finset.range K, c k * B ^ k < B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
    have h2 : c K < B := hc K (Nat.lt_succ_self K)
    have hB : 1 ≤ B := by have := hc 0 (Nat.zero_lt_succ K); omega
    have h3 : c K * B ^ K ≤ (B - 1) * B ^ K := Nat.mul_le_mul_right _ (by omega)
    have h4 : B ^ K + (B - 1) * B ^ K = B ^ (K + 1) := by
      have : (1 + (B - 1)) * B ^ K = B * B ^ K := by rw [Nat.add_sub_of_le hB]
      rw [pow_succ', ← this, add_mul, one_mul]
    omega

private lemma geom_series_eq (B m : ℕ) (hB : 2 ≤ B) :
    ((B ^ (m + 1) - 1) / (B - 1)) = ∑ i ∈ Finset.range (m + 1), B ^ i := by
  have hmul : (∑ i ∈ Finset.range (m + 1), B ^ i) * (B - 1) = B ^ (m + 1) - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ B ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : B ^ (m + 1) * (B - 1) = B ^ (m + 1 + 1) - B ^ (m + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      rw [h2]
      have h3 : B ^ (m + 1) ≤ B ^ (m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

private lemma poly_mul_geom_decomp (B : ℕ) (b : ℕ → ℕ) (m : ℕ) :
    ∃ high : ℕ,
      (∑ k ∈ Finset.range (m + 1), b k * B ^ k) * (∑ i ∈ Finset.range (m + 1), B ^ i) =
        (∑ k ∈ Finset.range m, (∑ j ∈ Finset.range (k + 1), b j) * B ^ k) +
          (∑ j ∈ Finset.range (m + 1), b j) * B ^ m + high * B ^ (m + 1) := by
  let Y : ℕ → ℕ := fun r ↦ ∑ k ∈ Finset.range (r + 1), b k * B ^ k
  let G : ℕ → ℕ := fun r ↦ ∑ i ∈ Finset.range (r + 1), B ^ i
  let S : ℕ → ℕ := fun r ↦ ∑ j ∈ Finset.range (r + 1), b j
  let L : ℕ → ℕ := fun r ↦ ∑ k ∈ Finset.range r, S k * B ^ k
  have hYL (r : ℕ) : Y r + B * L r = L r + S r * B ^ r := by
    induction r with
    | zero => dsimp [Y, L, S]; simp
    | succ r ih =>
      have hY : Y (r + 1) = Y r + b (r + 1) * B ^ (r + 1) := Finset.sum_range_succ _ _
      have hL : L (r + 1) = L r + S r * B ^ r := Finset.sum_range_succ _ _
      have hS : S (r + 1) = S r + b (r + 1) := Finset.sum_range_succ _ _
      rw [hY, hL, hS]
      calc (Y r + b (r + 1) * B ^ (r + 1)) + B * (L r + S r * B ^ r)
          = (Y r + B * L r) + (S r + b (r + 1)) * B ^ (r + 1) := by rw [pow_succ']; ring
        _ = (L r + S r * B ^ r) + (S r + b (r + 1)) * B ^ (r + 1) := by rw [ih]
  have hG (r : ℕ) : G (r + 1) = B * G r + 1 := by
    dsimp [G]; rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ', add_comm]
  induction m with
  | zero => refine ⟨0, ?_⟩; dsimp [Y, G, L, S]; simp
  | succ m ih =>
    obtain ⟨high, hhigh⟩ := ih
    refine ⟨high + b (m + 1) * G m, ?_⟩
    change Y (m + 1) * G (m + 1) = L (m + 1) + S (m + 1) * B ^ (m + 1) + _
    have hY : Y (m + 1) = Y m + b (m + 1) * B ^ (m + 1) := Finset.sum_range_succ _ _
    have hL : L (m + 1) = L m + S m * B ^ m := Finset.sum_range_succ _ _
    have hS : S (m + 1) = S m + b (m + 1) := Finset.sum_range_succ _ _
    rw [hY, hG m]
    calc (Y m + b (m + 1) * B ^ (m + 1)) * (B * G m + 1)
        = B * (Y m * G m) + Y m + b (m + 1) * B ^ (m + 1) * (B * G m + 1) := by ring
      _ = B * (L m + S m * B ^ m + high * B ^ (m + 1)) + Y m +
            b (m + 1) * B ^ (m + 1) * (B * G m + 1) := by rw [hhigh]
      _ = (Y m + B * L m) + (S m + b (m + 1)) * B ^ (m + 1) +
            (high + b (m + 1) * G m) * B ^ (m + 1 + 1) := by
          rw [pow_succ B (m + 1), pow_succ' B m]; ring
      _ = L (m + 1) + S (m + 1) * B ^ (m + 1) +
            (high + b (m + 1) * G m) * B ^ (m + 1 + 1) := by rw [hYL m, ← hL, ← hS]

private lemma poly_mod_trunc (B m M : ℕ) (hm : m ≤ M) (b : ℕ → ℕ) (hb : ∀ k ≤ M, b k < B) :
    (∑ k ∈ Finset.range (M + 1), b k * B ^ k) % B ^ (m + 1) =
      ∑ k ∈ Finset.range (m + 1), b k * B ^ k := by
  classical
  have hsplit : ∑ k ∈ Finset.range (M + 1), b k * B ^ k =
      (∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ k < m + 1), b k * B ^ k) +
        (∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ ¬ k < m + 1), b k * B ^ k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfilt : (Finset.range (M + 1)).filter (fun k ↦ k < m + 1) = Finset.range (m + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hdvd : B ^ (m + 1) ∣
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ ¬ k < m + 1), b k * B ^ k := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk_ge : m + 1 ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
    exact dvd_mul_of_dvd_right ⟨B ^ (k - (m + 1)), by rw [← pow_add, Nat.add_sub_of_le hk_ge]⟩ _
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hsplit, hfilt, hQ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact base_poly_lt_pow B (m + 1) b (fun k hk ↦ hb k (by omega))

private lemma subsetRankCount_sum_le_two_pow (n M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), subsetRankCount n k ≤ 2 ^ n := by
  have hsum : ∑ k ∈ Finset.range (M + 1), subsetRankCount n k =
      #{s : Finset (Fin n) | rankSubsetSum n s ≤ M} := by
    rw [← wilcoxonDPTable_sum, list_sum_eq_sum_range, wilcoxonDPTable_length]
    exact Finset.sum_congr rfl fun k hk ↦
      (wilcoxonDPTable_getD n M k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  rw [hsum]
  calc #{s : Finset (Fin n) | rankSubsetSum n s ≤ M}
      ≤ #(Finset.univ : Finset (Finset (Fin n))) := Finset.card_le_univ _
    _ = 2 ^ n := by simp

private lemma subsetRankCount_lt_forty_pow {r : ℕ} (hr : r ≤ 34) (k : ℕ) :
    subsetRankCount r k < 2 ^ 40 := by
  have h1 : subsetRankCount r k ≤ ∑ j ∈ Finset.range (k + 1), subsetRankCount r j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have h2 := subsetRankCount_sum_le_two_pow r k
  have h3 : 2 ^ r ≤ 2 ^ 34 := Nat.pow_le_pow_right (by omega) hr
  have h4 : (2 : ℕ) ^ 34 < 2 ^ 40 := by norm_num
  omega

private lemma subsetRankCount_one_le_zero (n : ℕ) : 1 ≤ subsetRankCount n 0 := by
  dsimp [subsetRankCount]
  exact Finset.one_le_card.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma packDP_eq_poly {n : ℕ} (hn : n ≤ 34) (M : ℕ) :
    packDP n M = ∑ k ∈ Finset.range (M + 1), subsetRankCount n k * (2 ^ 40) ^ k := by
  classical
  let B : ℕ := 2 ^ 40
  induction n with
  | zero =>
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range M, subsetRankCount 0 (k + 1) * B ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [subsetRankCount_zero]; simp
    rw [hzero, zero_add, subsetRankCount_zero]; rfl
  | succ n ih =>
    have hX : packDP n M = ∑ k ∈ Finset.range (M + 1), subsetRankCount n k * B ^ k :=
      ih (Nat.le_of_succ_le hn)
    have hX_ne : packDP n M ≠ 0 := by
      have hge1 : 1 ≤ packDP n M := by
        rw [hX, Finset.sum_range_succ']
        have h0 : 1 ≤ subsetRankCount n 0 * B ^ 0 := by simpa using subsetRankCount_one_le_zero n
        omega
      omega
    have hstep : packDP (n + 1) M =
        (packDP n M + (packDP n M <<< (40 * (n + 1)))) % (1 <<< (40 * (M + 1))) := by
      cases h : packDP n M with
      | zero => exact absurd h hX_ne
      | succ x' => rw [packDP, h]; rfl
    rw [hstep, Nat.shiftLeft_eq, shiftLeft_one_forty_mul, hX]
    have hpow_shift : 2 ^ (40 * (n + 1)) = B ^ (n + 1) := pow_mul 2 40 (n + 1)
    rw [hpow_shift, Finset.sum_mul]
    have hmul_term : ∀ k ∈ Finset.range (M + 1),
        (subsetRankCount n k * B ^ k) * B ^ (n + 1) = subsetRankCount n k * B ^ (k + (n + 1)) :=
      fun k _ ↦ by rw [mul_assoc, ← pow_add]
    rw [Finset.sum_congr rfl hmul_term]
    have hsplit : ∑ k ∈ Finset.range (M + 1), subsetRankCount n k * B ^ (k + (n + 1)) =
        (∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ k + (n + 1) < M + 1),
          subsetRankCount n k * B ^ (k + (n + 1))) +
        (∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ ¬ (k + (n + 1) < M + 1)),
          subsetRankCount n k * B ^ (k + (n + 1))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hbij :
        (∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ k + (n + 1) < M + 1),
          subsetRankCount n k * B ^ (k + (n + 1))) =
        ∑ j ∈ Finset.range (M + 1),
          (if n + 1 ≤ j then subsetRankCount n (j - (n + 1)) else 0) * B ^ j := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (M + 1))
        (p := fun j ↦ n + 1 ≤ j)]
      have hzero_low : ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ ¬ n + 1 ≤ j),
          (if n + 1 ≤ j then subsetRankCount n (j - (n + 1)) else 0) * B ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ n + 1 ≤ j := (Finset.mem_filter.mp hj).2
        rw [ite_eq_right (fun h ↦ absurd h hnot), zero_mul]
      rw [hzero_low, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k + (n + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨j - (n + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
          by omega⟩
      · intro k _
        have hle : n + 1 ≤ k + (n + 1) := by omega
        rw [ite_eq_left hle, Nat.add_sub_cancel]
    have hdvd : B ^ (M + 1) ∣
        ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ ¬ (k + (n + 1) < M + 1)),
          subsetRankCount n k * B ^ (k + (n + 1)) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hk_ge : M + 1 ≤ k + (n + 1) := by have := (Finset.mem_filter.mp hk).2; omega
      exact dvd_mul_of_dvd_right
        ⟨B ^ (k + (n + 1) - (M + 1)), by rw [← pow_add, Nat.add_sub_of_le hk_ge]⟩ _
    obtain ⟨Q, hQ⟩ := hdvd
    have hcomb :
        (∑ k ∈ Finset.range (M + 1), subsetRankCount n k * B ^ k) +
          (∑ j ∈ Finset.range (M + 1),
            (if n + 1 ≤ j then subsetRankCount n (j - (n + 1)) else 0) * B ^ j) =
        ∑ j ∈ Finset.range (M + 1), subsetRankCount (n + 1) j * B ^ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, ← subsetRankCount_succ]
    rw [hsplit, hbij, hQ, ← add_assoc, hcomb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact base_poly_lt_pow B (M + 1) (subsetRankCount (n + 1))
      (fun j _ ↦ subsetRankCount_lt_forty_pow hn j)

private lemma wilcoxonDPTable_sum_eq_geomSum {n m : ℕ} (hn : n ≤ 34) (hm : m ≤ 264) :
    (wilcoxonDPTable n m).sum = geomSum m (packDP n 264) := by
  let B : ℕ := 2 ^ 40
  have hB : 2 ≤ B := by norm_num [B]
  have hsum_lt : ∑ j ∈ Finset.range (m + 1), subsetRankCount n j < B := by
    have h1 := subsetRankCount_sum_le_two_pow n m
    have h2 : 2 ^ n ≤ 2 ^ 34 := Nat.pow_le_pow_right (by omega) hn
    have h3 : (2 : ℕ) ^ 34 < B := by norm_num [B]
    omega
  have hX : packDP n 264 = ∑ k ∈ Finset.range (264 + 1), subsetRankCount n k * B ^ k :=
    packDP_eq_poly hn 264
  have hX_ne : packDP n 264 ≠ 0 := by
    have hge1 : 1 ≤ packDP n 264 := by
      rw [hX, Finset.sum_range_succ']
      have h0 : 1 ≤ subsetRankCount n 0 * B ^ 0 := by simpa using subsetRankCount_one_le_zero n
      omega
    omega
  have h1 : (1 <<< (40 * (m + 1))) = B ^ (m + 1) := shiftLeft_one_forty_mul (m + 1)
  have h2 : (1 <<< 40) = B := rfl
  have hgeom : ((1 <<< (40 * (m + 1))) - 1) / ((1 <<< 40) - 1) =
      ∑ i ∈ Finset.range (m + 1), B ^ i := by rw [h1, h2]; exact geom_series_eq B m hB
  have htrunc : packDP n 264 % (1 <<< (40 * (m + 1))) =
      ∑ k ∈ Finset.range (m + 1), subsetRankCount n k * B ^ k := by
    rw [h1, hX]; exact poly_mod_trunc B m 264 hm (subsetRankCount n)
      (fun k _ ↦ subsetRankCount_lt_forty_pow hn k)
  obtain ⟨high, hdecomp⟩ := poly_mul_geom_decomp B (subsetRankCount n) m
  let L : ℕ := ∑ k ∈ Finset.range m, (∑ j ∈ Finset.range (k + 1), subsetRankCount n j) * B ^ k
  let S : ℕ := ∑ j ∈ Finset.range (m + 1), subsetRankCount n j
  have hL_lt : L < B ^ m := by
    refine base_poly_lt_pow B m (fun k ↦ ∑ j ∈ Finset.range (k + 1), subsetRankCount n j)
      fun k hk ↦ ?_
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) hsum_lt
  have hdecomp' :
      (∑ k ∈ Finset.range (m + 1), subsetRankCount n k * B ^ k) *
        (∑ i ∈ Finset.range (m + 1), B ^ i) =
      L + (S + high * B) * B ^ m := by rw [hdecomp, pow_succ B m]; ring
  have hdiv : (L + (S + high * B) * B ^ m) / B ^ m = S + high * B := by
    rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (pow_ne_zero m (by omega))),
      Nat.div_eq_of_lt hL_lt, zero_add]
  have hmod : (S + high * B) % B = S := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
  have htable_sum : (wilcoxonDPTable n m).sum = S := by
    rw [list_sum_eq_sum_range, wilcoxonDPTable_length]
    exact Finset.sum_congr rfl fun j hj ↦
      wilcoxonDPTable_getD n m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [htable_sum]
  obtain ⟨x', hx'⟩ := Nat.exists_eq_succ_of_ne_zero hX_ne
  rw [hx']
  simp only [geomSum]
  rw [← hx', htrunc, hgeom, hdecomp', Nat.shiftRight_eq_div_pow, pow_mul, h2, hdiv, hmod]

/-- Exact two-sided Wilcoxon signed-rank $p$-value for HR ($W^+ = 424$) at $n = 34$ in Table 3:
`64305009 / 2147483648` ($\approx 0.029944$, reported as `0.0299`, with $p < 0.05$). -/
theorem flightStudy_sdrt_hr_pvalue :
    twoSidedWilcoxonPValue 34 424 = 64305009 / 2147483648 ∧
      (299 / 10000 < twoSidedWilcoxonPValue 34 424 ∧
        twoSidedWilcoxonPValue 34 424 < 300 / 10000) ∧
      |twoSidedWilcoxonPValue 34 424 - 299 / 10000| < 5 / 100000 ∧
      twoSidedWilcoxonPValue 34 424 < 5 / 100 := by
  have hsum : (wilcoxonDPTable 34 (min 424 (34 * (34 + 1) / 2 - 424))).sum = 257220036 := by
    rw [(by decide : min 424 (34 * (34 + 1) / 2 - 424) = 171),
      wilcoxonDPTable_sum_eq_geomSum (by omega) (by omega)]
    rfl
  have hval : twoSidedWilcoxonPValue 34 424 = 64305009 / 2147483648 := by
    rw [twoSidedWilcoxonPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided Wilcoxon signed-rank $p$-value for rMSSD ($W^+ = 247$) at $n = 34$ in Table 3:
`1706900903 / 4294967296` ($\approx 0.397419$, reported as `0.3974`). -/
theorem flightStudy_sdrt_rmssd_pvalue :
    twoSidedWilcoxonPValue 34 247 = 1706900903 / 4294967296 ∧
      (3974 / 10000 < twoSidedWilcoxonPValue 34 247 ∧
        twoSidedWilcoxonPValue 34 247 < 3975 / 10000) ∧
      |twoSidedWilcoxonPValue 34 247 - 3974 / 10000| < 5 / 100000 ∧
      19 / 100 < twoSidedWilcoxonPValue 34 247 := by
  have hsum : (wilcoxonDPTable 34 (min 247 (34 * (34 + 1) / 2 - 247))).sum = 3413801806 := by
    rw [(by decide : min 247 (34 * (34 + 1) / 2 - 247) = 247),
      wilcoxonDPTable_sum_eq_geomSum (by omega) (by omega)]
    rfl
  have hval : twoSidedWilcoxonPValue 34 247 = 1706900903 / 4294967296 := by
    rw [twoSidedWilcoxonPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided Wilcoxon signed-rank $p$-value for SDNN ($W^+ = 220$) at $n = 34$ in Table 3:
`1636919463 / 8589934592` ($\approx 0.190563$, reported as `0.1906`). -/
theorem flightStudy_sdrt_sdnn_pvalue :
    twoSidedWilcoxonPValue 34 220 = 1636919463 / 8589934592 ∧
      (1905 / 10000 < twoSidedWilcoxonPValue 34 220 ∧
        twoSidedWilcoxonPValue 34 220 < 1906 / 10000) ∧
      |twoSidedWilcoxonPValue 34 220 - 1906 / 10000| < 5 / 100000 ∧
      19 / 100 < twoSidedWilcoxonPValue 34 220 := by
  have hsum : (wilcoxonDPTable 34 (min 220 (34 * (34 + 1) / 2 - 220))).sum = 1636919463 := by
    rw [(by decide : min 220 (34 * (34 + 1) / 2 - 220) = 220),
      wilcoxonDPTable_sum_eq_geomSum (by omega) (by omega)]
    rfl
  have hval : twoSidedWilcoxonPValue 34 220 = 1636919463 / 8589934592 := by
    rw [twoSidedWilcoxonPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided Wilcoxon signed-rank $p$-value for HF ($W^+ = 240$) at $n = 34$ in Table 3:
`717757659 / 2147483648` ($\approx 0.334232$, reported as `0.3342`). -/
theorem flightStudy_sdrt_hf_pvalue :
    twoSidedWilcoxonPValue 34 240 = 717757659 / 2147483648 ∧
      (3342 / 10000 < twoSidedWilcoxonPValue 34 240 ∧
        twoSidedWilcoxonPValue 34 240 < 3343 / 10000) ∧
      |twoSidedWilcoxonPValue 34 240 - 3342 / 10000| < 5 / 100000 ∧
      19 / 100 < twoSidedWilcoxonPValue 34 240 := by
  have hsum : (wilcoxonDPTable 34 (min 240 (34 * (34 + 1) / 2 - 240))).sum = 2871030636 := by
    rw [(by decide : min 240 (34 * (34 + 1) / 2 - 240) = 240),
      wilcoxonDPTable_sum_eq_geomSum (by omega) (by omega)]
    rfl
  have hval : twoSidedWilcoxonPValue 34 240 = 717757659 / 2147483648 := by
    rw [twoSidedWilcoxonPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact two-sided Wilcoxon signed-rank $p$-value for LF ($W^+ = 264$) at $n = 34$ in Table 3:
`309861585 / 536870912` ($\approx 0.577162$, reported as `0.5772`). -/
theorem flightStudy_sdrt_lf_pvalue :
    twoSidedWilcoxonPValue 34 264 = 309861585 / 536870912 ∧
      (5771 / 10000 < twoSidedWilcoxonPValue 34 264 ∧
        twoSidedWilcoxonPValue 34 264 < 5772 / 10000) ∧
      |twoSidedWilcoxonPValue 34 264 - 5772 / 10000| < 5 / 100000 ∧
      19 / 100 < twoSidedWilcoxonPValue 34 264 := by
  have hsum : (wilcoxonDPTable 34 (min 264 (34 * (34 + 1) / 2 - 264))).sum = 4957785360 := by
    rw [(by decide : min 264 (34 * (34 + 1) / 2 - 264) = 264),
      wilcoxonDPTable_sum_eq_geomSum (by omega) (by omega)]
    rfl
  have hval : twoSidedWilcoxonPValue 34 264 = 309861585 / 536870912 := by
    rw [twoSidedWilcoxonPValue_def, hsum]; norm_num
  refine ⟨hval, ?_, ?_, ?_⟩ <;> rw [hval] <;> norm_num

end FlightStudyPValues

/-! ### Joint Intended-Domain Non-Vacuity Witness on Continuous KL Paired Curves -/

section FlightStudyJointWitness

private lemma klCombo_pos_on_quarter_grid :
    ∀ k : Fin 3,
      0 < klBasisFun 0 ((![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) k) +
        (1 / 4) * klBasisFun 1 ((![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) k) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  intro k
  fin_cases k
  · change 0 < klBasisFun 0 (1 / 4) + (1 / 4) * klBasisFun 1 (1 / 4)
    rw [klBasisFun_def, klBasisFun_def]
    have h1 : 0 < Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (1 / 4)) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    have h2 : 0 < Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (1 / 4)) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    linarith [mul_pos hsqrt h1, mul_pos hsqrt h2]
  · change 0 < klBasisFun 0 (1 / 2) + (1 / 4) * klBasisFun 1 (1 / 2)
    rw [klBasisFun_def, klBasisFun_def]
    have h1 : 0 < Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (1 / 2)) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    have h2 : 0 < Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (1 / 2)) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    linarith [mul_pos hsqrt h1, mul_pos hsqrt h2]
  · change 0 < klBasisFun 0 (3 / 4) + (1 / 4) * klBasisFun 1 (3 / 4)
    rw [klBasisFun_def, klBasisFun_def]
    have hmono : Real.sin (Real.pi / 6) < Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) := by
      apply Real.strictMonoOn_sin
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    rw [Real.sin_pi_div_six] at hmono
    have hge : -1 ≤ Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) := Real.neg_one_le_sin _
    have hsum : 0 < Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) +
        (1 / 4) * Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) := by linarith
    have hfactor :
        Real.sqrt 2 * Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) +
          (1 / 4) * (Real.sqrt 2 * Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (3 / 4))) =
        Real.sqrt 2 * (Real.sin (((0 : ℕ) + 1 / 2) * Real.pi * (3 / 4)) +
          (1 / 4) * Real.sin (((1 : ℕ) + 1 / 2) * Real.pi * (3 / 4))) := by ring
    rw [hfactor]
    exact mul_pos hsqrt hsum

private lemma rademacher_pi3_coord_indep_symm {α : Type*} [MeasurableSpace α] [Neg α]
    (ψ : Fin 3 → ℝ → α) (hψ : ∀ i, Measurable (ψ i))
    (hneg : ∀ i t, ψ i (-t) = -ψ i t) :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
    iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ψ i (ω i)) P ∧
      (∀ i, Measurable (fun ω : Fin 3 → ℝ ↦ ψ i (ω i))) ∧
      (∀ i, P.map (fun ω : Fin 3 → ℝ ↦ -ψ i (ω i)) = P.map (fun ω : Fin 3 → ℝ ↦ ψ i (ω i))) := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
  have hbase := iIndepFun_pi (μ := fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ ↦ aemeasurable_id)
  refine ⟨?_, fun i ↦ (hψ i).comp (measurable_pi_apply i), fun i ↦ ?_⟩
  · simpa only [Function.comp_def, id_eq] using hbase.comp ψ hψ
  · have heval : P.map (Function.eval i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    have hi : Measurable (Function.eval i : (Fin 3 → ℝ) → ℝ) := measurable_pi_apply i
    have hcomp_neg : (fun ω : Fin 3 → ℝ ↦ -ψ i (ω i)) = (ψ i ∘ Neg.neg) ∘ Function.eval i :=
      funext fun ω ↦ (hneg i (ω i)).symm
    have hcomp_pos : (fun ω : Fin 3 → ℝ ↦ ψ i (ω i)) = ψ i ∘ Function.eval i := rfl
    rw [hcomp_neg, hcomp_pos, ← Measure.map_map ((hψ i).comp measurable_neg) hi,
      ← Measure.map_map (hψ i) hi]
    change Measure.map (ψ i ∘ Neg.neg) (P.map (Function.eval i)) =
      Measure.map (ψ i) (P.map (Function.eval i))
    rw [heval]
    conv_rhs => rw [← TauCeti.Probability.rademacherMeasure_map_neg]
    rw [Measure.map_map (hψ i) measurable_neg]

/-- Joint intended-domain non-vacuity witness on continuous Karhunen–Loève paired curves:
an explicit paired functional process `X : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ → ℝ` constructed
from `klBasisFun 0` and `klBasisFun 1` on `[0, 1]` and an odd evaluation grid
`grid = ![1 / 4, 1 / 2, 3 / 4]` under the product Rademacher law, simultaneously realizing:
1. pathwise continuity `Continuous (X ω i j)` for all `ω, i, j`,
2. `HasLaw (fun ω ↦ fstSuffStat (diffSign (pairedGridDiff (X ω) grid))) Bin(3, 1 / 2) P`,
3. `HasLaw (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (pairedDiff (X ω) i) grid))
   Bin(3, 1 / 2) P`,
4. `HasLaw (fun ω ↦ sdrtStatNoZero (pairedGridDiff (X ω) grid)) (wilcoxonNullLaw 3) P` and
   `HasLaw (fun ω ↦ sdrtStatPlusNoZero (pairedGridDiff (X ω) grid)) (wilcoxonPlusNullLaw 3) P`. -/
theorem flightStudy_paired_curves_joint_witness :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
    let grid : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let X : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ → ℝ :=
      fun ω i j s ↦
        (if j = 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ((i : ℝ) + 1) * ω i *
          (klBasisFun 0 s + (1 / 4) * klBasisFun 1 s)
    (∀ ω i j, Continuous (X ω i j)) ∧
      HasLaw (fun ω ↦ fstSuffStat (diffSign (pairedGridDiff (X ω) grid)))
        Bin(3, ⟨1 / 2, by norm_num⟩) P ∧
      HasLaw (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (pairedDiff (X ω) i) grid))
        Bin(3, ⟨1 / 2, by norm_num⟩) P ∧
      HasLaw (fun ω ↦ sdrtStatNoZero (pairedGridDiff (X ω) grid))
        (ProbabilityTheory.wilcoxonNullLaw 3) P ∧
      HasLaw (fun ω ↦ sdrtStatPlusNoZero (pairedGridDiff (X ω) grid))
        (ProbabilityTheory.wilcoxonPlusNullLaw 3) P := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure)
  let grid : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
  let φ : ℝ → ℝ := fun s ↦ klBasisFun 0 s + (1 / 4) * klBasisFun 1 s
  let X : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ → ℝ :=
    fun ω i j s ↦
      (if j = 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ((i : ℝ) + 1) * ω i * φ s
  have hφ_cont : Continuous φ :=
    (continuous_klBasisFun 0).add ((continuous_klBasisFun 1).const_mul (1 / 4))
  have hcont : ∀ ω i j, Continuous (X ω i j) := fun ω i j ↦ hφ_cont.const_mul _
  have hdiff_eq (ω : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
      pairedDiff (X ω) i s = ((i : ℝ) + 1) * ω i * φ s := by
    rw [pairedDiff_apply]; dsimp only [X]
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_eq_left (rfl : (1 : Fin 2) = 1), ite_eq_right (fun h ↦ absurd h h0)]; ring
  have hgrid_eq (ω : Fin 3 → ℝ) (i k : Fin 3) :
      pairedGridDiff (X ω) grid i k = ((i : ℝ) + 1) * ω i * φ (grid k) := by
    rw [pairedGridDiff_def]; exact hdiff_eq ω i (grid k)
  have hφ_pos (k : Fin 3) : 0 < φ (grid k) := klCombo_pos_on_quarter_grid k
  have hae_rad : ∀ᵐ ω ∂P, ∀ i : Fin 3, ω i = -1 ∨ ω i = 1 := by
    refine ae_all_iff.2 fun i ↦ ?_
    have heval : HasLaw (Function.eval i) TauCeti.Probability.rademacherMeasure P :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
    refine (heval.ae_iff ((measurable_id.eq_const (-1)).or (measurable_id.eq_const 1))).2 ?_
    rw [TauCeti.Probability.rademacherMeasure_eq]; simp
  have hsign_meas : Measurable Real.sign := by
    have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  -- 1. fstSuffStat law
  let ψG : Fin 3 → ℝ → Fin 3 → ℝ := fun i t k ↦ Real.sign (((i : ℝ) + 1) * t * φ (grid k))
  obtain ⟨hG_indep, hG_meas, hG_sym⟩ := rademacher_pi3_coord_indep_symm ψG
    (fun i ↦ Measurable.of_eval fun k ↦ hsign_meas.comp ((measurable_id.const_mul _).mul_const _))
    (fun i t ↦ by
      ext k; dsimp only [ψG]; rw [Pi.neg_apply, ← Real.sign_neg]; congr 1; ring)
  have hG_eq : (fun ω ↦ fstSuffStat (diffSign (pairedGridDiff (X ω) grid))) =
      fun ω ↦ fstSuffStat (fun i ↦ ψG i (ω i)) :=
    funext fun ω ↦ congrArg fstSuffStat (funext fun i ↦ funext fun k ↦ by
      rw [diffSign_apply, hgrid_eq])
  have hG_pm : ∀ i : Fin 3, ∀ᵐ ω ∂P, ∀ k : Fin 3, ψG i (ω i) k = 1 ∨ ψG i (ω i) k = -1 := by
    intro i; refine hae_rad.mono fun ω hω k ↦ ?_; dsimp only [ψG]
    have hpos : 0 < ((i : ℝ) + 1) * φ (grid k) := mul_pos (by positivity) (hφ_pos k)
    rcases hω i with hi | hi
    · right; exact Real.sign_of_neg (by rw [hi]; nlinarith)
    · left; exact Real.sign_of_pos (by rw [hi]; nlinarith)
  have hLaw_suff : HasLaw (fun ω ↦ fstSuffStat (diffSign (pairedGridDiff (X ω) grid)))
      Bin(3, ⟨1 / 2, by norm_num⟩) P := by
    rw [hG_eq]
    exact fstSuffStat_hasLaw_binomial_of_odd ⟨1, rfl⟩ hG_indep hG_meas hG_sym hG_pm
  -- 2. fstIntStat law
  let ψC : Fin 3 → ℝ → (ℝ → ℝ) := fun i t s ↦ ((i : ℝ) + 1) * t * φ s
  obtain ⟨hDc_indep, hDc_meas, hDc_sym⟩ := rademacher_pi3_coord_indep_symm ψC
    (fun i ↦ Measurable.of_eval fun s ↦ (measurable_id.const_mul _).mul_const _)
    (fun i t ↦ by ext s; dsimp [ψC]; ring)
  have hDc_eq : (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (pairedDiff (X ω) i) grid)) =
      fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (ψC i (ω i)) grid) :=
    funext fun ω ↦ congrArg fstIntStat (funext fun i ↦ by
      congr 1; ext s; exact hdiff_eq ω i s)
  have hDc_zero : ∀ i : Fin 3, ∀ᵐ ω ∂P, trapezoidalDiffStat (ψC i (ω i)) grid ≠ 0 := by
    intro i; refine hae_rad.mono fun ω hω ↦ ?_
    have htrap : trapezoidalDiffStat (ψC i (ω i)) grid =
        ((i : ℝ) + 1) * ω i * ((1 / 8) * (φ (grid 0) + 2 * φ (grid 1) + φ (grid 2))) := by
      rw [trapezoidalDiffStat_def, Fin.sum_univ_two]; dsimp only [ψC]
      have hg0 : grid 0 = 1 / 4 := rfl
      have hg1 : grid 1 = 1 / 2 := rfl
      have hg2 : grid 2 = 3 / 4 := rfl
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        hg0, hg1, hg2]
      ring
    rw [htrap]
    have hsum_pos : 0 < (1 / 8) * (φ (grid 0) + 2 * φ (grid 1) + φ (grid 2)) := by
      have h0 := hφ_pos 0; have h1 := hφ_pos 1; have h2 := hφ_pos 2; positivity
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hω_ne : ω i ≠ 0 := by rcases hω i with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (mul_ne_zero hi_pos.ne' hω_ne) hsum_pos.ne'
  have hLaw_int :
      HasLaw (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (pairedDiff (X ω) i) grid))
        Bin(3, ⟨1 / 2, by norm_num⟩) P := by
    rw [hDc_eq]
    exact fstIntStat_trapezoidal_hasLaw_binomial grid hDc_indep hDc_meas hDc_sym hDc_zero
  -- 3. SDRT laws
  let ψD : Fin 3 → ℝ → Fin 3 → ℝ := fun i t k ↦ ((i : ℝ) + 1) * t * φ (grid k)
  obtain ⟨hDg_indep, hDg_meas, hDg_sym⟩ := rademacher_pi3_coord_indep_symm ψD
    (fun i ↦ Measurable.of_eval fun k ↦ (measurable_id.const_mul _).mul_const _)
    (fun i t ↦ by ext k; dsimp [ψD]; ring)
  have hsum_eval (ω : Fin 3 → ℝ) (hω : ∀ i : Fin 3, ω i = -1 ∨ ω i = 1) (i : Fin 3) :
      sdrtSummaryNoZero (fun j ↦ ψD j (ω j)) i = ((i : ℝ) + 1) * ω i := by
    have hrank (k : Fin 3) :
        ProbabilityTheory.sampleRank (fun j : Fin 3 ↦ |ψD j (ω j) k|) i = (i : ℝ) + 1 := by
      have habs_fn :
          (fun j : Fin 3 ↦ |ψD j (ω j) k|) = fun j : Fin 3 ↦ ((j : ℝ) + 1) * φ (grid k) := by
        ext j; have hj := hω j; dsimp only [ψD]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (hφ_pos k)]
        rcases hj with hj | hj <;> simp [hj]
      rw [habs_fn, ProbabilityTheory.sampleRank_eq_of_injective]
      · have hfilt :
            Finset.univ.filter (fun j : Fin 3 ↦
              ((j : ℝ) + 1) * φ (grid k) < ((i : ℝ) + 1) * φ (grid k)) =
            Finset.univ.filter (fun j : Fin 3 ↦ j < i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mul_lt_mul_iff_of_pos_right (hφ_pos k), add_lt_add_iff_right, Nat.cast_lt]
          exact Fin.val_fin_lt
        have hcard : (#{j : Fin 3 | j < i} : ℕ) = (i : ℕ) := by
          rw [Finset.card_filter, Fin.sum_univ_three]; fin_cases i <;> simp
        rw [hfilt, hcard]
      · intro j₁ j₂ heq
        exact Fin.ext (Nat.cast_injective
          (add_right_cancel (mul_right_cancel₀ (hφ_pos k).ne' heq)))
    have hsign_k (k : Fin 3) : Real.sign (ψD i (ω i) k) = ω i := by
      have hpos : 0 < ((i : ℝ) + 1) * φ (grid k) := mul_pos (by positivity) (hφ_pos k)
      dsimp only [ψD]
      rcases hω i with hi | hi
      · rw [hi]; exact Real.sign_of_neg (by nlinarith)
      · rw [hi]; exact Real.sign_of_pos (by nlinarith)
    rw [sdrtSummaryNoZero_def, Fin.sum_univ_three, hrank 0, hrank 1, hrank 2,
      hsign_k 0, hsign_k 1, hsign_k 2]
    norm_num; ring
  have habs_one (ω : Fin 3 → ℝ) (hω : ∀ i : Fin 3, ω i = -1 ∨ ω i = 1) (i : Fin 3) :
      |ω i| = 1 := by rcases hω i with hi | hi <;> rw [hi] <;> norm_num
  have hDg_zero : ∀ᵐ ω ∂P, ∀ i : Fin 3, sdrtSummaryNoZero (fun j ↦ ψD j (ω j)) i ≠ 0 := by
    refine hae_rad.mono fun ω hω i ↦ ?_; rw [hsum_eval ω hω i]
    exact mul_ne_zero (by positivity) (by rcases hω i with h | h <;> rw [h] <;> norm_num)
  have hDg_abs : ∀ᵐ ω ∂P, ∀ i j : Fin 3, i ≠ j →
      |sdrtSummaryNoZero (fun j' ↦ ψD j' (ω j')) i| ≠
        |sdrtSummaryNoZero (fun j' ↦ ψD j' (ω j')) j| := by
    refine hae_rad.mono fun ω hω i j hij heq ↦ ?_
    rw [hsum_eval ω hω i, hsum_eval ω hω j, abs_mul, abs_mul,
      habs_one ω hω i, habs_one ω hω j, mul_one, mul_one,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at heq
    exact hij (Fin.ext (Nat.cast_injective (add_right_cancel heq)))
  have hDg_eq : (fun ω ↦ sdrtStatNoZero (pairedGridDiff (X ω) grid)) =
      fun ω ↦ sdrtStatNoZero (fun i ↦ ψD i (ω i)) :=
    funext fun ω ↦ congrArg sdrtStatNoZero (funext fun i ↦ funext fun k ↦ hgrid_eq ω i k)
  have hDg_plus_eq : (fun ω ↦ sdrtStatPlusNoZero (pairedGridDiff (X ω) grid)) =
      fun ω ↦ sdrtStatPlusNoZero (fun i ↦ ψD i (ω i)) :=
    funext fun ω ↦ congrArg sdrtStatPlusNoZero (funext fun i ↦ funext fun k ↦ hgrid_eq ω i k)
  have hLaw_sdrt :
      HasLaw (fun ω ↦ sdrtStatNoZero (pairedGridDiff (X ω) grid))
        (ProbabilityTheory.wilcoxonNullLaw 3) P := by
    rw [hDg_eq]
    exact sdrtStatNoZero_hasLaw_wilcoxonNullLaw hDg_indep hDg_meas hDg_sym hDg_zero hDg_abs
  have hLaw_sdrt_plus :
      HasLaw (fun ω ↦ sdrtStatPlusNoZero (pairedGridDiff (X ω) grid))
        (ProbabilityTheory.wilcoxonPlusNullLaw 3) P := by
    rw [hDg_plus_eq]
    exact sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw hDg_indep hDg_meas hDg_sym
      hDg_zero hDg_abs
  exact ⟨hcont, hLaw_suff, hLaw_int, hLaw_sdrt, hLaw_sdrt_plus⟩

end FlightStudyJointWitness

end Papers.arxiv_2509_24170
