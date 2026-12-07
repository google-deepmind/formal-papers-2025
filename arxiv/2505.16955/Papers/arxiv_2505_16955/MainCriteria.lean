module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16955.AcyclicityAndUpperBound
public import Papers.arxiv_2505_16955.OppositeMinimalMutation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Boundedness Criteria for Rank-Three Real Quivers

Completes Sections 1.2, 2.3, and 2.4 of `arXiv:2505.16955v3`, proving Proposition 1.2
(`\label{thm:main}`, including explicit parts (i) and (ii)) and Theorem 1.1
on canonical skew-symmetric real exchange matrices `B : Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

- `Papers.arxiv_2505_16955.isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_iff_isMarkovQuiver_or_isMutationAcyclic_and_le_four`
- `Papers.arxiv_2505_16955.mutationClassNorm_le_sqrt_markovConstant_of_isMutationBounded`
- `Papers.arxiv_2505_16955.monotone_and_tendsto_quiverNorm_of_not_isMutationBounded`,
  `Papers.arxiv_2505_16955.monotone_and_tendsto_iterOppMinWeightMutation_of_not_isMutationBounded`
- `Papers.arxiv_2505_16955.isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_fin_three_iff`,
  `Papers.arxiv_2505_16955.isMutationBounded_cyclicQuiverMatrix_iff`,
  `Papers.arxiv_2505_16955.isMutationBounded_acyclicQuiverMatrix_iff`

## Source correspondence

- `main.tex` lines 279--288, 525--555, 629--633:
  `isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four`,
  `isMutationBounded_iff_isMarkovQuiver_or_isMutationAcyclic_and_le_four`,
  `mutationClassNorm_le_sqrt_markovConstant_of_isMutationBounded`,
  `monotone_and_tendsto_quiverNorm_of_not_isMutationBounded`,
  `monotone_and_tendsto_iterOppMinWeightMutation_of_not_isMutationBounded`.
- `main.tex` lines 272--275, 637--644:
  `isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four`,
  `isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four`,
  `isMutationBounded_fin_three_iff`, `isMutationBounded_cyclicQuiverMatrix_iff`,
  `isMutationBounded_acyclicQuiverMatrix_iff`.

## Formalization Notes

See `Papers/arxiv_2505_16955/OppositeMinimalMutation.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix Filter
open scoped Topology ENNReal

/-! ### 4. Main Boundedness Characterizations and Asymptotic Divergence -/

private lemma tendsto_div_two_atTop : Tendsto (fun i : ℕ ↦ i / 2) atTop atTop :=
  tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨2 * N, fun _ hi ↦ by omega⟩

private lemma monotone_and_tendsto_of_muStar_gt_two {p₀ q₀ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hrq₀ : r₀ ≤ q₀) (hqp₀ : q₀ ≤ p₀) (hp₀ : 2 < p₀) :
    (∀ i, muStarQ p₀ q₀ r₀ i <
        muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i) ∧
      Monotone (muStarP p₀ q₀ r₀) ∧
      Tendsto (muStarP p₀ q₀ r₀) atTop atTop := by
  have hinv : ∀ i, 0 < muStarR p₀ q₀ r₀ i ∧
      muStarR p₀ q₀ r₀ i ≤ muStarQ p₀ q₀ r₀ i ∧
      muStarQ p₀ q₀ r₀ i ≤ muStarP p₀ q₀ r₀ i ∧
      p₀ ≤ muStarP p₀ q₀ r₀ i := by
    intro i
    induction i with
    | zero => simp [hr₀, hrq₀, hqp₀]
    | succ i ih =>
      obtain ⟨hri, hrqi, hqpi, hp0i⟩ := ih
      have hqi_pos : 0 < muStarQ p₀ q₀ r₀ i := hri.trans_le hrqi
      have hwi : muStarQ p₀ q₀ r₀ i <
          muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i := by nlinarith
      simp only [muStarP_succ, muStarQ_succ, muStarR_succ]
      exact ⟨hqi_pos, le_min hqpi hwi.le, min_le_max, hp0i.trans (le_max_left _ _)⟩
  have hgrow : ∀ i, (p₀ - 1) * muStarQ p₀ q₀ r₀ i ≤
      muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i := by
    intro i
    obtain ⟨hri, hrqi, _, hp0i⟩ := hinv i
    have hqi_pos : 0 < muStarQ p₀ q₀ r₀ i := hri.trans_le hrqi
    nlinarith
  have hlt : ∀ i, muStarQ p₀ q₀ r₀ i <
      muStarP p₀ q₀ r₀ i * muStarQ p₀ q₀ r₀ i - muStarR p₀ q₀ r₀ i := by
    intro i
    obtain ⟨hri, hrqi, _, _⟩ := hinv i
    have hqi_pos : 0 < muStarQ p₀ q₀ r₀ i := hri.trans_le hrqi
    have := hgrow i
    nlinarith
  have hmono : Monotone (muStarP p₀ q₀ r₀) :=
    monotone_nat_of_le_succ fun i ↦ by rw [muStarP_succ]; exact le_max_left _ _
  have hq_pow : ∀ i : ℕ, (p₀ - 1) ^ (i / 2) * q₀ ≤ muStarQ p₀ q₀ r₀ i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 =>
        have h1 : 1 / 2 = 0 := rfl
        rw [h1, pow_zero, one_mul, muStarQ_succ, muStarP_zero, muStarQ_zero, muStarR_zero]
        exact le_min hqp₀ (by simpa using (hlt 0).le)
      | m + 2 =>
        have ihm := ih m (by omega)
        have hstep_q : (p₀ - 1) * muStarQ p₀ q₀ r₀ m ≤ muStarQ p₀ q₀ r₀ (m + 2) := by
          rw [muStarQ_succ]
          have hp_m1 : (p₀ - 1) * muStarQ p₀ q₀ r₀ m ≤ muStarP p₀ q₀ r₀ (m + 1) :=
            (hgrow m).trans (muStar_sub_le_next_p p₀ q₀ r₀ m)
          have hqm_le_qm1 : muStarQ p₀ q₀ r₀ m ≤ muStarQ p₀ q₀ r₀ (m + 1) := by
            simpa using (hinv (m + 1)).2.1
          have hw_m1 : (p₀ - 1) * muStarQ p₀ q₀ r₀ m ≤
              muStarP p₀ q₀ r₀ (m + 1) * muStarQ p₀ q₀ r₀ (m + 1) - muStarR p₀ q₀ r₀ (m + 1) :=
            (mul_le_mul_of_nonneg_left hqm_le_qm1 (by linarith)).trans (hgrow (m + 1))
          exact le_min hp_m1 hw_m1
        have hexp : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ihm (by linarith)).trans hstep_q
  have hp_ge : ∀ i : ℕ, (p₀ - 1) ^ (i / 2) * q₀ ≤ muStarP p₀ q₀ r₀ i :=
    fun i ↦ (hq_pow i).trans (hinv i).2.2.1
  have hq₀ : 0 < q₀ := hr₀.trans_le hrq₀
  have htend : Tendsto (muStarP p₀ q₀ r₀) atTop atTop :=
    tendsto_atTop_mono hp_ge
      (((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < p₀ - 1)).comp
        tendsto_div_two_atTop).atTop_mul_const hq₀)
  exact ⟨hlt, hmono, htend⟩

/-- Starting from any cyclic quiver `B₀` in an unbounded skew-symmetric rank-3 mutation class,
every sequence obtained by iteratively mutating opposite an edge of minimal weight remains cyclic
and has non-decreasing quiver norms diverging to `+∞`. -/
theorem monotone_and_tendsto_quiverNorm_of_not_isMutationBounded
    {B B₀ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hunbdd : ¬ B.IsMutationBounded)
    (hB₀_mem : B₀ ∈ B.orderedMutationClass) (hcyc₀ : B₀.IsCyclicWeightedQuiver)
    {seq : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hseq0 : seq 0 = B₀)
    (hseq : ∀ i, ∃ k, IsOppMinWeightVertex (seq i) k ∧
      seq (i + 1) = (seq i).orderedMatrixMutation k) :
    (∀ i, (seq i).IsCyclicWeightedQuiver) ∧
      Monotone (fun i ↦ (seq i).quiverNorm) ∧
      Tendsto (fun i ↦ (seq i).quiverNorm) atTop atTop := by
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  have hunbdd₀ : ¬ B₀.IsMutationBounded := by rwa [isMutationBounded_iff_of_mem hB₀_mem]
  have hr₀ : 0 < minWeight B₀ := minWeight_pos_of_isCyclic hB₀_skew hcyc₀
  have hrq₀ : minWeight B₀ ≤ midWeight B₀ := minWeight_le_midWeight B₀
  have hqp₀ : midWeight B₀ ≤ maxWeight B₀ := midWeight_le_maxWeight B₀
  rcases le_or_gt (maxWeight B₀) 2 with hp₀2 | hp₀2
  · have hC4 : 4 < markovConstant B₀ := by
      by_contra hle4
      push Not at hle4
      have hnorm : B₀.quiverNorm ≤ 2 := by rwa [← maxWeight_eq_quiverNorm hB₀_skew]
      rcases isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two hB₀_skew hnorm with
        hM | hacyc
      · exact hunbdd₀ (isMutationBounded_of_isMarkovQuiver hB₀_skew hM).2.2.2.2.1
      · exact hunbdd₀
          (isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four hB₀_skew hacyc hle4).1
    have hC_eq : markovConstant B₀ = cyclicMarkov (maxWeight B₀) (midWeight B₀) (minWeight B₀) :=
      markovConstant_eq_sorted_of_isCyclic hcyc₀
    have hC4' : 4 < cyclicMarkov (maxWeight B₀) (midWeight B₀) (minWeight B₀) := hC_eq ▸ hC4
    have hgrow := muStar_q_lt_sub hr₀ hrq₀ hqp₀ hp₀2 hC4'
    have hstate := oppMinWeight_seq_eq_muStar hB₀_skew hcyc₀ hseq0 hseq hgrow
    have hnorm_eq : ∀ i, (seq i).quiverNorm =
        muStarP (maxWeight B₀) (midWeight B₀) (minWeight B₀) i := fun i ↦ by
      rw [← maxWeight_eq_quiverNorm (hstate i).1, (hstate i).2.2.1]
    have hmono : Monotone (fun i ↦ (seq i).quiverNorm) := by
      refine monotone_nat_of_le_succ fun i ↦ ?_
      rw [hnorm_eq i, hnorm_eq (i + 1), muStarP_succ]
      exact le_max_left _ _
    have hq₀ : 0 < midWeight B₀ := hr₀.trans_le hrq₀
    have hp_lower : ∀ i : ℕ,
        (markovConstant B₀ / 4) ^ (i / 2) * midWeight B₀ ≤ (seq i).quiverNorm := by
      intro i
      cases i with
      | zero =>
        rw [hnorm_eq 0]
        simp only [Nat.zero_div, pow_zero, one_mul, muStarP_zero]
        exact hqp₀
      | succ j =>
        obtain ⟨_, hmark, hle_next⟩ :=
          oppMinWeight_seq_markov_inequality hB₀_skew hcyc₀ hp₀2 hC4 hseq0 hseq j
        have hexp : (j + 1) / 2 ≤ (j + 2) / 2 := by omega
        have hpow : (markovConstant B₀ / 4) ^ ((j + 1) / 2) ≤
            (markovConstant B₀ / 4) ^ ((j + 2) / 2) :=
          pow_le_pow_right₀ (by linarith) hexp
        exact ((mul_le_mul_of_nonneg_right hpow hq₀.le).trans hmark.le).trans hle_next
    have htend : Tendsto (fun i ↦ (seq i).quiverNorm) atTop atTop :=
      tendsto_atTop_mono hp_lower
        (((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < markovConstant B₀ / 4)).comp
          tendsto_div_two_atTop).atTop_mul_const hq₀)
    exact ⟨fun i ↦ (hstate i).2.1, hmono, htend⟩
  · obtain ⟨hgrow, hmono_p, htend_p⟩ :=
      monotone_and_tendsto_of_muStar_gt_two hr₀ hrq₀ hqp₀ hp₀2
    have hstate := oppMinWeight_seq_eq_muStar hB₀_skew hcyc₀ hseq0 hseq hgrow
    have hnorm_eq : (fun i ↦ (seq i).quiverNorm) =
        muStarP (maxWeight B₀) (midWeight B₀) (minWeight B₀) := by
      ext i
      rw [← maxWeight_eq_quiverNorm (hstate i).1, (hstate i).2.2.1]
    rw [hnorm_eq]
    exact ⟨fun i ↦ (hstate i).2.1, hmono_p, htend_p⟩

/-- Specialization of `monotone_and_tendsto_quiverNorm_of_not_isMutationBounded` to the canonical
sequence `iterOppMinWeightMutation B₀`. -/
theorem monotone_and_tendsto_iterOppMinWeightMutation_of_not_isMutationBounded
    {B B₀ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hunbdd : ¬ B.IsMutationBounded)
    (hB₀_mem : B₀ ∈ B.orderedMutationClass) (hcyc₀ : B₀.IsCyclicWeightedQuiver) :
    (∀ i, (iterOppMinWeightMutation B₀ i).IsCyclicWeightedQuiver) ∧
      Monotone (fun i ↦ (iterOppMinWeightMutation B₀ i).quiverNorm) ∧
      Tendsto (fun i ↦ (iterOppMinWeightMutation B₀ i).quiverNorm) atTop atTop :=
  monotone_and_tendsto_quiverNorm_of_not_isMutationBounded hB hunbdd hB₀_mem hcyc₀
    (iterOppMinWeightMutation_zero B₀)
    fun i ↦ ⟨oppMinWeightVertex (iterOppMinWeightMutation B₀ i),
      isOppMinWeightVertex_oppMinWeightVertex _, iterOppMinWeightMutation_succ B₀ i⟩

/-- A connected skew-symmetric `3 × 3` real quiver `B` satisfying `¬ IsMarkovQuiver B` is
mutation-bounded if and only if it is mutation-acyclic and `markovConstant B ≤ 4`. -/
theorem isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hnM : ¬ IsMarkovQuiver B) :
    B.IsMutationBounded ↔ B.IsMutationAcyclic ∧ markovConstant B ≤ 4 := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨hacyc, hC⟩ ↦
    (isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four hB hacyc hC).1⟩
  obtain ⟨B', hB'_mem, hcyc'⟩ := exists_isCyclicWeightedQuiver_of_isConnected hB hconn
  have hB'_skew : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hB hB'_mem
  have hB'_norm : B'.quiverNorm ≤ 2 :=
    (isMutationBounded_iff_forall_cyclic_le_two hB).mp hbdd B' hB'_mem hcyc'
  have hacyc : B.IsMutationAcyclic := by
    rcases isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two hB'_skew hB'_norm with
      hM' | hacyc'
    · exact absurd ((isMarkovQuiver_iff_of_mem hB hB'_mem).mp hM') hnM
    · exact (isMutationAcyclic_iff_of_mem hB'_mem).mp hacyc'
  refine ⟨hacyc, ?_⟩
  by_contra hgt4
  push Not at hgt4
  have hB'_max : maxWeight B' ≤ 2 := by rwa [maxWeight_eq_quiverNorm hB'_skew]
  have hB'_C4 : 4 < markovConstant B' := by
    rwa [markovConstant_of_mem_orderedMutationClass hB hB'_mem]
  have hr₀ : 0 < minWeight B' := minWeight_pos_of_isCyclic hB'_skew hcyc'
  have hq₀ : 0 < midWeight B' := hr₀.trans_le (minWeight_le_midWeight B')
  obtain ⟨M, _, hM_bound⟩ := isMutationBounded_iff_exists_bound.mp
    ((isMutationBounded_iff_of_mem hB'_mem).mpr hbdd)
  have htend : Tendsto
      (fun i : ℕ ↦ (markovConstant B' / 4) ^ ((i + 2) / 2) * midWeight B') atTop atTop :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < markovConstant B' / 4)).comp
      (tendsto_div_two_atTop.comp (tendsto_add_atTop_nat 2))).atTop_mul_const hq₀)
  obtain ⟨i, hi⟩ := (tendsto_atTop.mp htend (M + 1)).exists
  obtain ⟨_, hmark, hle_next⟩ := oppMinWeight_seq_markov_inequality hB'_skew hcyc' hB'_max hB'_C4
    (iterOppMinWeightMutation_zero B') (fun j ↦ ⟨oppMinWeightVertex (iterOppMinWeightMutation B' j),
      isOppMinWeightVertex_oppMinWeightVertex _, iterOppMinWeightMutation_succ B' j⟩) i
  have hM_le := hM_bound _ (iterOppMinWeightMutation_mem_orderedMutationClass B' (i + 1))
  linarith

/-- Every connected skew-symmetric `3 × 3` real quiver `B` is mutation-bounded if and only if
either `IsMarkovQuiver B` holds or `B` is mutation-acyclic with `markovConstant B ≤ 4`. -/
theorem isMutationBounded_iff_isMarkovQuiver_or_isMutationAcyclic_and_le_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    B.IsMutationBounded ↔
      IsMarkovQuiver B ∨ (B.IsMutationAcyclic ∧ markovConstant B ≤ 4) := by
  by_cases hM : IsMarkovQuiver B
  · exact ⟨fun _ ↦ Or.inl hM, fun _ ↦ (isMutationBounded_of_isMarkovQuiver hB hM).2.2.2.2.1⟩
  · rw [isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four hB hconn hM]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hM⟩

/-- Every mutation-bounded skew-symmetric `3 × 3` real quiver `B` satisfies
`B.mutationClassNorm ≤ ENNReal.ofReal (Real.sqrt (markovConstant B))`. -/
theorem mutationClassNorm_le_sqrt_markovConstant_of_isMutationBounded
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hbdd : B.IsMutationBounded) :
    B.mutationClassNorm ≤ ENNReal.ofReal (Real.sqrt (markovConstant B)) := by
  by_cases hconn : B.IsConnectedWeightedQuiver
  · rcases (isMutationBounded_iff_isMarkovQuiver_or_isMutationAcyclic_and_le_four hB hconn).mp
      hbdd with hM | ⟨hacyc, hC⟩
    · obtain ⟨hmc, _, _, _, _, hmcn⟩ := isMutationBounded_of_isMarkovQuiver hB hM
      rw [hmc, hmcn]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
      norm_num
    · exact (isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four hB hacyc hC).2
  · rw [(isMutationBounded_of_not_isConnected hB hconn).2.2]
    have hacyc : B.IsAcyclicWeightedQuiver := by
      rw [← not_isCyclicWeightedQuiver_iff]
      intro hcyc
      exact hconn ((isConnectedWeightedQuiver_fin_three_iff hB).mpr
        ((minWeight_pos_of_isCyclic hB hcyc).trans_le (minWeight_le_midWeight B)))
    exact ENNReal.ofReal_le_ofReal (quiverNorm_le_sqrt_markovConstant_of_isAcyclic hB hacyc).2

/-- A connected skew-symmetric `3 × 3` real quiver `B` is mutation-bounded if and only if
`maxWeight B ≤ 2` and `markovConstant B ≤ 4`. -/
theorem isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    B.IsMutationBounded ↔ maxWeight B ≤ 2 ∧ markovConstant B ≤ 4 := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨hmax, hC⟩ ↦ ?_⟩
  · obtain ⟨B', hB'_mem, hcyc', hle⟩ :=
      exists_isCyclicWeightedQuiver_quiverNorm_ge_of_isConnected hB hconn
    have hB'_le : B'.quiverNorm ≤ 2 :=
      (isMutationBounded_iff_forall_cyclic_le_two hB).mp hbdd B' hB'_mem hcyc'
    have hmax2 : maxWeight B ≤ 2 := by
      rw [maxWeight_eq_quiverNorm hB]; exact hle.trans hB'_le
    rcases (isMutationBounded_iff_isMarkovQuiver_or_isMutationAcyclic_and_le_four hB hconn).mp
      hbdd with hM | ⟨_, hC⟩
    · exact ⟨hmax2, by linarith [(isMutationBounded_of_isMarkovQuiver hB hM).1]⟩
    · exact ⟨hmax2, hC⟩
  · have hnorm : B.quiverNorm ≤ 2 := by rwa [← maxWeight_eq_quiverNorm hB]
    rcases isMarkovQuiver_or_isMutationAcyclic_of_quiverNorm_le_two hB hnorm with hM | hacyc
    · exact (isMutationBounded_of_isMarkovQuiver hB hM).2.2.2.2.1
    · exact (isMutationBounded_of_isMutationAcyclic_of_markovConstant_le_four hB hacyc hC).1

/-- Quiver-norm form of the connected rank-3 boundedness criterion: `B.IsMutationBounded` holds if
and only if `B.quiverNorm ≤ 2` and `markovConstant B ≤ 4`. -/
theorem isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    B.IsMutationBounded ↔ B.quiverNorm ≤ 2 ∧ markovConstant B ≤ 4 := by
  rw [← maxWeight_eq_quiverNorm hB]
  exact isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four hB hconn

/-- Unrestricted boundedness characterization for arbitrary skew-symmetric `3 × 3` real quivers:
`B.IsMutationBounded` holds if and only if `B` is disconnected or satisfies both `B.quiverNorm ≤ 2`
and `markovConstant B ≤ 4`. -/
theorem isMutationBounded_fin_three_iff {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    B.IsMutationBounded ↔
      ¬ B.IsConnectedWeightedQuiver ∨ (B.quiverNorm ≤ 2 ∧ markovConstant B ≤ 4) := by
  by_cases hconn : B.IsConnectedWeightedQuiver
  · simp [hconn, isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four hB hconn]
  · exact ⟨fun _ ↦ Or.inl hconn, fun _ ↦ (isMutationBounded_of_not_isConnected hB hconn).2.1⟩

/-- For sorted positive weights `0 < r ≤ q ≤ p`, `cyclicQuiverMatrix p q r` is mutation-bounded if
and only if `p ≤ 2` and `cyclicMarkov p q r ≤ 4`. -/
theorem isMutationBounded_cyclicQuiverMatrix_iff {p q r : ℝ}
    (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p) :
    (cyclicQuiverMatrix p q r).IsMutationBounded ↔ p ≤ 2 ∧ cyclicMarkov p q r ≤ 4 := by
  have hskew := skewSymm_cyclicQuiverMatrix p q r
  obtain ⟨hmx, hmd, hmn⟩ := sortedWeights_cyclicQuiverMatrix hr.le hrq hqp
  have hcyc := isCyclicWeightedQuiver_cyclicQuiverMatrix (hr.trans_le (hrq.trans hqp))
    (hr.trans_le hrq) hr
  have hconn : (cyclicQuiverMatrix p q r).IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew, hmd]
    exact hr.trans_le hrq
  rw [isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four hskew hconn,
    markovConstant_eq_sorted_of_isCyclic hcyc, hmx, hmd, hmn]

/-- For sorted nonnegative weights `0 ≤ r ≤ q ≤ p` with `0 < q`, `acyclicQuiverMatrix p q r` is
mutation-bounded if and only if `p ≤ 2` and `acyclicMarkov p q r ≤ 4`. -/
theorem isMutationBounded_acyclicQuiverMatrix_iff {p q r : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) (hq : 0 < q) :
    (acyclicQuiverMatrix p q r).IsMutationBounded ↔ p ≤ 2 ∧ acyclicMarkov p q r ≤ 4 := by
  have hskew := skewSymm_acyclicQuiverMatrix p q r
  obtain ⟨hmx, hmd, hmn⟩ := sortedWeights_acyclicQuiverMatrix hr hrq hqp
  have hacyc := isAcyclicWeightedQuiver_acyclicQuiverMatrix (hr.trans (hrq.trans hqp)) hr q
  have hconn : (acyclicQuiverMatrix p q r).IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew, hmd]
    exact hq
  rw [isMutationBounded_iff_maxWeight_le_two_and_markovConstant_le_four hskew hconn,
    markovConstant_eq_sorted_of_isAcyclic hacyc, hmx, hmd, hmn]

end Papers.arxiv_2505_16955
