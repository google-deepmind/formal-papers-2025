module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.Properties
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding Concentration and Consistency Non-Vacuity Witness

Two-sided Hoeffding tail bounds for mutually independent `[0, 1]`-valued random variables and a
genuine graph-only permutation-equivariant degree-thresholding community recovery witness for
`IsConsistentCommunityEstimator` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_15471.hoeffding_unit_sum_upper`,
  `Papers.arxiv_2507_15471.hoeffding_unit_sum_lower`: finite-sum Hoeffding inequalities for
  mutually independent `[0, 1]`-valued random variables.
* `Papers.arxiv_2507_15471.exists_consistent_community_estimator`: non-vacuity witness for
  `IsConsistentCommunityEstimator` on a balanced assortative 2-community SBM using degree
  thresholding.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`): Definition `\label{cons.def}`
  (`main.tex:280-285`) and Assumption `\label{A1}` (`main.tex:344-346`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Hoeffding Concentration for Independent Unit-Interval Sums -/

/-- Upper-tail Hoeffding inequality for finite sums of mutually independent `[0, 1]`-valued random
variables. -/
theorem hoeffding_unit_sum_upper {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_mem : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {N : ℕ} (hsN : s.card ≤ N) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | (∑ i ∈ s, μ[Y i]) + ε ≤ ∑ i ∈ s, Y i ω} ≤
      Real.exp (-2 * ε ^ 2 / (N : ℝ)) := by
  by_cases hs0 : s = ∅
  · subst hs0
    simp only [Finset.sum_empty, zero_add]
    have hsub : {ω : Ω | ε ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hε.not_ge h
    rw [hsub, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hscard_pos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
    let Z : ι → Ω → ℝ := fun i ω ↦ Y i ω - μ[Y i]
    have hZ_indep : iIndepFun Z μ := by
      have hc := hY_indep.comp (fun i x ↦ x - μ[Y i]) (fun _ ↦ measurable_id.sub measurable_const)
      exact hc
    let c0 : NNReal := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    have hc0_eq : (c0 : ℝ) = 1 / 4 := by
      dsimp only [c0]
      simp
      norm_num
    have hZ_subG : ∀ i ∈ s, HasSubgaussianMGF (Z i) c0 μ := fun i _ ↦
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
        (hY_meas i).aemeasurable (Eventually.of_forall (hY_mem i))
    have hmeas := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hZ_indep hZ_subG hε.le
    have hset : {ω | (∑ i ∈ s, μ[Y i]) + ε ≤ ∑ i ∈ s, Y i ω} = {ω | ε ≤ ∑ i ∈ s, Z i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]
    refine hmeas.trans (Real.exp_le_exp.mpr ?_)
    have hsum_c : (2 : ℝ) * (((∑ _ ∈ s, c0 : NNReal) : ℝ)) = (s.card : ℝ) / 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, hc0_eq]
      ring
    rw [hsum_c]
    have hs_pos_r : (0 : ℝ) < s.card := Nat.cast_pos.mpr hscard_pos
    have hsN_r : (s.card : ℝ) ≤ N := Nat.cast_le.mpr hsN
    have hleft : -(ε ^ 2) / ((s.card : ℝ) / 2) = -(2 * ε ^ 2 / (s.card : ℝ)) := by ring
    have hright : -2 * ε ^ 2 / (N : ℝ) = -(2 * ε ^ 2 / (N : ℝ)) := by ring
    rw [hleft, hright, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hs_pos_r hsN_r

/-- Lower-tail Hoeffding inequality for finite sums of mutually independent `[0, 1]`-valued random
variables. -/
theorem hoeffding_unit_sum_lower {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_mem : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {N : ℕ} (hsN : s.card ≤ N) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∑ i ∈ s, Y i ω ≤ (∑ i ∈ s, μ[Y i]) - ε} ≤
      Real.exp (-2 * ε ^ 2 / (N : ℝ)) := by
  by_cases hs0 : s = ∅
  · subst hs0
    simp only [Finset.sum_empty, zero_sub]
    have hsub : {ω : Ω | (0 : ℝ) ≤ -ε} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (h : (0 : ℝ) ≤ -ε) ↦ by linarith
    rw [hsub, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hscard_pos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
    let Z : ι → Ω → ℝ := fun i ω ↦ -(Y i ω - μ[Y i])
    have hZ_indep : iIndepFun Z μ := by
      have hc := hY_indep.comp (fun i x ↦ -(x - μ[Y i]))
        (fun _ ↦ (measurable_id.sub measurable_const).neg)
      exact hc
    let c0 : NNReal := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    have hc0_eq : (c0 : ℝ) = 1 / 4 := by
      dsimp only [c0]
      simp
      norm_num
    have hZ_subG : ∀ i ∈ s, HasSubgaussianMGF (Z i) c0 μ := fun i _ ↦
      (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
        (hY_meas i).aemeasurable (Eventually.of_forall (hY_mem i))).neg
    have hmeas := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hZ_indep hZ_subG hε.le
    have hset : {ω | ∑ i ∈ s, Y i ω ≤ (∑ i ∈ s, μ[Y i]) - ε} = {ω | ε ≤ ∑ i ∈ s, Z i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Z, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]
    refine hmeas.trans (Real.exp_le_exp.mpr ?_)
    have hsum_c : (2 : ℝ) * (((∑ _ ∈ s, c0 : NNReal) : ℝ)) = (s.card : ℝ) / 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, hc0_eq]
      ring
    rw [hsum_c]
    have hs_pos_r : (0 : ℝ) < s.card := Nat.cast_pos.mpr hscard_pos
    have hsN_r : (s.card : ℝ) ≤ N := Nat.cast_le.mpr hsN
    have hleft : -(ε ^ 2) / ((s.card : ℝ) / 2) = -(2 * ε ^ 2 / (s.card : ℝ)) := by ring
    have hright : -2 * ε ^ 2 / (N : ℝ) = -(2 * ε ^ 2 / (N : ℝ)) := by ring
    rw [hleft, hright, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hs_pos_r hsN_r

/-! ### Non-Vacuity Witness for `IsConsistentCommunityEstimator` -/

/-- Non-vacuity witness for `IsConsistentCommunityEstimator` on a non-degenerate `2`-community
balanced assortative SBM using a genuine graph-only permutation-equivariant degree-thresholding
estimator. -/
theorem exists_consistent_community_estimator :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : IsBlockProbMatrix G)
      (g : ∀ n, Fin (n + 1) → Fin 2)
      (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin 2),
      IsAssortative G ∧ (∀ n, 1 ≤ n → IsBalancedPartition (1 / 2) 2 (g n)) ∧
        IsConsistentCommunityEstimator
          (fun n ↦ sbmMeasure (g n) G hG) (fun _ ↦ 2) g gHat := by
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun k k' ↦
      if k = 0 ∧ k' = 0 then (4 / 5 : ℝ) else if k = 1 ∧ k' = 1 then (3 / 5 : ℝ) else 1 / 5
  have hG : IsBlockProbMatrix G := (isBlockProbMatrix_iff _).mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [G],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [G]⟩
  let g : ∀ n, Fin (n + 1) → Fin 2 := fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  let gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin 2 := fun n A i ↦
    let _ := Classical.decRel A.Adj
    if (9 / 20 : ℝ) * ((n : ℝ) + 1) ≤
        ((Finset.univ.filter fun w : Fin (n + 1) ↦ A.Adj i w).card : ℝ) then 0 else 1
  have hcard0 : ∀ n, (Finset.univ.filter (fun i : Fin (n + 1) ↦ g n i = ⟨0, by decide⟩)).card =
      n / 2 + 1 := fun n ↦ by
    trans (Finset.range (n / 2 + 1)).card
    · refine Finset.card_bij (fun (i : Fin (n + 1)) _ ↦ i.1 / 2) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro q hq
        have hqn := Finset.mem_range.mp hq
        exact ⟨⟨2 * q, by omega⟩, by simp [g], by simp⟩
    · exact Finset.card_range (n / 2 + 1)
  have hcard1 : ∀ n, (Finset.univ.filter (fun i : Fin (n + 1) ↦ g n i = ⟨1, by decide⟩)).card =
      (n + 1) / 2 := fun n ↦ by
    trans (Finset.range ((n + 1) / 2)).card
    · refine Finset.card_bij (fun (i : Fin (n + 1)) _ ↦ i.1 / 2) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro q hq
        have hqn := Finset.mem_range.mp hq
        exact ⟨⟨2 * q + 1, by omega⟩, by simp [g], by simp; omega⟩
    · exact Finset.card_range ((n + 1) / 2)
  refine ⟨G, hG, g, gHat, ?_, ?_, ?_⟩
  · rw [isAssortative_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [G]
  · intro n hn
    refine (isBalancedPartition_iff (1 / 2) 2 (g n)).mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    fin_cases k
    · rw [hcard0 n]
      push_cast
      have hdiv1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      have hdiv2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      constructor <;> linarith
    · rw [hcard1 n]
      push_cast
      have h1 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
      have h2 : (n : ℝ) + 1 ≤ 4 * (((n + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ 4 * ((n + 1) / 2))
      constructor <;> linarith
  · rw [isConsistentCommunityEstimator_iff]
    let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) := fun n ↦ sbmMeasure (g n) G hG
    have hfail_bound : ∀ᶠ n : ℕ in atTop,
        (P n).real {A | gHat n A ≠ g n} ≤
          ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1) / 800) := by
      filter_upwards [eventually_ge_atTop 40] with n hn40
      have hvertex_bound : ∀ i : Fin (n + 1),
          (P n).real {A | gHat n A i ≠ g n i} ≤ Real.exp (-((n : ℝ) + 1) / 800) := by
        intro i
        let Y : {w : Fin (n + 1) // w ≠ i} → SimpleGraph (Fin (n + 1)) → ℝ := fun w A ↦
          ({G' : SimpleGraph (Fin (n + 1)) | s(i, w.1) ∈ G'.edgeSet}).indicator
            (fun _ ↦ (1 : ℝ)) A
        let emb : {w : Fin (n + 1) // w ≠ i} → {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag} :=
          fun w ↦ ⟨s(i, w.1), by simp [w.2.symm]⟩
        have hemb_inj : Function.Injective emb := by
          intro w₁ w₂ heq
          have hs : s(i, w₁.1) = s(i, w₂.1) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Subtype.ext h2
          · exact absurd h2 w₁.2
        have hY_indep : iIndepFun Y (P n) := by
          dsimp only [P]
          rw [sbmMeasure_def]
          exact (iIndepFun_edgeIndicator_inhomogeneousRandomMeasure
            (sbmEdgeProb (g n) G hG)).precomp hemb_inj
        have hY_meas : ∀ w, Measurable (Y w) := fun _ ↦ Measurable.of_discrete
        have hY_mem : ∀ w A, Y w A ∈ Set.Icc (0 : ℝ) 1 := fun w A ↦ by
          dsimp only [Y]
          by_cases hmem : s(i, w.1) ∈ A.edgeSet
          · rw [Set.indicator_of_mem (show A ∈ {G' | s(i, w.1) ∈ G'.edgeSet} from hmem)]
            norm_num
          · rw [Set.indicator_of_notMem (show A ∉ {G' | s(i, w.1) ∈ G'.edgeSet} from hmem)]
            norm_num
        have hY_int : ∀ w, (P n)[Y w] = G (g n i) (g n w.1) := fun w ↦ by
          dsimp only [Y, P]
          rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one,
            sbmMeasure_def,
            SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _ (by simp [w.2.symm]),
            sbmEdgeProb_mk]
        have hsum_deg : ∀ (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj],
            ∑ w : {w : Fin (n + 1) // w ≠ i}, Y w A =
              ((Finset.univ.filter fun w : Fin (n + 1) ↦ A.Adj i w).card : ℝ) := by
          intro A _
          have hfilt : Finset.univ.filter (fun w : Fin (n + 1) ↦ A.Adj i w) =
              (Finset.univ.erase i).filter (fun w ↦ A.Adj i w) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
              and_true]
            exact ⟨fun h ↦ ⟨(A.ne_of_adj h).symm, h⟩, fun h ↦ h.2⟩
          rw [hfilt, Finset.card_filter, Nat.cast_sum]
          have heq1 : ∑ w : {w : Fin (n + 1) // w ≠ i}, Y w A =
              ∑ w ∈ Finset.univ.erase i, if A.Adj i w then (1 : ℝ) else 0 := by
            trans ∑ w : {w : Fin (n + 1) // w ∈ Finset.univ.erase i},
              if A.Adj i w.1 then (1 : ℝ) else 0
            · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun w ↦ ?_
              by_cases hA : A.Adj i w.1 <;> simp [Y, SimpleGraph.mem_edgeSet, hA]
            · rw [Finset.sum_coe_sort (Finset.univ.erase i)
                (fun w ↦ if A.Adj i w then (1 : ℝ) else 0)]
          exact heq1.trans (Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp)
        have hfin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := fun x ↦ by
          fin_cases x <;> simp
        have hμ_sum : ∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w] =
            ((n / 2 + 1 : ℕ) : ℝ) * G (g n i) ⟨0, by decide⟩ +
              (((n + 1) / 2 : ℕ) : ℝ) * G (g n i) ⟨1, by decide⟩ - G (g n i) (g n i) := by
          have heq1 : ∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w] =
              ∑ w ∈ Finset.univ.erase i, G (g n i) (g n w) := by
            trans ∑ w : {w : Fin (n + 1) // w ∈ Finset.univ.erase i}, G (g n i) (g n w.1)
            · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun w ↦ ?_
              exact hY_int w
            · rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun w ↦ G (g n i) (g n w))]
          rw [heq1, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
          have htot : ∑ w : Fin (n + 1), G (g n i) (g n w) =
              ((n / 2 + 1 : ℕ) : ℝ) * G (g n i) ⟨0, by decide⟩ +
                (((n + 1) / 2 : ℕ) : ℝ) * G (g n i) ⟨1, by decide⟩ := by
            have hpt : ∀ w : Fin (n + 1), G (g n i) (g n w) =
                (if g n w = ⟨0, by decide⟩ then G (g n i) ⟨0, by decide⟩ else 0) +
                  (if g n w = ⟨1, by decide⟩ then G (g n i) ⟨1, by decide⟩ else 0) := by
              intro w
              rcases hfin2 (g n w) with hgw0 | hgw1
              · have hne1 : g n w ≠ ⟨1, by decide⟩ := by rw [hgw0]; decide
                rw [ite_eq_left hgw0, ite_eq_right hne1, add_zero, hgw0]
              · have hne0 : g n w ≠ ⟨0, by decide⟩ := by rw [hgw1]; decide
                rw [ite_eq_right hne0, ite_eq_left hgw1, zero_add, hgw1]
            have hsum0 : (∑ w : Fin (n + 1),
                if g n w = ⟨0, by decide⟩ then G (g n i) ⟨0, by decide⟩ else 0) =
                ((n / 2 + 1 : ℕ) : ℝ) * G (g n i) ⟨0, by decide⟩ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard0 n]
            have hsum1 : (∑ w : Fin (n + 1),
                if g n w = ⟨1, by decide⟩ then G (g n i) ⟨1, by decide⟩ else 0) =
                (((n + 1) / 2 : ℕ) : ℝ) * G (g n i) ⟨1, by decide⟩ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard1 n]
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, hsum0, hsum1]
          rw [htot]
        have hε_pos : (0 : ℝ) < (1 / 40 : ℝ) * ((n : ℝ) + 1) := by positivity
        have hscard : (Finset.univ : Finset {w : Fin (n + 1) // w ≠ i}).card ≤ n + 1 := by
          rw [Finset.card_univ]
          exact (Fintype.card_subtype_le _).trans (by simp)
        have hexp_eq :
            Real.exp (-2 * ((1 / 40 : ℝ) * ((n : ℝ) + 1)) ^ 2 / ((n + 1 : ℕ) : ℝ)) =
              Real.exp (-((n : ℝ) + 1) / 800) := by
          congr 1
          push_cast
          have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hnp]
          ring
        have hdiv_n : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 ∧
            2 * ((n / 2 : ℕ) : ℝ) ≤ n ∧
            (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) ∧
            2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
          · exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
          · exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
          · exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
        have hn_r : (40 : ℝ) ≤ n := by exact_mod_cast hn40
        rcases hfin2 (g n i) with hgi | hgi1
        · have hG00 : G ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 / 5 := by simp [G]
          have hG01 : G ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 / 5 := by simp [G]
          have hμ_ge : (9 / 20 : ℝ) * ((n : ℝ) + 1) + (1 / 40 : ℝ) * ((n : ℝ) + 1) ≤
              ∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w] := by
            rw [hμ_sum, hgi, hG00, hG01]
            push_cast
            linarith
          have hsub : {A : SimpleGraph (Fin (n + 1)) | gHat n A i ≠ g n i} ⊆
              {A | ∑ w : {w : Fin (n + 1) // w ≠ i}, Y w A ≤
                (∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w]) -
                  (1 / 40 : ℝ) * ((n : ℝ) + 1)} := by
            intro A hA
            dsimp only [Set.mem_ofPred_eq, gHat] at hA ⊢
            let _ := Classical.decRel A.Adj
            have hlt : ¬ (9 / 20 : ℝ) * ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun w : Fin (n + 1) ↦ A.Adj i w).card : ℝ) := by
              intro hge
              rw [ite_eq_left hge, hgi] at hA
              exact hA rfl
            have hdeg_lt := not_le.mp hlt
            rw [← hsum_deg A] at hdeg_lt
            linarith
          have htail := hoeffding_unit_sum_lower hY_indep hY_meas hY_mem Finset.univ hscard hε_pos
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans_eq hexp_eq)
        · have hG10 : G ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 / 5 := by simp [G]
          have hG11 : G ⟨1, by decide⟩ ⟨1, by decide⟩ = 3 / 5 := by simp [G]
          have hμ_le : ∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w] +
              (1 / 40 : ℝ) * ((n : ℝ) + 1) ≤ (9 / 20 : ℝ) * ((n : ℝ) + 1) := by
            rw [hμ_sum, hgi1, hG10, hG11]
            push_cast
            linarith
          have hsub : {A : SimpleGraph (Fin (n + 1)) | gHat n A i ≠ g n i} ⊆
              {A | (∑ w : {w : Fin (n + 1) // w ≠ i}, (P n)[Y w]) +
                  (1 / 40 : ℝ) * ((n : ℝ) + 1) ≤
                ∑ w : {w : Fin (n + 1) // w ≠ i}, Y w A} := by
            intro A hA
            dsimp only [Set.mem_ofPred_eq, gHat] at hA ⊢
            let _ := Classical.decRel A.Adj
            have hge : (9 / 20 : ℝ) * ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun w : Fin (n + 1) ↦ A.Adj i w).card : ℝ) := by
              by_contra hlt
              rw [ite_eq_right hlt, hgi1] at hA
              exact hA rfl
            rw [← hsum_deg A] at hge
            linarith
          have htail := hoeffding_unit_sum_upper hY_indep hY_meas hY_mem Finset.univ hscard hε_pos
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans_eq hexp_eq)
      have hunion : {A : SimpleGraph (Fin (n + 1)) | gHat n A ≠ g n} ⊆
          ⋃ i : Fin (n + 1), {A | gHat n A i ≠ g n i} := by
        intro A hA
        rw [Set.mem_iUnion]
        by_contra hnone
        push Not at hnone
        simp only [Set.mem_ofPred_eq, not_not] at hnone
        exact hA (funext hnone)
      have hbi : (⋃ i : Fin (n + 1), {A | gHat n A i ≠ g n i}) =
          ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), {A | gHat n A i ≠ g n i} := by
        simp
      have hle_sum : (P n).real {A | gHat n A ≠ g n} ≤
          ∑ i : Fin (n + 1), (P n).real {A | gHat n A i ≠ g n i} := by
        refine (measureReal_mono (hunion.trans_eq hbi) (measure_ne_top _ _)).trans ?_
        rw [measureReal_def]
        have hm := measure_biUnion_finset_le (μ := P n) (Finset.univ : Finset (Fin (n + 1)))
          (fun i ↦ {A | gHat n A i ≠ g n i})
        have hne_top :
            ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), P n {A | gHat n A i ≠ g n i} ≠ ∞ :=
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
        refine (ENNReal.toReal_mono hne_top hm).trans_eq ?_
        exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
      refine hle_sum.trans ?_
      calc ∑ i : Fin (n + 1), (P n).real {A | gHat n A i ≠ g n i}
          ≤ ∑ _ : Fin (n + 1), Real.exp (-((n : ℝ) + 1) / 800) :=
            Finset.sum_le_sum fun i _ ↦ hvertex_bound i
        _ = ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1) / 800) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hexp_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1) / 800))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 800) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
      have h0' : Tendsto (fun n : ℕ ↦ 800 * ((((n : ℝ) + 1) / 800) ^ 1 *
          Real.exp (-(((n : ℝ) + 1) / 800)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (800 : ℝ))).mul h0
      refine h0'.congr fun n ↦ ?_
      simp only [pow_one]
      ring_nf
    have hfail_zero : Tendsto (fun n ↦ (P n).real {A | gHat n A ≠ g n}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hfail_bound
    have hcompl : (fun n ↦ (P n).real {A | gHat n A = g n}) =
        fun n ↦ 1 - (P n).real {A | gHat n A ≠ g n} := by
      ext n
      have hc : {A : SimpleGraph (Fin (n + 1)) | gHat n A ≠ g n} =
          {A : SimpleGraph (Fin (n + 1)) | gHat n A = g n}ᶜ := rfl
      rw [hc, measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
    rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail_zero

end Papers.arxiv_2507_15471
