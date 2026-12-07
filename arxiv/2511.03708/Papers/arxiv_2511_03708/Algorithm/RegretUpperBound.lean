module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Algorithm.RoBINElimEvents
public import Papers.arxiv_2511_03708.LowerBound.PrefixTV

/-!
# Tree Regret Decomposition, General `RoBIN` Upper Bound, and Policy Refinement

Formalizes the hierarchical tree regret decomposition (`binLiveRegret`, `binBornRegret`), the
clean-event surviving-arm gap bound for `roBINPolicy`, the general `RoBIN` regret upper bound
`lem_basedb_regret` (`lem_basedb_regret_raw`, `lem_basedb_regret_finite`,
`lem_basedb_regret_top`), the canonical sample-count floor `roBINMinCount`, and the fixed-grid
batch-refinement embedding `refinePolicy` (`Appendix E` and `Section 4` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.binLiveRegret`, `Papers.arxiv_2511_03708.binBornRegret`,
  `Papers.arxiv_2511_03708.binBornRegret_eq_live_add_sum_children`,
  `Papers.arxiv_2511_03708.binBornRegret_last_eq_live`,
  `Papers.arxiv_2511_03708.sum_binBornRegret_one_eq`,
  `Papers.arxiv_2511_03708.sum_binLiveRegret_eq`
- `Papers.arxiv_2511_03708.roBINBufferConst`,
  `Papers.arxiv_2511_03708.roBIN_clean_gap_le_of_postArms_pair`,
  `Papers.arxiv_2511_03708.roBINMinCount`
- `Papers.arxiv_2511_03708.lem_basedb_regret_raw`,
  `Papers.arxiv_2511_03708.measureReal_marginSet_le_of_nonneg`,
  `Papers.arxiv_2511_03708.lem_basedb_regret_finite`,
  `Papers.arxiv_2511_03708.lem_basedb_regret_top`
- `Papers.arxiv_2511_03708.exists_validBatchGrid_refinement`,
  `Papers.arxiv_2511_03708.refinePolicy`,
  `Papers.arxiv_2511_03708.expectedRegret_refinePolicy`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 4, Section 6.2, and
  Appendix E: tree regret decomposition and general
  fixed-grid regret upper bound.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Tree regret decomposition (`Appendix E`) -/

section TreeRegretDecomposition

/-- Live regret `r_T^{live}(C)` incurred on bin `(i, u)` while active during batch `i`. -/
noncomputable def binLiveRegret {d : ℕ} (P : ContextualBandit d) (T : ℕ) (g tGrid : ℕ → ℕ)
    (i : ℕ) (u : BinCoord d g i) (ω : SampleSpace d T) (obs : ObsVec d T) : ℝ :=
  ∑ t : Fin T,
    @ite ℝ (tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i ∧ (ω t).1 ∈ binCell d g i u)
      (Classical.propDecidable _)
      (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) 0

/-- Definitional formula for `binLiveRegret`. -/
theorem binLiveRegret_def {d : ℕ} (P : ContextualBandit d) (T : ℕ) (g tGrid : ℕ → ℕ)
    (i : ℕ) (u : BinCoord d g i) (ω : SampleSpace d T) (obs : ObsVec d T) :
    binLiveRegret P T g tGrid i u ω obs =
      ∑ t : Fin T,
        @ite ℝ (tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i ∧ (ω t).1 ∈ binCell d g i u)
          (Classical.propDecidable _)
          (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) 0 := by rfl

/-- Born regret `r_T^{born}(C)` incurred on bin `(i, u)` from batch `i` onward. -/
noncomputable def binBornRegret {d : ℕ} (P : ContextualBandit d) (T : ℕ) (g tGrid : ℕ → ℕ)
    (i : ℕ) (u : BinCoord d g i) (ω : SampleSpace d T) (obs : ObsVec d T) : ℝ :=
  ∑ t : Fin T,
    @ite ℝ (tGrid (i - 1) ≤ t.val ∧ (ω t).1 ∈ binCell d g i u) (Classical.propDecidable _)
      (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) 0

/-- Definitional formula for `binBornRegret`. -/
theorem binBornRegret_def {d : ℕ} (P : ContextualBandit d) (T : ℕ) (g tGrid : ℕ → ℕ)
    (i : ℕ) (u : BinCoord d g i) (ω : SampleSpace d T) (obs : ObsVec d T) :
    binBornRegret P T g tGrid i u ω obs =
      ∑ t : Fin T,
        @ite ℝ (tGrid (i - 1) ≤ t.val ∧ (ω t).1 ∈ binCell d g i u) (Classical.propDecidable _)
          (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) 0 := by rfl

/-- Recursive tree identity `r_T^{born}(C) = r_T^{live}(C) + ∑_{C' ∈ child(C)} r_T^{born}(C')`
for `1 ≤ i < M`. -/
theorem binBornRegret_eq_live_add_sum_children {d M T : ℕ} (P : ContextualBandit d)
    {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (hv : IsValidBatchGrid M T tGrid)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i < M) (u : BinCoord d g i)
    (ω : SampleSpace d T) (obs : ObsVec d T) :
    binBornRegret P T g tGrid i u ω obs =
      binLiveRegret P T g tGrid i u ω obs +
        ∑ v ∈ Finset.univ.filter (fun v : BinCoord d g (i + 1) ↦ parentCoord d g i v = u),
          binBornRegret P T g tGrid (i + 1) v ω obs := by
  classical
  have hlt : tGrid (i - 1) < tGrid i := by
    have h := ((isValidBatchGrid_def M T tGrid).mp hv).2.2 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at h
  rw [binBornRegret_def, binLiveRegret_def]
  simp_rw [binBornRegret_def, Nat.add_sub_cancel]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set r : ℝ := optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1
  by_cases hxu : (ω t).1 ∈ binCell d g i u
  · have hmem_u : ∃ v₀ : BinCoord d g (i + 1),
        parentCoord d g i v₀ = u ∧ (ω t).1 ∈ binCell d g (i + 1) v₀ := by
      have hbi := biUnion_binCell_parentCoord_eq hg d i u
      rw [← hbi] at hxu
      simpa [Set.mem_iUnion₂] using hxu
    rcases hmem_u with ⟨v₀, hv₀_par, hv₀_mem⟩
    conv_rhs =>
      arg 2
      rw [Finset.sum_eq_single v₀
        (fun v _ hne ↦ by
          have hnot : (ω t).1 ∉ binCell d g (i + 1) v :=
            Set.disjoint_left.mp (pairwise_disjoint_binCell d g (i + 1) hne.symm) hv₀_mem
          simp [hnot])
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_par⟩) hnot)]
    by_cases ht1 : tGrid (i - 1) ≤ t.val <;> by_cases ht2 : t.val < tGrid i
    · have hnot : ¬ tGrid i ≤ t.val := by omega
      simp [hxu, hv₀_mem, ht1, ht2, hnot]
    · have hle : tGrid i ≤ t.val := by omega
      simp [hxu, hv₀_mem, ht1, ht2, hle]
    · have hnot : ¬ tGrid i ≤ t.val := by omega
      simp [hxu, hv₀_mem, ht1, ht2, hnot]
    · have hnot : ¬ tGrid i ≤ t.val := by omega
      simp [hxu, hv₀_mem, ht1, ht2, hnot]
  · rw [Finset.sum_eq_zero, add_zero]
    · simp [hxu]
    · intro v hv
      have hpar := (Finset.mem_filter.mp hv).2
      have hsub := hpar ▸ binCell_subset_parent d g i v
      simp [show (ω t).1 ∉ binCell d g (i + 1) v from fun h ↦ hxu (hsub h)]

/-- At the final depth `M`, born regret equals live regret (`tGrid M = T`). -/
theorem binBornRegret_last_eq_live {d M T : ℕ} (P : ContextualBandit d) (g : ℕ → ℕ)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (u : BinCoord d g M)
    (ω : SampleSpace d T) (obs : ObsVec d T) :
    binBornRegret P T g tGrid M u ω obs = binLiveRegret P T g tGrid M u ω obs := by
  rw [binBornRegret_def, binLiveRegret_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have htM : t.val < tGrid M := ((isValidBatchGrid_def M T tGrid).mp hv).2.1 ▸ t.isLt
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨h1.1, htM, h1.2⟩ h2
  · exact absurd ⟨h3.1, h3.2.2⟩ h1
  · rfl

/-- At depth `1`, summing `binBornRegret` over all bins recovers cumulative trajectory regret when
all covariates lie in `unitCube d`. -/
theorem sum_binBornRegret_one_eq {d M T : ℕ} (P : ContextualBandit d) {g tGrid : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) (hv : IsValidBatchGrid M T tGrid)
    {ω : SampleSpace d T} (hω : ∀ t : Fin T, (ω t).1 ∈ unitCube d) (obs : ObsVec d T) :
    ∑ u : BinCoord d g 1, binBornRegret P T g tGrid 1 u ω obs =
      ∑ t : Fin T, (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) := by
  classical
  have ht0 : tGrid 0 = 0 := ((isValidBatchGrid_def M T tGrid).mp hv).1
  simp_rw [binBornRegret_def P, Nat.sub_self, ht0, Nat.zero_le, true_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let u₀ := locateBin d g hg 1 (ω t).1
  have hu₀ : (ω t).1 ∈ binCell d g 1 u₀ := mem_binCell_locateBin hg 1 (hω t)
  rw [Finset.sum_eq_single u₀]
  · simp [hu₀]
  · intro u _ hne
    have hnot : (ω t).1 ∉ binCell d g 1 u :=
      Set.disjoint_left.mp (pairwise_disjoint_binCell d g 1 hne.symm) hu₀
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ u₀) hnot

private theorem sum_binLiveRegret_eq_sum_batchFinset {d : ℕ} {T : ℕ} (P : ContextualBandit d)
    {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) {ω : SampleSpace d T}
    (hω : ∀ t : Fin T, (ω t).1 ∈ unitCube d) (obs : ObsVec d T) (i : ℕ) :
    ∑ u : BinCoord d g i, binLiveRegret P T g tGrid i u ω obs =
      ∑ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T,
        (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) := by
  classical
  simp_rw [binLiveRegret_def]
  rw [Finset.sum_comm, batchFinset_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i
  · let u₀ := locateBin d g hg i (ω t).1
    have hu₀ : (ω t).1 ∈ binCell d g i u₀ := mem_binCell_locateBin hg i (hω t)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, Finset.sum_eq_single u₀]
    · simp [ht.1, ht.2, hu₀]
    · intro u _ hne
      have hnot : (ω t).1 ∉ binCell d g i u :=
        Set.disjoint_left.mp (pairwise_disjoint_binCell d g i hne.symm) hu₀
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h
    · exact absurd ⟨h.1, h.2.1⟩ ht
    · rfl

/-- Complete telescoping tree regret decomposition over batches `1 ≤ i ≤ M`. -/
theorem sum_binLiveRegret_eq {d M T : ℕ} (hM : 1 ≤ M) (P : ContextualBandit d)
    {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (hv : IsValidBatchGrid M T tGrid)
    {ω : SampleSpace d T} (hω : ∀ t : Fin T, (ω t).1 ∈ unitCube d) (obs : ObsVec d T) :
    ∑ t : Fin T, (optReward P (ω t).1 - meanReward P (obs t).2.1 (ω t).1) =
      ∑ i ∈ Finset.Icc 1 M, ∑ u : BinCoord d g i,
        binLiveRegret P T g tGrid i u ω obs := by
  have hiter : ∀ n, 1 ≤ n → n ≤ M →
      ∑ u : BinCoord d g 1, binBornRegret P T g tGrid 1 u ω obs =
        (∑ i ∈ Finset.Icc 1 (n - 1), ∑ u : BinCoord d g i,
          binLiveRegret P T g tGrid i u ω obs) +
        ∑ v : BinCoord d g n, binBornRegret P T g tGrid n v ω obs := by
    intro n hn1 hnM
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp
      · have ih' := ih hm1 (by omega)
        have hstep : ∑ u : BinCoord d g m, binBornRegret P T g tGrid m u ω obs =
            (∑ u : BinCoord d g m, binLiveRegret P T g tGrid m u ω obs) +
            ∑ v : BinCoord d g (m + 1), binBornRegret P T g tGrid (m + 1) v ω obs := by
          have hfib : (∑ u : BinCoord d g m,
              ∑ v ∈ Finset.univ.filter
                (fun v : BinCoord d g (m + 1) ↦ parentCoord d g m v = u),
                binBornRegret P T g tGrid (m + 1) v ω obs) =
              ∑ v : BinCoord d g (m + 1), binBornRegret P T g tGrid (m + 1) v ω obs := by
            simpa using (Finset.sum_fiberwise (Finset.univ : Finset (BinCoord d g (m + 1)))
              (parentCoord d g m) fun v ↦ binBornRegret P T g tGrid (m + 1) v ω obs)
          rw [← hfib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦
            binBornRegret_eq_live_add_sum_children P hg hv hm1 (by omega) u ω obs
        have hins : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hins, Finset.sum_insert (by simp; omega)]
        linarith
  rw [← sum_binBornRegret_one_eq P hg hv hω obs, hiter M hM le_rfl]
  have hins : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp; omega)]
  have hlast : ∑ v : BinCoord d g M, binBornRegret P T g tGrid M v ω obs =
      ∑ v : BinCoord d g M, binLiveRegret P T g tGrid M v ω obs :=
    Finset.sum_congr rfl fun v _ ↦ binBornRegret_last_eq_live P g hv v ω obs
  linarith

end TreeRegretDecomposition

/-! ### Clean-event surviving-arm gap bound and `roBINMinCount` -/

section RoBINGapAndMinCount

/-- Oscillation-plus-concentration buffer constant `18 L d^{β/2} + 8` for `RoBIN`. -/
noncomputable def roBINBufferConst (β L : ℝ) (d : ℕ) : ℝ :=
  18 * L * (d : ℝ) ^ (β / 2) + 8

/-- Definitional formula for `roBINBufferConst`. -/
theorem roBINBufferConst_def (β L : ℝ) (d : ℕ) :
    roBINBufferConst β L d = 18 * L * (d : ℝ) ^ (β / 2) + 8 := by rfl

/-- Positivity of `roBINBufferConst` whenever `0 ≤ L`. -/
theorem roBINBufferConst_pos {β L : ℝ} (hL : 0 ≤ L) (d : ℕ) :
    0 < roBINBufferConst β L d := by
  rw [roBINBufferConst_def]
  have : 0 ≤ (d : ℝ) ^ (β / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hL) this]

/-- On `roBINCleanEvent`, if both arms survive batch `b ∈ [1, M - 1]` on a positive-mass bin
`(b, u)`, then `|f^{(1)}(x) - f^{(-1)}(x)| ≤ roBINBufferConst β L d * w_b^β` for all `x ∈ C`. -/
theorem roBIN_clean_gap_le_of_postArms_pair {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞}
    {d M T : ℕ} (hT : 1 ≤ T) {P : ContextualBandit d}
    (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ α)
    {g tGrid minCount : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid)
    (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    {seed : PolicySeed T} {ω : SampleSpace d T}
    (hclean : roBINCleanEvent β L P M g tGrid minCount
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2)
    {b : ℕ} (hb : b ∈ Finset.Icc 1 (M - 1)) {u : BinCoord d g b}
    (hpos : 0 < P.covariateLaw.real (binCell d g b u))
    (hrate : Real.log (4 * (T : ℝ) ^ 3) / ((minCount b / 2 : ℕ) : ℝ) ≤
      (binWidth g b) ^ (2 * β))
    (hlen : 2 * max (minCount b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
        ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ)) ≤
      ((tGrid b - tGrid (b - 1) : ℕ) : ℝ))
    (hpost : roBINPostArms β L d T g tGrid minCount b u
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 = {true, false}) :
    ∀ x ∈ binCell d g b u,
      |meanReward P true x - meanReward P false x| ≤
        roBINBufferConst β L d * (binWidth g b) ^ β := by
  rcases mem_envClass_iff.mp hP with ⟨hbdd, hsm, _⟩
  rcases (isHolderSmooth_def (meanReward P) β L).mp hsm with ⟨hβ0, _, hL0, _⟩
  let obs := (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2
  have hclean' := (roBINCleanEvent_def β L P M g tGrid minCount obs).mp hclean
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hpair : ∀ s : Finset Bool, ¬ s.card ≤ 1 → s = {true, false} := by decide
  have hw_nn : 0 ≤ binWidth g b := binWidth_nonneg g b
  have hwb_nn : 0 ≤ (binWidth g b) ^ β := Real.rpow_nonneg hw_nn β
  have hrad_le : √(Real.log (4 * (T : ℝ) ^ 3) / ((minCount b / 2 : ℕ) : ℝ)) ≤
      (binWidth g b) ^ β := by
    refine (Real.sqrt_le_sqrt hrate).trans_eq ?_
    rw [mul_comm 2 β, Real.rpow_mul hw_nn, Real.rpow_two, Real.sqrt_sq hwb_nn]
  have hpre_not1 : ¬ (roBINPreArms β L d T g tGrid minCount b u obs).card ≤ 1 := by
    intro hle
    have heq : roBINPostArms β L d T g tGrid minCount b u obs =
        roBINPreArms β L d T g tGrid minCount b u obs := by
      rw [roBINPostArms_eq β L d T g tGrid minCount hb1 u obs]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
    have hcard : (roBINPostArms β L d T g tGrid minCount b u obs).card ≤ 1 := heq ▸ hle
    rw [hpost] at hcard
    simp at hcard
  have hpre_pair := hpair _ hpre_not1
  have hLd_nn : 0 ≤ L * (d : ℝ) ^ (β / 2) :=
    mul_nonneg hL0.le (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  rw [roBINPostArms_eq β L d T g tGrid minCount hb1 u obs] at hpost
  dsimp only at hpost
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpre_not1] at hpost
  by_cases hm : minCount b ≤ binVisitCount (binCell d g b u) (tGrid (b - 1)) (tGrid b) obs
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hpost
    have ⟨_, _, hcond⟩ :=
      (roBIN_clean_elim hβ0.le hL0.le hT P hg hv hmin hclean hb u).2 hpre_pair hm hpost
    intro x hx
    have ht := abs_binCondMean_sub_meanReward_le P hsm hpos true hx
    have hf := abs_binCondMean_sub_meanReward_le P hsm hpos false hx
    have htri : |meanReward P true x - meanReward P false x| ≤
        |binCondMean P (binCell d g b u) true - meanReward P true x| +
        |binCondMean P (binCell d g b u) true - binCondMean P (binCell d g b u) false| +
        |binCondMean P (binCell d g b u) false - meanReward P false x| := by
      have h1 := abs_sub_le (meanReward P true x) (binCondMean P (binCell d g b u) true)
        (meanReward P false x)
      have h2 := abs_sub_le (binCondMean P (binCell d g b u) true)
        (binCondMean P (binCell d g b u) false) (meanReward P false x)
      rw [abs_sub_comm (meanReward P true x) (binCondMean P (binCell d g b u) true)] at h1
      linarith
    rw [roBINBufferConst_def]
    have h14 : 14 * L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β + 8 * (binWidth g b) ^ β ≤
        (18 * L * (d : ℝ) ^ (β / 2) + 8) * (binWidth g b) ^ β := by
      have hmul : 14 * (L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β) ≤
          18 * (L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β) := by
        gcongr; norm_num
      linarith
    linarith [htri, ht, hf, hcond, hrad_le, h14]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm] at hpost
    set uStar := bestNeighbor u fun u' ↦
      binVisitCount (binCell d g b u') (tGrid (b - 1)) (tGrid b) obs
    have hmStar : minCount b ≤
        binVisitCount (binCell d g b uStar) (tGrid (b - 1)) (tGrid b) obs :=
      minCount_le_binVisitCount_bestNeighbor_of_roBINCleanVisitEvent hbdd hg hclean'.1
        hb hpos hlen
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmStar h] at hpost
    have hpreStar_not1 : ¬ (roBINPreArms β L d T g tGrid minCount b uStar obs).card ≤ 1 := by
      intro hle
      have heq : roBINOwnPost β L d T g tGrid minCount b uStar obs =
          roBINPreArms β L d T g tGrid minCount b uStar obs := by
        rw [roBINOwnPost_eq β L d T g tGrid minCount hb1 uStar obs]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
      have hcard : (roBINOwnPost β L d T g tGrid minCount b uStar obs).card ≤ 1 := heq ▸ hle
      rw [hpost] at hcard
      simp at hcard
    have ⟨hposStar, _, hcond⟩ := (roBIN_clean_elim hβ0.le hL0.le hT P hg hv hmin hclean hb
      uStar).2 (hpair _ hpreStar_not1) hmStar hpost
    have hnb : AreNeighborBins uStar u := areNeighborBins_symm (bestNeighbor_spec u _).1
    intro x hx
    have ht := abs_binCondMean_sub_meanReward_le_of_areNeighborBins P hnb hsm hposStar true hx
    have hf := abs_binCondMean_sub_meanReward_le_of_areNeighborBins P hnb hsm hposStar false hx
    have htri : |meanReward P true x - meanReward P false x| ≤
        |binCondMean P (binCell d g b uStar) true - meanReward P true x| +
        |binCondMean P (binCell d g b uStar) true - binCondMean P (binCell d g b uStar) false| +
        |binCondMean P (binCell d g b uStar) false - meanReward P false x| := by
      have h1 := abs_sub_le (meanReward P true x) (binCondMean P (binCell d g b uStar) true)
        (meanReward P false x)
      have h2 := abs_sub_le (binCondMean P (binCell d g b uStar) true)
        (binCondMean P (binCell d g b uStar) false) (meanReward P false x)
      rw [abs_sub_comm (meanReward P true x) (binCondMean P (binCell d g b uStar) true)] at h1
      linarith
    rw [roBINBufferConst_def]
    have h16 : 16 * L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β + 8 * (binWidth g b) ^ β ≤
        (18 * L * (d : ℝ) ^ (β / 2) + 8) * (binWidth g b) ^ β := by
      have hmul : 16 * (L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β) ≤
          18 * (L * (d : ℝ) ^ (β / 2) * (binWidth g b) ^ β) := by
        gcongr; norm_num
      linarith
    linarith [htri, ht, hf, hcond, hrad_le, h16]

/-- Canonical per-batch sample-count floor `minCount b` ensuring `RoBIN` concentration. -/
noncomputable def roBINMinCount (β : ℝ) (T : ℕ) (g : ℕ → ℕ) (b : ℕ) : ℕ :=
  max 2 (2 * Nat.ceil (Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))))

/-- Definitional formula for `roBINMinCount`. -/
theorem roBINMinCount_def (β : ℝ) (T : ℕ) (g : ℕ → ℕ) (b : ℕ) :
    roBINMinCount β T g b =
      max 2 (2 * Nat.ceil (Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β)))) := by
  rfl

/-- `roBINMinCount` is always at least `2`. -/
theorem two_le_roBINMinCount (β : ℝ) (T : ℕ) (g : ℕ → ℕ) (b : ℕ) :
    2 ≤ roBINMinCount β T g b :=
  le_max_left _ _

private theorem one_le_log_four_mul_cube {T : ℕ} (hT : 1 ≤ T) :
    1 ≤ Real.log (4 * (T : ℝ) ^ 3) := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h1
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have he1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT3 : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ hT1
  simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 4 * (T : ℝ) ^ 3)

/-- `roBINMinCount` satisfies the confidence-radius rate condition `hrate` for every `1 ≤ T` and
every `b`. -/
theorem roBINMinCount_rate_le {β : ℝ} {T : ℕ} (hT : 1 ≤ T) {g : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) (b : ℕ) :
    Real.log (4 * (T : ℝ) ^ 3) / ((roBINMinCount β T g b / 2 : ℕ) : ℝ) ≤
      (binWidth g b) ^ (2 * β) := by
  have hw_pos : 0 < binWidth g b := binWidth_pos hg b
  have hlog : 1 ≤ Real.log (4 * (T : ℝ) ^ 3) := one_le_log_four_mul_cube hT
  have hpow_pos : 0 < (binWidth g b) ^ (-(2 * β)) := Real.rpow_pos_of_pos hw_pos _
  set x : ℝ := Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))
  have hx_pos : 0 < x := mul_pos (by linarith) hpow_pos
  have hdiv_ge : Nat.ceil x ≤ roBINMinCount β T g b / 2 := by
    rw [roBINMinCount_def]
    exact Nat.le_div_iff_mul_le zero_lt_two |>.mpr
      ((by omega : Nat.ceil x * 2 = 2 * Nat.ceil x) ▸ le_max_right 2 (2 * Nat.ceil x))
  have hx_le : x ≤ ((roBINMinCount β T g b / 2 : ℕ) : ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast hdiv_ge)
  calc Real.log (4 * (T : ℝ) ^ 3) / ((roBINMinCount β T g b / 2 : ℕ) : ℝ)
      ≤ Real.log (4 * (T : ℝ) ^ 3) / x :=
        div_le_div_of_nonneg_left (by linarith) hx_pos hx_le
    _ = ((binWidth g b) ^ (-(2 * β)))⁻¹ := by
        dsimp [x]; rw [div_mul_cancel_left₀ (by linarith)]
    _ = (binWidth g b) ^ (2 * β) := by
        rw [Real.rpow_neg hw_pos.le, inv_inv]

/-- `roBINMinCount` satisfies the batch-length ceiling bound for `1 ≤ T` and `0 < β`. -/
theorem max_roBINMinCount_le {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) {g : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) (b : ℕ) :
    max (roBINMinCount β T g b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) ≤
      12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β)) := by
  have hw := binWidth_mem_Ioc hg b
  have hlog : 1 ≤ Real.log (4 * (T : ℝ) ^ 3) := one_le_log_four_mul_cube hT
  have hpow_ge1 : 1 ≤ (binWidth g b) ^ (-(2 * β)) := by
    rw [Real.rpow_neg hw.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hw.1 _)]
    exact Real.rpow_le_one hw.1.le hw.2 (by positivity)
  set x : ℝ := Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))
  have hx1 : 1 ≤ x := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β)) :=
          mul_le_mul hlog hpow_ge1 zero_le_one (by linarith)
  refine max_le ?_ ?_
  · rw [roBINMinCount_def]
    have hceil : (Nat.ceil x : ℝ) ≤ 2 * x := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
    have hnat : ((max 2 (2 * Nat.ceil x) : ℕ) : ℝ) =
        max (2 : ℝ) (2 * (Nat.ceil x : ℝ)) := by push_cast; rfl
    rw [hnat]
    exact max_le (by linarith) (by linarith)
  · calc 12 * Real.log (4 * (T : ℝ) ^ 3)
        = 12 * Real.log (4 * (T : ℝ) ^ 3) * 1 := (mul_one _).symm
      _ ≤ 12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_left hpow_ge1 (by linarith)

end RoBINGapAndMinCount

/-! ### General `RoBIN` regret upper bound -/

section RoBINRegretUpperBound

private def marginSet {d : ℕ} (P : ContextualBandit d) (δ : ℝ) : Set (Fin d → ℝ) :=
  {x | 0 < |meanReward P true x - meanReward P false x| ∧
    |meanReward P true x - meanReward P false x| ≤ δ}

private theorem measurableSet_marginSet {d : ℕ} (P : ContextualBandit d) (δ : ℝ) :
    MeasurableSet (marginSet P δ) := by
  have hg : Measurable fun x ↦ |meanReward P true x - meanReward P false x| :=
    continuous_abs.measurable.comp
      ((measurable_meanReward P true).sub (measurable_meanReward P false))
  exact (measurableSet_lt measurable_const hg).inter (measurableSet_le hg measurable_const)

/-- Raw general `RoBIN` regret upper bound for arbitrary
`α : ℝ≥0∞` in `envClass`. -/
theorem lem_basedb_regret_raw {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞} {d M T : ℕ}
    (hT : 1 ≤ T) (hM : 1 ≤ M) {P : ContextualBandit d}
    (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ α)
    {g tGrid minCount : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hg2 : ∀ l, l < M - 1 → 2 ≤ g l) (hv : IsValidBatchGrid M T tGrid)
    (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    (hrate : ∀ b ∈ Finset.Icc 1 (M - 1),
      Real.log (4 * (T : ℝ) ^ 3) / ((minCount b / 2 : ℕ) : ℝ) ≤ (binWidth g b) ^ (2 * β))
    (hlen : ∀ b ∈ Finset.Icc 1 (M - 1),
      2 * max (minCount b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
          ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ)) ≤
        ((tGrid b - tGrid (b - 1) : ℕ) : ℝ)) :
    expectedRegret P (roBINPolicy β L d M T g hg tGrid minCount) ≤
      2 * (tGrid 1 : ℝ) +
        ∑ i ∈ Finset.Icc 2 M,
          ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
            (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
            P.covariateLaw.real
              {x | 0 < |meanReward P true x - meanReward P false x| ∧
                |meanReward P true x - meanReward P false x| ≤
                  roBINBufferConst β L d * (binWidth g (i - 1)) ^ β} := by
  classical
  let pol := roBINPolicy β L d M T g hg tGrid minCount
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · have hle := (expectedRegret_mem_Icc P pol).2
    have ht1 : tGrid 1 = T := ((isValidBatchGrid_def 1 T tGrid).mp hv).2.1
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    change expectedRegret P pol ≤ 2 * (tGrid 1 : ℝ) + _
    rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero, ht1]
    linarith
  · rcases mem_envClass_iff.mp hP with ⟨_, hsm, _⟩
    have hL0 : 0 ≤ L := ((isHolderSmooth_def (meanReward P) β L).mp hsm).2.2.1.le
    have hv_def := (isValidBatchGrid_def M T tGrid).mp hv
    let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
    let ν := Measure.pi fun _ : Fin T ↦ roundLaw P
    let Δ : ℕ → ℝ := fun i ↦ roBINBufferConst β L d * (binWidth g (i - 1)) ^ β
    have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i ↦
      mul_nonneg (roBINBufferConst_pos hL0 d).le (Real.rpow_nonneg (binWidth_nonneg g (i - 1)) β)
    let reg : PolicySeed T × SampleSpace d T → ℝ := fun p ↦
      ∑ t : Fin T,
        (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
    have hreg_meas : Measurable reg := by
      refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
      have hx : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.2 t).1 :=
        measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
      have ha : Measurable fun p : PolicySeed T × SampleSpace d T ↦
          ((runPolicy pol p.1 p.2).2 t).2.1 :=
        measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
          (measurable_snd.comp (measurable_runPolicy pol))))
      have hm_eq : (fun p : PolicySeed T × SampleSpace d T ↦
            optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) =
          fun p ↦ optReward P (p.2 t).1 -
            (if ((runPolicy pol p.1 p.2).2 t).2.1 = true then
              meanReward P true (p.2 t).1 else meanReward P false (p.2 t).1) := by
        ext p; cases ((runPolicy pol p.1 p.2).2 t).2.1 <;> simp
      rw [hm_eq]
      exact (measurable_optReward P |>.comp hx).sub (Measurable.ite
        (measurableSet_eq_fun ha measurable_const) ((measurable_meanReward P true).comp hx)
        ((measurable_meanReward P false).comp hx))
    have hreg_bnd : ∀ p, reg p ∈ Set.Icc (0 : ℝ) T := fun p ↦
      ⟨Finset.sum_nonneg fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).1,
       (Finset.sum_le_sum fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).2).trans_eq
         (by simp)⟩
    have hreg_int : Integrable reg μ := Integrable.of_mem_Icc 0 T hreg_meas.aemeasurable
      (Filter.Eventually.of_forall hreg_bnd)
    let cleanSet : Set (PolicySeed T × SampleSpace d T) :=
      {p | roBINCleanEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}
    have hclean_meas : MeasurableSet cleanSet :=
      (measurable_snd.comp (measurable_runPolicy pol))
        (measurableSet_roBINCleanEvent β L P M g tGrid minCount)
    let goodSample : Set (SampleSpace d T) :=
      {ω | ∀ t : Fin T, (ω t).1 ∈ unitCube d ∧ ∀ b ∈ Finset.Icc 1 (M - 1),
        ∀ u : BinCoord d g b, P.covariateLaw.real (binCell d g b u) = 0 →
          (ω t).1 ∉ binCell d g b u}
    have hgood_compl_null : ν goodSampleᶜ = 0 := by
      have hsub : goodSampleᶜ ⊆
          (⋃ t : Fin T, {ω : SampleSpace d T | (ω t).1 ∈ (unitCube d)ᶜ}) ∪
          (⋃ t : Fin T, ⋃ b ∈ Finset.Icc 1 (M - 1), ⋃ u : BinCoord d g b,
            if P.covariateLaw.real (binCell d g b u) = 0 then
              {ω : SampleSpace d T | (ω t).1 ∈ binCell d g b u}
            else ∅) := by
        intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, goodSample, not_forall] at hω
        rcases hω with ⟨t, ht⟩
        by_cases hcube : (ω t).1 ∈ unitCube d
        · have ht2 : ¬ ∀ b ∈ Finset.Icc 1 (M - 1), ∀ u : BinCoord d g b,
              P.covariateLaw.real (binCell d g b u) = 0 → (ω t).1 ∉ binCell d g b u :=
            fun h ↦ ht ⟨hcube, h⟩
          simp only [not_forall] at ht2
          rcases ht2 with ⟨b, hb, u, h0, hmem⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨t, Set.mem_biUnion hb (Set.mem_iUnion.mpr ⟨u, ?_⟩)⟩)
          simpa [h0] using hmem
        · exact Or.inl (Set.mem_iUnion.mpr ⟨t, hcube⟩)
      refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun t ↦ ?_)
        (measure_iUnion_null fun t ↦ measure_biUnion_null_iff (Finset.finite_toSet _).countable
          |>.mpr fun b _ ↦ measure_iUnion_null fun u ↦ ?_))
      · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by
          rw [eval_roundLaw_fst_measureReal P (measurableSet_unitCube d).compl t,
            measureReal_def, P.support_covariateLaw]; simp)
      · by_cases h0 : P.covariateLaw.real (binCell d g b u) = 0
        · simp only [h0, ↓reduceIte]
          exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by
            rw [eval_roundLaw_fst_measureReal P (measurableSet_binCell d g b u) t, h0])
        · simp [h0]
    have hae_good : ∀ᵐ p ∂μ, p.2 ∈ goodSample := by
      have hgood_eq : goodSample = ⋂ t : Fin T,
          ({ω : SampleSpace d T | (ω t).1 ∈ unitCube d} ∩
            ⋂ (b ∈ Finset.Icc 1 (M - 1)) (u : BinCoord d g b)
              (_ : P.covariateLaw.real (binCell d g b u) = 0),
              {ω : SampleSpace d T | (ω t).1 ∈ binCell d g b u}ᶜ) := by
        ext ω; simp [goodSample]
      have hgood_meas : MeasurableSet goodSample := by
        rw [hgood_eq]
        refine MeasurableSet.iInter fun t ↦ MeasurableSet.inter ?_ ?_
        · exact (measurable_fst.comp (measurable_pi_apply t)) (measurableSet_unitCube d)
        · refine MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
            MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦ ?_
          exact ((measurable_fst.comp (measurable_pi_apply t))
            (measurableSet_binCell d g b u)).compl
      have hnull : μ (Set.univ ×ˢ goodSampleᶜ) = 0 := by
        rw [Measure.prod_prod, hgood_compl_null, mul_zero]
      have heq : {p : PolicySeed T × SampleSpace d T | p.2 ∉ goodSample} =
          Set.univ ×ˢ goodSampleᶜ := by ext p; simp
      exact ae_iff.mpr (heq ▸ hnull)
    let rhs : PolicySeed T × SampleSpace d T → ℝ := fun p ↦
      cleanSetᶜ.indicator (fun _ ↦ (T : ℝ)) p + (tGrid 1 : ℝ) +
        ∑ i ∈ Finset.Icc 2 M, ∑ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T,
          ({q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)}).indicator
            (fun _ ↦ Δ i) p
    have hrhs_int : Integrable rhs μ := by
      refine (((integrable_const (T : ℝ)).indicator hclean_meas.compl).add
        (integrable_const (tGrid 1 : ℝ))).add
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun t _ ↦ ?_)
      have hm : MeasurableSet {q : PolicySeed T × SampleSpace d T |
          (q.2 t).1 ∈ marginSet P (Δ i)} :=
        (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
          (measurableSet_marginSet P (Δ i))
      exact (integrable_const (Δ i)).indicator hm
    have hae_le : ∀ᵐ p ∂μ, reg p ≤ rhs p := by
      filter_upwards [hae_good] with p hp
      have hp_cube : ∀ t : Fin T, (p.2 t).1 ∈ unitCube d := fun t ↦ (hp t).1
      have hreg_decomp : reg p = ∑ i ∈ Finset.Icc 1 M,
          ∑ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T,
            (optReward P (p.2 t).1 -
              meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) := by
        dsimp [reg]
        have heq_sum : (∑ t : Fin T, (optReward P (p.2 t).1 -
              meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)) =
            ∑ i ∈ Finset.Icc 1 M, ∑ u : BinCoord d g i,
              binLiveRegret P T g tGrid i u p.2 (runPolicy pol p.1 p.2).2 :=
          sum_binLiveRegret_eq hM P hg hv hp_cube (runPolicy pol p.1 p.2).2
        rw [heq_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          sum_binLiveRegret_eq_sum_batchFinset P hg hp_cube (runPolicy pol p.1 p.2).2 i
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 2 M, ∑ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T,
          ({q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)}).indicator
            (fun _ ↦ Δ i) p :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
          Set.indicator_nonneg (fun _ _ ↦ hΔ_nn i) p
      by_cases hclean : p ∈ cleanSet
      · dsimp only [rhs]
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hclean), zero_add]
        have hins : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hreg_decomp, hins, Finset.sum_insert (by simp)]
        refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun t ht ↦ ?_)
        · calc ∑ t ∈ batchFinset (tGrid (1 - 1)) (tGrid 1) T,
                (optReward P (p.2 t).1 -
                  meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
              ≤ ∑ _t ∈ batchFinset (tGrid (1 - 1)) (tGrid 1) T, (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).2
            _ = ((batchFinset (tGrid 0) (tGrid 1) T).card : ℝ) := by simp
            _ = ((tGrid 1 - tGrid 0 : ℕ) : ℝ) := by
                rw [batchFinset_def, card_batch_filter_eq hv le_rfl hM]
            _ = (tGrid 1 : ℝ) := by rw [hv_def.1, Nat.sub_zero]
        · have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
          have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
          let b := m + 1
          have hb_mem : b ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hb_lt : b < M := by omega
          have ht_b : tGrid b ≤ t.val ∧ t.val < tGrid (b + 1) := by
            rw [batchFinset_def, Finset.mem_filter] at ht
            simpa [b] using ht.2
          let obs := (runPolicy pol p.1 p.2).2
          let v := locateBin d g hg (b + 1) (p.2 t).1
          let u := parentCoord d g b v
          have hxv : (p.2 t).1 ∈ binCell d g (b + 1) v :=
            mem_binCell_locateBin hg (b + 1) (hp_cube t)
          have hxu : (p.2 t).1 ∈ binCell d g b u := binCell_subset_parent d g b v hxv
          have hpos : 0 < P.covariateLaw.real (binCell d g b u) := by
            refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ ?_)
            exact (hp t).2 b hb_mem u h0 hxu
          have hrun := runPolicy_roBINPolicy_eq (β := β) (L := L) hg hv minCount p.1 p.2 hb_lt
            ht_b.1 ht_b.2
          have harm_eq : (obs t).2.1 = selectActiveArm
              (roBINPostArms β L d T g tGrid minCount b u obs)
              (priorVisits (binCell d g (b + 1) v) (tGrid b) t fun s ↦ (p.2 s).1) := by
            have hobs_a : (obs t).2.1 = selectActiveArm
                (roBINPreArms β L d T g tGrid minCount (b + 1) v obs)
                (priorVisits (binCell d g (b + 1) v) (tGrid b) t fun s ↦ (p.2 s).1) := by
              change ((runPolicy pol p.1 p.2).2 t).2.1 = _
              rw [hrun]
            rw [hobs_a, roBINPreArms_succ β L d T g tGrid minCount m v obs]
          have hne : (roBINPostArms β L d T g tGrid minCount b u obs).Nonempty :=
            (roBINArms_nonempty hL0 d T g tGrid minCount b obs u).2.2
          by_cases hcard : (roBINPostArms β L d T g tGrid minCount b u obs).card ≤ 1
          · obtain ⟨k, hk⟩ : ∃ k : Bool,
                roBINPostArms β L d T g tGrid minCount b u obs = {k} := by
              rcases hne with ⟨k, hk⟩
              exact ⟨k, Finset.eq_singleton_iff_unique_mem.mpr
                ⟨hk, fun k' hk' ↦ Finset.card_le_one.mp hcard k' hk' k hk⟩⟩
            have ha_k : (obs t).2.1 = k := by rw [harm_eq, hk, selectActiveArm_singleton]
            have hopt := optReward_eq_of_roBINPostArms_singleton hT hsm hg hg2 hv hmin hclean
              hb_mem hk (p.2 t).1 hxu
            rw [ha_k, hopt, sub_self]
            exact Set.indicator_nonneg (fun _ _ ↦ hΔ_nn (m + 2)) p
          · have hpair : roBINPostArms β L d T g tGrid minCount b u obs = {true, false} := by
              have hdec : ∀ s : Finset Bool, ¬ s.card ≤ 1 → s = {true, false} := by decide
              exact hdec _ hcard
            have hgap := roBIN_clean_gap_le_of_postArms_pair hT hP hg hv hmin hclean hb_mem
              hpos (hrate b hb_mem) (hlen b hb_mem) hpair (p.2 t).1 hxu
            change optReward P (p.2 t).1 - meanReward P (obs t).2.1 (p.2 t).1 ≤ _
            by_cases heq : meanReward P true (p.2 t).1 = meanReward P false (p.2 t).1
            · have h0 : optReward P (p.2 t).1 - meanReward P (obs t).2.1 (p.2 t).1 = 0 := by
                rw [optReward_def]; cases (obs t).2.1 <;> simp [heq]
              rw [h0]
              exact Set.indicator_nonneg (fun _ _ ↦ hΔ_nn (m + 2)) p
            · have hmem_m : p ∈ {q : PolicySeed T × SampleSpace d T |
                  (q.2 t).1 ∈ marginSet P (Δ (m + 2))} :=
                ⟨abs_pos.mpr (sub_ne_zero.mpr heq), by simpa [Δ, b] using hgap⟩
              rw [Set.indicator_of_mem hmem_m]
              have hle_gap : optReward P (p.2 t).1 - meanReward P (obs t).2.1 (p.2 t).1 ≤
                  |meanReward P true (p.2 t).1 - meanReward P false (p.2 t).1| := by
                rw [optReward_def]
                cases (obs t).2.1 <;> rcases abs_cases
                    (meanReward P true (p.2 t).1 - meanReward P false (p.2 t).1) with
                    ⟨h, _⟩ | ⟨h, _⟩ <;> simp <;>
                  linarith [le_max_left (meanReward P true (p.2 t).1)
                    (meanReward P false (p.2 t).1), le_max_right (meanReward P true (p.2 t).1)
                    (meanReward P false (p.2 t).1)]
              exact hle_gap.trans (by simpa [Δ, b] using hgap)
      · dsimp only [rhs]
        rw [Set.indicator_of_mem (Set.mem_compl hclean)]
        have hT_le : reg p ≤ (T : ℝ) := (hreg_bnd p).2
        have ht1_nn : (0 : ℝ) ≤ (tGrid 1 : ℝ) := Nat.cast_nonneg _
        linarith
    have hint_all := integral_mono_ae hreg_int hrhs_int hae_le
    rw [← expectedRegret_def] at hint_all
    have hclean_err : ∫ p, cleanSetᶜ.indicator (fun _ ↦ (T : ℝ)) p ∂μ ≤ (tGrid 1 : ℝ) := by
      rw [integral_indicator_const (T : ℝ) hclean_meas.compl, smul_eq_mul]
      have hprob := roBIN_clean_event_prob β L hT P minCount hg hv
      have hc : μ.real cleanSetᶜ ≤ 1 / (T : ℝ) ^ 2 := by
        rw [measureReal_compl hclean_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
        linarith
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have ht1_ge : (1 : ℝ) ≤ (tGrid 1 : ℝ) := by
        have hlt := hv_def.2.2 0 hM
        rw [hv_def.1] at hlt
        exact_mod_cast hlt
      calc μ.real cleanSetᶜ * (T : ℝ)
          ≤ (1 / (T : ℝ) ^ 2) * (T : ℝ) := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = 1 / (T : ℝ) := by field_simp
        _ ≤ 1 := div_le_one_of_le₀ hT1 (by linarith)
        _ ≤ (tGrid 1 : ℝ) := ht1_ge
    have hrhs_eval : ∫ p, rhs p ∂μ =
        (∫ p, cleanSetᶜ.indicator (fun _ ↦ (T : ℝ)) p ∂μ) + (tGrid 1 : ℝ) +
          ∑ i ∈ Finset.Icc 2 M,
            ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * Δ i *
              P.covariateLaw.real (marginSet P (Δ i)) := by
      dsimp only [rhs]
      have hterm_int : ∀ (i : ℕ) (t : Fin T), Integrable
          (fun p : PolicySeed T × SampleSpace d T ↦
            ({q : PolicySeed T × SampleSpace d T |
              (q.2 t).1 ∈ marginSet P (Δ i)}).indicator (fun _ ↦ Δ i) p) μ := fun i t ↦
        (integrable_const (Δ i)).indicator
          ((measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
            (measurableSet_marginSet P (Δ i)))
      have hint1 : Integrable
          (fun p ↦ cleanSetᶜ.indicator (fun _ ↦ (T : ℝ)) p + (tGrid 1 : ℝ)) μ :=
        ((integrable_const (T : ℝ)).indicator hclean_meas.compl).add (integrable_const _)
      have hint2 : Integrable (fun p ↦ ∑ i ∈ Finset.Icc 2 M,
          ∑ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T,
            ({q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)}).indicator
              (fun _ ↦ Δ i) p) μ :=
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun t _ ↦ hterm_int i t
      rw [integral_add hint1 hint2,
        integral_add ((integrable_const (T : ℝ)).indicator hclean_meas.compl)
          (integrable_const _),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      congr 1
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun t _ ↦ hterm_int i t]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum _ fun t _ ↦ hterm_int i t]
      have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
      have hterm : ∀ t : Fin T,
          (∫ p, ({q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)}).indicator
            (fun _ ↦ Δ i) p ∂μ) = Δ i * P.covariateLaw.real (marginSet P (Δ i)) := fun t ↦ by
        have hmS : MeasurableSet (marginSet P (Δ i)) := measurableSet_marginSet P (Δ i)
        have hmeq : {q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)} =
            Set.univ ×ˢ {ω : SampleSpace d T | (ω t).1 ∈ marginSet P (Δ i)} := by
          ext q; simp
        have hmQ : MeasurableSet
            {q : PolicySeed T × SampleSpace d T | (q.2 t).1 ∈ marginSet P (Δ i)} :=
          (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)) hmS
        rw [integral_indicator_const (Δ i) hmQ, smul_eq_mul, mul_comm, hmeq, measureReal_def,
          Measure.prod_prod, measure_univ, one_mul, ← measureReal_def,
          eval_roundLaw_fst_measureReal P hmS t]
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, batchFinset_def,
        card_batch_filter_eq hv hi1 hiM, mul_assoc]
    change expectedRegret P pol ≤ _
    rw [hrhs_eval] at hint_all
    have hfin : expectedRegret P pol ≤ 2 * (tGrid 1 : ℝ) + ∑ i ∈ Finset.Icc 2 M,
        ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * Δ i * P.covariateLaw.real (marginSet P (Δ i)) := by
      linarith
    simpa [Δ, marginSet] using hfin

/-- Margin set probability bound valid for every `δ ≥ 0` when `α ≠ ⊤` and `α.toReal ≤ d / β`. -/
theorem measureReal_marginSet_le_of_nonneg {d : ℕ} {P_X : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P_X] {f : Bool → (Fin d → ℝ) → ℝ} {α : ℝ≥0∞} {δ₀ D₀ β : ℝ}
    (hmarg : HasMargin P_X f α δ₀ D₀) (hα : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P_X.real {x | 0 < |f true x - f false x| ∧ |f true x - f false x| ≤ δ} ≤
      max D₀ (δ₀ ^ (-(d : ℝ) / β)) * δ ^ α.toReal := by
  lift α to ℝ≥0 using hα
  rcases (hasMargin_def P_X f (α : ℝ≥0∞) δ₀ D₀).mp hmarg with ⟨⟨hδ0_pos, hδ0_lt⟩, _, hm⟩
  by_cases hle : δ ≤ δ₀
  · have hbound := hm δ ⟨hδ, hle⟩
    rw [marginBound_coe] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ _))
  · push Not at hle
    have hprob1 : P_X.real {x | 0 < |f true x - f false x| ∧ |f true x - f false x| ≤ δ} ≤ 1 := by
      calc P_X.real {x | 0 < |f true x - f false x| ∧ |f true x - f false x| ≤ δ}
          ≤ P_X.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
        _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hpow1 : δ₀ ^ ((d : ℝ) / β) ≤ δ₀ ^ (α : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0_pos hδ0_lt.le (by simpa using hα_le)
    have hpow2 : δ₀ ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ0_pos.le hle.le α.coe_nonneg
    have hmul1 : 1 ≤ δ₀ ^ (-(d : ℝ) / β) * δ ^ (α : ℝ) := by
      have hid : δ₀ ^ (-(d : ℝ) / β) * δ₀ ^ ((d : ℝ) / β) = 1 := by
        rw [neg_div, Real.rpow_neg hδ0_pos.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ0_pos _).ne']
      calc (1 : ℝ) = δ₀ ^ (-(d : ℝ) / β) * δ₀ ^ ((d : ℝ) / β) := hid.symm
        _ ≤ δ₀ ^ (-(d : ℝ) / β) * δ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.rpow_nonneg hδ0_pos.le _)
    have hmul2 : δ₀ ^ (-(d : ℝ) / β) * δ ^ (α : ℝ) ≤
        max D₀ (δ₀ ^ (-(d : ℝ) / β)) * δ ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ _)
    simpa using hprob1.trans (hmul1.trans hmul2)

/-- General `RoBIN` regret upper bound for finite margin parameter
`α ≠ ⊤` with `α.toReal ≤ d / β`. -/
theorem lem_basedb_regret_finite {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞} {d M T : ℕ}
    (hT : 1 ≤ T) (hM : 1 ≤ M) {P : ContextualBandit d}
    (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ α) (hα : α ≠ ⊤)
    (hα_le : α.toReal ≤ (d : ℝ) / β) {g tGrid minCount : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) (hg2 : ∀ l, l < M - 1 → 2 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    (hrate : ∀ b ∈ Finset.Icc 1 (M - 1),
      Real.log (4 * (T : ℝ) ^ 3) / ((minCount b / 2 : ℕ) : ℝ) ≤ (binWidth g b) ^ (2 * β))
    (hlen : ∀ b ∈ Finset.Icc 1 (M - 1),
      2 * max (minCount b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
          ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ)) ≤
        ((tGrid b - tGrid (b - 1) : ℕ) : ℝ)) :
    expectedRegret P (roBINPolicy β L d M T g hg tGrid minCount) ≤
      2 * (tGrid 1 : ℝ) +
        (max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + α.toReal)) *
          ∑ i ∈ Finset.Icc 2 M,
            ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
              (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) := by
  rcases mem_envClass_iff.mp hP with ⟨_, hsm, hmarg⟩
  have hL0 : 0 ≤ L := ((isHolderSmooth_def (meanReward P) β L).mp hsm).2.2.1.le
  have hK_pos : 0 < roBINBufferConst β L d := roBINBufferConst_pos hL0 d
  have hraw := lem_basedb_regret_raw hT hM hP hg hg2 hv hmin hrate hlen
  refine hraw.trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_pos : 0 < binWidth g (i - 1) := binWidth_pos hg (i - 1)
  have hΔ_pos : 0 < roBINBufferConst β L d * (binWidth g (i - 1)) ^ β :=
    mul_pos hK_pos (Real.rpow_pos_of_pos hw_pos β)
  have hm := measureReal_marginSet_le_of_nonneg hmarg hα hα_le hΔ_pos.le
  have hmul : ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
      (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
      P.covariateLaw.real {x | 0 < |meanReward P true x - meanReward P false x| ∧
        |meanReward P true x - meanReward P false x| ≤
          roBINBufferConst β L d * (binWidth g (i - 1)) ^ β} ≤
      ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
        (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
        (max D₀ (δ₀ ^ (-(d : ℝ) / β)) *
          (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ α.toReal) :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le)
  refine hmul.trans_eq ?_
  have hpow1 : (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
      (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ α.toReal =
      (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ (1 + α.toReal) := by
    rw [Real.rpow_add hΔ_pos, Real.rpow_one]
  have hpow2 : (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ (1 + α.toReal) =
      (roBINBufferConst β L d) ^ (1 + α.toReal) *
        (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) := by
    rw [Real.mul_rpow hK_pos.le (Real.rpow_pos_of_pos hw_pos β).le,
      ← Real.rpow_mul hw_pos.le]
  calc ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
        (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
        (max D₀ (δ₀ ^ (-(d : ℝ) / β)) *
          (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ α.toReal)
      = ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * max D₀ (δ₀ ^ (-(d : ℝ) / β)) *
          ((roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
            (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ^ α.toReal) := by ring
    _ = ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * max D₀ (δ₀ ^ (-(d : ℝ) / β)) *
          ((roBINBufferConst β L d) ^ (1 + α.toReal) *
            (binWidth g (i - 1)) ^ (β * (1 + α.toReal))) := by rw [hpow1, hpow2]
    _ = max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + α.toReal) *
          (((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
            (binWidth g (i - 1)) ^ (β * (1 + α.toReal))) := by ring

/-- General `RoBIN` regret upper bound for infinite margin `α = ⊤`
once later bin radii satisfy `roBINBufferConst β L d * w_{i - 1}^β ≤ δ₀`. -/
theorem lem_basedb_regret_top {β L cLow cHigh δ₀ D₀ : ℝ} {d M T : ℕ}
    (hT : 1 ≤ T) (hM : 1 ≤ M) {P : ContextualBandit d}
    (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ ⊤)
    {g tGrid minCount : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hg2 : ∀ l, l < M - 1 → 2 ≤ g l) (hv : IsValidBatchGrid M T tGrid)
    (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    (hrate : ∀ b ∈ Finset.Icc 1 (M - 1),
      Real.log (4 * (T : ℝ) ^ 3) / ((minCount b / 2 : ℕ) : ℝ) ≤ (binWidth g b) ^ (2 * β))
    (hlen : ∀ b ∈ Finset.Icc 1 (M - 1),
      2 * max (minCount b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
          ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ)) ≤
        ((tGrid b - tGrid (b - 1) : ℕ) : ℝ))
    (hsmall : ∀ i ∈ Finset.Icc 2 M, roBINBufferConst β L d * (binWidth g (i - 1)) ^ β ≤ δ₀) :
    expectedRegret P (roBINPolicy β L d M T g hg tGrid minCount) ≤ 2 * (tGrid 1 : ℝ) := by
  rcases mem_envClass_iff.mp hP with ⟨_, hsm, hmarg⟩
  have hL0 : 0 ≤ L := ((isHolderSmooth_def (meanReward P) β L).mp hsm).2.2.1.le
  have hraw := lem_basedb_regret_raw hT hM hP hg hg2 hv hmin hrate hlen
  have hsum0 : ∑ i ∈ Finset.Icc 2 M,
      ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
        (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) *
        P.covariateLaw.real
          {x | 0 < |meanReward P true x - meanReward P false x| ∧
            |meanReward P true x - meanReward P false x| ≤
              roBINBufferConst β L d * (binWidth g (i - 1)) ^ β} = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hΔ_nn : 0 ≤ roBINBufferConst β L d * (binWidth g (i - 1)) ^ β :=
      mul_nonneg (roBINBufferConst_pos hL0 d).le (Real.rpow_nonneg (binWidth_nonneg g (i - 1)) β)
    have hprob := ((hasMargin_def P.covariateLaw (meanReward P) ⊤ δ₀ D₀).mp hmarg).2.2
      (roBINBufferConst β L d * (binWidth g (i - 1)) ^ β) ⟨hΔ_nn, hsmall i hi⟩
    rw [marginBound_top] at hprob
    have hzero : P.covariateLaw.real {x | 0 < |meanReward P true x - meanReward P false x| ∧
        |meanReward P true x - meanReward P false x| ≤
          roBINBufferConst β L d * (binWidth g (i - 1)) ^ β} = 0 :=
      le_antisymm hprob measureReal_nonneg
    rw [hzero, mul_zero]
  linarith

end RoBINRegretUpperBound

/-! ### Batch-grid refinement policy embedding (`refinePolicy`) -/

section PolicyRefinement

/-- Every valid `M₁`-batch grid can be refined to a valid `M₂`-batch grid (`1 ≤ M₁ ≤ M₂ ≤ T`). -/
theorem exists_validBatchGrid_refinement {M₁ M₂ T : ℕ} (hM1 : 1 ≤ M₁) (hM12 : M₁ ≤ M₂)
    (hM2T : M₂ ≤ T) {tGrid₁ : ℕ → ℕ} (hv₁ : IsValidBatchGrid M₁ T tGrid₁) :
    ∃ tGrid₂ : ℕ → ℕ, IsValidBatchGrid M₂ T tGrid₂ ∧ ∀ j ≤ M₁, ∃ k ≤ M₂, tGrid₂ k = tGrid₁ j := by
  classical
  rcases eq_or_lt_of_le (le_trans hM1 hM12) with hM2_1 | hM2_gt
  · have hM1_1 : M₁ = 1 := by omega
    subst hM1_1
    rw [← hM2_1]
    exact ⟨tGrid₁, hv₁, fun j hj ↦ ⟨j, hj, rfl⟩⟩
  · have hT2 : 2 ≤ T := le_trans hM2_gt hM2T
    let toFin : ℕ → Fin (T - 1) := fun j ↦
      if h : 1 ≤ tGrid₁ j ∧ tGrid₁ j < T then ⟨tGrid₁ j - 1, by omega⟩ else ⟨0, by omega⟩
    let S₁ : Finset (Fin (T - 1)) := (Finset.Icc 1 (M₁ - 1)).image toFin
    have hS₁_card : S₁.card ≤ M₂ - 1 := by
      have hcard : (Finset.Icc 1 (M₁ - 1)).card = M₁ - 1 := by
        rw [Nat.card_Icc]; omega
      calc S₁.card ≤ (Finset.Icc 1 (M₁ - 1)).card := Finset.card_image_le
        _ = M₁ - 1 := hcard
        _ ≤ M₂ - 1 := Nat.sub_le_sub_right hM12 1
    have hM₂_card : M₂ - 1 ≤ Fintype.card (Fin (T - 1)) := by
      rw [Fintype.card_fin]; exact Nat.sub_le_sub_right hM2T 1
    obtain ⟨S₂, hS₁₂, hS₂_card⟩ := Finset.exists_superset_card_eq hS₁_card hM₂_card
    let e : Fin (M₂ - 1) ↪o Fin (T - 1) := S₂.orderEmbOfFin hS₂_card
    let tGrid₂ : ℕ → ℕ := fun k ↦
      if hk0 : k = 0 then 0 else if hk : k < M₂ then (e ⟨k - 1, by omega⟩).val + 1 else T
    have hv₁_def := (isValidBatchGrid_def M₁ T tGrid₁).mp hv₁
    have htGrid₂_zero : tGrid₂ 0 = 0 := by
      dsimp only [tGrid₂]; split_ifs <;> first | rfl | contradiction
    have htGrid₂_eq : ∀ k (hk0 : k ≠ 0) (hk : k < M₂),
        tGrid₂ k = (e ⟨k - 1, by omega⟩).val + 1 := by
      intro k hk0 hk
      dsimp only [tGrid₂]
      split_ifs <;> first | contradiction | rfl
    have htGrid₂_M₂ : tGrid₂ M₂ = T := by
      dsimp only [tGrid₂]
      split_ifs <;> omega
    have hv₂ : IsValidBatchGrid M₂ T tGrid₂ := by
      rw [isValidBatchGrid_def]
      refine ⟨htGrid₂_zero, htGrid₂_M₂, fun b hb ↦ ?_⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · rw [htGrid₂_zero, htGrid₂_eq 1 (by decide) hM2_gt]
        omega
      · by_cases hb1 : b + 1 < M₂
        · have hlt : e ⟨b - 1, by omega⟩ < e ⟨b, by omega⟩ :=
            e.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hfin : (⟨b + 1 - 1, by omega⟩ : Fin (M₂ - 1)) = ⟨b, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel b 1)
          rw [htGrid₂_eq b (by omega) hb, htGrid₂_eq (b + 1) (by omega) hb1, hfin]
          exact Nat.succ_lt_succ hlt
        · have hlt : (e ⟨b - 1, by omega⟩).val < T - 1 := (e ⟨b - 1, by omega⟩).isLt
          have hbe : b + 1 = M₂ := by omega
          rw [htGrid₂_eq b (by omega) hb, hbe, htGrid₂_M₂]
          omega
    refine ⟨tGrid₂, hv₂, fun j hj ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact ⟨0, Nat.zero_le M₂, by rw [htGrid₂_zero, hv₁_def.1]⟩
    · by_cases hjM : j = M₁
      · subst hjM
        exact ⟨M₂, le_rfl, by rw [htGrid₂_M₂, hv₁_def.2.1]⟩
      · have hj_mem : j ∈ Finset.Icc 1 (M₁ - 1) := Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩
        have hgt0 : 1 ≤ tGrid₁ j := by
          have h01 := hv₁_def.2.2 0 hM1
          have h := hv₁.add_sub_le (by omega : 1 ≤ j) (by omega : j ≤ M₁)
          rw [hv₁_def.1, show (0 : ℕ) + 1 = 1 by rfl] at h01
          omega
        have hltT : tGrid₁ j < T := by
          have h := hv₁.add_sub_le (by omega : j ≤ M₁) le_rfl
          rw [hv₁_def.2.1] at h; omega
        have hinS₂ : toFin j ∈ S₂ := hS₁₂ (Finset.mem_image_of_mem toFin hj_mem)
        have hinRange : toFin j ∈ Set.range e := by
          simpa [e, Finset.range_orderEmbOfFin] using hinS₂
        rcases hinRange with ⟨m, hm⟩
        refine ⟨m.val + 1, by omega, ?_⟩
        have hfin : (⟨m.val + 1 - 1, by omega⟩ : Fin (M₂ - 1)) = m :=
          Fin.ext (Nat.add_sub_cancel m.val 1)
        rw [htGrid₂_eq (m.val + 1) (by omega) (by omega), hfin, hm]
        dsimp only [toFin]
        split_ifs with h
        · dsimp only; omega
        · exact absurd ⟨hgt0, hltT⟩ h

/-- Embed an `M₁`-batch policy running on fixed grid `tGrid₁` into an `M₂`-batch policy running
on a refined grid `tGrid₂`. -/
def refinePolicy {d M₁ M₂ T : ℕ} (pol : BatchedPolicy d M₁ T)
    (tGrid₁ tGrid₂ : ℕ → ℕ) : BatchedPolicy d M₂ T where
  nextEnd b _ _ := tGrid₂ (b.val + 1)
  chooseArm t seed X obs :=
    if M₁ = 0 then false
    else pol.chooseArm t seed X (maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val)) obs)
  measurable_nextEnd _ := measurable_const
  measurable_chooseArm t := by
    by_cases hM : M₁ = 0
    · simp [hM]
    · simp only [hM, ↓reduceIte]
      exact (pol.measurable_chooseArm t).comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          ((measurable_maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val))).comp measurable_snd.snd)))

/-- Projection `nextEnd` of `refinePolicy`. -/
@[simp]
theorem refinePolicy_nextEnd {d M₁ M₂ T : ℕ} (pol : BatchedPolicy d M₁ T)
    (tGrid₁ tGrid₂ : ℕ → ℕ) (b : Fin M₂) (seed : PolicySeed T) (obs : ObsVec d T) :
    (refinePolicy pol tGrid₁ tGrid₂).nextEnd b seed obs = tGrid₂ (b.val + 1) := by rfl

/-- Projection `chooseArm` of `refinePolicy`. -/
theorem refinePolicy_chooseArm {d M₁ M₂ T : ℕ} (pol : BatchedPolicy d M₁ T)
    (tGrid₁ tGrid₂ : ℕ → ℕ) (t : Fin T) (seed : PolicySeed T)
    (X : Fin T → Fin d → ℝ) (obs : ObsVec d T) :
    (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂).chooseArm t seed X obs =
      if M₁ = 0 then false
      else pol.chooseArm t seed X (maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val)) obs) := by rfl

/-- `refinePolicy` always has a fixed batch grid. -/
theorem isFixedGrid_refinePolicy {d M₁ M₂ T : ℕ} (pol : BatchedPolicy d M₁ T)
    (tGrid₁ tGrid₂ : ℕ → ℕ) : (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂).IsFixedGrid := by
  rw [BatchedPolicy.isFixedGrid_iff]
  intro _ _ _ _ _
  rfl

/-- Embedding a fixed-grid `M₁`-batch policy `pol` into a valid refinement `tGrid₂` preserves
`expectedRegret` identically for every environment `P`. -/
theorem expectedRegret_refinePolicy {d M₁ M₂ T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M₁ T) {tGrid₁ tGrid₂ : ℕ → ℕ}
    (hend : ∀ b seed obs, pol.nextEnd b seed obs = tGrid₁ (b.val + 1))
    (hv₁ : IsValidBatchGrid M₁ T tGrid₁) (hv₂ : IsValidBatchGrid M₂ T tGrid₂)
    (hsub : ∀ j ≤ M₁, ∃ k ≤ M₂, tGrid₂ k = tGrid₁ j) :
    expectedRegret P (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) = expectedRegret P pol := by
  rw [expectedRegret_def, expectedRegret_def]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
  · simp
  · have hM1_ne : M₁ ≠ 0 := by
      rintro rfl
      have hv1_def := (isValidBatchGrid_def 0 T tGrid₁).mp hv₁
      have h0 := hv1_def.1
      have hT := hv1_def.2.1
      omega
    have hobs_eq : ∀ (seed : PolicySeed T) (ω : SampleSpace d T) (t : Fin T),
        (runPolicy (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) seed ω).2 t =
          (runPolicy pol seed ω).2 t := by
      intro seed ω
      suffices h : ∀ n : ℕ, ∀ t : Fin T, t.val < n →
          (runPolicy (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) seed ω).2 t =
            (runPolicy pol seed ω).2 t from
        fun t ↦ h T t t.isLt
      intro n
      induction n with
      | zero => intro t ht; omega
      | succ n ih =>
        intro t ht
        rcases hv₁.mem_batchIndex t with ⟨hb1, ht1_l, ht1_r⟩
        rcases hv₂.mem_batchIndex t with ⟨hb2, ht2_l, ht2_r⟩
        have hrun1 := runPolicy_obs_eq pol hv₁ seed
          (fun b obs ↦ hend b seed obs) ω hb1 ht1_l ht1_r
        have hrun2 := runPolicy_obs_eq (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) hv₂ seed
          (fun _ _ ↦ rfl) ω hb2 ht2_l ht2_r
        dsimp only at hrun1 hrun2
        have hle_grid : tGrid₁ (batchIndex M₁ tGrid₁ t.val) ≤
            tGrid₂ (batchIndex M₂ tGrid₂ t.val) := by
          obtain ⟨k, hkM2, hk_eq⟩ := hsub (batchIndex M₁ tGrid₁ t.val) (by omega)
          by_contra hlt
          push Not at hlt
          have hle_k : batchIndex M₂ tGrid₂ t.val + 1 ≤ k := by
            by_contra hk_le
            have hk_le' : k ≤ batchIndex M₂ tGrid₂ t.val := by omega
            have h := hv₂.add_sub_le hk_le' (by omega : batchIndex M₂ tGrid₂ t.val ≤ M₂)
            omega
          have h := hv₂.add_sub_le hle_k hkM2
          omega
        have hmask_eq : maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val))
            (maskObs (tGrid₂ (batchIndex M₂ tGrid₂ t.val))
              (runPolicy (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) seed ω).2) =
            maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val)) (runPolicy pol seed ω).2 := by
          funext ℓ
          simp only [maskObs_apply]
          by_cases hℓ : ℓ.val < tGrid₁ (batchIndex M₁ tGrid₁ t.val)
          · have hℓ2 : ℓ.val < tGrid₂ (batchIndex M₂ tGrid₂ t.val) := lt_of_lt_of_le hℓ hle_grid
            have hℓt : ℓ.val < n := by omega
            simp [hℓ, hℓ2, ih ℓ hℓt]
          · simp [hℓ]
        have ha_eq : (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂).chooseArm t seed
            (maskCtx t fun s ↦ (ω s).1) (maskObs (tGrid₂ (batchIndex M₂ tGrid₂ t.val))
              (runPolicy (refinePolicy (M₂ := M₂) pol tGrid₁ tGrid₂) seed ω).2) =
            pol.chooseArm t seed (maskCtx t fun s ↦ (ω s).1)
              (maskObs (tGrid₁ (batchIndex M₁ tGrid₁ t.val)) (runPolicy pol seed ω).2) := by
          rw [refinePolicy_chooseArm, ite_eq_right_iff.mpr fun h ↦ absurd h hM1_ne, hmask_eq]
        rw [hrun2, ha_eq, hrun1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [hobs_eq p.1 p.2 t]

end PolicyRefinement

end Papers.arxiv_2511_03708
