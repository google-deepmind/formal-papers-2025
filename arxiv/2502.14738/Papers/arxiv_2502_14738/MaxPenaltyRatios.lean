module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Shreyas Sundaram, Mahsa
   Ghasemi, "Robust Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2502.14738 (v2), https://arxiv.org/abs/2502.14738. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14738.Defs
public import PaperLib.Optimization.SubmodularityRatio.GeneralizedCurvature

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodularity and Curvature Ratios for Maximum-Penalty Information Selection

This module formalizes the set-function ratio characterizations of the per-hypothesis utility
`classUtility` ($f_{\theta_p}$) and aggregate R-MPIS objective `rmpisObjective` ($\Lambda$) from
Section 3.1 of:

* Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for
  Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2`.

## Source Correspondence

* Section 3.1, Definition 3, Remark 1,
  and Equations,,: parameter-free global submodularity ratio
  `globalSubmodularityRatio`, its `[0, 1]` range and submodularity characterization
  `remark_submodularityRatio`, and monotonicity of `classUtility` and `rmpisObjective`.
* Section 3.1, Lemma 1 and Equation:
  row-wise penalty gap bounds `minPenaltyGap`, `maxPenaltyGap`, `classSubmodBound`, the
  zero-marginal-sum implication `contractSetFn_classUtility_eq_zero_of_sum_marginalReturn_eq_zero`,
  and the submodularity-ratio lower bound `lma_approx_submod`.
* Section 3.1, Lemma 2 and Remark 2:
  closed-form expressions `classInvCurvBound`, `classSuperaddBound`, `classBipartiteBound`,
  repaired inverse generalized curvature bound `lma_ratios_invGenCurvature`, superadditivity and
  bipartite subadditivity bounds `lma_ratios_superadditivity`, `lma_ratios_bipartite`,
  `remark_kappa`, and unconditional subadditivity identities
  `bipartiteSubadditivityRatio_classUtility_eq_one` and
  `bipartiteSubadditivityRatio_rmpisObjective_eq_one`.
* Section 3.1, Proposition 1: aggregate curvature and ratio bounds
  `prop_overall_invGenCurvature`, `prop_overall_superadditivity`, `prop_overall_bipartite`, and
  `prop_overall_submodularityRatio`.

## Formalization Notes Summary

Section 3.1 of `arXiv:2502.14738v2` exhibits four statement discrepancies, all witnessed on a
single three-hypothesis (`Fin 3`), two-sensor (`Fin 2`), binary-observation `ObservationModel`
(`twoSensorObsModel`) and penalty matrix (`threeHypPenaltyMatrix`) satisfying all standing
assumptions (`IsPenaltyMatrix`, `HasUniquePenalties`, and Remark 2's penalty condition):

1. In Lemma 2(i), the proof invokes diminishing marginal returns up to a
   factor $\gamma_p$ across nested base sets $S \setminus \{i\}$ and $(S \setminus \{i\}) \cup V$,
   which does not hold when $f_{\theta_p}(S) = f_{\theta_p}(S \setminus \{i\})$ while
   $f_{\theta_p}(S \cup V) > f_{\theta_p}((S \setminus \{i\}) \cup V)$
   (`counterexample_lma_ratios_invGenCurvature`, where $\check{\alpha}_0 = 1 > 1/2$); adding
   active-marginal non-degeneracy yields the sharp upper bound `lma_ratios_invGenCurvature`.
2. Lemma 1 and Lemma 2(ii)–(iii) state `=`
   where their proofs establish inequality bounds (`counterexample_lma_approx_submod_strict`,
   `counterexample_lma_ratios_strict`); moreover, $f_{\theta_p}$ is always subadditive, so
   $\kappa_p = 1$ unconditionally (`bipartiteSubadditivityRatio_classUtility_eq_one`).
3. Proposition 1 states `=` where finite-sum aggregation yields
   inequality bounds (`counterexample_prop_overall_ratios_strict`).

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators

/-! ### 1. Global Submodularity Ratio, Remark 1, and Monotonicity -/

section GlobalSubmodularityRatio

/-- Parameter-free global submodularity ratio of a set function `f : Finset ι → ℝ` over a finite
ground type `ι`, defined as `submodularityRatio f Finset.univ (Fintype.card ι)`. -/
noncomputable def globalSubmodularityRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) : ℝ :=
  submodularityRatio f Finset.univ (Fintype.card ι)

theorem globalSubmodularityRatio_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    globalSubmodularityRatio (ι := ι) =
      fun f ↦ submodularityRatio f Finset.univ (Fintype.card ι) := by
  rfl

@[simp]
theorem globalSubmodularityRatio_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) :
    globalSubmodularityRatio f = submodularityRatio f Finset.univ (Fintype.card ι) := by
  rfl

/-- The global submodularity ratio lower-bounds `submodularityRatio f U k` for every base domain
`U` and cardinality parameter `k`. -/
theorem globalSubmodularityRatio_le_submodularityRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) (U : Finset ι) (k : ℕ) :
    globalSubmodularityRatio f ≤ submodularityRatio f U k := by
  rw [globalSubmodularityRatio_apply]
  by_cases hne : (activeSubmodularPairs f U k).Nonempty
  · have hsub : activeSubmodularPairs f U k ⊆
        activeSubmodularPairs f Finset.univ (Fintype.card ι) := by
      intro p hp
      rcases mem_activeSubmodularPairs_iff.mp hp with ⟨_, _, hdisj, hcon⟩
      exact mem_activeSubmodularPairs_iff.mpr
        ⟨Finset.subset_univ p.1, Finset.card_le_univ p.2, hdisj, hcon⟩
    have hne_univ : (activeSubmodularPairs f Finset.univ (Fintype.card ι)).Nonempty :=
      hne.mono hsub
    rw [submodularityRatio_def, submodularityRatio_def]
    simp only [hne_univ, hne, ↓reduceDIte]
    exact Finset.inf'_mono _ hsub hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [submodularityRatio_of_active_empty hne]
    by_cases hι : Nonempty ι
    · exact submodularityRatio_le_one f Finset.univ Fintype.card_pos
    · rw [not_nonempty_iff] at hι
      have hempty : activeSubmodularPairs f Finset.univ (Fintype.card ι) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases mem_activeSubmodularPairs_iff.mp hp with ⟨_, _, _, hcon⟩
        have hp2 : p.2 = ∅ := Finset.eq_empty_of_isEmpty p.2
        rw [hp2, contractSetFn_empty_right] at hcon
        exact hcon rfl
      rw [submodularityRatio_of_active_empty hempty]

/-- Multiplicative increment inequality for `globalSubmodularityRatio` across arbitrary subsets
`A, B : Finset ι`. -/
theorem globalSubmodularityRatio_mul_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → ℝ} (hf : Monotone f) (A B : Finset ι) :
    globalSubmodularityRatio f * (f (A ∪ B) - f B) ≤
      ∑ a ∈ A \ B, (f (insert a B) - f B) := by
  rw [globalSubmodularityRatio_apply]
  have h := hf.submodularityRatio_mul_contractSetFn_le (Finset.subset_univ B)
    (Finset.card_le_univ (A \ B)) Finset.disjoint_sdiff
  rwa [contractSetFn_def, Finset.sdiff_union_self_eq_union,
    Finset.sum_congr rfl fun a _ ↦ marginalReturn_def f a B] at h

/-- Any monotone set function has `globalSubmodularityRatio f ∈ [0, 1]`, and is submodular if and
only if `globalSubmodularityRatio f = 1`. -/
theorem remark_submodularityRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → ℝ} (hf : Monotone f) :
    (0 ≤ globalSubmodularityRatio f ∧ globalSubmodularityRatio f ≤ 1) ∧
      (TauCeti.IsSubmodular f ↔ globalSubmodularityRatio f = 1) := by
  have hnonneg : 0 ≤ globalSubmodularityRatio f := by
    rw [globalSubmodularityRatio_apply]
    exact hf.submodularityRatio_nonneg Finset.univ (Fintype.card ι)
  have hle_one : globalSubmodularityRatio f ≤ 1 := by
    refine (globalSubmodularityRatio_le_submodularityRatio f Finset.univ 1).trans ?_
    exact submodularityRatio_le_one f Finset.univ le_rfl
  refine ⟨⟨hnonneg, hle_one⟩, ⟨fun hsub ↦ le_antisymm hle_one ?_, fun heq ↦ ?_⟩⟩
  · rw [globalSubmodularityRatio_apply]
    exact hsub.one_le_submodularityRatio_of_monotone hf Finset.univ (Fintype.card ι)
  · rw [isSubmodular_iff_one_le_submodularityRatio_two hf]
    intro U
    rw [← heq]
    exact globalSubmodularityRatio_le_submodularityRatio f U 2

/-- Bundled `Monotone` predicate for the per-hypothesis utility `classUtility M Xi θ_p`. -/
theorem monotone_classUtility {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    Monotone (classUtility M Xi θ_p) :=
  fun _ _ hsub ↦ classUtility_mono M Xi θ_p hsub

/-- Bundled `Monotone` predicate for the aggregate R-MPIS objective `rmpisObjective M Xi`. -/
theorem monotone_rmpisObjective {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    Monotone (rmpisObjective M Xi) :=
  fun _ _ hsub ↦ rmpisObjective_mono M Xi hsub

end GlobalSubmodularityRatio

/-! ### 2. Penalty Gaps and Approximate Submodularity -/

section PenaltyGapsAndLemma1

/-- Minimum pairwise misclassification penalty gap `min_{i ≠ j} |Xi θ_p i - Xi θ_p j|` in row
`θ_p` of `Xi`, defaulting to `0` if `Θ` has fewer than two elements. -/
noncomputable def minPenaltyGap {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
    (Finset.univ : Finset Θ).offDiag.inf' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
  else 0

theorem minPenaltyGap_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    minPenaltyGap Xi θ_p =
      if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
        (Finset.univ : Finset Θ).offDiag.inf' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
      else 0 := by
  rfl

/-- Maximum pairwise misclassification penalty gap `max_{i ≠ j} |Xi θ_p i - Xi θ_p j|` in row
`θ_p` of `Xi`, defaulting to `0` if `Θ` has fewer than two elements. -/
noncomputable def maxPenaltyGap {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
    (Finset.univ : Finset Θ).offDiag.sup' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
  else 0

theorem maxPenaltyGap_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxPenaltyGap Xi θ_p =
      if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
        (Finset.univ : Finset Θ).offDiag.sup' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
      else 0 := by
  rfl

/-- Per-hypothesis submodularity-ratio lower bound `minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p`. -/
noncomputable def classSubmodBound {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p

theorem classSubmodBound_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classSubmodBound Xi θ_p = minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p := by
  rfl

theorem univ_offDiag_nonempty {Θ : Type*} [Fintype Θ] [Nontrivial Θ] :
    (Finset.univ : Finset Θ).offDiag.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Θ
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩

theorem minPenaltyGap_eq_inf' {Θ : Type*} [Fintype Θ] [Nontrivial Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    minPenaltyGap Xi θ_p =
      (Finset.univ : Finset Θ).offDiag.inf' univ_offDiag_nonempty
        (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|) := by
  rw [minPenaltyGap_def]
  simp only [univ_offDiag_nonempty, ↓reduceDIte]

theorem maxPenaltyGap_eq_sup' {Θ : Type*} [Fintype Θ] [Nontrivial Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxPenaltyGap Xi θ_p =
      (Finset.univ : Finset Θ).offDiag.sup' univ_offDiag_nonempty
        (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|) := by
  rw [maxPenaltyGap_def]
  simp only [univ_offDiag_nonempty, ↓reduceDIte]

theorem minPenaltyGap_le_abs_sub {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p i j : Θ) (hij : i ≠ j) :
    minPenaltyGap Xi θ_p ≤ |Xi θ_p i - Xi θ_p j| := by
  classical
  have hmem : (i, j) ∈ (Finset.univ : Finset Θ).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hne : (Finset.univ : Finset Θ).offDiag.Nonempty := ⟨(i, j), hmem⟩
  rw [minPenaltyGap_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|) hmem

theorem abs_sub_le_maxPenaltyGap {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p i j : Θ) (hij : i ≠ j) :
    |Xi θ_p i - Xi θ_p j| ≤ maxPenaltyGap Xi θ_p := by
  classical
  have hmem : (i, j) ∈ (Finset.univ : Finset Θ).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hne : (Finset.univ : Finset Θ).offDiag.Nonempty := ⟨(i, j), hmem⟩
  rw [maxPenaltyGap_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|) hmem

theorem minPenaltyGap_pos {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    0 < minPenaltyGap Xi θ_p := by
  classical
  have _ : Nonempty Θ := ⟨θ_p⟩
  have _ : Nontrivial Θ := hXi.nontrivial
  rw [minPenaltyGap_eq_inf', Finset.lt_inf'_iff]
  intro q hq
  exact abs_sub_pos.mpr
    ((hasUniquePenalties_iff Xi).mp huniq θ_p q.1 q.2 (Finset.mem_offDiag.mp hq).2.2)

theorem minPenaltyGap_le_maxPenaltyGap {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    minPenaltyGap Xi θ_p ≤ maxPenaltyGap Xi θ_p := by
  classical
  by_cases hne : (Finset.univ : Finset Θ).offDiag.Nonempty
  · obtain ⟨q, hq⟩ := hne
    exact (minPenaltyGap_le_abs_sub Xi θ_p q.1 q.2 (Finset.mem_offDiag.mp hq).2.2).trans
      (abs_sub_le_maxPenaltyGap Xi θ_p q.1 q.2 (Finset.mem_offDiag.mp hq).2.2)
  · simp [minPenaltyGap_def, maxPenaltyGap_def, hne]

theorem maxPenaltyGap_pos {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    0 < maxPenaltyGap Xi θ_p :=
  (minPenaltyGap_pos hXi huniq θ_p).trans_le (minPenaltyGap_le_maxPenaltyGap Xi θ_p)

theorem maxPenaltyGap_le_one {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    maxPenaltyGap Xi θ_p ≤ 1 := by
  by_cases hne : (Finset.univ : Finset Θ).offDiag.Nonempty
  · rw [maxPenaltyGap_def]
    simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun q _ ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith [hXi.entry_le_one θ_p q.1, hXi.entry_nonneg θ_p q.2]
    · linarith [hXi.entry_le_one θ_p q.2, hXi.entry_nonneg θ_p q.1]
  · simp [maxPenaltyGap_def, hne]

theorem classSubmodBound_mem_Ioc {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    0 < classSubmodBound Xi θ_p ∧ classSubmodBound Xi θ_p ≤ 1 := by
  have hmin := minPenaltyGap_pos hXi huniq θ_p
  have hmax := maxPenaltyGap_pos hXi huniq θ_p
  rw [classSubmodBound_def]
  exact ⟨div_pos hmin hmax, (div_le_one hmax).mpr (minPenaltyGap_le_maxPenaltyGap Xi θ_p)⟩

/-- Any strictly positive nested increment of `classUtility M Xi θ_p` lies between
`minPenaltyGap Xi θ_p` and `maxPenaltyGap Xi θ_p`. -/
private lemma classUtility_sub_bounds {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) {A B : Finset ι}
    (hAB : A ⊆ B) (hne : classUtility M Xi θ_p B - classUtility M Xi θ_p A ≠ 0) :
    0 < classUtility M Xi θ_p B - classUtility M Xi θ_p A ∧
      minPenaltyGap Xi θ_p ≤ classUtility M Xi θ_p B - classUtility M Xi θ_p A ∧
      classUtility M Xi θ_p B - classUtility M Xi θ_p A ≤ maxPenaltyGap Xi θ_p := by
  have hpos : 0 < classUtility M Xi θ_p B - classUtility M Xi θ_p A :=
    lt_of_le_of_ne (sub_nonneg.mpr (classUtility_mono M Xi θ_p hAB)) (Ne.symm hne)
  obtain ⟨θ_A, _, hmaxA⟩ :=
    Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p A) (fun θ_j ↦ Xi θ_p θ_j)
  obtain ⟨θ_B, _, hmaxB⟩ :=
    Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p B) (fun θ_j ↦ Xi θ_p θ_j)
  have hdiff : classUtility M Xi θ_p B - classUtility M Xi θ_p A = Xi θ_p θ_A - Xi θ_p θ_B := by
    rw [classUtility_apply, classUtility_apply, maxMisclassPenalty_apply, maxMisclassPenalty_apply,
      hmaxA, hmaxB]
    ring
  have hneΘ : θ_A ≠ θ_B := by
    intro heq
    rw [heq, sub_self] at hdiff
    exact hne hdiff
  have habs : |Xi θ_p θ_A - Xi θ_p θ_B| = classUtility M Xi θ_p B - classUtility M Xi θ_p A := by
    rw [← hdiff, abs_of_pos hpos]
  refine ⟨hpos, ?_, ?_⟩
  · rw [← habs]
    exact minPenaltyGap_le_abs_sub Xi θ_p θ_A θ_B hneΘ
  · rw [← habs]
    exact abs_sub_le_maxPenaltyGap Xi θ_p θ_A θ_B hneΘ

/-- Under unique per-row penalties, if adding each single source `a ∈ S` to `L` yields zero
marginal gain in `classUtility M Xi θ_p`, then adding all of `S` jointly to `L` also yields zero
gain. -/
theorem contractSetFn_classUtility_eq_zero_of_sum_marginalReturn_eq_zero
    {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι] [∀ i, Fintype (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (huniq : HasUniquePenalties Xi)
    (θ_p : Θ) (L S : Finset ι)
    (hsum : ∑ a ∈ S, marginalReturn (classUtility M Xi θ_p) a L = 0) :
    contractSetFn (classUtility M Xi θ_p) L S = 0 := by
  have hterm0 : ∀ a ∈ S, marginalReturn (classUtility M Xi θ_p) a L = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      (monotone_classUtility M Xi θ_p).marginalReturn_nonneg a L).mp hsum
  obtain ⟨θ_q, hθ_qL, hmaxL⟩ :=
    Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p L) (fun θ_j ↦ Xi θ_p θ_j)
  have hθ_q_mem_S : ∀ a ∈ S, θ_q ∈ M.obsEquivSet θ_p {a} := by
    intro a ha
    obtain ⟨θ_r, hθ_r_ins, hmax_ins⟩ :=
      Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p (insert a L)) (fun θ_j ↦ Xi θ_p θ_j)
    have hmr := hterm0 a ha
    rw [marginalReturn_def, classUtility_apply, classUtility_apply,
      maxMisclassPenalty_apply, maxMisclassPenalty_apply, hmax_ins, hmaxL] at hmr
    have heq_xi : Xi θ_p θ_r = Xi θ_p θ_q := by linarith
    have heq_θ : θ_r = θ_q := by
      by_contra hne
      exact (hasUniquePenalties_iff Xi).mp huniq θ_p θ_r θ_q hne heq_xi
    rw [heq_θ, M.mem_obsEquivSet_iff_forall_mem] at hθ_r_ins
    exact hθ_r_ins a (Finset.mem_insert_self a L)
  have hθ_q_union : θ_q ∈ M.obsEquivSet θ_p (S ∪ L) := by
    rw [M.mem_obsEquivSet_iff_forall_mem]
    intro s hs
    rcases Finset.mem_union.mp hs with hsS | hsL
    · exact hθ_q_mem_S s hsS
    · exact (M.mem_obsEquivSet_iff_forall_mem θ_p θ_q L).mp hθ_qL s hsL
  have hle1 : maxMisclassPenalty M Xi θ_p L ≤ maxMisclassPenalty M Xi θ_p (S ∪ L) := by
    rw [maxMisclassPenalty_apply, hmaxL, maxMisclassPenalty_apply]
    exact Finset.le_sup' (fun θ_j ↦ Xi θ_p θ_j) hθ_q_union
  have hle2 : maxMisclassPenalty M Xi θ_p (S ∪ L) ≤ maxMisclassPenalty M Xi θ_p L :=
    maxMisclassPenalty_antitone M Xi θ_p Finset.subset_union_right
  rw [contractSetFn_def, classUtility_apply, classUtility_apply]
  linarith

/-- Under unique per-row misclassification penalties, the submodularity ratio of `classUtility`
is at least `classSubmodBound Xi θ_p = minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p`. -/
theorem lma_approx_submod {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (huniq : HasUniquePenalties Xi) (θ_p : Θ) (U : Finset ι) (k : ℕ) :
    classSubmodBound Xi θ_p ≤ submodularityRatio (classUtility M Xi θ_p) U k := by
  have hbound := classSubmodBound_mem_Ioc hXi huniq θ_p
  refine le_submodularityRatio_of_le_one hbound.2 fun L S _ _ _ hcon0 ↦ ?_
  have hsum_ne : ∑ a ∈ S, marginalReturn (classUtility M Xi θ_p) a L ≠ 0 := fun hsum0 ↦
    hcon0 (contractSetFn_classUtility_eq_zero_of_sum_marginalReturn_eq_zero M huniq θ_p L S hsum0)
  obtain ⟨a₀, ha₀S, ha₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [marginalReturn_def] at ha₀_ne
  have ha₀_bds := classUtility_sub_bounds M Xi θ_p (Finset.subset_insert a₀ L) ha₀_ne
  have hsum_lb : minPenaltyGap Xi θ_p ≤
      ∑ a ∈ S, marginalReturn (classUtility M Xi θ_p) a L := by
    refine ha₀_bds.2.1.trans ?_
    rw [← marginalReturn_def]
    exact Finset.single_le_sum
      (fun a _ ↦ (monotone_classUtility M Xi θ_p).marginalReturn_nonneg a L) ha₀S
  rw [contractSetFn_def] at hcon0 ⊢
  have hcon_bds := classUtility_sub_bounds M Xi θ_p Finset.subset_union_right hcon0
  have hmin_pos := minPenaltyGap_pos hXi huniq θ_p
  have hmax_pos := maxPenaltyGap_pos hXi huniq θ_p
  rw [classSubmodBound_def, le_div_iff₀ hcon_bds.1]
  calc
    minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p *
        (classUtility M Xi θ_p (S ∪ L) - classUtility M Xi θ_p L)
      ≤ minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p * maxPenaltyGap Xi θ_p :=
        mul_le_mul_of_nonneg_left hcon_bds.2.2 (div_nonneg hmin_pos.le hmax_pos.le)
    _ = minPenaltyGap Xi θ_p := div_mul_cancel₀ _ hmax_pos.ne'
    _ ≤ ∑ a ∈ S, marginalReturn (classUtility M Xi θ_p) a L := hsum_lb

/-- Global submodularity-ratio specialization of `lma_approx_submod`. -/
theorem lma_approx_submod_global {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    classSubmodBound Xi θ_p ≤ globalSubmodularityRatio (classUtility M Xi θ_p) := by
  rw [globalSubmodularityRatio_apply]
  exact lma_approx_submod M hXi huniq θ_p Finset.univ (Fintype.card ι)

end PenaltyGapsAndLemma1

/-! ### 3. Curvature, Superadditivity, and Bipartite Bounds -/

section ClassRatioBounds

/-- Closed-form inverse generalized curvature bound
`1 - minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p` for hypothesis `θ_p`. -/
noncomputable def classInvCurvBound {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  1 - minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p

theorem classInvCurvBound_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classInvCurvBound Xi θ_p = 1 - minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p := by
  rfl

/-- Closed-form superadditivity-ratio lower bound
`(1 - max_j Xi_{p, j}) / (|D| * (1 - min_j Xi_{p, j}))` over domain `D`. -/
noncomputable def classSuperaddBound {Θ ι : Type*} [Fintype Θ] (D : Finset ι)
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ : Finset Θ).Nonempty then
    (1 - Finset.univ.sup' h (Xi θ_p)) / ((D.card : ℝ) * (1 - Finset.univ.inf' h (Xi θ_p)))
  else 0

theorem classSuperaddBound_def {Θ ι : Type*} [Fintype Θ] (D : Finset ι)
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classSuperaddBound D Xi θ_p =
      if h : (Finset.univ : Finset Θ).Nonempty then
        (1 - Finset.univ.sup' h (Xi θ_p)) / ((D.card : ℝ) * (1 - Finset.univ.inf' h (Xi θ_p)))
      else 0 := by
  rfl

/-- Closed-form bipartite subadditivity expression
`2 * (1 - max_j Xi_{p, j}) / (1 - min_j Xi_{p, j})` for hypothesis `θ_p`. -/
noncomputable def classBipartiteBound {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ : Finset Θ).Nonempty then
    2 * (1 - Finset.univ.sup' h (Xi θ_p)) / (1 - Finset.univ.inf' h (Xi θ_p))
  else 0

theorem classBipartiteBound_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    classBipartiteBound Xi θ_p =
      if h : (Finset.univ : Finset Θ).Nonempty then
        2 * (1 - Finset.univ.sup' h (Xi θ_p)) / (1 - Finset.univ.inf' h (Xi θ_p))
      else 0 := by
  rfl

/-- For any zero-diagonal nonnegative penalty matrix `Xi`, the row minimum over `Θ` is `0`. -/
theorem univ_inf'_penalty_eq_zero {Θ : Type*} [Fintype Θ] {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (h : (Finset.univ : Finset Θ).Nonempty) :
    Finset.univ.inf' h (Xi θ_p) = 0 := by
  apply le_antisymm
  · exact (Finset.inf'_le (Xi θ_p) (Finset.mem_univ θ_p)).trans_eq (hXi.diag_eq_zero θ_p)
  · exact Finset.le_inf' h _ fun j _ ↦ hXi.entry_nonneg θ_p j

/-- Under unique per-row penalties and active-marginal non-degeneracy on `D` (every element `i`
with nonzero marginal gain in `S ∪ V` also has nonzero marginal gain in `S`), the inverse
generalized curvature of `classUtility M Xi θ_p` over `D` is at most `classInvCurvBound Xi θ_p`. -/
theorem lma_ratios_invGenCurvature {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (huniq : HasUniquePenalties Xi) (θ_p : Θ) (D : Finset ι)
    (hact : ∀ S ⊆ D, ∀ V ⊆ D, ∀ i ∈ S \ V,
      classUtility M Xi θ_p (S ∪ V) ≠ classUtility M Xi θ_p ((S \ {i}) ∪ V) →
      classUtility M Xi θ_p S ≠ classUtility M Xi θ_p (S \ {i})) :
    Optimization.invGenCurvature (classUtility M Xi θ_p) D ≤ classInvCurvBound Xi θ_p := by
  have hbound := classSubmodBound_mem_Ioc hXi huniq θ_p
  have hcurv_nonneg : 0 ≤ classInvCurvBound Xi θ_p := by
    rw [classInvCurvBound_def, ← classSubmodBound_def]
    linarith [hbound.2]
  by_cases hne : (Optimization.activeInvCurvatureTriples (classUtility M Xi θ_p) D).Nonempty
  · rw [Optimization.invGenCurvature_def]
    simp only [hne, ↓reduceDIte, max_le_iff]
    refine ⟨hcurv_nonneg, Finset.sup'_le _ _ fun t ht ↦ ?_⟩
    rcases Optimization.mem_activeInvCurvatureTriples_iff.mp ht with ⟨hSD, hVD, hi, hden0⟩
    have hnum0 : classUtility M Xi θ_p t.1 - classUtility M Xi θ_p (t.1 \ {t.2.2}) ≠ 0 :=
      sub_ne_zero.mpr (hact t.1 hSD t.2.1 hVD t.2.2 hi (sub_ne_zero.mp hden0))
    have hnum_bds := classUtility_sub_bounds M Xi θ_p Finset.sdiff_subset hnum0
    have hden_bds := classUtility_sub_bounds M Xi θ_p
      (Finset.union_subset_union_left Finset.sdiff_subset) hden0
    have hmin_pos := minPenaltyGap_pos hXi huniq θ_p
    have hmax_pos := maxPenaltyGap_pos hXi huniq θ_p
    rw [classInvCurvBound_def]
    suffices hle : minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p ≤
        (classUtility M Xi θ_p t.1 - classUtility M Xi θ_p (t.1 \ {t.2.2})) /
          (classUtility M Xi θ_p (t.1 ∪ t.2.1) -
            classUtility M Xi θ_p ((t.1 \ {t.2.2}) ∪ t.2.1)) by
      linarith
    rw [le_div_iff₀ hden_bds.1]
    calc
      minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p *
          (classUtility M Xi θ_p (t.1 ∪ t.2.1) -
            classUtility M Xi θ_p ((t.1 \ {t.2.2}) ∪ t.2.1))
        ≤ minPenaltyGap Xi θ_p / maxPenaltyGap Xi θ_p * maxPenaltyGap Xi θ_p :=
          mul_le_mul_of_nonneg_left hden_bds.2.2 (div_nonneg hmin_pos.le hmax_pos.le)
      _ = minPenaltyGap Xi θ_p := div_mul_cancel₀ _ hmax_pos.ne'
      _ ≤ classUtility M Xi θ_p t.1 - classUtility M Xi θ_p (t.1 \ {t.2.2}) := hnum_bds.2.1
  · rw [Optimization.invGenCurvature_def]
    simp only [hne, ↓reduceDIte]
    exact hcurv_nonneg

/-- Over any nonempty source domain `D`, the superadditivity ratio of `classUtility M Xi θ_p` is
at least `classSuperaddBound D Xi θ_p`. -/
theorem lma_ratios_superadditivity {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (θ_p : Θ) {D : Finset ι} (hD : D.Nonempty) :
    classSuperaddBound D Xi θ_p ≤
      Optimization.superadditivityRatio (classUtility M Xi θ_p) D := by
  have hneΘ : (Finset.univ : Finset Θ).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
  have hinf0 : Finset.univ.inf' hneΘ (Xi θ_p) = 0 := univ_inf'_penalty_eq_zero hXi θ_p hneΘ
  have hsup_le_one : Finset.univ.sup' hneΘ (Xi θ_p) ≤ 1 :=
    Finset.sup'_le _ _ fun j _ ↦ hXi.entry_le_one θ_p j
  have hsup_nonneg : 0 ≤ Finset.univ.sup' hneΘ (Xi θ_p) :=
    (hXi.diag_eq_zero θ_p).symm.trans_le (Finset.le_sup' (Xi θ_p) (Finset.mem_univ θ_p))
  have hDpos : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hb_le_one : classSuperaddBound D Xi θ_p ≤ 1 := by
    rw [classSuperaddBound_def]
    simp only [hneΘ, ↓reduceDIte, hinf0, sub_zero, mul_one]
    refine (div_le_one (by linarith)).mpr ?_
    linarith
  by_cases hne : (Optimization.activeSuperadditivitySets (classUtility M Xi θ_p) D).Nonempty
  · rw [Optimization.superadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨hb_le_one, fun S hS ↦ ?_⟩
    rcases Optimization.mem_activeSuperadditivitySets_iff.mp hS with ⟨hSD, hsum0⟩
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, classUtility M Xi θ_p {i} :=
      Finset.sum_nonneg fun i _ ↦ classUtility_nonneg M hXi θ_p {i}
    have hsum_pos : 0 < ∑ i ∈ S, classUtility M Xi θ_p {i} :=
      lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0)
    have hsum_ub : ∑ i ∈ S, classUtility M Xi θ_p {i} ≤
        (D.card : ℝ) * (1 - Finset.univ.inf' hneΘ (Xi θ_p)) := by
      rw [hinf0, sub_zero, mul_one]
      calc
        ∑ i ∈ S, classUtility M Xi θ_p {i} ≤ ∑ _i ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ classUtility_le_one M hXi θ_p {i}
        _ = (S.card : ℝ) := by simp
        _ ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_le_card hSD
    have hfS_lb : 1 - Finset.univ.sup' hneΘ (Xi θ_p) ≤ classUtility M Xi θ_p S := by
      rw [classUtility_apply, maxMisclassPenalty_apply]
      refine sub_le_sub_left ?_ 1
      exact Finset.sup'_mono (Xi θ_p) (Finset.subset_univ _) (M.obsEquivSet_nonempty θ_p S)
    have hden_pos : 0 < (D.card : ℝ) * (1 - Finset.univ.inf' hneΘ (Xi θ_p)) := by
      rw [hinf0, sub_zero, mul_one]
      linarith
    rw [classSuperaddBound_def]
    simp only [hneΘ, ↓reduceDIte]
    rw [le_div_iff₀ hsum_pos]
    calc
      (1 - Finset.univ.sup' hneΘ (Xi θ_p)) /
          ((D.card : ℝ) * (1 - Finset.univ.inf' hneΘ (Xi θ_p))) *
          ∑ i ∈ S, classUtility M Xi θ_p {i}
        ≤ (1 - Finset.univ.sup' hneΘ (Xi θ_p)) /
            ((D.card : ℝ) * (1 - Finset.univ.inf' hneΘ (Xi θ_p))) *
            ((D.card : ℝ) * (1 - Finset.univ.inf' hneΘ (Xi θ_p))) :=
          mul_le_mul_of_nonneg_left hsum_ub (div_nonneg (by linarith) hden_pos.le)
      _ = 1 - Finset.univ.sup' hneΘ (Xi θ_p) := div_mul_cancel₀ _ hden_pos.ne'
      _ ≤ classUtility M Xi θ_p S := hfS_lb
  · rw [Optimization.superadditivityRatio_def]
    simp only [hne, ↓reduceDIte]
    exact hb_le_one

/-- Clipped bipartite subadditivity-ratio lower bound `min 1 (classBipartiteBound Xi θ_p)` for
`classUtility M Xi θ_p` over `D`. -/
theorem lma_ratios_bipartite {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (θ_p : Θ) (D : Finset ι) :
    min 1 (classBipartiteBound Xi θ_p) ≤
      Optimization.bipartiteSubadditivityRatio (classUtility M Xi θ_p) D := by
  have hneΘ : (Finset.univ : Finset Θ).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
  have hinf0 : Finset.univ.inf' hneΘ (Xi θ_p) = 0 := univ_inf'_penalty_eq_zero hXi θ_p hneΘ
  have hsup_le_one : Finset.univ.sup' hneΘ (Xi θ_p) ≤ 1 :=
    Finset.sup'_le _ _ fun j _ ↦ hXi.entry_le_one θ_p j
  by_cases hne : (Optimization.activeBipartitePairs (classUtility M Xi θ_p) D).Nonempty
  · rw [Optimization.bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨min_le_left _ _, fun p hp ↦ (min_le_right _ _).trans ?_⟩
    rcases Optimization.mem_activeBipartitePairs_iff.mp hp with ⟨_, _, _, hAB0⟩
    have hAB_pos : 0 < classUtility M Xi θ_p (p.1 ∪ p.2) :=
      lt_of_le_of_ne (classUtility_nonneg M hXi θ_p (p.1 ∪ p.2)) (Ne.symm hAB0)
    have hfA_lb : 1 - Finset.univ.sup' hneΘ (Xi θ_p) ≤ classUtility M Xi θ_p p.1 := by
      rw [classUtility_apply, maxMisclassPenalty_apply]
      exact sub_le_sub_left
        (Finset.sup'_mono (Xi θ_p) (Finset.subset_univ _) (M.obsEquivSet_nonempty θ_p p.1)) 1
    have hfB_lb : 1 - Finset.univ.sup' hneΘ (Xi θ_p) ≤ classUtility M Xi θ_p p.2 := by
      rw [classUtility_apply, maxMisclassPenalty_apply]
      exact sub_le_sub_left
        (Finset.sup'_mono (Xi θ_p) (Finset.subset_univ _) (M.obsEquivSet_nonempty θ_p p.2)) 1
    have hfAB_ub : classUtility M Xi θ_p (p.1 ∪ p.2) ≤ 1 :=
      classUtility_le_one M hXi θ_p (p.1 ∪ p.2)
    rw [classBipartiteBound_def]
    simp only [hneΘ, ↓reduceDIte, hinf0, sub_zero, div_one]
    rw [le_div_iff₀ hAB_pos]
    calc
      2 * (1 - Finset.univ.sup' hneΘ (Xi θ_p)) * classUtility M Xi θ_p (p.1 ∪ p.2)
        ≤ 2 * (1 - Finset.univ.sup' hneΘ (Xi θ_p)) * 1 :=
          mul_le_mul_of_nonneg_left hfAB_ub (by linarith)
      _ ≤ classUtility M Xi θ_p p.1 + classUtility M Xi θ_p p.2 := by linarith
  · rw [Optimization.bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte]
    exact min_le_left _ _

/-- Under the penalty-row condition `2 * (1 - max_j Xi_{p, j}) ≤ 1 - min_j Xi_{p, j}`, the
unclipped expression `classBipartiteBound Xi θ_p` is at most `1` and lower-bounds
`bipartiteSubadditivityRatio (classUtility M Xi θ_p) D`. -/
theorem remark_kappa {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (θ_p : Θ) (D : Finset ι)
    (hpen : 2 * (1 - Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (Xi θ_p)) ≤
      1 - Finset.univ.inf' ⟨θ_p, Finset.mem_univ θ_p⟩ (Xi θ_p)) :
    classBipartiteBound Xi θ_p ≤ 1 ∧
      classBipartiteBound Xi θ_p ≤
        Optimization.bipartiteSubadditivityRatio (classUtility M Xi θ_p) D := by
  have hneΘ : (Finset.univ : Finset Θ).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
  have hinf0 : Finset.univ.inf' hneΘ (Xi θ_p) = 0 := univ_inf'_penalty_eq_zero hXi θ_p hneΘ
  have hle1 : classBipartiteBound Xi θ_p ≤ 1 := by
    rw [classBipartiteBound_def]
    simp only [hneΘ, ↓reduceDIte, hinf0] at hpen ⊢
    linarith
  refine ⟨hle1, ?_⟩
  have hmin : min 1 (classBipartiteBound Xi θ_p) = classBipartiteBound Xi θ_p :=
    min_eq_right hle1
  rw [← hmin]
  exact lma_ratios_bipartite M hXi θ_p D

/-- Unconditional subadditivity of `classUtility M Xi θ_p` across arbitrary source subsets
`A, B`. -/
theorem classUtility_subadditive {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (θ_p : Θ) (A B : Finset ι) :
    classUtility M Xi θ_p (A ∪ B) ≤
      classUtility M Xi θ_p A + classUtility M Xi θ_p B := by
  classical
  obtain ⟨θ_a, hθ_aA, hmaxA⟩ :=
    Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p A) (fun θ_j ↦ Xi θ_p θ_j)
  obtain ⟨θ_b, hθ_bB, hmaxB⟩ :=
    Finset.exists_mem_eq_sup' (M.obsEquivSet_nonempty θ_p B) (fun θ_j ↦ Xi θ_p θ_j)
  by_cases hab : θ_a = θ_b
  · have hmemAB : θ_a ∈ M.obsEquivSet θ_p (A ∪ B) := by
      rw [M.obsEquivSet_union]
      exact Finset.mem_inter.mpr ⟨hθ_aA, hab ▸ hθ_bB⟩
    have hle_max : Xi θ_p θ_a ≤ maxMisclassPenalty M Xi θ_p (A ∪ B) := by
      rw [maxMisclassPenalty_apply]
      exact Finset.le_sup' (fun θ_j ↦ Xi θ_p θ_j) hmemAB
    have hfB_nonneg : 0 ≤ classUtility M Xi θ_p B := classUtility_nonneg M hXi θ_p B
    rw [classUtility_apply M Xi θ_p (A ∪ B), classUtility_apply M Xi θ_p A,
      maxMisclassPenalty_apply M Xi θ_p A, hmaxA]
    linarith
  · have hpair_sum : Xi θ_p θ_a + Xi θ_p θ_b ≤ 1 := by
      rw [← Finset.sum_pair hab, ← hXi.row_sum_eq_one θ_p]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ hXi.entry_nonneg θ_p j
    have hfAB_le : classUtility M Xi θ_p (A ∪ B) ≤ 1 := classUtility_le_one M hXi θ_p (A ∪ B)
    rw [classUtility_apply M Xi θ_p A, classUtility_apply M Xi θ_p B,
      maxMisclassPenalty_apply M Xi θ_p A, maxMisclassPenalty_apply M Xi θ_p B, hmaxA, hmaxB]
    linarith

/-- For every row-stochastic zero-diagonal penalty matrix `Xi`, the bipartite subadditivity ratio
of `classUtility M Xi θ_p` is identically `1` on every domain `D`. -/
theorem bipartiteSubadditivityRatio_classUtility_eq_one {Θ ι : Type*} {O : ι → Type*}
    [Fintype Θ] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (θ_p : Θ) (D : Finset ι) :
    Optimization.bipartiteSubadditivityRatio (classUtility M Xi θ_p) D = 1 := by
  apply le_antisymm (Optimization.bipartiteSubadditivityRatio_le_one _ D)
  by_cases hne : (Optimization.activeBipartitePairs (classUtility M Xi θ_p) D).Nonempty
  · rw [Optimization.bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨le_rfl, fun p hp ↦ ?_⟩
    rcases Optimization.mem_activeBipartitePairs_iff.mp hp with ⟨_, _, _, hAB0⟩
    have hAB_pos : 0 < classUtility M Xi θ_p (p.1 ∪ p.2) :=
      lt_of_le_of_ne (classUtility_nonneg M hXi θ_p (p.1 ∪ p.2)) (Ne.symm hAB0)
    rw [le_div_iff₀ hAB_pos, one_mul]
    exact classUtility_subadditive M hXi θ_p p.1 p.2
  · simp [Optimization.bipartiteSubadditivityRatio_def, hne]

/-- For every row-stochastic zero-diagonal penalty matrix `Xi`, the bipartite subadditivity ratio
of the aggregate R-MPIS objective `rmpisObjective M Xi` is identically `1` on every domain `D`. -/
theorem bipartiteSubadditivityRatio_rmpisObjective_eq_one {Θ ι : Type*} {O : ι → Type*}
    [Fintype Θ] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (D : Finset ι) :
    Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D = 1 := by
  apply le_antisymm (Optimization.bipartiteSubadditivityRatio_le_one _ D)
  by_cases hne : (Optimization.activeBipartitePairs (rmpisObjective M Xi) D).Nonempty
  · rw [Optimization.bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨le_rfl, fun p hp ↦ ?_⟩
    rcases Optimization.mem_activeBipartitePairs_iff.mp hp with ⟨_, _, _, hAB0⟩
    have hAB_pos : 0 < rmpisObjective M Xi (p.1 ∪ p.2) :=
      lt_of_le_of_ne (rmpisObjective_nonneg M hXi (p.1 ∪ p.2)) (Ne.symm hAB0)
    rw [le_div_iff₀ hAB_pos, one_mul, rmpisObjective_apply, rmpisObjective_apply,
      rmpisObjective_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun θ_p _ ↦ classUtility_subadditive M hXi θ_p p.1 p.2
  · simp [Optimization.bipartiteSubadditivityRatio_def, hne]

end ClassRatioBounds

/-! ### 4. Aggregate Ratios of the R-MPIS Objective -/

section OverallRatios

/-- The inverse generalized curvature of `rmpisObjective M Xi` over `D` is at most the maximum
per-hypothesis inverse generalized curvature over `Θ`. -/
theorem prop_overall_invGenCurvature {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Nonempty Θ]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (D : Finset ι) :
    Optimization.invGenCurvature (rmpisObjective M Xi) D ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.invGenCurvature (classUtility M Xi θ_p) D) := by
  rw [rmpisObjective_def]
  exact Optimization.invGenCurvature_sum_le Finset.univ Finset.univ_nonempty
    (fun θ_p ↦ classUtility M Xi θ_p) (fun θ_p _ ↦ monotone_classUtility M Xi θ_p) D

/-- The superadditivity ratio of `rmpisObjective M Xi` over `D` is at least the minimum
per-hypothesis superadditivity ratio over `Θ`. -/
theorem prop_overall_superadditivity {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Nonempty Θ]
    [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (D : Finset ι) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.superadditivityRatio (classUtility M Xi θ_p) D) ≤
      Optimization.superadditivityRatio (rmpisObjective M Xi) D := by
  rw [rmpisObjective_def]
  exact Optimization.le_superadditivityRatio_sum Finset.univ Finset.univ_nonempty
    (fun θ_p ↦ classUtility M Xi θ_p) (fun θ_p _ S _ ↦ classUtility_nonneg M hXi θ_p S)

/-- The bipartite subadditivity ratio of `rmpisObjective M Xi` over `D` is at least the minimum
per-hypothesis bipartite subadditivity ratio over `Θ`. -/
theorem prop_overall_bipartite {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Nonempty Θ]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (D : Finset ι) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.bipartiteSubadditivityRatio (classUtility M Xi θ_p) D) ≤
      Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D := by
  rw [rmpisObjective_def]
  exact Optimization.le_bipartiteSubadditivityRatio_sum Finset.univ Finset.univ_nonempty
    (fun θ_p ↦ classUtility M Xi θ_p) (fun θ_p _ S _ ↦ classUtility_nonneg M hXi θ_p S)

/-- For `1 ≤ k`, the submodularity ratio of `rmpisObjective M Xi` with respect to `(U, k)` is at
least the minimum per-hypothesis submodularity ratio over `Θ`. -/
theorem prop_overall_submodularityRatio {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Nonempty Θ]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (U : Finset ι) {k : ℕ} (hk : 1 ≤ k) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ submodularityRatio (classUtility M Xi θ_p) U k) ≤
      submodularityRatio (rmpisObjective M Xi) U k := by
  rw [rmpisObjective_def]
  exact Optimization.le_submodularityRatio_sum Finset.univ Finset.univ_nonempty
    (fun θ_p ↦ classUtility M Xi θ_p) (fun θ_p _ ↦ monotone_classUtility M Xi θ_p) U hk

/-- Global submodularity-ratio aggregation bound for `rmpisObjective M Xi`. -/
theorem prop_overall_globalSubmodularityRatio {Θ ι : Type*} {O : ι → Type*}
    [Fintype Θ] [Nonempty Θ] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ globalSubmodularityRatio (classUtility M Xi θ_p)) ≤
      globalSubmodularityRatio (rmpisObjective M Xi) := by
  by_cases hι : Nonempty ι
  · simp only [globalSubmodularityRatio_apply]
    exact prop_overall_submodularityRatio M Xi Finset.univ Fintype.card_pos
  · rw [not_nonempty_iff] at hι
    have hempty : ∀ f : Finset ι → ℝ, globalSubmodularityRatio f = 1 := by
      intro f
      rw [globalSubmodularityRatio_apply]
      apply submodularityRatio_of_active_empty
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases mem_activeSubmodularPairs_iff.mp hp with ⟨_, _, _, hcon⟩
      rw [Finset.eq_empty_of_isEmpty p.2, contractSetFn_empty_right] at hcon
      exact hcon rfl
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    exact (Finset.inf'_le (fun θ_p ↦ globalSubmodularityRatio (classUtility M Xi θ_p))
      (Finset.mem_univ θ₀)).trans_eq (by rw [hempty, hempty])

end OverallRatios

/-! ### 5. Genuine-Carrier Counterexamples (`Fin 3`, `Fin 2`) for Section 3.1 Errata -/

section Counterexamples

/-- Three-hypothesis row-stochastic misclassification penalty matrix with unique per-row penalties
`0`, `1 / 3`, and `2 / 3`. -/
noncomputable def threeHypPenaltyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦
    match i.val, j.val with
    | 0, 0 => 0
    | 0, 1 => 1 / 3
    | 0, 2 => 2 / 3
    | 1, 0 => 1 / 3
    | 1, 1 => 0
    | 1, 2 => 2 / 3
    | 2, 0 => 1 / 3
    | 2, 1 => 2 / 3
    | _, _ => 0

theorem threeHypPenaltyMatrix_def (i j : Fin 3) :
    threeHypPenaltyMatrix i j =
      match i.val, j.val with
      | 0, 0 => 0
      | 0, 1 => 1 / 3
      | 0, 2 => 2 / 3
      | 1, 0 => 1 / 3
      | 1, 1 => 0
      | 1, 2 => 2 / 3
      | 2, 0 => 1 / 3
      | 2, 1 => 2 / 3
      | _, _ => 0 := by
  rfl

/-- Marginal conditional likelihood table for the two-sensor binary-observation benchmark model
over `Fin 3`. -/
noncomputable def twoSensorLik (i : Fin 2) (θ : Fin 3) (o : Fin 2) : ℝ :=
  match i.val, θ.val, o.val with
  | 0, 1, 0 => 1 / 4
  | 0, 1, 1 => 3 / 4
  | 1, 2, 0 => 1 / 4
  | 1, 2, 1 => 3 / 4
  | _, _, _ => 1 / 2

theorem twoSensorLik_def (i : Fin 2) (θ : Fin 3) (o : Fin 2) :
    twoSensorLik i θ o =
      match i.val, θ.val, o.val with
      | 0, 1, 0 => 1 / 4
      | 0, 1, 1 => 3 / 4
      | 1, 2, 0 => 1 / 4
      | 1, 2, 1 => 3 / 4
      | _, _, _ => 1 / 2 := by
  rfl

/-- Two-sensor binary-observation statistical model over `Fin 3` in which sensor `0` distinguishes
hypothesis `1` from `{0, 2}` and sensor `1` distinguishes hypothesis `2` from `{0, 1}`. -/
noncomputable def twoSensorObsModel : ObservationModel (Fin 3) (Fin 2) (fun _ ↦ Fin 2) where
  lik := twoSensorLik
  lik_pos i θ o := by
    fin_cases i <;> fin_cases θ <;> fin_cases o <;> norm_num [twoSensorLik]
  sum_lik_eq_one i θ := by
    fin_cases i <;> fin_cases θ <;> norm_num [Fin.sum_univ_two, twoSensorLik]

theorem twoSensorObsModel_lik : twoSensorObsModel.lik = twoSensorLik := by rfl

theorem isPenaltyMatrix_threeHypPenaltyMatrix : IsPenaltyMatrix threeHypPenaltyMatrix := by
  rw [isPenaltyMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [threeHypPenaltyMatrix]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, threeHypPenaltyMatrix]
  · fin_cases i <;> norm_num [threeHypPenaltyMatrix]

theorem hasUniquePenalties_threeHypPenaltyMatrix : HasUniquePenalties threeHypPenaltyMatrix := by
  rw [hasUniquePenalties_iff]
  intro p i j hij
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    (try exact absurd rfl hij) <;> norm_num [threeHypPenaltyMatrix]

private lemma sup'_univ_fin_three (f : Fin 3 → ℝ) (h : (Finset.univ : Finset (Fin 3)).Nonempty) :
    (Finset.univ : Finset (Fin 3)).sup' h f = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    fin_cases x
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2)))

private lemma sup'_threeHyp (θ_p : Fin 3) (h : (Finset.univ : Finset (Fin 3)).Nonempty) :
    (Finset.univ : Finset (Fin 3)).sup' h (fun j ↦ threeHypPenaltyMatrix θ_p j) = 2 / 3 := by
  rw [sup'_univ_fin_three]
  fin_cases θ_p <;> norm_num [threeHypPenaltyMatrix]

/-- Every row of `threeHypPenaltyMatrix` satisfies the penalty condition
`2 * (1 - max_j Xi_{p, j}) ≤ 1 - min_j Xi_{p, j}`. -/
theorem remark_kappa_cond_threeHypPenaltyMatrix (θ_p : Fin 3) :
    2 * (1 - Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p)) ≤
      1 - Finset.univ.inf' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p) := by
  have hinf : Finset.univ.inf' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p) = 0 :=
    univ_inf'_penalty_eq_zero isPenaltyMatrix_threeHypPenaltyMatrix θ_p _
  have hsup : Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p) = 2 / 3 :=
    sup'_threeHyp θ_p _
  rw [hinf, hsup]
  norm_num

private lemma minPenaltyGap_threeHyp (θ_p : Fin 3) :
    minPenaltyGap threeHypPenaltyMatrix θ_p = 1 / 3 := by
  apply le_antisymm
  · fin_cases θ_p
    · exact (minPenaltyGap_le_abs_sub threeHypPenaltyMatrix 0 0 1 (by decide)).trans_eq
        (by norm_num [threeHypPenaltyMatrix])
    · exact (minPenaltyGap_le_abs_sub threeHypPenaltyMatrix 1 1 0 (by decide)).trans_eq
        (by norm_num [threeHypPenaltyMatrix])
    · exact (minPenaltyGap_le_abs_sub threeHypPenaltyMatrix 2 2 0 (by decide)).trans_eq
        (by norm_num [threeHypPenaltyMatrix])
  · rw [minPenaltyGap_eq_inf']
    refine Finset.le_inf' _ _ fun q hq ↦ ?_
    have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    rcases q with ⟨i, j⟩
    fin_cases θ_p <;> fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hne) <;> norm_num [threeHypPenaltyMatrix]

private lemma maxPenaltyGap_threeHyp (θ_p : Fin 3) :
    maxPenaltyGap threeHypPenaltyMatrix θ_p = 2 / 3 := by
  apply le_antisymm
  · rw [maxPenaltyGap_eq_sup']
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rcases q with ⟨i, j⟩
    fin_cases θ_p <;> fin_cases i <;> fin_cases j <;> norm_num [threeHypPenaltyMatrix]
  · fin_cases θ_p
    · exact le_trans (by norm_num [threeHypPenaltyMatrix])
        (abs_sub_le_maxPenaltyGap threeHypPenaltyMatrix 0 0 2 (by decide))
    · exact le_trans (by norm_num [threeHypPenaltyMatrix])
        (abs_sub_le_maxPenaltyGap threeHypPenaltyMatrix 1 1 2 (by decide))
    · exact le_trans (by norm_num [threeHypPenaltyMatrix])
        (abs_sub_le_maxPenaltyGap threeHypPenaltyMatrix 2 2 1 (by decide))

private lemma obsEquivSet_twoSensor_s0 :
    twoSensorObsModel.obsEquivSet 0 {0} = ({0, 2} : Finset (Fin 3)) ∧
      twoSensorObsModel.obsEquivSet 1 {0} = ({1} : Finset (Fin 3)) ∧
      twoSensorObsModel.obsEquivSet 2 {0} = ({0, 2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext θ; rw [twoSensorObsModel.mem_obsEquivSet_singleton_iff];
      fin_cases θ <;> simp [twoSensorObsModel_lik, twoSensorLik, Fin.forall_fin_two])

private lemma obsEquivSet_twoSensor_s1 :
    twoSensorObsModel.obsEquivSet 0 {1} = ({0, 1} : Finset (Fin 3)) ∧
      twoSensorObsModel.obsEquivSet 1 {1} = ({0, 1} : Finset (Fin 3)) ∧
      twoSensorObsModel.obsEquivSet 2 {1} = ({2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext θ; rw [twoSensorObsModel.mem_obsEquivSet_singleton_iff];
      fin_cases θ <;> simp [twoSensorObsModel_lik, twoSensorLik, Fin.forall_fin_two])

private lemma fin_two_univ_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

private lemma fin_two_finset_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  revert S; decide

private lemma sup'_pair_eq_max {α : Type*} [DecidableEq α] (a b : α) (f : α → ℝ)
    (h : ({a, b} : Finset α).Nonempty) :
    ({a, b} : Finset α).sup' h f = max (f a) (f b) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_max_left _ _
    · rw [Finset.mem_singleton.mp hx']
      exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (by simp)) (Finset.le_sup' f (by simp))

private lemma classUtility_twoSensor_zero :
    classUtility twoSensorObsModel threeHypPenaltyMatrix 0 ∅ = 1 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 0 {0} = 1 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 0 {1} = 2 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 0 Finset.univ = 1 := by
  have huniv : twoSensorObsModel.obsEquivSet 0 Finset.univ = {0} := by
    rw [fin_two_univ_eq, ← Finset.singleton_union, twoSensorObsModel.obsEquivSet_union,
      obsEquivSet_twoSensor_s0.1, obsEquivSet_twoSensor_s1.1]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [classUtility_apply, maxMisclassPenalty_apply, twoSensorObsModel.obsEquivSet_empty,
      sup'_threeHyp]
    norm_num
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s0.1,
      sup'_pair_eq_max]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s1.1,
      sup'_pair_eq_max]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, huniv, Finset.sup'_singleton]
    norm_num [threeHypPenaltyMatrix]

private lemma classUtility_twoSensor_one :
    classUtility twoSensorObsModel threeHypPenaltyMatrix 1 ∅ = 1 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 1 {0} = 1 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 1 {1} = 2 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 1 Finset.univ = 1 := by
  have huniv : twoSensorObsModel.obsEquivSet 1 Finset.univ = {1} := by
    rw [fin_two_univ_eq, ← Finset.singleton_union, twoSensorObsModel.obsEquivSet_union,
      obsEquivSet_twoSensor_s0.2.1, obsEquivSet_twoSensor_s1.2.1]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [classUtility_apply, maxMisclassPenalty_apply, twoSensorObsModel.obsEquivSet_empty,
      sup'_threeHyp]
    norm_num
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s0.2.1,
      Finset.sup'_singleton]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s1.2.1,
      sup'_pair_eq_max]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, huniv, Finset.sup'_singleton]
    norm_num [threeHypPenaltyMatrix]

private lemma classUtility_twoSensor_two :
    classUtility twoSensorObsModel threeHypPenaltyMatrix 2 ∅ = 1 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 2 {0} = 2 / 3 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 2 {1} = 1 ∧
      classUtility twoSensorObsModel threeHypPenaltyMatrix 2 Finset.univ = 1 := by
  have huniv : twoSensorObsModel.obsEquivSet 2 Finset.univ = {2} := by
    rw [fin_two_univ_eq, ← Finset.singleton_union, twoSensorObsModel.obsEquivSet_union,
      obsEquivSet_twoSensor_s0.2.2, obsEquivSet_twoSensor_s1.2.2]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [classUtility_apply, maxMisclassPenalty_apply, twoSensorObsModel.obsEquivSet_empty,
      sup'_threeHyp]
    norm_num
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s0.2.2,
      sup'_pair_eq_max]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, obsEquivSet_twoSensor_s1.2.2,
      Finset.sup'_singleton]
    norm_num [threeHypPenaltyMatrix]
  · simp only [classUtility_apply, maxMisclassPenalty_apply, huniv, Finset.sup'_singleton]
    norm_num [threeHypPenaltyMatrix]

private lemma rmpisObjective_twoSensor :
    rmpisObjective twoSensorObsModel threeHypPenaltyMatrix ∅ = 1 ∧
      rmpisObjective twoSensorObsModel threeHypPenaltyMatrix {0} = 2 ∧
      rmpisObjective twoSensorObsModel threeHypPenaltyMatrix {1} = 7 / 3 ∧
      rmpisObjective twoSensorObsModel threeHypPenaltyMatrix Finset.univ = 3 := by
  have h0 := classUtility_twoSensor_zero
  have h1 := classUtility_twoSensor_one
  have h2 := classUtility_twoSensor_two
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [rmpisObjective_apply, Fin.sum_univ_three, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2] <;>
    norm_num

/-- Every set function on `Fin 2` satisfying `g univ + g ∅ ≤ g {0} + g {1}` is submodular. -/
private lemma isSubmodular_fin_two_of_le {g : Finset (Fin 2) → ℝ}
    (hle : g Finset.univ + g ∅ ≤ g {0} + g {1}) :
    TauCeti.IsSubmodular g := by
  rw [← isSubmodularOver_univ_iff, isSubmodularOver_iff_pair_sub isLowerSet_univ]
  intro S i j hiS hjS hij _
  have hS : S = ∅ := by
    revert S i j hiS hjS hij
    decide
  subst hS
  have h01 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
  have h10 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
  clear hiS hjS
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · refine ⟨fun h _ ↦ absurd rfl h, fun _ _ ↦ ?_⟩
    change g (insert 1 {0}) - g {1} ≤ g {0} - g ∅
    rw [h01]
    linarith
  · refine ⟨fun _ _ ↦ ?_, fun h _ ↦ absurd rfl h⟩
    change g (insert 0 {1}) - g {0} ≤ g {1} - g ∅
    rw [h10]
    linarith

/-- Any monotone submodular set function has inverse generalized curvature `0`. -/
private lemma invGenCurvature_eq_zero_of_isSubmodular {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) (D : Finset E) :
    Optimization.invGenCurvature g D = 0 := by
  apply le_antisymm _ (Optimization.invGenCurvature_nonneg g D)
  by_cases hne : (Optimization.activeInvCurvatureTriples g D).Nonempty
  · rw [Optimization.invGenCurvature_def]
    simp only [hne, ↓reduceDIte, max_le_iff, le_refl, true_and]
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rcases Optimization.mem_activeInvCurvatureTriples_iff.mp ht with ⟨_, _, hi, hden0⟩
    rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiV⟩
    have hden_pos : 0 < g (t.1 ∪ t.2.1) - g ((t.1 \ {t.2.2}) ∪ t.2.1) :=
      lt_of_le_of_ne
        (sub_nonneg.mpr (hg_mono (Finset.union_subset_union_left Finset.sdiff_subset)))
        (Ne.symm hden0)
    have hi_not : t.2.2 ∉ (t.1 \ {t.2.2}) ∪ t.2.1 := by simp [hiV]
    have hmr := hg_sub.marginalReturn_le_of_subset
      (Finset.subset_union_left : t.1 \ {t.2.2} ⊆ (t.1 \ {t.2.2}) ∪ t.2.1) hi_not
    have hins1 : insert t.2.2 (t.1 \ {t.2.2}) = t.1 := Finset.insert_sdiff_self_of_mem hiS
    have hins2 : insert t.2.2 ((t.1 \ {t.2.2}) ∪ t.2.1) = t.1 ∪ t.2.1 := by
      rw [← Finset.insert_union, hins1]
    rw [marginalReturn_def, marginalReturn_def, hins1, hins2] at hmr
    have hdiv : 1 ≤ (g t.1 - g (t.1 \ {t.2.2})) /
        (g (t.1 ∪ t.2.1) - g ((t.1 \ {t.2.2}) ∪ t.2.1)) :=
      (one_le_div hden_pos).mpr hmr
    linarith
  · simp [Optimization.invGenCurvature_def, hne]

/-- Exact formula for `superadditivityRatio` on `Finset.univ : Finset (Fin 2)` when singleton
values are strictly positive. -/
private lemma superadditivityRatio_fin_two {g : Finset (Fin 2) → ℝ}
    (hg0 : 0 < g {0}) (hg1 : 0 < g {1}) :
    Optimization.superadditivityRatio g Finset.univ =
      min 1 (g Finset.univ / (g {0} + g {1})) := by
  have hsum_univ : ∑ i ∈ (Finset.univ : Finset (Fin 2)), g {i} = g {0} + g {1} :=
    Fin.sum_univ_two fun i ↦ g {i}
  have hmem_univ : (Finset.univ : Finset (Fin 2)) ∈
      Optimization.activeSuperadditivitySets g Finset.univ := by
    rw [Optimization.mem_activeSuperadditivitySets_iff, hsum_univ]
    exact ⟨Finset.subset_univ _, (add_pos hg0 hg1).ne'⟩
  have hne : (Optimization.activeSuperadditivitySets g Finset.univ).Nonempty := ⟨_, hmem_univ⟩
  rw [Optimization.superadditivityRatio_def]
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · refine min_le_min le_rfl ?_
    exact (Finset.inf'_le (fun S ↦ g S / ∑ i ∈ S, g {i}) hmem_univ).trans_eq (by rw [hsum_univ])
  · rw [le_min_iff, Finset.le_inf'_iff]
    refine ⟨min_le_left _ _, fun S hS ↦ ?_⟩
    rcases Optimization.mem_activeSuperadditivitySets_iff.mp hS with ⟨_, hsum0⟩
    rcases fin_two_finset_cases S with rfl | rfl | rfl | rfl
    · simp at hsum0
    · rw [Finset.sum_singleton, div_self hg0.ne']
      exact min_le_left _ _
    · rw [Finset.sum_singleton, div_self hg1.ne']
      exact min_le_left _ _
    · rw [hsum_univ]
      exact min_le_right _ _

/-- Counterexample showing that without active-marginal non-degeneracy, `invGenCurvature` of
`classUtility` at hypothesis `0` equals `1`, strictly exceeding `classInvCurvBound = 1 / 2`. -/
theorem counterexample_lma_ratios_invGenCurvature :
    IsPenaltyMatrix threeHypPenaltyMatrix ∧
      HasUniquePenalties threeHypPenaltyMatrix ∧
      (∀ θ_p : Fin 3,
        2 * (1 - Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p)) ≤
          1 - Finset.univ.inf' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p)) ∧
      Optimization.invGenCurvature
        (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 ∧
      classInvCurvBound threeHypPenaltyMatrix 0 = 1 / 2 ∧
      classInvCurvBound threeHypPenaltyMatrix 0 <
        Optimization.invGenCurvature
          (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ := by
  have h0 := classUtility_twoSensor_zero
  have hcurv_eq : Optimization.invGenCurvature
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 := by
    apply le_antisymm
      (Optimization.invGenCurvature_le_one
        (monotone_classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ)
    have hu : ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ := by decide
    have hs : (({0} : Finset (Fin 2)) \ {0}) ∪ {1} = {1} := by decide
    have hs0 : ({0} : Finset (Fin 2)) \ {0} = ∅ := by decide
    have hmem : (({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)), (0 : Fin 2)) ∈
        Optimization.activeInvCurvatureTriples
          (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ := by
      rw [Optimization.mem_activeInvCurvatureTriples_iff]
      refine ⟨Finset.subset_univ _, Finset.subset_univ _, by decide, ?_⟩
      dsimp only
      rw [hu, hs, h0.2.2.2, h0.2.2.1]
      norm_num
    have hne : (Optimization.activeInvCurvatureTriples
        (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ).Nonempty :=
      ⟨_, hmem⟩
    rw [Optimization.invGenCurvature_def]
    simp only [hne, ↓reduceDIte]
    refine le_trans ?_ ((Finset.le_sup' _ hmem).trans (le_max_right _ _))
    dsimp only
    rw [hu, hs, hs0, h0.2.1, h0.1, h0.2.2.2, h0.2.2.1]
    norm_num
  have hb_eq : classInvCurvBound threeHypPenaltyMatrix 0 = 1 / 2 := by
    rw [classInvCurvBound_def, minPenaltyGap_threeHyp 0, maxPenaltyGap_threeHyp 0]
    norm_num
  exact ⟨isPenaltyMatrix_threeHypPenaltyMatrix, hasUniquePenalties_threeHypPenaltyMatrix,
    remark_kappa_cond_threeHypPenaltyMatrix, hcurv_eq, hb_eq, by linarith⟩

/-- Counterexample showing strict inequality in the submodularity-ratio bound: at hypothesis `1`,
`globalSubmodularityRatio` equals `1` whereas `classSubmodBound` equals `1 / 2`. -/
theorem counterexample_lma_approx_submod_strict :
    IsPenaltyMatrix threeHypPenaltyMatrix ∧
      HasUniquePenalties threeHypPenaltyMatrix ∧
      globalSubmodularityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix 1) = 1 ∧
      classSubmodBound threeHypPenaltyMatrix 1 = 1 / 2 ∧
      classSubmodBound threeHypPenaltyMatrix 1 <
        globalSubmodularityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix 1) := by
  have h1 := classUtility_twoSensor_one
  have hsub : TauCeti.IsSubmodular
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 1) := by
    apply isSubmodular_fin_two_of_le
    rw [h1.2.2.2, h1.1, h1.2.1, h1.2.2.1]
    norm_num
  have hγ_eq : globalSubmodularityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 1) = 1 :=
    (remark_submodularityRatio
      (monotone_classUtility twoSensorObsModel threeHypPenaltyMatrix 1)).2.mp hsub
  have hb_eq : classSubmodBound threeHypPenaltyMatrix 1 = 1 / 2 := by
    rw [classSubmodBound_def, minPenaltyGap_threeHyp 1, maxPenaltyGap_threeHyp 1]
    norm_num
  exact ⟨isPenaltyMatrix_threeHypPenaltyMatrix, hasUniquePenalties_threeHypPenaltyMatrix,
    hγ_eq, hb_eq, by linarith⟩

/-- Counterexample showing strict inequalities in both the superadditivity-ratio bound (`1 / 6 < 1`)
and the bipartite subadditivity-ratio bound (`2 / 3 < 1`) at hypothesis `0`. -/
theorem counterexample_lma_ratios_strict :
    IsPenaltyMatrix threeHypPenaltyMatrix ∧
      HasUniquePenalties threeHypPenaltyMatrix ∧
      (∀ θ_p : Fin 3,
        2 * (1 - Finset.univ.sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p)) ≤
          1 - Finset.univ.inf' ⟨θ_p, Finset.mem_univ θ_p⟩ (threeHypPenaltyMatrix θ_p)) ∧
      Optimization.superadditivityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 ∧
      classSuperaddBound (Finset.univ : Finset (Fin 2)) threeHypPenaltyMatrix 0 = 1 / 6 ∧
      classSuperaddBound (Finset.univ : Finset (Fin 2)) threeHypPenaltyMatrix 0 <
        Optimization.superadditivityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ ∧
      Optimization.bipartiteSubadditivityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 ∧
      classBipartiteBound threeHypPenaltyMatrix 0 = 2 / 3 ∧
      classBipartiteBound threeHypPenaltyMatrix 0 <
        Optimization.bipartiteSubadditivityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ := by
  have h0 := classUtility_twoSensor_zero
  have hν_eq : Optimization.superadditivityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 := by
    rw [superadditivityRatio_fin_two (by linarith [h0.2.1]) (by linarith [h0.2.2.1]),
      h0.2.2.2, h0.2.1, h0.2.2.1]
    norm_num
  have hneΘ : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hinf0 : Finset.univ.inf' hneΘ (threeHypPenaltyMatrix 0) = 0 :=
    univ_inf'_penalty_eq_zero isPenaltyMatrix_threeHypPenaltyMatrix 0 hneΘ
  have hsup0 : Finset.univ.sup' hneΘ (threeHypPenaltyMatrix 0) = 2 / 3 := sup'_threeHyp 0 hneΘ
  have hνb_eq :
      classSuperaddBound (Finset.univ : Finset (Fin 2)) threeHypPenaltyMatrix 0 = 1 / 6 := by
    rw [classSuperaddBound_def]
    simp only [hneΘ, ↓reduceDIte, hinf0, hsup0, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hκ_eq : Optimization.bipartiteSubadditivityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 :=
    bipartiteSubadditivityRatio_classUtility_eq_one twoSensorObsModel
      isPenaltyMatrix_threeHypPenaltyMatrix 0 Finset.univ
  have hκb_eq : classBipartiteBound threeHypPenaltyMatrix 0 = 2 / 3 := by
    rw [classBipartiteBound_def]
    simp only [hneΘ, ↓reduceDIte, hinf0, hsup0]
    norm_num
  exact ⟨isPenaltyMatrix_threeHypPenaltyMatrix, hasUniquePenalties_threeHypPenaltyMatrix,
    remark_kappa_cond_threeHypPenaltyMatrix, hν_eq, hνb_eq, by linarith,
    hκ_eq, hκb_eq, by linarith⟩

/-- Counterexample showing strict inequalities in the aggregate R-MPIS bounds for inverse
generalized curvature (`0 < 1`), superadditivity ratio (`3 / 5 < 9 / 13`), and global submodularity
ratio (`1 / 2 < 1`). -/
theorem counterexample_prop_overall_ratios_strict :
    IsPenaltyMatrix threeHypPenaltyMatrix ∧
      HasUniquePenalties threeHypPenaltyMatrix ∧
      Optimization.invGenCurvature
        (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.invGenCurvature
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) = 1 ∧
      Optimization.invGenCurvature
        (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ <
        Finset.univ.sup' Finset.univ_nonempty
          (fun θ_p ↦ Optimization.invGenCurvature
            (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.superadditivityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) = 3 / 5 ∧
      Optimization.superadditivityRatio
        (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ = 9 / 13 ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.superadditivityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) <
        Optimization.superadditivityRatio
          (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ globalSubmodularityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p)) = 1 / 2 ∧
      globalSubmodularityRatio
        (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ globalSubmodularityRatio
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p)) <
        globalSubmodularityRatio
          (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) := by
  have h0 := classUtility_twoSensor_zero
  have h1 := classUtility_twoSensor_one
  have h2 := classUtility_twoSensor_two
  have hΛ := rmpisObjective_twoSensor
  have hΛ_sub : TauCeti.IsSubmodular
      (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) := by
    apply isSubmodular_fin_two_of_le
    rw [hΛ.2.2.2, hΛ.1, hΛ.2.1, hΛ.2.2.1]
    norm_num
  have hαΛ : Optimization.invGenCurvature
      (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ = 0 :=
    invGenCurvature_eq_zero_of_isSubmodular
      (monotone_rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) hΛ_sub Finset.univ
  have hα_max : Finset.univ.sup' Finset.univ_nonempty
      (fun θ_p ↦ Optimization.invGenCurvature
        (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun θ_p _ ↦ Optimization.invGenCurvature_le_one
        (monotone_classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ
    · exact counterexample_lma_ratios_invGenCurvature.2.2.2.1.symm.trans_le
        (Finset.le_sup' (fun θ_p ↦ Optimization.invGenCurvature
          (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ)
          (Finset.mem_univ 0))
  have hν0 : Optimization.superadditivityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) Finset.univ = 1 :=
    counterexample_lma_ratios_strict.2.2.2.1
  have hν1 : Optimization.superadditivityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 1) Finset.univ = 3 / 5 := by
    rw [superadditivityRatio_fin_two (by linarith [h1.2.1]) (by linarith [h1.2.2.1]),
      h1.2.2.2, h1.2.1, h1.2.2.1]
    norm_num
  have hν2 : Optimization.superadditivityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 2) Finset.univ = 3 / 5 := by
    rw [superadditivityRatio_fin_two (by linarith [h2.2.1]) (by linarith [h2.2.2.1]),
      h2.2.2.2, h2.2.1, h2.2.2.1]
    norm_num
  have hν_min : Finset.univ.inf' Finset.univ_nonempty
      (fun θ_p ↦ Optimization.superadditivityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ) = 3 / 5 := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun θ_p ↦ Optimization.superadditivityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p) Finset.univ)
        (Finset.mem_univ 1)).trans_eq hν1
    · refine Finset.le_inf' _ _ fun θ_p _ ↦ ?_
      rcases θ_p with ⟨_ | _ | _ | k, hk⟩
      · exact (by norm_num : (3 / 5 : ℝ) ≤ 1).trans_eq hν0.symm
      · exact hν1.symm.le
      · exact hν2.symm.le
      · omega
  have hνΛ : Optimization.superadditivityRatio
      (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) Finset.univ = 9 / 13 := by
    rw [superadditivityRatio_fin_two (by linarith [hΛ.2.1]) (by linarith [hΛ.2.2.1]),
      hΛ.2.2.2, hΛ.2.1, hΛ.2.2.1]
    norm_num
  have hγ0 : globalSubmodularityRatio
      (classUtility twoSensorObsModel threeHypPenaltyMatrix 0) = 1 / 2 := by
    apply le_antisymm
    · rw [globalSubmodularityRatio_apply]
      have hmem : ((∅ : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))) ∈
          activeSubmodularPairs (classUtility twoSensorObsModel threeHypPenaltyMatrix 0)
            Finset.univ (Fintype.card (Fin 2)) := by
        rw [mem_activeSubmodularPairs_iff]
        refine ⟨Finset.empty_subset _, Finset.card_le_univ _, Finset.disjoint_empty_left _, ?_⟩
        rw [contractSetFn_empty_left, h0.2.2.2, h0.1]
        norm_num
      refine (submodularityRatio_le_div_of_mem hmem).trans_eq ?_
      rw [Fin.sum_univ_two, marginalReturn_empty, marginalReturn_empty, contractSetFn_empty_left,
        h0.2.1, h0.2.2.1, h0.2.2.2, h0.1]
      norm_num
    · have hlb := lma_approx_submod_global twoSensorObsModel isPenaltyMatrix_threeHypPenaltyMatrix
        hasUniquePenalties_threeHypPenaltyMatrix 0
      rwa [classSubmodBound_def, minPenaltyGap_threeHyp 0, maxPenaltyGap_threeHyp 0,
        show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num] at hlb
  have hγ_min : Finset.univ.inf' Finset.univ_nonempty
      (fun θ_p ↦ globalSubmodularityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p)) = 1 / 2 := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun θ_p ↦ globalSubmodularityRatio
        (classUtility twoSensorObsModel threeHypPenaltyMatrix θ_p))
        (Finset.mem_univ 0)).trans_eq hγ0
    · refine Finset.le_inf' _ _ fun θ_p _ ↦ ?_
      have hlb := lma_approx_submod_global twoSensorObsModel isPenaltyMatrix_threeHypPenaltyMatrix
        hasUniquePenalties_threeHypPenaltyMatrix θ_p
      rwa [classSubmodBound_def, minPenaltyGap_threeHyp θ_p, maxPenaltyGap_threeHyp θ_p,
        show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num] at hlb
  have hγΛ : globalSubmodularityRatio
      (rmpisObjective twoSensorObsModel threeHypPenaltyMatrix) = 1 :=
    (remark_submodularityRatio
      (monotone_rmpisObjective twoSensorObsModel threeHypPenaltyMatrix)).2.mp hΛ_sub
  exact ⟨isPenaltyMatrix_threeHypPenaltyMatrix, hasUniquePenalties_threeHypPenaltyMatrix,
    hαΛ, hα_max, by linarith, hν_min, hνΛ, by linarith, hγ_min, hγΛ, by linarith⟩

end Counterexamples

end Papers.arxiv_2502_14738
