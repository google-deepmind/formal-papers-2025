module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.IDSubsetLyapunov

/-!
# ID Policy with Reassignment, Baseline ERC Policy, and Mixing Transport

This module formalizes Algorithm 2 (`idPolicy` and `idPolicyWithReassignment`), the conforming
number $N_t^*$, the baseline ERC policy from Appendix B.2 (`ercPolicy`), and invariance of
Assumption 1 (`IsUniformlyMixingUnichain`) under arm reindexing together with its $\ell_1$-norm
characterization.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.idealActionPMF`,
  `Papers.arxiv_2502_06072.WCMDP.conformingCount`,
  `Papers.arxiv_2502_06072.WCMDP.idTruncate`: ideal action distribution
  $\widehat{\bm{A}}_t \sim \prod_i \bar{\pi}_i^*(\cdot \mid S_{i,t})$, conforming number $N_t^*$,
  and priority-order budget truncation.
* `Papers.arxiv_2502_06072.WCMDP.idPolicy`,
  `Papers.arxiv_2502_06072.WCMDP.idPolicyWithReassignment`: stationary ID policy on reassigned
  arms and the full Algorithm 2 ID policy with reassignment on `M`.
* `Papers.arxiv_2502_06072.WCMDP.ercIndex`,
  `Papers.arxiv_2502_06072.WCMDP.ercPolicy`: baseline ERC policy.
* `Papers.arxiv_2502_06072.WCMDP.IsUniformlyMixingUnichain.reindex`,
  `Papers.arxiv_2502_06072.WCMDP.IsUniformlyMixingUnichain.vecL1Norm_pow_tau_sub_le`: invariance
  of Assumption 1 under arm permutation and $\ell_1$-norm mixing bound.

## Source correspondence

Corresponds to Section 3, Section 4,
Appendix B.2, and Appendix G (`conforming number` $N_t^*$) of
`arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Ideal Actions, Conforming Number, and Algorithm 2 (`idPolicyWithReassignment`) -/

section IDPolicyDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Product distribution $\prod_{i \in \mathrm{Fin}\, N} \bar{\pi}_i^*(\cdot \mid s_i)$ of ideal
actions $\widehat{\bm{A}}_t$ sampled independently at system state `s`. -/
noncomputable def idealActionPMF (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) : PMF (Fin N → A) :=
  prodPMF fun i : Fin N ↦ M.singleArmPolicy y hy i (s i)

lemma idealActionPMF_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) :
    M.idealActionPMF y hy s = prodPMF fun i : Fin N ↦ M.singleArmPolicy y hy i (s i) := by rfl

lemma idealActionPMF_toReal (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A) :
    (M.idealActionPMF y hy s aHat).toReal =
      ∏ i : Fin N, (M.singleArmPolicy y hy i (s i) (aHat i)).toReal := by
  rw [idealActionPMF_def]
  exact prodPMF_toReal _ aHat

lemma sum_idealActionPMF_one (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) :
    ∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal = 1 := by
  rw [idealActionPMF_def]
  exact sum_prodPMF_one _

lemma sum_idealActionPMF_eval (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (i : Fin N) (f : A → ℝ) :
    (∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal * f (aHat i)) =
      ∑ a : A, (M.singleArmPolicy y hy i (s i) a).toReal * f a := by
  rw [idealActionPMF_def]
  exact sum_prodPMF_eval (α := fun _ ↦ A) (fun j ↦ M.singleArmPolicy y hy j (s j)) i f

/-- Predicate asserting that executing ideal actions `aHat` on the prefix $[n]$ satisfies all $K$
budget constraints at system state `s`. -/
def IsConformingPrefix (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) (n : ℕ) : Prop :=
  ∀ k : Fin K, ∑ i ∈ prefixSet N n, M.cost k i (s i) (aHat i) ≤ M.budget k * N

lemma isConformingPrefix_def (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) (n : ℕ) :
    M.IsConformingPrefix s aHat n =
      ∀ k : Fin K, ∑ i ∈ prefixSet N n, M.cost k i (s i) (aHat i) ≤ M.budget k * N := by rfl

@[simp, grind =]
lemma isConformingPrefix_iff (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) (n : ℕ) :
    M.IsConformingPrefix s aHat n ↔
      ∀ k : Fin K, ∑ i ∈ prefixSet N n, M.cost k i (s i) (aHat i) ≤ M.budget k * N := by rfl

lemma isConformingPrefix_zero (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.IsConformingPrefix s aHat 0 := fun k ↦ by
  rw [prefixSet_zero, Finset.sum_empty]
  exact mul_nonneg (M.budget_pos k).le (Nat.cast_nonneg N)

lemma IsConformingPrefix.anti {M : WCMDP S A N K} {s : Fin N → S} {aHat : Fin N → A} {m n : ℕ}
    (hmn : m ≤ n) (hn : M.IsConformingPrefix s aHat n) :
    M.IsConformingPrefix s aHat m := fun k ↦
  (Finset.sum_le_sum_of_subset_of_nonneg (prefixSet_mono hmn)
    fun i _ _ ↦ M.cost_nonneg k i (s i) (aHat i)).trans (hn k)

/-- Conforming number $N_t^* \in \{0, \dots, N\}$: largest prefix length $n \le N$ whose ideal
actions satisfy all $K$ budget constraints (`Appendix.tex`, eq. (34)). -/
noncomputable def conformingCount (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) : ℕ :=
  by
    classical
    exact ((Finset.Iic N).filter (M.IsConformingPrefix s aHat)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N),
        M.isConformingPrefix_zero s aHat⟩⟩

lemma conformingCount_def (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.conformingCount s aHat =
      by
        classical
        exact ((Finset.Iic N).filter (M.IsConformingPrefix s aHat)).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N),
            M.isConformingPrefix_zero s aHat⟩⟩ := by rfl

lemma conformingCount_le (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.conformingCount s aHat ≤ N := by
  classical
  have hmem := Finset.max'_mem ((Finset.Iic N).filter (M.IsConformingPrefix s aHat))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N),
      M.isConformingPrefix_zero s aHat⟩⟩
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1

lemma isConformingPrefix_conformingCount (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.IsConformingPrefix s aHat (M.conformingCount s aHat) := by
  classical
  have hmem := Finset.max'_mem ((Finset.Iic N).filter (M.IsConformingPrefix s aHat))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N),
      M.isConformingPrefix_zero s aHat⟩⟩
  exact (Finset.mem_filter.mp hmem).2

lemma le_conformingCount_iff (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    {n : ℕ} (hn : n ≤ N) :
    n ≤ M.conformingCount s aHat ↔ M.IsConformingPrefix s aHat n := by
  classical
  constructor
  · intro hle
    exact (M.isConformingPrefix_conformingCount s aHat).anti hle
  · intro hfeas
    exact Finset.le_max' ((Finset.Iic N).filter (M.IsConformingPrefix s aHat)) n
      (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hn, hfeas⟩)

/-- Priority-order action truncation in Algorithm 2 (`alg:id policy`): arms $i < N_t^*$ execute
their ideal action $\widehat{A}_i$, while arms $i \ge N_t^*$ take `zeroAction`. -/
noncomputable def idTruncate (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    Fin N → A :=
  fun i ↦ if i.1 < M.conformingCount s aHat then aHat i else M.zeroAction

lemma idTruncate_def (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.idTruncate s aHat =
      fun i ↦ if i.1 < M.conformingCount s aHat then aHat i else M.zeroAction := by rfl

@[simp, grind =]
lemma idTruncate_apply (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) (i : Fin N) :
    M.idTruncate s aHat i = if i.1 < M.conformingCount s aHat then aHat i else M.zeroAction := by
  rfl

/-- Truncating ideal actions at `conformingCount` always yields a budget-feasible system action. -/
theorem isFeasibleAction_idTruncate (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    M.IsFeasibleAction s (M.idTruncate s aHat) := fun k ↦ by
  have hpoint : ∀ i : Fin N, M.cost k i (s i) (M.idTruncate s aHat i) =
      if i.1 < M.conformingCount s aHat then M.cost k i (s i) (aHat i) else 0 := fun i ↦ by
    rw [idTruncate_apply]
    split_ifs
    · rfl
    · exact M.cost_zeroAction k i (s i)
  simp_rw [hpoint]
  rw [← Finset.sum_filter]
  exact M.isConformingPrefix_conformingCount s aHat k

/-- Stationary Markov ID policy on `M` executing ideal actions in ascending order of arm IDs. -/
noncomputable def idPolicy (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : StationaryPolicy M where
  actionPMF s := (M.idealActionPMF y hy s).map (M.idTruncate s)
  feasible s a ha := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨aHat, _, rfl⟩
    exact M.isFeasibleAction_idTruncate s aHat

@[simp]
lemma idPolicy_actionPMF (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) :
    (M.idPolicy y hy).actionPMF s = (M.idealActionPMF y hy s).map (M.idTruncate s) := by rfl

/-- Reassigned WCMDP instance obtained by applying Algorithm 1 (`reassignIDs`) to `(M, y)`. -/
noncomputable abbrev reassigned (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : WCMDP S A N K :=
  M.reindex (M.reassignPerm y hy)

lemma reassigned_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) :
    M.reassigned y hy = M.reindex (M.reassignPerm y hy) := by rfl

/-- Reassigned LP solution `lpSolReindex y (M.reassignPerm y hy)` on `M.reassigned y hy`. -/
noncomputable abbrev reassignedLPSol (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : Fin N → S → A → ℝ :=
  lpSolReindex y (M.reassignPerm y hy)

lemma reassignedLPSol_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) :
    M.reassignedLPSol y hy = lpSolReindex y (M.reassignPerm y hy) := by rfl

lemma isLPFeasible_reassignedLPSol (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) :
    (M.reassigned y hy).IsLPFeasible (M.reassignedLPSol y hy) :=
  isLPFeasible_reindex hy (M.reassignPerm y hy)

/-- **Algorithm 2 (`\label{alg:id policy}`, ID policy with reassignment)**:
First permutes arm IDs via Algorithm 1 (`reassignIDs`), runs the priority-order `idPolicy` on the
reassigned WCMDP, and conjugates actions back to the original arm coordinates of `M`. -/
noncomputable def idPolicyWithReassignment (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : StationaryPolicy M :=
  ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
    (M.isLPFeasible_reassignedLPSol y hy)).unreindex

lemma idPolicyWithReassignment_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) :
    M.idPolicyWithReassignment y hy =
      ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
        (M.isLPFeasible_reassignedLPSol y hy)).unreindex := by rfl

lemma finiteHorizonAvgReward_idPolicyWithReassignment (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (T : ℕ) :
    M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T =
      (M.reassigned y hy).finiteHorizonAvgReward
        ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy
        (fun i ↦ s₀ (M.reassignPerm y hy i)) T := by
  rw [idPolicyWithReassignment_def, StationaryPolicy.unreindex_toHistoryPolicy]
  exact M.finiteHorizonAvgReward_unreindex (M.reassignPerm y hy) _ s₀ T

lemma avgReward_idPolicyWithReassignment (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ =
      (M.reassigned y hy).avgReward
        ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy
        (fun i ↦ s₀ (M.reassignPerm y hy i)) := by
  rw [idPolicyWithReassignment_def, StationaryPolicy.unreindex_toHistoryPolicy]
  exact M.avgReward_unreindex (M.reassignPerm y hy) _ s₀

/-! ### 2. Baseline Expected-Reward-Ordered (ERC) Policy -/

/-- Single-arm state index $\mathcal{I}(i, s) = \sum_{a \in \mathbb{A}} \bar{\pi}_i^*(a \mid s)
r_i(s, a)$ used by the baseline ERC policy. -/
noncomputable def ercIndex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) : ℝ :=
  M.armReward y hy i s

lemma ercIndex_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) :
    M.ercIndex y hy i s = M.armReward y hy i s := by rfl

/-- Arms sorted in descending order of `ercIndex` at state `s` (breaking ties by arm ID). -/
noncomputable def ercArmOrder (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) : List (Fin N) :=
  by
    classical
    exact (List.finRange N).mergeSort fun i j ↦
      decide (M.ercIndex y hy j (s j) < M.ercIndex y hy i (s i) ∨
        (M.ercIndex y hy j (s j) = M.ercIndex y hy i (s i) ∧ i ≤ j))

private noncomputable def ercGreedyFold (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A) :
    List (Fin N) → (Fin N → A) → (Fin N → A)
  | [], acc => acc
  | i :: rest, acc =>
      by
        classical
        let cand := Function.update acc i (aHat i)
        exact ercGreedyFold M s aHat rest (if M.IsFeasibleAction s cand then cand else acc)

private lemma isFeasibleAction_ercGreedyFold (M : WCMDP S A N K) (s : Fin N → S)
    (aHat : Fin N → A) :
    ∀ (L : List (Fin N)) (acc : Fin N → A), M.IsFeasibleAction s acc →
      M.IsFeasibleAction s (ercGreedyFold M s aHat L acc)
  | [], acc, hacc => hacc
  | i :: rest, acc, hacc => by
      classical
      dsimp only [ercGreedyFold]
      split_ifs with hcand
      · exact isFeasibleAction_ercGreedyFold M s aHat rest _ hcand
      · exact isFeasibleAction_ercGreedyFold M s aHat rest acc hacc

/-- Greedy action selection along `ercArmOrder` for the baseline ERC policy. -/
noncomputable def ercTruncate (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A) : Fin N → A :=
  ercGreedyFold M s aHat (M.ercArmOrder y hy s) (fun _ ↦ M.zeroAction)

/-- Greedy ERC truncation always yields a budget-feasible system action. -/
theorem isFeasibleAction_ercTruncate (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A) :
    M.IsFeasibleAction s (M.ercTruncate y hy s aHat) :=
  isFeasibleAction_ercGreedyFold M s aHat (M.ercArmOrder y hy s) (fun _ ↦ M.zeroAction)
    (M.isFeasibleAction_zeroAction s)

/-- Baseline ERC stationary policy: sorts arms in descending order of
`ercIndex`, samples ideal actions from $\bar{\pi}_i^*$, and greedily applies each ideal action
whenever the remaining budget permits, defaulting to `zeroAction`. -/
noncomputable def ercPolicy (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : StationaryPolicy M where
  actionPMF s := (M.idealActionPMF y hy s).map (M.ercTruncate y hy s)
  feasible s a ha := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨aHat, _, rfl⟩
    exact M.isFeasibleAction_ercTruncate y hy s aHat

end IDPolicyDefs

/-! ### 3. Reindex Invariance of Single-Arm Chains and `IsUniformlyMixingUnichain` -/

section ReindexStat

lemma armStationaryDist_reindex {S A : Type*} [Fintype A] {N : ℕ}
    (y : Fin N → S → A → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    armStationaryDist (lpSolReindex y σ) i = armStationaryDist y (σ i) := by rfl

lemma armStatMatrix_reindex {S A : Type*} [Fintype A] {N : ℕ}
    (y : Fin N → S → A → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    armStatMatrix (lpSolReindex y σ) i = armStatMatrix y (σ i) := by rfl

end ReindexStat

section ReindexMixing

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

lemma singleArmPolicy_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (σ : Equiv.Perm (Fin N)) (i : Fin N) (s : S) :
    (M.reindex σ).singleArmPolicy (lpSolReindex y σ) (isLPFeasible_reindex hy σ) i s =
      M.singleArmPolicy y hy (σ i) s := by
  ext a
  apply ENNReal.toReal_eq_toReal_iff' ((M.reindex σ).singleArmPolicy _ _ i s |>.apply_ne_top a)
    (M.singleArmPolicy y hy (σ i) s |>.apply_ne_top a) |>.mp
  rw [singleArmPolicy_apply_toReal, singleArmPolicy_apply_toReal]
  rfl

lemma armTransitionMatrix_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (M.reindex σ).armTransitionMatrix (lpSolReindex y σ) (isLPFeasible_reindex hy σ) i =
      M.armTransitionMatrix y hy (σ i) := by
  ext s s'
  rw [armTransitionMatrix_apply, armTransitionMatrix_apply, reindex_kernel]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.singleArmPolicy_reindex y hy σ i s]

lemma armReward_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (M.reindex σ).armReward (lpSolReindex y σ) (isLPFeasible_reindex hy σ) i =
      M.armReward y hy (σ i) := by
  ext s
  change (∑ a : A,
      ((M.reindex σ).singleArmPolicy (lpSolReindex y σ) (isLPFeasible_reindex hy σ) i s a).toReal *
        (M.reindex σ).reward i s a) =
    ∑ a : A, (M.singleArmPolicy y hy (σ i) s a).toReal * M.reward (σ i) s a
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.singleArmPolicy_reindex y hy σ i s, reindex_reward]

lemma armCost_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (σ : Equiv.Perm (Fin N)) (k : Fin K) (i : Fin N) :
    (M.reindex σ).armCost (lpSolReindex y σ) (isLPFeasible_reindex hy σ) k i =
      M.armCost y hy k (σ i) := by
  ext s
  change (∑ a : A,
      ((M.reindex σ).singleArmPolicy (lpSolReindex y σ) (isLPFeasible_reindex hy σ) i s a).toReal *
        (M.reindex σ).cost k i s a) =
    ∑ a : A, (M.singleArmPolicy y hy (σ i) s a).toReal * M.cost k (σ i) s a
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.singleArmPolicy_reindex y hy σ i s, reindex_cost]

@[simp]
lemma reindex_lyapunovLipschitzConst (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (τ : ℕ) :
    (M.reindex σ).lyapunovLipschitzConst τ = M.lyapunovLipschitzConst τ := by
  rw [lyapunovLipschitzConst_def, lyapunovLipschitzConst_def, reindex_cMax, reindex_rMax]

@[simp]
lemma reindex_lyapunovDriftConst (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (τ : ℕ) :
    (M.reindex σ).lyapunovDriftConst τ = M.lyapunovDriftConst τ := by
  rw [lyapunovDriftConst_def, lyapunovDriftConst_def, reindex_cMax, reindex_rMax]

/-- Assumption 1 (`IsUniformlyMixingUnichain`) is preserved under any permutation `σ` of arm IDs,
in particular under Algorithm 1 (`reassignPerm`). -/
theorem IsUniformlyMixingUnichain.reindex {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).IsUniformlyMixingUnichain (lpSolReindex y σ)
      (isLPFeasible_reindex hy σ) τ where
  tau_pos := hAss.tau_pos
  unichain i := by
    rw [M.armTransitionMatrix_reindex y hy σ i]
    exact hAss.unichain (σ i)
  aperiodic i := by
    have heq := M.armTransitionMatrix_reindex y hy σ i
    intro x hx
    have hx' : x ∈ (hAss.unichain (σ i)).uniqueClosedClass := by
      have hU : (hAss.unichain (σ i)).uniqueClosedClass =
          (heq ▸ hAss.unichain (σ i)).uniqueClosedClass := by
        cases heq; rfl
      rwa [hU]
    obtain ⟨N₀, hN₀⟩ := hAss.aperiodic (σ i) x hx'
    exact ⟨N₀, fun k hk ↦ by rw [heq]; exact hN₀ k hk⟩
  mixingTime_le i := by
    rw [M.armTransitionMatrix_reindex y hy σ i, armStationaryDist_reindex]
    exact hAss.mixingTime_le (σ i)

/-- Under Assumption 1, the total-variation threshold $1/(2e)$ in `IsUniformlyMixingUnichain`
yields the $\ell_1$-norm mixing bound $\max_{s \in \mathbb{S}} \|P_i^\tau(s, \cdot) -
\mu_i^*\|_1 \le 1/e$ of `main.tex` eq. (6). -/
theorem IsUniformlyMixingUnichain.vecL1Norm_pow_tau_sub_le {M : WCMDP S A N K}
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (i : Fin N) (s : S) :
    vecL1Norm (((M.armTransitionMatrix y hy i) ^ τ) s - armStationaryDist y i) ≤
      1 / Real.exp 1 := by
  obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hAss.tau_pos)
  have hmat := M.matLInfNorm_pow_sub_statMatrix_tau_le hAss i
  rw [show armStatMatrix y i = Matrix.of fun _ s' ↦ armStationaryDist y i s' from rfl,
    sub_statMatrix_pow_succ (M.isStochasticMatrix_armTransitionMatrix y hy i)
      (isProbDist_armStationaryDist M y hy i)
      (M.isStationaryMeasure_armTransitionMatrix y hy i) τ'] at hmat
  have hrow := (sum_abs_row_le_matLInfNorm _ s).trans hmat
  simpa [vecL1Norm_def, Matrix.sub_apply, Real.exp_neg, one_div] using hrow

end ReindexMixing
end WCMDP
end Papers.arxiv_2502_06072
