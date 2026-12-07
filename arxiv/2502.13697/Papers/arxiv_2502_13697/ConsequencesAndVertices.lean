module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_13697.RegularBases

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Policies and Extreme-Point Characterization

This module formalizes Sections 5 and 6 of Mifrani and Noll's finite-horizon vector-valued Markov
decision process (vMDP) framework, building on `RegularBases`:

1. **Section 5 — Deterministic Policies, Regular Case**: unique positive action per `(t, j)`
   (Lemma 5.1 `\label{bfs_unique_action}`), non-degeneracy, regularity, and uniqueness of bases
   (Corollary 5.2 `\label{cor4}`), determinism of `policyOfFreq` on BFSs (Corollary 5.3
   `\label{cor5}`), deterministic efficient policies (Corollary 5.4 `\label{cor6}`),
   deterministic-to-BFS correspondence (Proposition 5.5 `\label{prop4}`, Corollary 5.6
   `\label{cor7}`), and exact vertex/BFS count `(∏ s, k_s)^(T - 1)` (Corollary 5.7 `\label{cor8}`).
2. **Section 6 — Deterministic Policies, General Case**: unique frequency vector for a selector
   (Lemma 6.1 `\label{lem9}`), extreme-point and regular-BFS representation of deterministic
   policies (Proposition 6.3 `\label{new1}`), regular deterministic realization of regular BFSs
   (Proposition 6.4), unconditional deterministic efficient policies (Corollary 6.5), elementary
   finite-horizon affinity proof that every extreme point admits a regular BFS (Proposition 6.6
   `\label{prop7}`), general vertex characterization and counts
   `card(ext P) = card(Π_r ∩ Π^D) = card(Π^D /_~) ≤ (∏ s, k_s)^(T - 1)` (Corollary 6.7), and
   exact equivalence-class cardinality over unreachable state-epoch pairs.

## Main declarations

- `VMDP.IsRegularVMDP.existsUnique_action_pos_of_isBFS`,
  `VMDP.IsRegularVMDP.card_support_eq_of_isBFS`,
  `VMDP.IsRegularVMDP.isNonDegenerateBFS_of_isBasicFeasibleFor`,
  `VMDP.IsRegularVMDP.isRegularBasis_of_isBasicFeasibleFor`,
  `VMDP.IsRegularVMDP.unique_basis_of_isBFS`,
  `VMDP.IsRegularVMDP.isDeterministic_policyOfFreq_of_isBFS`,
  `VMDP.IsRegularVMDP.exists_deterministic_isEfficientPolicy`,
  `VMDP.IsRegularVMDP.isNonDegenerateBFS_of_isDeterministic`,
  `VMDP.IsRegularVMDP.isDeterministic_iff_isBFS`,
  `VMDP.IsRegularVMDP.isBFS_iff_isDeterministic_policyOfFreq`,
  `VMDP.IsRegularVMDP.regularDetPolicyEquivBFS`,
  `VMDP.IsRegularVMDP.card_isBFS`, `VMDP.IsRegularVMDP.card_extremePoints`.
- `VMDP.existsUnique_stateActionFreq_of_detSelector`,
  `VMDP.isBFS_stateActionFreq_of_isDeterministic`,
  `VMDP.isExtreme_and_hasRegularBFS_of_isDeterministic`, `VMDP.isDeterministic_regularize`,
  `VMDP.exists_regular_deterministic_of_hasRegularBFS`, `VMDP.stateActionFreq_update_convexCombo`,
  `VMDP.isDeterministic_policyOfFreq_of_mem_extremePoints`,
  `VMDP.hasRegularBFS_of_mem_extremePoints`, `VMDP.exists_deterministic_isEfficientPolicy`,
  `VMDP.mem_extremePoints_iff_isDeterministic_policyOfFreq`,
  `VMDP.exists_deterministic_equiv_iff_mem_extremePoints`,
  `VMDP.regularDetPolicyEquivExtremePoints`,
  `VMDP.card_extremePoints_eq_card_regular_deterministic`, `VMDP.card_extremePoints_le`,
  `VMDP.card_extremePoints_eq_card_quotientDetPolicy`, `VMDP.unreachPairs`,
  `VMDP.policyEquiv_iff_agree_on_reachable`, `VMDP.card_equiv_detPolicies`,
  `VMDP.card_other_equiv_detPolicies`.

## Source correspondence

Corresponds to Sections 5–6 of
`pjo-sample_1_.tex` (`arXiv:2502.13697`).

## Formalization Notes

All results are proved under standard Lean axioms. For the deterministic equivalence-class size at
unreachable state-epoch pairs (`pjo-sample_1_.tex:1389-1390`, `arXiv:2502.13697v3`),
`card_equiv_detPolicies` and `card_other_equiv_detPolicies` prove
`∏ p ∈ unreachPairs π, numActions p.2` (and `- 1`), replacing `(k_{s₁}-1)⋯(k_{s_r}-1)`
(witness in `WeightRecovery.lean`; see `README.md`).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-! ### Private Algebraic Helpers -/

private lemma exists_detSelector_eq {π : M.Policy} (hπ : M.IsDeterministic π) :
    ∃ sel : M.DetSelector, M.detPolicy sel = π := by
  choose sel hsel using M.isDeterministic_iff.mp hπ
  exact ⟨sel, funext fun t ↦ funext fun s ↦ by rw [M.detPolicy_apply, ← hsel t s]⟩

private lemma sum_eq_of_le_of_sum_le {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, g i ≤ ∑ i, f i) (i : ι) : f i = g i := by
  by_contra hne
  have := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  omega

private lemma stateDistGiven_toReal_eq_zero_of_not_reach {π : M.Policy}
    {r : Fin (M.numDecisionEpochs + 1)} {s : Fin M.numStates}
    (h : ¬ M.IsReachable π r s) (j : Fin M.numStates) :
    (M.stateDistGiven π j r s).toReal = 0 :=
  le_antisymm (not_lt.mp fun hlt ↦ h (M.isReachable_iff.mpr ⟨j, hlt⟩)) ENNReal.toReal_nonneg

/-! ### 1. Section 5 — Deterministic Policies, Regular Case -/

private lemma IsRegularVMDP.term_pos_of_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    {x : M.VarIdx → ℝ} (hx : IsBFS M.constraintMatrix M.rhsVec x) (s : Fin M.numStates) :
    0 < x (.inr s) := by
  have hreg' := M.isRegularVMDP_def ▸ hreg
  have hx_mem : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet
  have hr := (M.isReachable_last_iff_pos (M.policyOfFreq x hx_mem) s).mp
    (hreg' (M.policyOfFreq x hx_mem) (Fin.last M.numDecisionEpochs) s)
  rwa [M.stateActionFreq_policyOfFreq x hx_mem] at hr

/-- **Lemma 5.1**: in a regular vMDP, every basic feasible solution
`x` of `(vLP)` has a unique action `a'` per `(t, j)` with `x_t(j, a') > 0` and `x_t(j, a) = 0` for
all `a ≠ a'`. -/
theorem IsRegularVMDP.existsUnique_action_pos_of_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    {x : M.VarIdx → ℝ} (hx : IsBFS M.constraintMatrix M.rhsVec x)
    (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    ∃! a' : Fin (M.numActions j),
      0 < x (.inl (t, ⟨j, a'⟩)) ∧ ∀ a, a ≠ a' → x (.inl (t, ⟨j, a⟩)) = 0 := by
  classical
  have hreg' := M.isRegularVMDP_def ▸ hreg
  have hx_mem : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet
  have hnn := (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx_mem).nonneg
  have hterm_pos : ∀ s : Fin M.numStates, 0 < x (.inr s) := hreg.term_pos_of_isBFS hx
  have hge_one : ∀ p : Fin M.numDecisionEpochs × Fin M.numStates,
      1 ≤ ((Finset.univ : Finset (Fin (M.numActions p.2))).filter
        fun a ↦ x (.inl (p.1, ⟨p.2, a⟩)) ≠ 0).card := fun ⟨t', s'⟩ ↦ by
    have hsum : 0 < ∑ a : Fin (M.numActions s'), x (.inl (t', ⟨s', a⟩)) := by
      have hr := (M.isReachable_castSucc_iff_sum_pos (M.policyOfFreq x hx_mem) t' s').mp
        (hreg' (M.policyOfFreq x hx_mem) t'.castSucc s')
      rwa [M.stateActionFreq_policyOfFreq x hx_mem] at hr
    have hex : ∃ a : Fin (M.numActions s'), x (.inl (t', ⟨s', a⟩)) ≠ 0 := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦ hnone a]
    obtain ⟨a, ha⟩ := hex; exact Finset.card_pos.mpr ⟨a, by simp [ha]⟩
  have hle_m := card_support_le_of_mem_extremePoints hx.mem_extremePoints
  have hsplit : (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0).card =
      (∑ p : Fin M.numDecisionEpochs × Fin M.numStates,
        ((Finset.univ : Finset (Fin (M.numActions p.2))).filter
          fun a ↦ x (.inl (p.1, ⟨p.2, a⟩)) ≠ 0).card) + M.numStates := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun s' _ ↦ (Finset.card_filter _ _).symm
    · simp [fun s ↦ (hterm_pos s).ne']
  have hrow : Fintype.card M.RowIdx = M.numDecisionEpochs * M.numStates + M.numStates := by
    rw [M.card_rowIdx, M.horizon_def]; ring
  rw [hsplit, hrow] at hle_m
  have hsum_le : (∑ p : Fin M.numDecisionEpochs × Fin M.numStates,
      ((Finset.univ : Finset (Fin (M.numActions p.2))).filter
        fun a ↦ x (.inl (p.1, ⟨p.2, a⟩)) ≠ 0).card) ≤
      ∑ _p : Fin M.numDecisionEpochs × Fin M.numStates, (1 : ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
      mul_one]; omega
  obtain ⟨a', ha'eq⟩ := Finset.card_eq_one.mp (sum_eq_of_le_of_sum_le hge_one hsum_le (t, j)).symm
  refine ⟨a', ⟨?_, ?_⟩, ?_⟩
  · have hmem : a' ∈ (Finset.univ : Finset (Fin (M.numActions j))).filter
        fun a ↦ x (.inl (t, ⟨j, a⟩)) ≠ 0 := by rw [ha'eq]; exact Finset.mem_singleton_self a'
    exact lt_of_le_of_ne (hnn _) (Finset.mem_filter.mp hmem).2.symm
  · intro a hne; by_contra hnz
    have hmem : a ∈ (Finset.univ : Finset (Fin (M.numActions j))).filter
        fun a ↦ x (.inl (t, ⟨j, a⟩)) ≠ 0 := by simp [hnz]
    rw [ha'eq, Finset.mem_singleton] at hmem; exact hne hmem
  · intro a'' ⟨hpos'', _⟩; by_contra hne
    have hmem : a'' ∈ (Finset.univ : Finset (Fin (M.numActions j))).filter
        fun a ↦ x (.inl (t, ⟨j, a⟩)) ≠ 0 := by simp [hpos''.ne']
    rw [ha'eq, Finset.mem_singleton] at hmem; exact hne hmem

/-- **Corollary 5.2 (`\label{cor4}`, support count)**: in a regular vMDP, every BFS has exactly
`m = Fintype.card RowIdx` nonzero entries. -/
theorem IsRegularVMDP.card_support_eq_of_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    {x : M.VarIdx → ℝ} (hx : IsBFS M.constraintMatrix M.rhsVec x)
    [DecidablePred fun idx : M.VarIdx ↦ x idx ≠ 0] :
    (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0).card = Fintype.card M.RowIdx := by
  classical
  have hterm_pos : ∀ s : Fin M.numStates, 0 < x (.inr s) := hreg.term_pos_of_isBFS hx
  have hconv : (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0).card =
      ∑ idx : M.VarIdx, if x idx ≠ 0 then (1 : ℕ) else 0 := by
    rw [Finset.card_filter]
  rw [hconv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : ∀ t : Fin M.numDecisionEpochs,
      (∑ p : (s : Fin M.numStates) × Fin (M.numActions s),
        if x (.inl (t, p)) ≠ 0 then (1 : ℕ) else 0) = M.numStates := fun t ↦ by
    rw [Fintype.sum_sigma]
    have hs : ∀ s : Fin M.numStates,
        (∑ a : Fin (M.numActions s), if x (.inl (t, ⟨s, a⟩)) ≠ 0 then (1 : ℕ) else 0) = 1 :=
      fun s ↦ by
        obtain ⟨a', ⟨hpos, hzero⟩, _⟩ := hreg.existsUnique_action_pos_of_isBFS hx t s
        rw [Finset.sum_eq_single a' (fun a _ ha ↦ by simp [hzero a ha]) (by simp)]
        simp [hpos.ne']
    simp_rw [hs]; simp
  have hinr : (∑ s : Fin M.numStates, if x (.inr s) ≠ 0 then (1 : ℕ) else 0) = M.numStates := by
    simp [fun s ↦ (hterm_pos s).ne']
  simp_rw [hinl]; rw [hinr, M.card_rowIdx, M.horizon_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma IsRegularVMDP.support_eq_basis {M : VMDP} (hreg : M.IsRegularVMDP)
    {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x)
    [DecidablePred fun idx : M.VarIdx ↦ x idx ≠ 0] :
    (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0) = B := by
  have hsub : (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0) ⊆ B := fun idx hmem ↦ by
    have hnz : x idx ≠ 0 := (Finset.mem_filter.mp hmem).2
    by_contra hnot
    obtain ⟨hB, rfl, _⟩ := isBasicFeasibleFor_iff.mp hx
    exact hnz (basicSolution_apply_of_notMem hB M.rhsVec hnot)
  have hcard : B.card ≤ (Finset.univ.filter fun idx : M.VarIdx ↦ x idx ≠ 0).card := by
    rw [hreg.card_support_eq_of_isBFS (isBFS_iff.mpr ⟨B, hx⟩), (isLPBasis_iff.mp hx.isLPBasis).1]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- **Corollary 5.2**: in a regular vMDP, every BFS of `(vLP)` is non-degenerate.
-/
theorem IsRegularVMDP.isNonDegenerateBFS_of_isBasicFeasibleFor {M : VMDP} (hreg : M.IsRegularVMDP)
    {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    IsNonDegenerateBFS M.constraintMatrix M.rhsVec B x := by
  classical
  rw [isNonDegenerateBFS_iff]
  refine ⟨hx, fun idx hidx ↦ ?_⟩
  rw [← hreg.support_eq_basis hx, Finset.mem_filter] at hidx
  exact lt_of_le_of_ne ((mem_lpFeasibleSet_iff.mp hx.mem_lpFeasibleSet).2 idx) hidx.2.symm

/-- **Corollary 5.2 / Appendix**: in a regular vMDP, every feasible basis of `(vLP)` is regular. -/
theorem IsRegularVMDP.isRegularBasis_of_isBasicFeasibleFor {M : VMDP} (hreg : M.IsRegularVMDP)
    {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    M.IsRegularBasis B := by
  classical
  have hx_bfs : IsBFS M.constraintMatrix M.rhsVec x := isBFS_iff.mpr ⟨B, hx⟩
  have hterm_pos : ∀ s : Fin M.numStates, 0 < x (.inr s) := hreg.term_pos_of_isBFS hx_bfs
  let sel : M.DetSelector := fun t s ↦ (hreg.existsUnique_action_pos_of_isBFS hx_bfs t s).choose
  rw [M.isRegularBasis_iff]
  refine ⟨sel, ?_⟩
  rw [← hreg.support_eq_basis hx]
  ext idx; cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    obtain ⟨⟨hpos, hzero⟩, _⟩ := (hreg.existsUnique_action_pos_of_isBFS hx_bfs t s).choose_spec
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_regularBasis_inl]
    exact ⟨fun hnz ↦ by by_contra hne; exact hnz (hzero a hne), fun h ↦ h ▸ hpos.ne'⟩
  | inr s => simp [M.inr_mem_regularBasis sel s, (hterm_pos s).ne']

/-- **Corollary 5.2 (uniqueness of basis)**: in a regular vMDP, every BFS has a unique basis. -/
theorem IsRegularVMDP.unique_basis_of_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    {B₁ B₂ : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hB₁ : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B₁ x)
    (hB₂ : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B₂ x) : B₁ = B₂ := by
  classical
  rw [← hreg.support_eq_basis hB₁, hreg.support_eq_basis hB₂]

/-- **Corollary 5.3**: in a regular vMDP, `policyOfFreq x` of any BFS `x` is
deterministic. -/
theorem IsRegularVMDP.isDeterministic_policyOfFreq_of_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    {x : M.VarIdx → ℝ} (hx : IsBFS M.constraintMatrix M.rhsVec x) :
    M.IsDeterministic
      (M.policyOfFreq x (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet)) := by
  rw [M.isDeterministic_iff_actionProb]
  intro t s
  obtain ⟨a', ⟨hpos, hzero⟩, _⟩ := hreg.existsUnique_action_pos_of_isBFS hx t s
  have hsum : ∑ a : Fin (M.numActions s), x (.inl (t, ⟨s, a⟩)) = x (.inl (t, ⟨s, a'⟩)) :=
    Finset.sum_eq_single a' (fun a _ ha ↦ hzero a ha) (by simp)
  exact ⟨a', by rw [M.actionProb_policyOfFreq_of_pos _ (by rwa [hsum]), hsum, div_self hpos.ne']⟩

/-- **Corollary 5.4**: every regular vMDP admits a deterministic efficient policy.
-/
theorem IsRegularVMDP.exists_deterministic_isEfficientPolicy {M : VMDP} (hreg : M.IsRegularVMDP) :
    ∃ π : M.Policy, M.IsDeterministic π ∧ M.IsEfficientPolicy π := by
  obtain ⟨x, hbfs, heff⟩ := M.exists_efficient_isBFS
  have hx : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hbfs.mem_lpFeasibleSet
  exact ⟨M.policyOfFreq x hx, hreg.isDeterministic_policyOfFreq_of_isBFS hbfs,
    (M.isEfficientPolicy_policyOfFreq_iff hx).mpr heff⟩

/-- **Proposition 5.5 / Proposition 6.3**: for every deterministic policy `π`,
`stateActionFreq π` is a basic feasible solution of `(vLP)`. -/
theorem isBFS_stateActionFreq_of_isDeterministic {π : M.Policy} (hπ : M.IsDeterministic π) :
    IsBFS M.constraintMatrix M.rhsVec (M.stateActionFreq π) := by
  obtain ⟨sel, rfl⟩ := M.exists_detSelector_eq hπ
  exact isBFS_iff.mpr ⟨M.regularBasis sel, M.isBasicFeasibleFor_regularBasis sel⟩

/-- **Proposition 5.5 + Corollary 5.2 (regular non-degeneracy)**: in a regular vMDP, every
deterministic policy induces a non-degenerate BFS with a regular basis. -/
theorem IsRegularVMDP.isNonDegenerateBFS_of_isDeterministic {M : VMDP} (hreg : M.IsRegularVMDP)
    {π : M.Policy} (hπ : M.IsDeterministic π) :
    ∃ B, M.IsRegularBasis B ∧
      IsNonDegenerateBFS M.constraintMatrix M.rhsVec B (M.stateActionFreq π) := by
  obtain ⟨sel, rfl⟩ := M.exists_detSelector_eq hπ
  exact ⟨M.regularBasis sel, M.isRegularBasis_iff.mpr ⟨sel, rfl⟩,
    hreg.isNonDegenerateBFS_of_isBasicFeasibleFor (M.isBasicFeasibleFor_regularBasis sel)⟩

/-- **Corollary 5.6 (`\label{cor7}`, policy direction)**: in a regular vMDP, `π` is deterministic
iff `stateActionFreq π` is a BFS of `(vLP)`. -/
theorem IsRegularVMDP.isDeterministic_iff_isBFS {M : VMDP} (hreg : M.IsRegularVMDP)
    (π : M.Policy) :
    M.IsDeterministic π ↔ IsBFS M.constraintMatrix M.rhsVec (M.stateActionFreq π) := by
  refine ⟨M.isBFS_stateActionFreq_of_isDeterministic, fun hbfs ↦ ?_⟩
  have hdet := hreg.isDeterministic_policyOfFreq_of_isBFS hbfs
  rwa [M.policyOfFreq_stateActionFreq (IsRegularVMDP.isRegularPolicy M hreg π)] at hdet

/-- **Corollary 5.6 (`\label{cor7}`, frequency direction)**: in a regular vMDP, `x ∈ P` is a BFS
iff `policyOfFreq x` is deterministic. -/
theorem IsRegularVMDP.isBFS_iff_isDeterministic_policyOfFreq {M : VMDP} (hreg : M.IsRegularVMDP)
    {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet) :
    IsBFS M.constraintMatrix M.rhsVec x ↔ M.IsDeterministic (M.policyOfFreq x hx) := by
  rw [hreg.isDeterministic_iff_isBFS, M.stateActionFreq_policyOfFreq x hx]

/-- **Corollary 5.6 (`\label{cor7}`, bijection)**: in a regular vMDP, canonical bijection between
deterministic policies and basic feasible solutions of `(vLP)`. -/
noncomputable def IsRegularVMDP.regularDetPolicyEquivBFS {M : VMDP} (hreg : M.IsRegularVMDP) :
    {π : M.Policy // M.IsDeterministic π} ≃
      {x : M.VarIdx → ℝ // IsBFS M.constraintMatrix M.rhsVec x} where
  toFun π := ⟨M.stateActionFreq π.1, M.isBFS_stateActionFreq_of_isDeterministic π.2⟩
  invFun x :=
    ⟨M.policyOfFreq x.1 (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ x.2.mem_lpFeasibleSet),
      hreg.isDeterministic_policyOfFreq_of_isBFS x.2⟩
  left_inv π := Subtype.ext (M.policyOfFreq_stateActionFreq
    (IsRegularVMDP.isRegularPolicy M hreg π.1))
  right_inv x := Subtype.ext (M.stateActionFreq_policyOfFreq x.1 _)

/-- Forward evaluation of `IsRegularVMDP.regularDetPolicyEquivBFS`. -/
@[simp]
theorem IsRegularVMDP.regularDetPolicyEquivBFS_apply {M : VMDP} (hreg : M.IsRegularVMDP)
    (π : {π : M.Policy // M.IsDeterministic π}) :
    (hreg.regularDetPolicyEquivBFS π).1 = M.stateActionFreq π.1 := by rfl

/-- Inverse evaluation of `IsRegularVMDP.regularDetPolicyEquivBFS`. -/
@[simp]
theorem IsRegularVMDP.regularDetPolicyEquivBFS_symm_apply {M : VMDP} (hreg : M.IsRegularVMDP)
    (x : {x : M.VarIdx → ℝ // IsBFS M.constraintMatrix M.rhsVec x}) :
    (hreg.regularDetPolicyEquivBFS.symm x).1 =
      M.policyOfFreq x.1 (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ x.2.mem_lpFeasibleSet) := by
  rfl

/-- **Corollary 5.7 (`\label{cor8}`, BFS count)**: in a regular vMDP, `(vLP)` has exactly
`(∏ s, k_s)^(T - 1)` basic feasible solutions. -/
theorem IsRegularVMDP.card_isBFS {M : VMDP} (hreg : M.IsRegularVMDP) :
    {x : M.VarIdx → ℝ | IsBFS M.constraintMatrix M.rhsVec x}.ncard =
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
  let e : (Set.univ : Set M.DetSelector) ≃
      {x : M.VarIdx → ℝ | IsBFS M.constraintMatrix M.rhsVec x} :=
    (Equiv.Set.univ M.DetSelector).trans
      (M.detSelectorEquivDetPolicy.trans hreg.regularDetPolicyEquivBFS)
  rw [← Set.ncard_congr' e, Set.ncard_univ, Nat.card_eq_fintype_card, M.card_detSelector]

/-- **Corollary 5.7 (`\label{cor8}`, vertex count)**: in a regular vMDP, `P` has exactly
`(∏ s, k_s)^(T - 1)` extreme points. -/
theorem IsRegularVMDP.card_extremePoints {M : VMDP} (hreg : M.IsRegularVMDP) :
    (Set.extremePoints ℝ M.stateActionFreqSet).ncard =
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
  have heq : Set.extremePoints ℝ M.stateActionFreqSet =
      {x : M.VarIdx → ℝ | IsBFS M.constraintMatrix M.rhsVec x} := by
    ext x
    rw [M.stateActionFreqSet_eq_lpFeasibleSet,
      mem_extremePoints_iff_isBFS M.surjective_constraintMatrix_mulVecLin]; rfl
  rw [heq, hreg.card_isBFS]

/-! ### 4. Section 6 — Deterministic Policies, General Case -/

/-- Any feasible `x ∈ P` supported on the actions of `sel` equals `stateActionFreq (detPolicy sel)`.
-/
theorem stateActionFreq_detPolicy_eq_of_support (sel : M.DetSelector) {x : M.VarIdx → ℝ}
    (hx : x ∈ M.stateActionFreqSet)
    (hzero : ∀ t s a, a ≠ sel t s → x (.inl (t, ⟨s, a⟩)) = 0) :
    x = M.stateActionFreq (M.detPolicy sel) := by
  rw [← M.basicSolution_regularBasis_eq_stateActionFreq sel]
  refine eq_basicSolution_of_mulVec_eq_of_support_subset (M.isLPBasis_regularBasis sel)
    (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).mulVec_eq fun idx hnot ↦ ?_
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    exact hzero t s a (by simpa [mem_regularBasis_inl] using hnot)
  | inr s => exact absurd (M.inr_mem_regularBasis sel s) hnot

/-- **Lemma 6.1**: for every selector `sel`, there exists a unique `x ∈ P`
vanishing on all `a ≠ sel t s`; moreover `x = stateActionFreq (detPolicy sel)` is a vertex. -/
theorem existsUnique_stateActionFreq_of_detSelector (sel : M.DetSelector) :
    ∃! x : M.VarIdx → ℝ, x ∈ M.stateActionFreqSet ∧
      ∀ t s a, a ≠ sel t s → x (.inl (t, ⟨s, a⟩)) = 0 :=
  ⟨M.stateActionFreq (M.detPolicy sel),
    ⟨M.stateActionFreq_mem_stateActionFreqSet (M.detPolicy sel), fun t s a hne ↦ by
      simp [M.stateActionFreq_inl, M.actionProb_detPolicy, hne]⟩,
    fun _ ⟨hx, hzero⟩ ↦ M.stateActionFreq_detPolicy_eq_of_support sel hx hzero⟩

/-- **Proposition 6.3**: for every deterministic policy `π`, `stateActionFreq π`
is an extreme point of `P` and admits a regular basic feasible solution. -/
theorem isExtreme_and_hasRegularBFS_of_isDeterministic {π : M.Policy} (hπ : M.IsDeterministic π) :
    M.stateActionFreq π ∈ Set.extremePoints ℝ M.stateActionFreqSet ∧
      M.HasRegularBFS (M.stateActionFreq π) := by
  obtain ⟨sel, rfl⟩ := M.exists_detSelector_eq hπ
  have hreg : M.HasRegularBFS (M.stateActionFreq (M.detPolicy sel)) :=
    M.hasRegularBFS_iff.mpr ⟨M.regularBasis sel,
      M.isRegularBFS_iff.mpr ⟨M.isRegularBasis_iff.mpr ⟨sel, rfl⟩,
        M.isBasicFeasibleFor_regularBasis sel⟩⟩
  exact ⟨hreg.mem_extremePoints, hreg⟩

/-- Regularizing a deterministic policy preserves determinism. -/
theorem isDeterministic_regularize {π : M.Policy} (hπ : M.IsDeterministic π) :
    M.IsDeterministic (M.regularize π) := by
  rw [M.isDeterministic_iff]; intro t s
  by_cases hreach : M.IsReachable π t.castSucc s
  · rw [M.regularize_of_isReachable hreach]; exact M.isDeterministic_iff.mp hπ t s
  · rw [M.regularize_of_not_isReachable hreach]; exact ⟨M.defaultAction s, rfl⟩

/-- **Proposition 6.4**: every point `x` admitting a regular BFS is realized as `stateActionFreq π`
by a regular deterministic policy `π ∈ Π_r ∩ Π^D`. -/
theorem exists_regular_deterministic_of_hasRegularBFS {x : M.VarIdx → ℝ}
    (hreg : M.HasRegularBFS x) :
    ∃ π : M.Policy, M.IsDeterministic π ∧ M.IsRegularPolicy π ∧ M.stateActionFreq π = x := by
  obtain ⟨sel, rfl⟩ := M.hasRegularBFS_iff_exists_detSelector.mp hreg
  exact ⟨M.regularize (M.detPolicy sel),
    M.isDeterministic_regularize (M.isDeterministic_detPolicy sel),
    M.isRegularPolicy_regularize _, M.stateActionFreq_regularize _⟩

/-- **Finite-horizon single-epoch affinity**: changing a policy only at a single epoch `t₀` acts
affinely on the induced state-action frequency vector `stateActionFreq`. -/
theorem stateActionFreq_update_convexCombo {π π₁ π₂ : M.Policy}
    {t₀ : Fin M.numDecisionEpochs} {lam : ℝ}
    (hother : ∀ t ≠ t₀, ∀ s, π₁ t s = π t s ∧ π₂ t s = π t s)
    (hat : ∀ s a, M.actionProb π t₀ s a =
      lam * M.actionProb π₁ t₀ s a + (1 - lam) * M.actionProb π₂ t₀ s a) :
    M.stateActionFreq π = lam • M.stateActionFreq π₁ + (1 - lam) • M.stateActionFreq π₂ := by
  have hdist_le : ∀ (j : Fin M.numStates) (r : Fin (M.numDecisionEpochs + 1)),
      r ≤ t₀.castSucc →
        M.stateDistGiven π₁ j r = M.stateDistGiven π j r ∧
          M.stateDistGiven π₂ j r = M.stateDistGiven π j r := fun j r ↦ by
    induction r using Fin.induction with
    | zero => intro _; simp
    | succ t ih =>
      intro hle
      have ht_ne : t ≠ t₀ := fun h ↦ (not_le.mpr Fin.castSucc_lt_succ) (h ▸ hle)
      obtain ⟨h1, h2⟩ := ih (le_trans Fin.castSucc_lt_succ.le hle)
      refine ⟨?_, ?_⟩
      · rw [M.stateDistGiven_succ, M.stateDistGiven_succ, h1]
        congr 1; funext s; rw [(hother t ht_ne s).1]
      · rw [M.stateDistGiven_succ, M.stateDistGiven_succ, h2]
        congr 1; funext s; rw [(hother t ht_ne s).2]
  have hdist_aff : ∀ (j : Fin M.numStates) (r : Fin (M.numDecisionEpochs + 1))
      (s : Fin M.numStates),
      (M.stateDistGiven π j r s).toReal =
        lam * (M.stateDistGiven π₁ j r s).toReal +
          (1 - lam) * (M.stateDistGiven π₂ j r s).toReal := fun j r ↦ by
    induction r using Fin.induction with
    | zero => intro s; simp only [M.stateDistGiven_zero]; ring
    | succ t ih =>
      intro s
      rw [M.stateDistGiven_succ_toReal π, M.stateDistGiven_succ_toReal π₁,
        M.stateDistGiven_succ_toReal π₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ht : t = t₀
      · subst ht; obtain ⟨h1, h2⟩ := hdist_le j t.castSucc le_rfl; rw [h1, h2, hat s' a]; ring
      · have ha1 : M.actionProb π₁ t s' a = M.actionProb π t s' a := by
          rw [M.actionProb_def, M.actionProb_def, (hother t ht s').1]
        have ha2 : M.actionProb π₂ t s' a = M.actionProb π t s' a := by
          rw [M.actionProb_def, M.actionProb_def, (hother t ht s').2]
        rw [ha1, ha2, ih s']; ring
  funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    rw [M.stateActionFreq_inl π, M.stateActionFreq_inl π₁, M.stateActionFreq_inl π₂]
    by_cases ht : t = t₀
    · subst ht
      simp_rw [fun j ↦ (hdist_le j t.castSucc le_rfl).1,
        fun j ↦ (hdist_le j t.castSucc le_rfl).2, hat s a]; ring
    · have ha1 : M.actionProb π₁ t s a = M.actionProb π t s a := by
        rw [M.actionProb_def, M.actionProb_def, (hother t ht s).1]
      have ha2 : M.actionProb π₂ t s a = M.actionProb π t s a := by
        rw [M.actionProb_def, M.actionProb_def, (hother t ht s).2]
      rw [ha1, ha2]
      have hsum : (∑ j : Fin M.numStates,
            M.initDist j * (M.stateDistGiven π j t.castSucc s).toReal) =
          lam * (∑ j : Fin M.numStates,
            M.initDist j * (M.stateDistGiven π₁ j t.castSucc s).toReal) +
          (1 - lam) * (∑ j : Fin M.numStates,
            M.initDist j * (M.stateDistGiven π₂ j t.castSucc s).toReal) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hdist_aff j t.castSucc s]; ring
      rw [hsum]; ring
  | inr s =>
    rw [M.stateActionFreq_inr π, M.stateActionFreq_inr π₁, M.stateActionFreq_inr π₂,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdist_aff j (Fin.last M.numDecisionEpochs) s]; ring

/-- Every extreme point `x` of `stateActionFreqSet` has a deterministic return policy
`policyOfFreq x` (key step for Proposition 6.6 and Corollary 6.7). -/
theorem isDeterministic_policyOfFreq_of_mem_extremePoints {x : M.VarIdx → ℝ}
    (hx : x ∈ Set.extremePoints ℝ M.stateActionFreqSet) :
    M.IsDeterministic (M.policyOfFreq x hx.1) := by
  classical
  let π := M.policyOfFreq x hx.1
  have hfreq : M.stateActionFreq π = x := M.stateActionFreq_policyOfFreq x hx.1
  have hreg : M.IsRegularPolicy π := M.isRegularPolicy_policyOfFreq x hx.1
  by_contra hndet
  rw [M.isDeterministic_iff_actionProb] at hndet; push Not at hndet
  obtain ⟨t₀, s₀, hne1⟩ := hndet
  have hreach : M.IsReachable π t₀.castSucc s₀ := by
    by_contra hunreach
    have hpure : M.policyOfFreq x hx.1 t₀ s₀ = PMF.pure (M.defaultAction s₀) :=
      M.isRegularPolicy_iff.mp hreg t₀ s₀ hunreach
    exact hne1 (M.defaultAction s₀) (by rw [M.actionProb_def, hpure]; simp)
  have hex_pos : ∃ a₀ : Fin (M.numActions s₀), 0 < M.actionProb π t₀ s₀ a₀ := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ a : Fin (M.numActions s₀), M.actionProb π t₀ s₀ a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hnone a) (M.actionProb_nonneg π t₀ s₀ a)
    linarith [M.sum_actionProb π t₀ s₀]
  obtain ⟨a₀, ha₀_pos⟩ := hex_pos
  let lam : ℝ := M.actionProb π t₀ s₀ a₀
  have hlam_lt : lam < 1 := lt_of_le_of_ne (by
    have := Finset.single_le_sum (f := fun a ↦ M.actionProb π t₀ s₀ a)
      (fun a _ ↦ M.actionProb_nonneg π t₀ s₀ a) (Finset.mem_univ a₀)
    rwa [M.sum_actionProb] at this) (hne1 a₀)
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  let μ₂ : PMF (Fin (M.numActions s₀)) :=
    PMF.ofFintype
      (fun a ↦ ENNReal.ofReal (if a = a₀ then 0 else M.actionProb π t₀ s₀ a / (1 - lam))) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (M.actionProb_nonneg π t₀ s₀ a) h1m_pos.le)]
        have hsum_rem : (∑ a : Fin (M.numActions s₀),
            if a = a₀ then (0 : ℝ) else M.actionProb π t₀ s₀ a / (1 - lam)) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ite_eq_left_iff.mpr (by simp), zero_add]
          have heq : (∑ a ∈ Finset.univ.erase a₀,
              if a = a₀ then (0 : ℝ) else M.actionProb π t₀ s₀ a / (1 - lam)) =
              (∑ a ∈ Finset.univ.erase a₀, M.actionProb π t₀ s₀ a) / (1 - lam) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
          rw [heq]
          have htot := Finset.add_sum_erase Finset.univ (fun a ↦ M.actionProb π t₀ s₀ a)
            (Finset.mem_univ a₀)
          rw [M.sum_actionProb] at htot
          have hnum : ∑ a ∈ Finset.univ.erase a₀, M.actionProb π t₀ s₀ a = 1 - lam := by
            dsimp only [lam]; linarith
          rw [hnum, div_self h1m_pos.ne']
        rw [hsum_rem, ENNReal.ofReal_one]
  let π₁ : M.Policy := fun t s ↦
    if ht : t = t₀ then if hs : s = s₀ then hs ▸ PMF.pure a₀ else π t s else π t s
  let π₂ : M.Policy := fun t s ↦
    if ht : t = t₀ then if hs : s = s₀ then hs ▸ μ₂ else π t s else π t s
  have hother : ∀ t ≠ t₀, ∀ s, π₁ t s = π t s ∧ π₂ t s = π t s := fun t ht s ↦ by
    simp [π₁, π₂, ht]
  have hπ₁_at : ∀ a, M.actionProb π₁ t₀ s₀ a = if a = a₀ then 1 else 0 := fun a ↦ by
    simp only [M.actionProb_def, π₁, ↓reduceDIte, PMF.pure_apply]; split_ifs <;> simp
  have hπ₂_at : ∀ a, M.actionProb π₂ t₀ s₀ a =
      if a = a₀ then 0 else M.actionProb π t₀ s₀ a / (1 - lam) := fun a ↦ by
    simp only [M.actionProb_def, π₂, ↓reduceDIte, μ₂, PMF.ofFintype_apply]
    split_ifs
    · simp
    · rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg h1m_pos.le)]
  have hat : ∀ s a, M.actionProb π t₀ s a =
      lam * M.actionProb π₁ t₀ s a + (1 - lam) * M.actionProb π₂ t₀ s a := fun s a ↦ by
    by_cases hs : s = s₀
    · subst hs; rw [hπ₁_at, hπ₂_at]
      by_cases ha : a = a₀
      · subst ha; simp [lam]
      · simp only [ha, ↓reduceIte, mul_zero, zero_add]; exact (mul_div_cancel₀ _ h1m_pos.ne').symm
    · have h1 : M.actionProb π₁ t₀ s a = M.actionProb π t₀ s a := by
        simp [M.actionProb_def, π₁, hs]
      have h2 : M.actionProb π₂ t₀ s a = M.actionProb π t₀ s a := by
        simp [M.actionProb_def, π₂, hs]
      rw [h1, h2]; ring
  have hcombo : x = lam • M.stateActionFreq π₁ + (1 - lam) • M.stateActionFreq π₂ := by
    rw [← hfreq]; exact M.stateActionFreq_update_convexCombo hother hat
  have hmem_seg : x ∈ openSegment ℝ (M.stateActionFreq π₁) (M.stateActionFreq π₂) :=
    ⟨lam, 1 - lam, ha₀_pos, h1m_pos, add_sub_cancel _ _, hcombo.symm⟩
  have heq₁ : M.stateActionFreq π₁ = x :=
    hx.2 (M.stateActionFreq_mem_stateActionFreqSet π₁)
      (M.stateActionFreq_mem_stateActionFreqSet π₂) hmem_seg
  have heq₂ : M.stateActionFreq π₂ = x :=
    hx.2 (M.stateActionFreq_mem_stateActionFreqSet π₂)
      (M.stateActionFreq_mem_stateActionFreqSet π₁) (by rwa [openSegment_symm] at hmem_seg)
  have hdist₁ : ∀ j, M.stateDistGiven π₁ j t₀.castSucc = M.stateDistGiven π j t₀.castSucc := by
    intro j
    suffices h : ∀ r : Fin (M.numDecisionEpochs + 1), r ≤ t₀.castSucc →
        M.stateDistGiven π₁ j r = M.stateDistGiven π j r from h t₀.castSucc le_rfl
    intro r; induction r using Fin.induction with
    | zero => intro _; simp
    | succ t ih =>
      intro hle
      have ht_ne : t ≠ t₀ := fun h ↦ (not_le.mpr Fin.castSucc_lt_succ) (h ▸ hle)
      rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih (le_trans Fin.castSucc_lt_succ.le hle)]
      congr 1; funext s; rw [(hother t ht_ne s).1]
  have hval₁ : 0 < M.stateActionFreq π₁ (.inl (t₀, ⟨s₀, a₀⟩)) := by
    rw [M.stateActionFreq_inl, hπ₁_at a₀, ite_eq_left_iff.mpr (by simp), mul_one]
    simp_rw [hdist₁, ← M.sum_stateActionFreq_inl]
    exact (M.isReachable_castSucc_iff_sum_pos π t₀ s₀).mp hreach
  have hval₂ : M.stateActionFreq π₂ (.inl (t₀, ⟨s₀, a₀⟩)) = 0 := by
    rw [M.stateActionFreq_inl, hπ₂_at a₀, ite_eq_left_iff.mpr (by simp), mul_zero]
  have hcontr := congrFun (heq₁.trans heq₂.symm) (.inl (t₀, ⟨s₀, a₀⟩))
  linarith

/-- **Proposition 6.6**: every extreme point of `stateActionFreqSet` admits a
representation as a regular basic feasible solution of `(vLP)`. -/
theorem hasRegularBFS_of_mem_extremePoints {x : M.VarIdx → ℝ}
    (hx : x ∈ Set.extremePoints ℝ M.stateActionFreqSet) :
    M.HasRegularBFS x := by
  have hreg := (M.isExtreme_and_hasRegularBFS_of_isDeterministic
    (M.isDeterministic_policyOfFreq_of_mem_extremePoints hx)).2
  rwa [M.stateActionFreq_policyOfFreq x hx.1] at hreg

/-- **Corollary 6.5 (unconditional)**: every finite-horizon vMDP admits a regular deterministic
efficient policy. -/
theorem exists_deterministic_isEfficientPolicy :
    ∃ π : M.Policy, M.IsDeterministic π ∧ M.IsRegularPolicy π ∧ M.IsEfficientPolicy π := by
  obtain ⟨x, hbfs, heff⟩ := M.exists_efficient_isBFS
  have hx_ext : x ∈ Set.extremePoints ℝ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hbfs.mem_extremePoints
  exact ⟨M.policyOfFreq x hx_ext.1,
    M.isDeterministic_policyOfFreq_of_mem_extremePoints hx_ext,
    M.isRegularPolicy_policyOfFreq x hx_ext.1,
    (M.isEfficientPolicy_policyOfFreq_iff hx_ext.1).mpr heff⟩

/-- **Corollary 6.7 (frequency form)**: `x ∈ P` is an extreme point iff `policyOfFreq x` is
deterministic. -/
theorem mem_extremePoints_iff_isDeterministic_policyOfFreq {x : M.VarIdx → ℝ}
    (hx : x ∈ M.stateActionFreqSet) :
    x ∈ Set.extremePoints ℝ M.stateActionFreqSet ↔ M.IsDeterministic (M.policyOfFreq x hx) := by
  refine ⟨M.isDeterministic_policyOfFreq_of_mem_extremePoints, fun hdet ↦ ?_⟩
  have hext := (M.isExtreme_and_hasRegularBFS_of_isDeterministic hdet).1
  rwa [M.stateActionFreq_policyOfFreq x hx] at hext

/-- **Corollary 6.7 (policy form)**: `π` is equivalent to a deterministic policy iff
`stateActionFreq π` is an extreme point of `P`. -/
theorem exists_deterministic_equiv_iff_mem_extremePoints (π : M.Policy) :
    (∃ π' : M.Policy, M.IsDeterministic π' ∧ M.PolicyEquiv π π') ↔
      M.stateActionFreq π ∈ Set.extremePoints ℝ M.stateActionFreqSet := by
  constructor
  · rintro ⟨π', hdet, heq⟩
    rw [M.policyEquiv_iff_stateActionFreq_eq.mp heq]
    exact (M.isExtreme_and_hasRegularBFS_of_isDeterministic hdet).1
  · intro hext
    refine ⟨M.policyOfFreq (M.stateActionFreq π) (M.stateActionFreq_mem_stateActionFreqSet π),
      M.isDeterministic_policyOfFreq_of_mem_extremePoints hext, ?_⟩
    rw [M.policyEquiv_iff_stateActionFreq_eq, M.stateActionFreq_policyOfFreq]

/-- Canonical bijection between `Π_r ∩ Π^D` and `Set.extremePoints ℝ stateActionFreqSet`. -/
noncomputable def regularDetPolicyEquivExtremePoints :
    {π : M.Policy // M.IsRegularPolicy π ∧ M.IsDeterministic π} ≃
      Set.extremePoints ℝ M.stateActionFreqSet where
  toFun π := ⟨M.stateActionFreq π.1, (M.isExtreme_and_hasRegularBFS_of_isDeterministic π.2.2).1⟩
  invFun x :=
    ⟨M.policyOfFreq x.1 x.2.1, M.isRegularPolicy_policyOfFreq x.1 x.2.1,
      M.isDeterministic_policyOfFreq_of_mem_extremePoints x.2⟩
  left_inv π := Subtype.ext (M.policyOfFreq_stateActionFreq π.2.1)
  right_inv x := Subtype.ext (M.stateActionFreq_policyOfFreq x.1 x.2.1)

/-- Forward evaluation of `regularDetPolicyEquivExtremePoints`. -/
@[simp]
theorem regularDetPolicyEquivExtremePoints_apply
    (π : {π : M.Policy // M.IsRegularPolicy π ∧ M.IsDeterministic π}) :
    (M.regularDetPolicyEquivExtremePoints π).1 = M.stateActionFreq π.1 := by rfl

/-- Inverse evaluation of `regularDetPolicyEquivExtremePoints`. -/
@[simp]
theorem regularDetPolicyEquivExtremePoints_symm_apply
    (x : Set.extremePoints ℝ M.stateActionFreqSet) :
    (M.regularDetPolicyEquivExtremePoints.symm x).1 = M.policyOfFreq x.1 x.2.1 := by rfl

/-- **Section 6 vertex count identity**: `card(ext P) = card(Π_r ∩ Π^D)`. -/
theorem card_extremePoints_eq_card_regular_deterministic :
    (Set.extremePoints ℝ M.stateActionFreqSet).ncard =
      {π : M.Policy | M.IsRegularPolicy π ∧ M.IsDeterministic π}.ncard :=
  Set.ncard_congr' M.regularDetPolicyEquivExtremePoints.symm

/-- **Section 6 vertex upper bound**: `card(ext P) ≤ (∏ s, k_s)^(T - 1)`. -/
theorem card_extremePoints_le :
    (Set.extremePoints ℝ M.stateActionFreqSet).ncard ≤
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
  have hfin : {π : M.Policy | M.IsDeterministic π}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv M.DetSelector M.detSelectorEquivDetPolicy)
  have hcard_det : {π : M.Policy | M.IsDeterministic π}.ncard =
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
    let e : (Set.univ : Set M.DetSelector) ≃ {π : M.Policy | M.IsDeterministic π} :=
      (Equiv.Set.univ M.DetSelector).trans M.detSelectorEquivDetPolicy
    rw [← Set.ncard_congr' e, Set.ncard_univ, Nat.card_eq_fintype_card, M.card_detSelector]
  rw [M.card_extremePoints_eq_card_regular_deterministic, ← hcard_det]
  exact Set.ncard_le_ncard (fun _ h ↦ h.2) hfin

/-- Policy equivalence setoid on the subtype of deterministic policies `Π^D`. -/
def detPolicySetoid : Setoid {π : M.Policy // M.IsDeterministic π} where
  r π₁ π₂ := M.PolicyEquiv π₁.1 π₂.1
  iseqv :=
    ⟨fun _ ↦ M.equivalence_policyEquiv.refl _,
     fun h ↦ M.equivalence_policyEquiv.symm h,
     fun h₁ h₂ ↦ M.equivalence_policyEquiv.trans h₁ h₂⟩

/-- Canonical bijection between `Π^D /_~` and `Π_r ∩ Π^D`. -/
noncomputable def quotientDetPolicyEquivRegularDetPolicy :
    Quotient M.detPolicySetoid ≃ {π : M.Policy // M.IsRegularPolicy π ∧ M.IsDeterministic π} where
  toFun := Quotient.lift
    (fun π ↦ ⟨M.regularize π.1, M.isRegularPolicy_regularize π.1,
      M.isDeterministic_regularize π.2⟩)
    (fun _ _ h ↦ Subtype.ext (M.policyEquiv_iff.mp h))
  invFun π := Quotient.mk M.detPolicySetoid ⟨π.1, π.2.2⟩
  left_inv q := Quotient.inductionOn q fun π ↦ Quotient.sound <| by
    change M.PolicyEquiv (M.regularize π.1) π.1; rw [M.policyEquiv_iff, M.regularize_idem]
  right_inv π := Subtype.ext (M.regularize_eq_self_of_isRegular π.2.1)

/-- **Section 6 quotient count identity**: `card(ext P) = card(Π^D /_~)`. -/
theorem card_extremePoints_eq_card_quotientDetPolicy :
    (Set.extremePoints ℝ M.stateActionFreqSet).ncard =
      Nat.card (Quotient M.detPolicySetoid) := by
  have heq := M.quotientDetPolicyEquivRegularDetPolicy.trans M.regularDetPolicyEquivExtremePoints
  rw [← Set.ncard_univ, Set.ncard_congr' ((Equiv.Set.univ _).trans heq)]

/-! ### 5. Equivalent Deterministic Policy Count over Unreachable State-Epoch Pairs -/

/-- The finite set of decision-epoch/state pairs `(t, s)` unreachable under policy `π`. -/
noncomputable def unreachPairs (π : M.Policy) :
    Finset (Fin M.numDecisionEpochs × Fin M.numStates) :=
  let _ := Classical.decPred fun p : Fin M.numDecisionEpochs × Fin M.numStates ↦
    ¬ M.IsReachable π p.1.castSucc p.2
  Finset.univ.filter fun p ↦ ¬ M.IsReachable π p.1.castSucc p.2

/-- Definitional equality for `VMDP.unreachPairs`. -/
theorem unreachPairs_def (π : M.Policy) :
    M.unreachPairs π =
      (let _ := Classical.decPred fun p : Fin M.numDecisionEpochs × Fin M.numStates ↦
        ¬ M.IsReachable π p.1.castSucc p.2;
      Finset.univ.filter fun p ↦ ¬ M.IsReachable π p.1.castSucc p.2) := by rfl

/-- Membership characterization for `VMDP.unreachPairs`. -/
@[simp]
theorem mem_unreachPairs_iff {π : M.Policy} {p : Fin M.numDecisionEpochs × Fin M.numStates} :
    p ∈ M.unreachPairs π ↔ ¬ M.IsReachable π p.1.castSucc p.2 := by
  rw [unreachPairs_def]; simp

/-- Two policies are equivalent iff they agree at every state-epoch pair reachable under the first.
-/
theorem policyEquiv_iff_agree_on_reachable {π π' : M.Policy} :
    M.PolicyEquiv π π' ↔ ∀ t s, M.IsReachable π t.castSucc s → π' t s = π t s := by
  constructor
  · intro heq t s hreach
    have hreg : M.regularize π = M.regularize π' := M.policyEquiv_iff.mp heq
    have hreach' : M.IsReachable π' t.castSucc s := by
      rw [← M.isReachable_regularize_iff, ← hreg, M.isReachable_regularize_iff]; exact hreach
    calc π' t s = M.regularize π' t s := (M.regularize_of_isReachable hreach').symm
      _ = M.regularize π t s := by rw [hreg]
      _ = π t s := M.regularize_of_isReachable hreach
  · intro hagree
    have hdist : ∀ (j : Fin M.numStates) (r : Fin (M.numDecisionEpochs + 1)),
        M.stateDistGiven π' j r = M.stateDistGiven π j r := fun j r ↦ by
      induction r using Fin.induction with
      | zero => simp
      | succ t ih =>
        rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih]
        ext j'; simp only [PMF.bind_apply]
        refine tsum_congr fun s ↦ ?_
        by_cases hs : M.IsReachable π t.castSucc s
        · rw [hagree t s hs]
        · have h0 : M.stateDistGiven π j t.castSucc s = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp (M.stateDistGiven_toReal_eq_zero_of_not_reach hs j)
              |>.resolve_right (PMF.apply_ne_top _ _)
          simp [h0]
    rw [M.policyEquiv_iff_stateActionFreq_eq]; funext idx; cases idx with
    | inl p =>
      rcases p with ⟨t, ⟨s, a⟩⟩
      rw [M.stateActionFreq_inl, M.stateActionFreq_inl]; simp_rw [hdist]
      by_cases hs : M.IsReachable π t.castSucc s
      · rw [M.actionProb_def, M.actionProb_def, hagree t s hs]
      · simp [M.stateDistGiven_toReal_eq_zero_of_not_reach hs]
    | inr s => simp_rw [M.stateActionFreq_inr, hdist]

/-- Exact size of the deterministic equivalence class `{π' ∈ Π^D | π ~ π'}`:
`∏ p ∈ unreachPairs π, numActions p.2`. -/
theorem card_equiv_detPolicies {π : M.Policy} (hπ : M.IsDeterministic π) :
    {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π'}.ncard =
      ∏ p ∈ M.unreachPairs π, M.numActions p.2 := by
  classical
  obtain ⟨sel₀, hsel₀⟩ := M.exists_detSelector_eq hπ
  let f : ((p : M.unreachPairs π) → Fin (M.numActions p.1.2)) → M.Policy := fun g ↦
    M.detPolicy fun t s ↦ if h : (t, s) ∈ M.unreachPairs π then g ⟨(t, s), h⟩ else sel₀ t s
  have hf_mem : ∀ g, f g ∈ {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π'} := fun g ↦ by
    refine ⟨M.isDeterministic_detPolicy _, M.policyEquiv_iff_agree_on_reachable.mpr fun t s hr ↦ ?_⟩
    have hnot : (t, s) ∉ M.unreachPairs π := by rw [M.mem_unreachPairs_iff]; exact not_not.mpr hr
    simp only [f, M.detPolicy_apply, hnot, ↓reduceDIte]
    rw [← M.detPolicy_apply sel₀ t s, hsel₀]
  have hf_inj : Function.Injective f := fun g₁ g₂ h ↦ by
    have hsel := M.detPolicy_injective h
    funext ⟨⟨t, s⟩, hp⟩; simpa [hp] using congrFun (congrFun hsel t) s
  have hf_surj : ∀ π' ∈ {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π'},
      ∃ g, f g = π' := fun π' ⟨hdet', heq⟩ ↦ by
    obtain ⟨sel', hsel'⟩ := M.exists_detSelector_eq hdet'
    refine ⟨fun p ↦ sel' p.1.1 p.1.2, funext fun t ↦ funext fun s ↦ ?_⟩
    by_cases h : (t, s) ∈ M.unreachPairs π
    · simp only [f, M.detPolicy_apply, h, ↓reduceDIte]
      rw [← M.detPolicy_apply sel' t s, hsel']
    · have hr : M.IsReachable π t.castSucc s := not_not.mp ((M.mem_unreachPairs_iff).not.mp h)
      simp only [f, M.detPolicy_apply, h, ↓reduceDIte]
      rw [← M.detPolicy_apply sel₀ t s, hsel₀,
        (M.policyEquiv_iff_agree_on_reachable.mp heq t s hr).symm]
  have himg : Set.range f = {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π'} :=
    Set.ext fun π' ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ hf_mem g, hf_surj π'⟩
  rw [← himg, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_coe_sort (M.unreachPairs π) fun p ↦ M.numActions p.2

/-- Exact count of deterministic policies `π' ≠ π` equivalent to a deterministic policy `π`:
`(∏ p ∈ unreachPairs π, numActions p.2) - 1`. -/
theorem card_other_equiv_detPolicies {π : M.Policy} (hπ : M.IsDeterministic π) :
    {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π' ∧ π' ≠ π}.ncard =
      (∏ p ∈ M.unreachPairs π, M.numActions p.2) - 1 := by
  let S : Set M.Policy := {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π'}
  have hS_fin : S.Finite :=
    (Set.finite_coe_iff.mp (Finite.of_equiv M.DetSelector M.detSelectorEquivDetPolicy)).subset
      (fun _ h ↦ Set.mem_ofPred_eq.mpr h.1)
  have hmem : π ∈ S := ⟨hπ, M.equivalence_policyEquiv.refl π⟩
  have heq : {π' : M.Policy | M.IsDeterministic π' ∧ M.PolicyEquiv π π' ∧ π' ≠ π} = S \ {π} := by
    ext π'; simp [S, and_assoc]
  rw [heq]
  have hins : insert π (S \ {π}) = S := by
    ext x; by_cases hx : x = π <;> simp [hx, hmem]
  have hcard := Set.ncard_insert_of_notMem (a := π) (s := S \ {π}) (by simp)
    (hS_fin.subset Set.sdiff_subset)
  rw [hins, M.card_equiv_detPolicies hπ] at hcard; omega

/-- Restricting the equivalence-class product to unreachable pairs with `1 < numActions p.2`
does not change its value. -/
theorem prod_unreachPairs_eq_prod_filter_gt_one (π : M.Policy) :
    (∏ p ∈ M.unreachPairs π, M.numActions p.2) =
      ∏ p ∈ (M.unreachPairs π).filter (fun p ↦ 1 < M.numActions p.2), M.numActions p.2 := by
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
  have hle : M.numActions p.2 ≤ 1 := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hp, hlt⟩)
  have hpos := M.numActions_pos p.2; omega

end VMDP

end Papers.arxiv_2502_13697
