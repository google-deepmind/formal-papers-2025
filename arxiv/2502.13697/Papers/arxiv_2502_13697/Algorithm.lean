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

public import Papers.arxiv_2502_13697.ConsequencesAndVertices
public import Papers.arxiv_2502_13697.VertexGraph

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7: Algorithm for Enumerating Efficient Deterministic Policies

This module formalizes the simplex-pivot, auxiliary-LP efficiency test, vertex-graph search, and
termination/completeness theory of Section 7 of Mifrani and Noll's
finite-horizon vector-valued Markov decision process (vMDP) framework:

1. **Simplex Pivots Between Regular Bases (Lemma 7.1)**: changing a deterministic
   selector at a single `(t₀, s₀)` exchanges one column of `regularBasis sel` for one nonbasic
   column in the same `(t₀, s₀)` block, yielding either an adjacent vertex of `P` or the same
   vertex (only possible at a degenerate BFS, and excluded for regular vMDPs).
2. **Auxiliary LP Efficiency Tests (Theorem 7.2 `\label{thm_cor22}`, Remark 7.3
   `\label{test_regular}`, Corollary 7.4 `\label{cor_thm_cor22}`)**: boundedness of the
   Evans–Steuer scalar auxiliary LP (7.1) characterizes efficiency of any BFS (and its simplified
   form without degeneracy slacks characterizes non-degenerate BFSs and all BFSs of regular vMDPs)
   and of deterministic policies.
3. **Preliminary Phase, Vertex-Graph Connectedness, and Dominance**: positive-weight scalarization
   constructs an initial efficient regular BFS; all efficient vertices are connected along edges of
   `P`; when there is a unique efficient vertex `x₀`, `C *ᵥ x₀` dominates the entire value set.
4. **Algorithm 1 and Finite Termination / Exactness (Proposition 7.5)**: formal
   transition system (`AlgoState`, `AlgoStep`, `AlgoSteps`) and total active-vertex-parameterized
   runner (`algoEnumerate`) enumerating all efficient vertices with regular BFS representations via
   Theorem 7.2, together with offline retrieval of regular efficient deterministic policies via
   `policyOfFreq`.

## Main declarations

- `VMDP.regularBasis_pivot_sdiff`, `VMDP.regularBasis_pivot_eq`,
  `VMDP.regularPivot_isAdjacentVertex_or_eq`, `VMDP.IsRegularVMDP.regularPivot_isAdjacentVertex`.
- `VMDP.isEfficientLP_iff_evansSteuerAux_bddAbove`,
  `VMDP.isEfficientLP_iff_evansSteuerAux_isGreatest_zero`,
  `VMDP.isEfficientLP_iff_evansSteuerNondeg_bddAbove`,
  `VMDP.IsRegularVMDP.isEfficientLP_iff_evansSteuerNondeg_bddAbove`,
  `VMDP.isEfficientPolicy_det_iff_evansSteuerAux_bddAbove`,
  `VMDP.isEfficientPolicy_detPolicy_iff_evansSteuerAux_bddAbove`.
- `VMDP.stateActionFreqSet_bounded`, `VMDP.exists_initial_efficient_regularBFS_of_pos_weight`,
  `VMDP.exists_initial_efficient_regularBFS`, `VMDP.reflTransGen_isAdjacentVertex_efficient`,
  `VMDP.unique_efficientVertex_dominates_lpValueSet`,
  `VMDP.unique_efficientVertex_dominates_policyValue`.
- `VMDP.vertexFinset`, `VMDP.efficientVertexSet`, `VMDP.efficientAdjVertices`, `VMDP.AlgoState`,
  `VMDP.algoInit`, `VMDP.algoExpand`, `VMDP.AlgoStep`, `VMDP.AlgoInvariant`, `VMDP.AlgoSteps`,
  `VMDP.algo_steps_le_card_efficientVertexSet`, `VMDP.algo_exact_at_termination`,
  `VMDP.algoLoop`, `VMDP.algoEnumerate`, `VMDP.algoEnumerate_spec`, `VMDP.algoPolicies_eq`.

## Source correspondence

Corresponds to Section 7 (`\label{sect_algo}`, `pjo-sample_1_.tex:1503-1705`) of
`pjo-sample_1_.tex` (`arXiv:2502.13697`).

## Formalization Notes

All results in this module are proved verbatim under standard Lean axioms. Weight-recovery KKT
conditions (7.2)–(7.3) and the two Section 7 errata are formalized in `WeightRecovery.lean`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-! ### 1. Simplex Pivots Between Regular Bases (Lemma 7.1) -/

section RegularPivot

/-- Changing a deterministic selector at a single `(t₀, s₀)` gives a basis difference consisting
of the single entering column `.inl (t₀, ⟨s₀, sel' t₀ s₀⟩)`. -/
theorem regularBasis_pivot_sdiff {sel sel' : M.DetSelector}
    {t₀ : Fin M.numDecisionEpochs} {s₀ : Fin M.numStates}
    (hne : sel t₀ s₀ ≠ sel' t₀ s₀)
    (heq : ∀ t s, (t, s) ≠ (t₀, s₀) → sel t s = sel' t s) :
    M.regularBasis sel' \ M.regularBasis sel = {.inl (t₀, ⟨s₀, sel' t₀ s₀⟩)} := by
  ext idx
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    simp only [Finset.mem_sdiff, M.mem_regularBasis_inl, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq, Sigma.mk.injEq]
    constructor
    · rintro ⟨ha', hne_a⟩
      have hts : (t, s) = (t₀, s₀) := by
        by_contra h
        exact hne_a (ha'.trans (heq t s h).symm)
      rcases Prod.mk.inj hts with ⟨ht, hs⟩
      subst ht; subst hs
      exact ⟨rfl, rfl, heq_of_eq ha'⟩
    · rintro ⟨ht, hs, ha⟩
      subst ht; subst hs
      have ha' : a = sel' t s := eq_of_heq ha
      exact ⟨ha', ha' ▸ hne.symm⟩
  | inr s =>
    simp [M.inr_mem_regularBasis]

/-- Changing a deterministic selector at a single `(t₀, s₀)` corresponds to a single-column
simplex basis exchange `B' = insert j (B.erase k)` with `k ∈ B` and `j ∉ B`. -/
theorem regularBasis_pivot_eq {sel sel' : M.DetSelector}
    {t₀ : Fin M.numDecisionEpochs} {s₀ : Fin M.numStates}
    (hne : sel t₀ s₀ ≠ sel' t₀ s₀)
    (heq : ∀ t s, (t, s) ≠ (t₀, s₀) → sel t s = sel' t s) :
    M.regularBasis sel' =
      insert (.inl (t₀, ⟨s₀, sel' t₀ s₀⟩))
        ((M.regularBasis sel).erase (.inl (t₀, ⟨s₀, sel t₀ s₀⟩))) ∧
    (.inl (t₀, ⟨s₀, sel t₀ s₀⟩) : M.VarIdx) ∈ M.regularBasis sel ∧
    (.inl (t₀, ⟨s₀, sel' t₀ s₀⟩) : M.VarIdx) ∉ M.regularBasis sel := by
  refine ⟨?_, ?_, ?_⟩
  · ext idx
    cases idx with
    | inl p =>
      rcases p with ⟨t, ⟨s, a⟩⟩
      simp only [M.mem_regularBasis_inl, Finset.mem_insert, Finset.mem_erase, ne_eq,
        Sum.inl.injEq, Prod.mk.injEq, Sigma.mk.injEq]
      by_cases hts : (t, s) = (t₀, s₀)
      · rcases Prod.mk.inj hts with ⟨ht, hs⟩
        subst ht; subst hs
        simp only [true_and, heq_eq_eq]
        constructor
        · intro ha; exact Or.inl ha
        · rintro (ha | ⟨hneq, ha⟩)
          · exact ha
          · exact False.elim (hneq ha)
      · have hsel := heq t s hts
        constructor
        · intro ha
          refine Or.inr ⟨fun h ↦ hts (Prod.ext h.1 h.2.1), ha.trans hsel.symm⟩
        · rintro (⟨ht, hs, _⟩ | ⟨_, ha⟩)
          · exact False.elim (hts (Prod.ext ht hs))
          · exact ha.trans hsel
    | inr s =>
      simp [M.inr_mem_regularBasis]
  · simp [M.mem_regularBasis_inl]
  · simp [M.mem_regularBasis_inl, hne.symm]

/-- **Lemma 7.1**: if two vertices `x, x'` are represented as regular basic
feasible solutions with bases `regularBasis sel` and `regularBasis sel'` differing at a sole
`(t₀, s₀)`, then `B → B'` is a single-column simplex pivot, either `x` and `x'` are adjacent
vertices of `P` or `x = x'`, and `x = x'` can only occur when `(regularBasis sel, x)` is
degenerate. -/
theorem regularPivot_isAdjacentVertex_or_eq {sel sel' : M.DetSelector}
    {x x' : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec (M.regularBasis sel) x)
    (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec (M.regularBasis sel') x')
    {t₀ : Fin M.numDecisionEpochs} {s₀ : Fin M.numStates}
    (hne : sel t₀ s₀ ≠ sel' t₀ s₀)
    (heq : ∀ t s, (t, s) ≠ (t₀, s₀) → sel t s = sel' t s) :
    (IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∨ x = x') ∧
      (x = x' → ¬ IsNonDegenerateBFS M.constraintMatrix M.rhsVec (M.regularBasis sel) x) := by
  have hsdiff := M.regularBasis_pivot_sdiff hne heq
  have hcard : (let _ := Classical.decEq M.VarIdx;
      (M.regularBasis sel' \ M.regularBasis sel).card ≤ 1) := by
    classical
    convert (by rw [hsdiff]; simp : (M.regularBasis sel' \ M.regularBasis sel).card ≤ 1)
  have hor := isAdjacentVertex_or_eq_of_card_sdiff_le_one hx hx' hcard
  refine ⟨hor.symm, fun hxx' hnd ↦ ?_⟩
  have hBne : M.regularBasis sel ≠ M.regularBasis sel' := fun hB ↦
    hne (congrFun (congrFun (M.regularBasis_injective hB) t₀) s₀)
  exact ne_of_isNonDegenerateBFS_of_ne_basis hnd hx' hBne hxx'

/-- **Lemma 7.1 (`\label{pivot}`, regular vMDP case)**: in a regular vMDP, changing a regular
basis at a single `(t₀, s₀)` always produces a strictly distinct adjacent vertex of `P`. -/
theorem IsRegularVMDP.regularPivot_isAdjacentVertex {M : VMDP} (hreg : M.IsRegularVMDP)
    {sel sel' : M.DetSelector} {x x' : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec (M.regularBasis sel) x)
    (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec (M.regularBasis sel') x')
    {t₀ : Fin M.numDecisionEpochs} {s₀ : Fin M.numStates}
    (hne : sel t₀ s₀ ≠ sel' t₀ s₀)
    (heq : ∀ t s, (t, s) ≠ (t₀, s₀) → sel t s = sel' t s) :
    IsAdjacentVertex M.constraintMatrix M.rhsVec x x' := by
  have hnd := hreg.isNonDegenerateBFS_of_isBasicFeasibleFor hx
  have hres := M.regularPivot_isAdjacentVertex_or_eq hx hx' hne heq
  exact hres.1.resolve_right fun hxx' ↦ hres.2 hxx' hnd

end RegularPivot

/-! ### 2. Auxiliary LP Efficiency Tests (Theorem 7.2, Remark 7.3, Corollary 7.4) -/

section AuxLPEfficiencyTest

/-- **Theorem 7.2**: a basic feasible solution `x` of `(vLP)`
with basic variables `B` is efficient if and only if the scalar auxiliary LP (7.1) is bounded
above. -/
theorem isEfficientLP_iff_evansSteuerAux_bddAbove {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔ BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx.isLPBasis x) := by
  rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet]
  exact isEfficientSol_vLP_iff_evansSteuerAux_bddAbove hx

/-- **Theorem 7.2 (zero-optimum equivalence)**: because `(u, v, s) = (0, 0, 0)` is always feasible
for (7.1), `x` is efficient if and only if `0` is the optimal value of (7.1). -/
theorem isEfficientLP_iff_evansSteuerAux_isGreatest_zero {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔ IsGreatest (evansSteuerAuxObjSet M.rewardMatrix hx.isLPBasis x) 0 := by
  rw [M.isEfficientLP_iff_evansSteuerAux_bddAbove hx,
    bddAbove_evansSteuerAuxObjSet_iff_isGreatest_zero]

/-- **Remark 7.3**: for any non-degenerate BFS `x` with basis `B`,
`Q = ∅` and efficiency is equivalent to boundedness of the simplified auxiliary LP without
degeneracy slacks. -/
theorem isEfficientLP_iff_evansSteuerNondeg_bddAbove {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsNonDegenerateBFS M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔
      BddAbove (evansSteuerNondegObjSet M.rewardMatrix hx.isBasicFeasibleFor.isLPBasis) := by
  rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet]
  exact isEfficientSol_vLP_iff_evansSteuerNondeg_bddAbove hx

/-- **Remark 7.3 (regular vMDP specialization)**: in a regular vMDP, every BFS is non-degenerate
(Corollary 5.2) and efficiency is tested by the simplified auxiliary LP without `Q`. -/
theorem IsRegularVMDP.isEfficientLP_iff_evansSteuerNondeg_bddAbove {M : VMDP}
    (hreg : M.IsRegularVMDP) {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔ BddAbove (evansSteuerNondegObjSet M.rewardMatrix hx.isLPBasis) :=
  M.isEfficientLP_iff_evansSteuerNondeg_bddAbove (hreg.isNonDegenerateBFS_of_isBasicFeasibleFor hx)

/-- **Corollary 7.4**: a deterministic policy `π` is efficient if and
only if the scalar auxiliary LP (7.1) associated with any BFS representation `(B, x_π)` of
`stateActionFreq π` is bounded above. -/
theorem isEfficientPolicy_det_iff_evansSteuerAux_bddAbove {π : M.Policy}
    {B : Finset M.VarIdx}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B (M.stateActionFreq π)) :
    M.IsEfficientPolicy π ↔
      BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx.isLPBasis (M.stateActionFreq π)) := by
  rw [M.isEfficientPolicy_iff_isEfficientLP, M.isEfficientLP_iff_evansSteuerAux_bddAbove hx]

/-- **Corollary 7.4 (selector form)**: `detPolicy sel` is efficient if and only if the scalar
auxiliary LP (7.1) at its canonical regular basis `regularBasis sel` is bounded above. -/
theorem isEfficientPolicy_detPolicy_iff_evansSteuerAux_bddAbove (sel : M.DetSelector) :
    M.IsEfficientPolicy (M.detPolicy sel) ↔
      BddAbove (evansSteuerAuxObjSet M.rewardMatrix
        (M.isBasicFeasibleFor_regularBasis sel).isLPBasis
        (M.stateActionFreq (M.detPolicy sel))) :=
  M.isEfficientPolicy_det_iff_evansSteuerAux_bddAbove (M.isBasicFeasibleFor_regularBasis sel)

end AuxLPEfficiencyTest

/-! ### 3. Preliminary Phase, Connectedness, and Unique-Vertex Dominance -/

section PreliminaryAndConnectedness

/-- Every coordinate of a feasible vector in `lpFeasibleSet M.constraintMatrix M.rhsVec` is
bounded above by `1`. -/
theorem stateActionFreqSet_bounded :
    ∃ K : ℝ, ∀ x ∈ lpFeasibleSet M.constraintMatrix M.rhsVec, ∀ j : M.VarIdx, x j ≤ K := by
  refine ⟨1, fun x hx j ↦ ?_⟩
  have hxP : x ∈ M.stateActionFreqSet := M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx
  have hfreq := M.stateActionFreq_policyOfFreq x hxP
  rw [← hfreq]
  cases j with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    rw [M.stateActionFreq_inl]
    have hsum_nonneg : 0 ≤ ∑ j : Fin M.numStates,
        M.initDist j * (M.stateDistGiven (M.policyOfFreq x hxP) j t.castSucc s).toReal :=
      Finset.sum_nonneg fun s₀ _ ↦ mul_nonneg (M.initDist_pos s₀).le ENNReal.toReal_nonneg
    have hsum_le : ∑ j : Fin M.numStates,
        M.initDist j * (M.stateDistGiven (M.policyOfFreq x hxP) j t.castSucc s).toReal ≤ 1 := by
      have h1 : ∑ j : Fin M.numStates,
          M.initDist j * (M.stateDistGiven (M.policyOfFreq x hxP) j t.castSucc s).toReal ≤
          ∑ j : Fin M.numStates, M.initDist j := by
        refine Finset.sum_le_sum fun s₀ _ ↦ ?_
        have hp : (M.stateDistGiven (M.policyOfFreq x hxP) s₀ t.castSucc s).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
        nlinarith [(M.initDist_pos s₀).le]
      linarith [M.sum_initDist]
    have hap_nonneg : 0 ≤ M.actionProb (M.policyOfFreq x hxP) t s a := by
      rw [M.actionProb_def]; exact ENNReal.toReal_nonneg
    have hap_le : M.actionProb (M.policyOfFreq x hxP) t s a ≤ 1 := by
      rw [M.actionProb_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    nlinarith
  | inr s =>
    rw [M.stateActionFreq_inr]
    have hle : ∑ s₀ : Fin M.numStates,
        M.initDist s₀ *
          (M.stateDistGiven (M.policyOfFreq x hxP) s₀ (Fin.last M.numDecisionEpochs) s).toReal ≤
        ∑ s₀ : Fin M.numStates, M.initDist s₀ := by
      refine Finset.sum_le_sum fun s₀ _ ↦ ?_
      have h1 : (M.stateDistGiven (M.policyOfFreq x hxP) s₀
          (Fin.last M.numDecisionEpochs) s).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
      nlinarith [(M.initDist_pos s₀).le]
    linarith [M.sum_initDist]

/-- **Preliminary phase (weighting factor approach, lines 1632–1634)**: for any strictly positive
weight vector `p : Fin M.numObjectives → ℝ`, maximizing `pᵀ * C * x` over `P` admits an optimal
efficient vertex `x₀` represented as a regular basic feasible solution `(B₀, x₀)`. -/
theorem exists_initial_efficient_regularBFS_of_pos_weight {p : Fin M.numObjectives → ℝ}
    (hp : ∀ i, 0 < p i) :
    ∃ B₀ x₀, M.IsRegularBFS B₀ x₀ ∧
      IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀ ∧
      ∀ y ∈ M.stateActionFreqSet,
        (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x₀ := by
  have hne : (lpFeasibleSet M.constraintMatrix M.rhsVec).Nonempty :=
    M.stateActionFreqSet_eq_lpFeasibleSet ▸ M.stateActionFreqSet_nonempty
  obtain ⟨K, hK⟩ := M.stateActionFreqSet_bounded
  have hbdd : BddAbove ((fun x ↦ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x) ''
      lpFeasibleSet M.constraintMatrix M.rhsVec) := by
    refine ⟨∑ j : M.VarIdx, |(M.rewardMatrixᵀ *ᵥ p) j| * max K 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hy0 : 0 ≤ y j := (mem_lpFeasibleSet_iff.mp hy).2 j
    have hyK : y j ≤ max K 0 := (hK y hy j).trans (le_max_left K 0)
    calc (M.rewardMatrixᵀ *ᵥ p) j * y j
        ≤ |(M.rewardMatrixᵀ *ᵥ p) j| * y j := mul_le_mul_of_nonneg_right (le_abs_self _) hy0
      _ ≤ |(M.rewardMatrixᵀ *ᵥ p) j| * max K 0 := mul_le_mul_of_nonneg_left hyK (abs_nonneg _)
  obtain ⟨x_opt, hx_opt, hmax⟩ := exists_isMaxOn_of_bddAbove hne hbdd
  obtain ⟨x₀, hx₀_ext, hmax₀⟩ := exists_extremePoint_maximizing_of_maximizing hx_opt hmax
  have hx₀_extP : x₀ ∈ Set.extremePoints ℝ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx₀_ext
  have hreg_ex := M.hasRegularBFS_of_mem_extremePoints hx₀_extP
  rw [hasRegularBFS_iff] at hreg_ex
  obtain ⟨B₀, hregB₀⟩ := hreg_ex
  have heff : IsEfficientSol (lpFeasibleSet M.constraintMatrix M.rhsVec)
      (M.rewardMatrix *ᵥ ·) x₀ :=
    isEfficientSol_vLP_of_pos_weight hx₀_ext.1 hp hmax₀
  refine ⟨B₀, x₀, hregB₀, isEfficientVertex_iff.mpr ⟨hx₀_ext, heff⟩, fun y hy ↦ ?_⟩
  exact hmax₀ y (M.stateActionFreqSet_eq_lpFeasibleSet ▸ hy)

/-- Existence of an initial efficient regular basic feasible solution for Algorithm 1. -/
theorem exists_initial_efficient_regularBFS :
    ∃ B₀ x₀, M.IsRegularBFS B₀ x₀ ∧
      IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀ := by
  obtain ⟨B₀, x₀, hreg, heff, _⟩ :=
    M.exists_initial_efficient_regularBFS_of_pos_weight (p := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  exact ⟨B₀, x₀, hreg, heff⟩

/-- **Connectedness of efficient vertices of `(vLP)` (Proposition 7.5 proof)**: any two efficient
vertices of `M` are joined by a path along edges between adjacent efficient vertices. -/
theorem reflTransGen_isAdjacentVertex_efficient {u v : M.VarIdx → ℝ}
    (hu : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix u)
    (hv : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix v) :
    Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex M.constraintMatrix M.rhsVec x y ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix y)
      u v :=
  reflTransGen_isAdjacentVertex_isEfficientVertex M.stateActionFreqSet_bounded M.rewardMatrix hu hv

/-- **Unique efficient vertex dominance (Proposition 7.5 proof, line 1685)**: if `x₀` is the
unique efficient vertex of `(vLP)`, then `C *ᵥ x₀` componentwise dominates the entire LP value
set `lpValueSet`. -/
theorem unique_efficientVertex_dominates_lpValueSet {x₀ : M.VarIdx → ℝ}
    (huniq : ∀ x, IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x → x = x₀)
    {y : Fin M.numObjectives → ℝ} (hy : y ∈ M.lpValueSet) :
    y ≤ M.rewardMatrix *ᵥ x₀ := by
  obtain ⟨z, hz, rfl⟩ := (M.mem_lpValueSet_iff).mp hy
  intro i₀
  by_contra hlt
  push Not at hlt
  let d : ℝ := (M.rewardMatrix *ᵥ z) i₀ - (M.rewardMatrix *ᵥ x₀) i₀
  have hd : 0 < d := sub_pos.mpr hlt
  let S : ℝ := ∑ i : Fin M.numObjectives,
    |(M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ x₀) i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let ε : ℝ := d / (2 * (S + 1))
  have hε : 0 < ε := div_pos hd (by linarith)
  let p : Fin M.numObjectives → ℝ := fun i ↦ if i = i₀ then 1 else ε
  have hp : ∀ i, 0 < p i := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [p, hi, hε]
  obtain ⟨_, v, _, hv_eff, hv_max⟩ := M.exists_initial_efficient_regularBFS_of_pos_weight hp
  have hv_eq : v = x₀ := huniq v hv_eff
  subst hv_eq
  have hle := hv_max z hz
  have hdot : ∀ w : M.VarIdx → ℝ,
      (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ w = p ⬝ᵥ (M.rewardMatrix *ᵥ w) := fun w ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hdot z, hdot v] at hle
  have hdiff_le : p ⬝ᵥ (M.rewardMatrix *ᵥ z - M.rewardMatrix *ᵥ v) ≤ 0 := by
    rw [dotProduct_sub]; linarith
  have hexpand : p ⬝ᵥ (M.rewardMatrix *ᵥ z - M.rewardMatrix *ᵥ v) =
      d + ε * ∑ i ∈ Finset.univ.erase i₀,
        ((M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [p, ↓reduceIte, one_mul, Pi.sub_apply, d]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  have hsum_bound : -(ε * S) ≤
      ε * ∑ i ∈ Finset.univ.erase i₀,
        ((M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i) := by
    have h1 : -S ≤ ∑ i ∈ Finset.univ.erase i₀,
        ((M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i) := by
      have h2 : ∑ i ∈ Finset.univ.erase i₀,
          (-|(M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i|) ≤
          ∑ i ∈ Finset.univ.erase i₀,
            ((M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i) :=
        Finset.sum_le_sum fun i _ ↦ neg_abs_le _
      have h3 : ∑ i ∈ Finset.univ.erase i₀,
          |(M.rewardMatrix *ᵥ z) i - (M.rewardMatrix *ᵥ v) i| ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦ abs_nonneg _
      rw [Finset.sum_neg_distrib] at h2
      linarith
    nlinarith
  have hεS : ε * S < d := by
    have hden : (0 : ℝ) < 2 * (S + 1) := by linarith
    have hmul : ε * (2 * (S + 1)) = d := div_mul_cancel₀ _ hden.ne'
    nlinarith
  linarith

/-- **Unique efficient vertex dominance (policy form)**: if `x₀` is the unique efficient vertex,
then `C *ᵥ x₀` dominates the vector value of every policy `π ∈ Π`. -/
theorem unique_efficientVertex_dominates_policyValue {x₀ : M.VarIdx → ℝ}
    (huniq : ∀ x, IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x → x = x₀)
    (π : M.Policy) :
    M.policyValue π ≤ M.rewardMatrix *ᵥ x₀ := by
  rw [M.policyValue_eq_rewardMatrix_mulVec]
  exact M.unique_efficientVertex_dominates_lpValueSet huniq
    ((M.mem_lpValueSet_iff).mpr ⟨M.stateActionFreq π, M.stateActionFreq_mem_stateActionFreqSet π,
      rfl⟩)

end PreliminaryAndConnectedness

/-! ### 4. Algorithm 1 and Proposition 7.5 -/

section Algorithm1

/-- The finite set of all extreme points (vertices) of `P = lpFeasibleSet M.constraintMatrix
M.rhsVec`. -/
noncomputable def vertexFinset : Finset (M.VarIdx → ℝ) :=
  (finite_extremePoints_lpFeasibleSet M.constraintMatrix M.rhsVec).toFinset

/-- Definitional equality for `VMDP.vertexFinset`. -/
theorem vertexFinset_def :
    M.vertexFinset = (finite_extremePoints_lpFeasibleSet M.constraintMatrix M.rhsVec).toFinset := by
  rfl

/-- Membership characterization for `VMDP.vertexFinset`. -/
@[simp]
theorem mem_vertexFinset_iff {x : M.VarIdx → ℝ} :
    x ∈ M.vertexFinset ↔ x ∈ Set.extremePoints ℝ (lpFeasibleSet M.constraintMatrix M.rhsVec) := by
  rw [vertexFinset_def, Set.Finite.mem_toFinset]

/-- The finite set of all efficient vertices of `(vLP)`. -/
noncomputable def efficientVertexSet : Finset (M.VarIdx → ℝ) :=
  let _ := Classical.decPred fun x ↦
    IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x
  M.vertexFinset.filter fun x ↦ IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x

/-- Definitional equality for `VMDP.efficientVertexSet`. -/
theorem efficientVertexSet_def :
    M.efficientVertexSet =
      (let _ := Classical.decPred fun x ↦
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x
       M.vertexFinset.filter fun x ↦
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x) := by
  rfl

/-- Membership characterization for `VMDP.efficientVertexSet`. -/
@[simp]
theorem mem_efficientVertexSet_iff {x : M.VarIdx → ℝ} :
    x ∈ M.efficientVertexSet ↔
      IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x := by
  classical
  rw [efficientVertexSet_def]
  simp only [Finset.mem_filter, M.mem_vertexFinset_iff, and_iff_right_iff_imp]
  exact IsEfficientVertex.mem_extremePoints

/-- The finite set of adjacent vertices of `x` that pass the regular-BFS Evans–Steuer auxiliary
LP efficiency test (Theorem 7.2 / Algorithm 1, Step 4). -/
noncomputable def efficientAdjVertices (x : M.VarIdx → ℝ) : Finset (M.VarIdx → ℝ) :=
  let _ := Classical.decPred fun x' ↦
    IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∧
      ∃ (B' : Finset M.VarIdx) (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B' x'),
        M.IsRegularBasis B' ∧ BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx'.isLPBasis x')
  M.vertexFinset.filter fun x' ↦
    IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∧
      ∃ (B' : Finset M.VarIdx) (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B' x'),
        M.IsRegularBasis B' ∧ BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx'.isLPBasis x')

/-- Definitional equality for `VMDP.efficientAdjVertices`. -/
theorem efficientAdjVertices_def (x : M.VarIdx → ℝ) :
    M.efficientAdjVertices x =
      (let _ := Classical.decPred fun x' ↦
        IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∧
          ∃ (B' : Finset M.VarIdx) (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B' x'),
            M.IsRegularBasis B' ∧
              BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx'.isLPBasis x')
       M.vertexFinset.filter fun x' ↦
        IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∧
          ∃ (B' : Finset M.VarIdx) (hx' : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B' x'),
            M.IsRegularBasis B' ∧
              BddAbove (evansSteuerAuxObjSet M.rewardMatrix hx'.isLPBasis x')) := by
  rfl

/-- By Theorem 7.2 and Proposition 6.6, the adjacent vertices accepted in Step 4 of Algorithm 1 are
precisely the adjacent efficient vertices of `x`. -/
@[simp]
theorem mem_efficientAdjVertices_iff {x x' : M.VarIdx → ℝ} :
    x' ∈ M.efficientAdjVertices x ↔
      IsAdjacentVertex M.constraintMatrix M.rhsVec x x' ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x' := by
  classical
  rw [efficientAdjVertices_def]
  simp only [Finset.mem_filter, M.mem_vertexFinset_iff, isEfficientVertex_iff]
  constructor
  · rintro ⟨hx'_ext, hadj, B', hx'_bfs, _, hbdd⟩
    have heff : M.IsEfficientLP x' := (M.isEfficientLP_iff_evansSteuerAux_bddAbove hx'_bfs).mpr hbdd
    rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet] at heff
    exact ⟨hadj, hx'_ext, heff⟩
  · rintro ⟨hadj, hx'_ext, heff⟩
    have hx'_extP : x' ∈ Set.extremePoints ℝ M.stateActionFreqSet :=
      M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx'_ext
    have hreg_ex := M.hasRegularBFS_of_mem_extremePoints hx'_extP
    rw [hasRegularBFS_iff] at hreg_ex
    obtain ⟨B', hreg_b⟩ := hreg_ex
    rw [isRegularBFS_iff] at hreg_b
    obtain ⟨hregB', hx'_bfs⟩ := hreg_b
    have heffLP : M.IsEfficientLP x' := by
      rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet]; exact heff
    exact ⟨hx'_ext, hadj, B', hx'_bfs, hregB',
      (M.isEfficientLP_iff_evansSteuerAux_bddAbove hx'_bfs).mp heffLP⟩

/-- State of Algorithm 1: the list `active` (`\mathscr L`) of efficient vertices
awaiting neighborhood expansion and the list `found` (`\mathscr E`) of efficient vertices
discovered so far. -/
structure AlgoState where
  /-- Pending active list `\mathscr L`. -/
  active : Finset (M.VarIdx → ℝ)
  /-- Discovered efficient vertex set `\mathscr E`. -/
  found : Finset (M.VarIdx → ℝ)

/-- **Algorithm 1, Step 1 (Initialize)**: set `\mathscr L = {x₀}` and `\mathscr E = {x₀}`. -/
def algoInit (x₀ : M.VarIdx → ℝ) : M.AlgoState :=
  ⟨{x₀}, {x₀}⟩

/-- Definitional equality for `VMDP.algoInit`. -/
theorem algoInit_def (x₀ : M.VarIdx → ℝ) : M.algoInit x₀ = ⟨{x₀}, {x₀}⟩ := by rfl

/-- Evaluation of `algoInit.active`. -/
@[simp]
theorem algoInit_active (x₀ : M.VarIdx → ℝ) : (M.algoInit x₀).active = {x₀} := by rfl

/-- Evaluation of `algoInit.found`. -/
@[simp]
theorem algoInit_found (x₀ : M.VarIdx → ℝ) : (M.algoInit x₀).found = {x₀} := by rfl

/-- **Algorithm 1, Steps 3–4 (single expansion step at active vertex `x`)**: remove `x` from
`\mathscr L`, test all adjacent vertices `x' ∉ \mathscr E` via Theorem 7.2, and add newly
discovered efficient vertices to both `\mathscr L` and `\mathscr E`. -/
noncomputable def algoExpand (s : M.AlgoState) (x : M.VarIdx → ℝ) : M.AlgoState :=
  let _ := Classical.decEq (M.VarIdx → ℝ)
  ⟨s.active.erase x ∪ (M.efficientAdjVertices x \ s.found),
    s.found ∪ (M.efficientAdjVertices x \ s.found)⟩

/-- Definitional equality for `VMDP.algoExpand`. -/
theorem algoExpand_def (s : M.AlgoState) (x : M.VarIdx → ℝ) :
    M.algoExpand s x =
      (let _ := Classical.decEq (M.VarIdx → ℝ)
       ⟨s.active.erase x ∪ (M.efficientAdjVertices x \ s.found),
         s.found ∪ (M.efficientAdjVertices x \ s.found)⟩) := by
  rfl

/-- Nondeterministic one-step transition relation of Algorithm 1: choose any active vertex
`x ∈ s.active` (Step 3) and expand its adjacent efficient vertices (Step 4). -/
def AlgoStep (s s' : M.AlgoState) : Prop :=
  ∃ x ∈ s.active, s' = M.algoExpand s x

/-- Definitional equality for `VMDP.AlgoStep`. -/
theorem algoStep_def (s s' : M.AlgoState) :
    M.AlgoStep s s' = (∃ x ∈ s.active, s' = M.algoExpand s x) := by rfl

/-- Characterization of `VMDP.AlgoStep`. -/
@[simp]
theorem algoStep_iff {s s' : M.AlgoState} :
    M.AlgoStep s s' ↔ ∃ x ∈ s.active, s' = M.algoExpand s x := by rfl

/-- Loop invariant of Algorithm 1 initialized at `x₀`:
1. `x₀ ∈ found`,
2. `active ⊆ found ⊆ efficientVertexSet`, and
3. every processed vertex `y ∈ found \ active` already has all of its adjacent efficient vertices
   inside `found`. -/
def AlgoInvariant (x₀ : M.VarIdx → ℝ) (s : M.AlgoState) : Prop :=
  let _ := Classical.decEq (M.VarIdx → ℝ)
  x₀ ∈ s.found ∧ s.active ⊆ s.found ∧ s.found ⊆ M.efficientVertexSet ∧
    ∀ y ∈ s.found \ s.active, ∀ z ∈ M.efficientAdjVertices y, z ∈ s.found

/-- Definitional equality for `VMDP.AlgoInvariant`. -/
theorem algoInvariant_def (x₀ : M.VarIdx → ℝ) (s : M.AlgoState) :
    M.AlgoInvariant x₀ s =
      (let _ := Classical.decEq (M.VarIdx → ℝ)
       x₀ ∈ s.found ∧ s.active ⊆ s.found ∧ s.found ⊆ M.efficientVertexSet ∧
        ∀ y ∈ s.found \ s.active, ∀ z ∈ M.efficientAdjVertices y, z ∈ s.found) := by
  rfl

/-- The initial state `algoInit x₀` satisfies `AlgoInvariant x₀` for any efficient vertex `x₀`. -/
theorem algoInvariant_init {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀) :
    M.AlgoInvariant x₀ (M.algoInit x₀) := by
  classical
  rw [algoInvariant_def]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro y hy; simp only [algoInit_found, Finset.mem_singleton] at hy
    subst hy; exact (M.mem_efficientVertexSet_iff).mpr hx₀
  · intro y hy; simp at hy

/-- Expanding an active vertex `x ∈ s.active` preserves `AlgoInvariant x₀` and inserts `x` into
the processed set `s.found \ s.active`. -/
theorem algoExpand_preserves {x₀ : M.VarIdx → ℝ} {s : M.AlgoState}
    (hinv : M.AlgoInvariant x₀ s) {x : M.VarIdx → ℝ} (hx : x ∈ s.active) :
    M.AlgoInvariant x₀ (M.algoExpand s x) ∧
      (let _ := Classical.decEq (M.VarIdx → ℝ)
       (M.algoExpand s x).found \ (M.algoExpand s x).active =
         insert x (s.found \ s.active)) := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  rw [algoInvariant_def] at hinv ⊢
  obtain ⟨hx0, hsub, heff, hclosed⟩ := hinv
  have hxfound : x ∈ s.found := hsub hx
  have hproc : (M.algoExpand s x).found \ (M.algoExpand s x).active =
      insert x (s.found \ s.active) := by
    rw [algoExpand_def]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases hyx : y = x
    · subst hyx; simp [hxfound]
    · by_cases hyf : y ∈ s.found
      · simp [hyx, hyf]
      · simp [hyx, hyf]
        tauto
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hproc⟩
  · rw [algoExpand_def]; exact Finset.mem_union_left _ hx0
  · rw [algoExpand_def]
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact Finset.mem_union_left _ (hsub (Finset.mem_of_mem_erase hy1))
    · exact Finset.mem_union_right _ hy2
  · rw [algoExpand_def]
    refine Finset.union_subset heff fun z hz ↦ ?_
    have hadj := (M.mem_efficientAdjVertices_iff).mp (Finset.mem_sdiff.mp hz).1
    exact (M.mem_efficientVertexSet_iff).mpr hadj.2
  · intro y hy z hz
    rw [hproc, Finset.mem_insert] at hy
    rw [algoExpand_def]
    rcases hy with rfl | hy''
    · by_cases hzf : z ∈ s.found
      · exact Finset.mem_union_left _ hzf
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzf⟩)
    · exact Finset.mem_union_left _ (hclosed y hy'' z hz)

/-- Every Algorithm 1 step increases the number of processed vertices `card (found \ active)` by
exactly `1`. -/
theorem algoStep_card_processed {x₀ : M.VarIdx → ℝ} {s s' : M.AlgoState}
    (hinv : M.AlgoInvariant x₀ s) (hstep : M.AlgoStep s s') :
    M.AlgoInvariant x₀ s' ∧
      (let _ := Classical.decEq (M.VarIdx → ℝ)
       (s'.found \ s'.active).card = (s.found \ s.active).card + 1) := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  obtain ⟨x, hx, rfl⟩ := hstep
  obtain ⟨hinv', hproc⟩ := M.algoExpand_preserves hinv hx
  refine ⟨hinv', ?_⟩
  have hx_not_proc : x ∉ s.found \ s.active := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
  have hproc' : (M.algoExpand s x).found \ (M.algoExpand s x).active =
      insert x (s.found \ s.active) := hproc
  have hcard_ins : (insert x (s.found \ s.active)).card = (s.found \ s.active).card + 1 :=
    Finset.card_insert_of_notMem hx_not_proc
  exact (congrArg Finset.card hproc').trans hcard_ins

/-- Multi-step reachability of `AlgoStep` in `k` steps. -/
def AlgoSteps : ℕ → M.AlgoState → M.AlgoState → Prop
  | 0, s, s' => s = s'
  | n + 1, s, s' => ∃ s₁, M.AlgoStep s s₁ ∧ AlgoSteps n s₁ s'

/-- Definitional equality for `VMDP.AlgoSteps` at `0`. -/
@[simp]
theorem algoSteps_zero {s s' : M.AlgoState} : M.AlgoSteps 0 s s' ↔ s = s' := by rfl

/-- Definitional equality for `VMDP.AlgoSteps` at `n + 1`. -/
@[simp]
theorem algoSteps_succ {n : ℕ} {s s' : M.AlgoState} :
    M.AlgoSteps (n + 1) s s' ↔ ∃ s₁, M.AlgoStep s s₁ ∧ M.AlgoSteps n s₁ s' := by rfl

/-- After `n` steps of Algorithm 1 from `algoInit x₀`, the loop invariant holds and exactly `n`
vertices have been processed. -/
theorem algoSteps_invariant_and_card {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀) :
    ∀ {n : ℕ} {s : M.AlgoState}, M.AlgoSteps n (M.algoInit x₀) s →
      M.AlgoInvariant x₀ s ∧
        (let _ := Classical.decEq (M.VarIdx → ℝ)
         (s.found \ s.active).card = n) := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  have hgen : ∀ (n : ℕ) (s₀ s : M.AlgoState),
      M.AlgoInvariant x₀ s₀ → M.AlgoSteps n s₀ s →
        M.AlgoInvariant x₀ s ∧ (s.found \ s.active).card = (s₀.found \ s₀.active).card + n := by
    intro n
    induction n with
    | zero =>
      intro s₀ s hinv h
      rw [algoSteps_zero] at h; subst h; simp [hinv]
    | succ k ih =>
      intro s₀ s hinv h
      rw [algoSteps_succ] at h
      obtain ⟨s₁, hstep, hrest⟩ := h
      obtain ⟨hinv₁, hcard₁⟩ := M.algoStep_card_processed hinv hstep
      obtain ⟨hinv', hcard'⟩ := ih s₁ s hinv₁ hrest
      refine ⟨hinv', ?_⟩
      omega
  intro n s hsteps
  obtain ⟨hinv, hcard⟩ := hgen n (M.algoInit x₀) s (M.algoInvariant_init hx₀) hsteps
  refine ⟨hinv, ?_⟩
  have h0 : ((M.algoInit x₀).found \ (M.algoInit x₀).active).card = 0 := by simp
  omega

/-- **Proposition 7.5 (finite termination bound)**: no run of Algorithm 1 can take more than
`M.efficientVertexSet.card` steps (and hence at most `(∏ s, M.numActions s) ^ M.numDecisionEpochs`
steps). -/
theorem algo_steps_le_card_efficientVertexSet {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀)
    {n : ℕ} {s : M.AlgoState} (hsteps : M.AlgoSteps n (M.algoInit x₀) s) :
    n ≤ M.efficientVertexSet.card := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  obtain ⟨hinv, hcard⟩ := M.algoSteps_invariant_and_card hx₀ hsteps
  rw [algoInvariant_def] at hinv
  have hsub : s.found \ s.active ⊆ M.efficientVertexSet :=
    Finset.sdiff_subset.trans hinv.2.2.1
  have hle := Finset.card_le_card hsub
  omega

/-- **Proposition 7.5 (soundness and completeness at termination)**: whenever Algorithm 1
terminates (`s.active = ∅`) from an efficient initial vertex `x₀`, the returned set `s.found`
equals the exact set of all efficient vertices `M.efficientVertexSet`, and every returned vertex
admits a regular basic feasible solution. -/
theorem algo_exact_at_termination {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀)
    {n : ℕ} {s : M.AlgoState} (hsteps : M.AlgoSteps n (M.algoInit x₀) s)
    (hterm : s.active = ∅) :
    s.found = M.efficientVertexSet ∧
      n = M.efficientVertexSet.card ∧
      ∀ x ∈ s.found, M.HasRegularBFS x := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  obtain ⟨hinv, hcard⟩ := M.algoSteps_invariant_and_card hx₀ hsteps
  rw [algoInvariant_def] at hinv
  obtain ⟨hx0, _, hsub, hclosed⟩ := hinv
  have hclosed_all : ∀ y ∈ s.found, ∀ z,
      IsAdjacentVertex M.constraintMatrix M.rhsVec y z →
      IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix z → z ∈ s.found := by
    intro y hy z hadj hz
    exact hclosed y (by rw [hterm]; simp [hy]) z ((M.mem_efficientAdjVertices_iff).mpr ⟨hadj, hz⟩)
  have hreach : ∀ v, Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex M.constraintMatrix M.rhsVec x y ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix y)
      x₀ v → v ∈ s.found := by
    intro v hv_path
    induction hv_path with
    | refl => exact hx0
    | @tail b c _ hstep ih => exact hclosed_all b ih c hstep.1 hstep.2.2
  have hsup : M.efficientVertexSet ⊆ s.found := fun v hv ↦
    hreach v (M.reflTransGen_isAdjacentVertex_efficient hx₀ ((M.mem_efficientVertexSet_iff).mp hv))
  have heq : s.found = M.efficientVertexSet := Finset.Subset.antisymm hsub hsup
  have hn : n = M.efficientVertexSet.card := by
    rw [← hcard, hterm, Finset.sdiff_empty, heq]
  refine ⟨heq, hn, fun x hx ↦ ?_⟩
  have hx_eff := (M.mem_efficientVertexSet_iff).mp (heq ▸ hx)
  exact M.hasRegularBFS_of_mem_extremePoints
    (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx_eff.mem_extremePoints)

/-- Fuel-indexed deterministic execution of Algorithm 1 parameterized by an arbitrary active-vertex
selection rule `chooseActive` at Step 3. -/
noncomputable def algoLoop
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L}) :
    ℕ → M.AlgoState → M.AlgoState
  | 0, s => s
  | k + 1, s =>
    if h : s.active.Nonempty then
      algoLoop chooseActive k (M.algoExpand s (chooseActive s.active h).1)
    else s

/-- **Algorithm 1 as a total function**: starting from an efficient vertex `x₀`
and an arbitrary Step-3 active-vertex selector `chooseActive`, executes Algorithm 1 for
`M.efficientVertexSet.card` steps and pairs each returned efficient vertex with a regular BFS
basis. -/
noncomputable def algoEnumerate
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L})
    (x₀ : M.VarIdx → ℝ) : Finset (Finset M.VarIdx × (M.VarIdx → ℝ)) :=
  let _ := Classical.decEq (Finset M.VarIdx × (M.VarIdx → ℝ))
  let _ := Classical.decPred fun x ↦ M.HasRegularBFS x
  let s_final := M.algoLoop chooseActive M.efficientVertexSet.card (M.algoInit x₀)
  s_final.found.image fun x ↦
    (if h : M.HasRegularBFS x then Classical.choose ((M.hasRegularBFS_iff).mp h) else ∅, x)

/-- Definitional equality for `VMDP.algoEnumerate`. -/
theorem algoEnumerate_def
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L})
    (x₀ : M.VarIdx → ℝ) :
    M.algoEnumerate chooseActive x₀ =
      (let _ := Classical.decEq (Finset M.VarIdx × (M.VarIdx → ℝ))
       let _ := Classical.decPred fun x ↦ M.HasRegularBFS x
       let s_final := M.algoLoop chooseActive M.efficientVertexSet.card (M.algoInit x₀)
       s_final.found.image fun x ↦
        (if h : M.HasRegularBFS x then
          Classical.choose ((M.hasRegularBFS_iff).mp h) else ∅, x)) := by
  rfl

private lemma algoLoop_reaches_steps
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L}) :
    ∀ (k : ℕ) (s : M.AlgoState),
      ∃ m ≤ k, M.AlgoSteps m s (M.algoLoop chooseActive k s) ∧
        (m < k → (M.algoLoop chooseActive k s).active = ∅) := by
  intro k
  induction k with
  | zero =>
    intro s; exact ⟨0, le_rfl, rfl, fun h ↦ False.elim (Nat.not_lt_zero 0 h)⟩
  | succ k ih =>
    intro s
    simp only [algoLoop]
    split_ifs with h
    · obtain ⟨m, hmle, hsteps, hterm⟩ := ih (M.algoExpand s (chooseActive s.active h).1)
      refine ⟨m + 1, Nat.succ_le_succ hmle, ?_, fun hlt ↦ hterm (Nat.lt_of_succ_lt_succ hlt)⟩
      exact ⟨_, ⟨(chooseActive s.active h).1, (chooseActive s.active h).2, rfl⟩, hsteps⟩
    · exact ⟨0, Nat.zero_le _, rfl, fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp h⟩

/-- **Proposition 7.5 (complete specification of Algorithm 1)**: for any initial efficient vertex
`x₀` and any active-vertex selection rule `chooseActive`, `algoLoop` terminates within
`M.efficientVertexSet.card` steps with `active = ∅`, and `algoEnumerate chooseActive x₀` returns
the exact set of all efficient vertices of `(vLP)`, each paired with an associated regular basic
feasible solution `(B, x)`. -/
theorem algoEnumerate_spec
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L})
    {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀) :
    (M.algoLoop chooseActive M.efficientVertexSet.card (M.algoInit x₀)).active = ∅ ∧
    (∀ p ∈ M.algoEnumerate chooseActive x₀,
      M.IsRegularBFS p.1 p.2 ∧
        IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix p.2) ∧
    (let _ := Classical.decEq (M.VarIdx → ℝ)
     (M.algoEnumerate chooseActive x₀).image Prod.snd = M.efficientVertexSet) := by
  let _ : DecidableEq (M.VarIdx → ℝ) := Classical.decEq (M.VarIdx → ℝ)
  let _ : DecidableEq (Finset M.VarIdx × (M.VarIdx → ℝ)) :=
    Classical.decEq (Finset M.VarIdx × (M.VarIdx → ℝ))
  let _ : DecidablePred (fun x ↦ M.HasRegularBFS x) :=
    Classical.decPred fun x ↦ M.HasRegularBFS x
  set N := M.efficientVertexSet.card
  set s_final := M.algoLoop chooseActive N (M.algoInit x₀)
  obtain ⟨m, hmle, hsteps, hlt_term⟩ := M.algoLoop_reaches_steps chooseActive N (M.algoInit x₀)
  have hterm : s_final.active = ∅ := by
    rcases hmle.lt_or_eq with hlt | rfl
    · exact hlt_term hlt
    · obtain ⟨hinv, hcard⟩ := M.algoSteps_invariant_and_card hx₀ hsteps
      rw [algoInvariant_def] at hinv
      have hcard' : (s_final.found \ s_final.active).card = N := by convert hcard
      have hle_found : s_final.found.card ≤ N := Finset.card_le_card hinv.2.2.1
      have hsub := hinv.2.1
      have hsdiff : (s_final.found \ s_final.active).card =
          s_final.found.card - s_final.active.card := Finset.card_sdiff_of_subset hsub
      have hact_le : s_final.active.card ≤ s_final.found.card := Finset.card_le_card hsub
      have hact0 : s_final.active.card = 0 := by omega
      exact Finset.card_eq_zero.mp hact0
  obtain ⟨hfound_eq, _, hreg_all⟩ := M.algo_exact_at_termination hx₀ hsteps hterm
  refine ⟨hterm, ?_, ?_⟩
  · intro p hp
    rw [M.algoEnumerate_def] at hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hreg : M.HasRegularBFS x := hreg_all x hx
    have hx_eff : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x :=
      (M.mem_efficientVertexSet_iff).mp (hfound_eq ▸ hx)
    simp only [hreg, ↓reduceDIte]
    exact ⟨Classical.choose_spec ((M.hasRegularBFS_iff).mp hreg), hx_eff⟩
  · have himg : (M.algoEnumerate chooseActive x₀).image Prod.snd = s_final.found := by
      rw [M.algoEnumerate_def, Finset.image_image]
      simp [Function.comp_def, s_final, N]
    exact himg.trans hfound_eq

/-- **Offline policy retrieval (lines 1653–1656)**: applying `policyOfFreq` to the vertices
returned by Algorithm 1 yields the exact set of all regular efficient deterministic policies
`Π_r ∩ Π^{DE}` (one canonical representative per equivalence class of efficient deterministic
policies). -/
theorem algoPolicies_eq
    (chooseActive : ∀ L : Finset (M.VarIdx → ℝ), L.Nonempty → {x // x ∈ L})
    {x₀ : M.VarIdx → ℝ}
    (hx₀ : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix x₀) :
    {π : M.Policy | ∃ (p : Finset M.VarIdx × (M.VarIdx → ℝ))
        (hp : p ∈ M.algoEnumerate chooseActive x₀),
        π = M.policyOfFreq p.2
          (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸
            ((M.algoEnumerate_spec chooseActive hx₀).2.1 p hp).2.mem_extremePoints.1)} =
      {π : M.Policy | M.IsRegularPolicy π ∧ M.IsDeterministic π ∧ M.IsEfficientPolicy π} := by
  classical
  obtain ⟨_, hspec, himg⟩ := M.algoEnumerate_spec chooseActive hx₀
  have himg' : (M.algoEnumerate chooseActive x₀).image Prod.snd = M.efficientVertexSet := by
    convert himg
  ext π
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_eff := (hspec p hp).2
    have hx_extP : p.2 ∈ Set.extremePoints ℝ M.stateActionFreqSet :=
      M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hp_eff.mem_extremePoints
    have heffLP : M.IsEfficientLP p.2 := by
      rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet]; exact hp_eff.isEfficientSol
    exact ⟨M.isRegularPolicy_policyOfFreq p.2 hx_extP.1,
      M.isDeterministic_policyOfFreq_of_mem_extremePoints hx_extP,
      (M.isEfficientPolicy_policyOfFreq_iff hx_extP.1).mpr heffLP⟩
  · rintro ⟨hreg, hdet, heff⟩
    have hx_extP : M.stateActionFreq π ∈ Set.extremePoints ℝ M.stateActionFreqSet :=
      (M.isExtreme_and_hasRegularBFS_of_isDeterministic hdet).1
    have hx_effLP : M.IsEfficientLP (M.stateActionFreq π) :=
      (M.isEfficientPolicy_iff_isEfficientLP π).mp heff
    have hx_effV : IsEfficientVertex M.constraintMatrix M.rhsVec M.rewardMatrix
        (M.stateActionFreq π) := by
      rw [isEfficientVertex_iff]
      refine ⟨M.stateActionFreqSet_eq_lpFeasibleSet ▸ hx_extP, ?_⟩
      rwa [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet] at hx_effLP
    have hmem_img : M.stateActionFreq π ∈ (M.algoEnumerate chooseActive x₀).image Prod.snd := by
      rw [himg', M.mem_efficientVertexSet_iff]; exact hx_effV
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hmem_img
    refine ⟨p, hp, ?_⟩
    have hp2_mem : p.2 ∈ M.stateActionFreqSet :=
      M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ (hspec p hp).2.mem_extremePoints.1
    have hfreq_eq : M.stateActionFreq (M.policyOfFreq p.2 hp2_mem) = M.stateActionFreq π := by
      rw [M.stateActionFreq_policyOfFreq p.2 hp2_mem, hp2]
    exact ((M.regularPolicy_eq_iff_stateActionFreq_eq
      (M.isRegularPolicy_policyOfFreq p.2 hp2_mem) hreg).mpr hfreq_eq).symm

end Algorithm1

/-! ### 5. Section 9: Single-Initial-State Deterministic Policies and Algorithm 1 -/

section SingleStateAlgorithm

/-- Upper bound `x j ≤ 1` for every feasible vector `x ∈ lpFeasibleSet constraintMatrix
(singleStateRhs s₀)`. -/
theorem singleStateFreqSet_bounded (s₀ : Fin M.numStates) :
    ∃ K : ℝ, ∀ x ∈ lpFeasibleSet M.constraintMatrix (M.singleStateRhs s₀),
      ∀ j : M.VarIdx, x j ≤ K := by
  have hfreq :
      lpFeasibleSet M.constraintMatrix (M.singleStateRhs s₀) = M.singleStateFreqSet s₀ := by
    ext x; rw [mem_lpFeasibleSet_iff, M.mem_singleStateFreqSet_iff_isPrimalFeasible,
      LinearProgramming.isPrimalFeasible_iff]
  refine ⟨1, fun x hx j ↦ ?_⟩
  rw [hfreq] at hx
  obtain ⟨π, hπ⟩ := M.singleState_exists_policy_of_mem s₀ x hx
  rw [← hπ]
  cases j with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    rw [M.singleStateFreq_inl]
    have h1 : (M.stateDistGiven π s₀ t.castSucc s).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    have h2 : M.actionProb π t s a ≤ 1 := by
      rw [M.actionProb_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    nlinarith [ENNReal.toReal_nonneg (a := M.stateDistGiven π s₀ t.castSucc s),
      M.actionProb_nonneg π t s a]
  | inr s =>
    rw [M.singleStateFreq_inr]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

/-- For any deterministic selector `sel` and initial state `s₀`,
`singleStateFreq s₀ (detPolicy sel)` is the basic feasible solution associated with
`regularBasis sel` in `singleStateFreqSet s₀`. -/
theorem isBasicFeasibleFor_regularBasis_singleState (s₀ : Fin M.numStates) (sel : M.DetSelector) :
    IsBasicFeasibleFor M.constraintMatrix (M.singleStateRhs s₀) (M.regularBasis sel)
      (M.singleStateFreq s₀ (M.detPolicy sel)) := by
  have hB := M.isLPBasis_regularBasis sel
  have hx := M.singleStateFreq_mem_singleStateFreqSet s₀ (M.detPolicy sel)
  have heq : M.singleStateFreq s₀ (M.detPolicy sel) = basicSolution hB (M.singleStateRhs s₀) := by
    refine eq_basicSolution_of_mulVec_eq_of_support_subset hB
      (M.mem_singleStateFreqSet_iff_isPrimalFeasible.mp hx).mulVec_eq fun idx hnot ↦ ?_
    cases idx with
    | inl p =>
      rcases p with ⟨t, ⟨s, a⟩⟩
      have hne : a ≠ sel t s := by simpa [M.mem_regularBasis_inl] using hnot
      simp [M.singleStateFreq_inl, M.actionProb_detPolicy, hne]
    | inr s => exact absurd (M.inr_mem_regularBasis sel s) hnot
  exact isBasicFeasibleFor_iff.mpr ⟨hB, heq, M.singleStateFreq_nonneg s₀ (M.detPolicy sel)⟩

private lemma singleStateFreq_update_convexCombo (s₀ : Fin M.numStates)
    {π π₁ π₂ : M.Policy} {t₀ : Fin M.numDecisionEpochs} {lam : ℝ}
    (hother : ∀ t ≠ t₀, ∀ s, π₁ t s = π t s ∧ π₂ t s = π t s)
    (hat : ∀ s a, M.actionProb π t₀ s a =
      lam * M.actionProb π₁ t₀ s a + (1 - lam) * M.actionProb π₂ t₀ s a) :
    M.singleStateFreq s₀ π =
      lam • M.singleStateFreq s₀ π₁ + (1 - lam) • M.singleStateFreq s₀ π₂ := by
  have hdist_le : ∀ (r : Fin (M.numDecisionEpochs + 1)), r ≤ t₀.castSucc →
      M.stateDistGiven π₁ s₀ r = M.stateDistGiven π s₀ r ∧
        M.stateDistGiven π₂ s₀ r = M.stateDistGiven π s₀ r := fun r ↦ by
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
  have hdist_aff : ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      (M.stateDistGiven π s₀ r s).toReal =
        lam * (M.stateDistGiven π₁ s₀ r s).toReal +
          (1 - lam) * (M.stateDistGiven π₂ s₀ r s).toReal := fun r ↦ by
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
      · subst ht; obtain ⟨h1, h2⟩ := hdist_le t.castSucc le_rfl; rw [h1, h2, hat s' a]; ring
      · have ha1 : M.actionProb π₁ t s' a = M.actionProb π t s' a := by
          rw [M.actionProb_def, M.actionProb_def, (hother t ht s').1]
        have ha2 : M.actionProb π₂ t s' a = M.actionProb π t s' a := by
          rw [M.actionProb_def, M.actionProb_def, (hother t ht s').2]
        rw [ha1, ha2, ih s']; ring
  funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    rw [M.singleStateFreq_inl s₀ π, M.singleStateFreq_inl s₀ π₁, M.singleStateFreq_inl s₀ π₂]
    by_cases ht : t = t₀
    · subst ht; rw [(hdist_le t.castSucc le_rfl).1, (hdist_le t.castSucc le_rfl).2, hat s a]; ring
    · have ha1 : M.actionProb π₁ t s a = M.actionProb π t s a := by
        rw [M.actionProb_def, M.actionProb_def, (hother t ht s).1]
      have ha2 : M.actionProb π₂ t s a = M.actionProb π t s a := by
        rw [M.actionProb_def, M.actionProb_def, (hother t ht s).2]
      rw [ha1, ha2, hdist_aff t.castSucc s]; ring
  | inr s =>
    rw [M.singleStateFreq_inr s₀ π, M.singleStateFreq_inr s₀ π₁, M.singleStateFreq_inr s₀ π₂,
      hdist_aff (Fin.last M.numDecisionEpochs) s]

/-- **Section 9 (`L1895–1896`)**: every extreme point `x` of `singleStateFreqSet s₀` is realized as
`singleStateFreq s₀ (detPolicy sel)` for a deterministic selector `sel` and admits a regular basic
feasible solution `(regularBasis sel, x)`. -/
theorem exists_detSelector_and_regularBFS_of_mem_extremePoints_singleState (s₀ : Fin M.numStates)
    {x : M.VarIdx → ℝ} (hx : x ∈ Set.extremePoints ℝ (M.singleStateFreqSet s₀)) :
    ∃ sel : M.DetSelector,
      x = M.singleStateFreq s₀ (M.detPolicy sel) ∧
        M.IsRegularBasis (M.regularBasis sel) ∧
        IsBasicFeasibleFor M.constraintMatrix (M.singleStateRhs s₀) (M.regularBasis sel) x := by
  classical
  have hxP := hx.1
  obtain ⟨π₀, hπ₀_freq⟩ := M.singleState_exists_policy_of_mem s₀ x hxP
  let π : M.Policy := fun t s ↦
    if 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) then π₀ t s
    else PMF.pure (M.defaultAction s)
  have hdist_eq : ∀ r : Fin (M.numDecisionEpochs + 1),
      M.stateDistGiven π s₀ r = M.stateDistGiven π₀ s₀ r := fun r ↦ by
    induction r using Fin.induction with
    | zero => simp
    | succ t ih =>
      rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih]
      ext j'; simp only [PMF.bind_apply]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩))
      · simp [π, hs]
      · have hzero : (M.stateDistGiven π₀ s₀ t.castSucc s).toReal = 0 := by
          rw [← M.sum_singleStateFreq_inl s₀ π₀ t s, hπ₀_freq]
          exact le_antisymm (not_lt.mp hs) (Finset.sum_nonneg fun _ _ ↦
            (M.mem_singleStateFreqSet_iff_isPrimalFeasible.mp hxP).nonneg _)
        have hp : M.stateDistGiven π₀ s₀ t.castSucc s = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (PMF.apply_ne_top _ _)
        simp [hp]
  have hπ_freq : M.singleStateFreq s₀ π = x := by
    rw [← hπ₀_freq]
    funext idx; cases idx with
    | inl p =>
      rcases p with ⟨t, ⟨s, a⟩⟩
      rw [M.singleStateFreq_inl, M.singleStateFreq_inl, hdist_eq]
      by_cases hs : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩))
      · simp [M.actionProb_def, π, hs]
      · have hzero : (M.stateDistGiven π₀ s₀ t.castSucc s).toReal = 0 := by
          rw [← M.sum_singleStateFreq_inl s₀ π₀ t s, hπ₀_freq]
          exact le_antisymm (not_lt.mp hs) (Finset.sum_nonneg fun _ _ ↦
            (M.mem_singleStateFreqSet_iff_isPrimalFeasible.mp hxP).nonneg _)
        simp [hzero]
    | inr s => rw [M.singleStateFreq_inr, M.singleStateFreq_inr, hdist_eq]
  have hnn : ∀ idx, 0 ≤ x idx := (M.mem_singleStateFreqSet_iff_isPrimalFeasible.mp hxP).nonneg
  have hdet : M.IsDeterministic π := by
    rw [M.isDeterministic_iff_actionProb]
    by_contra hndet; push Not at hndet
    obtain ⟨t₀, s', hne1⟩ := hndet
    have hpos_sum : 0 < ∑ a' : Fin (M.numActions s'), x (.inl (t₀, ⟨s', a'⟩)) := by
      by_contra hnone; push Not at hnone
      have hpure : π t₀ s' = PMF.pure (M.defaultAction s') := by simp [π, hnone]
      exact hne1 (M.defaultAction s') (by rw [M.actionProb_def, hpure]; simp)
    have hstate_pos : 0 < (M.stateDistGiven π s₀ t₀.castSucc s').toReal := by
      rw [← M.sum_singleStateFreq_inl, hπ_freq]; exact hpos_sum
    have hex_pos : ∃ a₀ : Fin (M.numActions s'), 0 < M.actionProb π t₀ s' a₀ := by
      by_contra hnone; push Not at hnone
      have h0' : ∑ a : Fin (M.numActions s'), M.actionProb π t₀ s' a = 0 :=
        Finset.sum_eq_zero fun a _ ↦ le_antisymm (hnone a) (M.actionProb_nonneg π t₀ s' a)
      linarith [M.sum_actionProb π t₀ s']
    obtain ⟨a₀, ha₀_pos⟩ := hex_pos
    let lam : ℝ := M.actionProb π t₀ s' a₀
    have hlam_lt : lam < 1 := lt_of_le_of_ne (by
      have := Finset.single_le_sum (f := fun a ↦ M.actionProb π t₀ s' a)
        (fun a _ ↦ M.actionProb_nonneg π t₀ s' a) (Finset.mem_univ a₀)
      rwa [M.sum_actionProb] at this) (hne1 a₀)
    have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
    let μ₂ : PMF (Fin (M.numActions s')) :=
      PMF.ofFintype
        (fun a ↦ ENNReal.ofReal (if a = a₀ then 0 else M.actionProb π t₀ s' a / (1 - lam))) <| by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (M.actionProb_nonneg π t₀ s' a) h1m_pos.le)]
          have hsum_rem : (∑ a : Fin (M.numActions s'),
              if a = a₀ then (0 : ℝ) else M.actionProb π t₀ s' a / (1 - lam)) = 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
              ite_eq_left_iff.mpr (by simp), zero_add]
            have heq : (∑ a ∈ Finset.univ.erase a₀,
                if a = a₀ then (0 : ℝ) else M.actionProb π t₀ s' a / (1 - lam)) =
                (∑ a ∈ Finset.univ.erase a₀, M.actionProb π t₀ s' a) / (1 - lam) := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
            rw [heq]
            have htot := Finset.add_sum_erase Finset.univ (fun a ↦ M.actionProb π t₀ s' a)
              (Finset.mem_univ a₀)
            rw [M.sum_actionProb] at htot
            have hnum : ∑ a ∈ Finset.univ.erase a₀, M.actionProb π t₀ s' a = 1 - lam := by
              dsimp only [lam]; linarith
            rw [hnum, div_self h1m_pos.ne']
          rw [hsum_rem, ENNReal.ofReal_one]
    let π₁ : M.Policy := fun t s ↦
      if ht : t = t₀ then if hs : s = s' then hs ▸ PMF.pure a₀ else π t s else π t s
    let π₂ : M.Policy := fun t s ↦
      if ht : t = t₀ then if hs : s = s' then hs ▸ μ₂ else π t s else π t s
    have hother : ∀ t ≠ t₀, ∀ s, π₁ t s = π t s ∧ π₂ t s = π t s := fun t ht s ↦ by
      simp [π₁, π₂, ht]
    have hπ₁_at : ∀ a, M.actionProb π₁ t₀ s' a = if a = a₀ then 1 else 0 := fun a ↦ by
      simp only [M.actionProb_def, π₁, ↓reduceDIte, PMF.pure_apply]; split_ifs <;> simp
    have hπ₂_at : ∀ a, M.actionProb π₂ t₀ s' a =
        if a = a₀ then 0 else M.actionProb π t₀ s' a / (1 - lam) := fun a ↦ by
      simp only [M.actionProb_def, π₂, ↓reduceDIte, μ₂, PMF.ofFintype_apply]
      split_ifs
      · simp
      · rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg h1m_pos.le)]
    have hat : ∀ s a, M.actionProb π t₀ s a =
        lam * M.actionProb π₁ t₀ s a + (1 - lam) * M.actionProb π₂ t₀ s a := fun s a ↦ by
      by_cases hs : s = s'
      · subst hs; rw [hπ₁_at, hπ₂_at]
        by_cases ha : a = a₀
        · subst ha; simp [lam]
        · simp only [ha, ↓reduceIte, mul_zero, zero_add]; exact (mul_div_cancel₀ _ h1m_pos.ne').symm
      · have h1 : M.actionProb π₁ t₀ s a = M.actionProb π t₀ s a := by
          simp [M.actionProb_def, π₁, hs]
        have h2 : M.actionProb π₂ t₀ s a = M.actionProb π t₀ s a := by
          simp [M.actionProb_def, π₂, hs]
        rw [h1, h2]; ring
    have hcombo : x = lam • M.singleStateFreq s₀ π₁ + (1 - lam) • M.singleStateFreq s₀ π₂ := by
      rw [← hπ_freq]; exact M.singleStateFreq_update_convexCombo s₀ hother hat
    have hmem_seg : x ∈ openSegment ℝ (M.singleStateFreq s₀ π₁) (M.singleStateFreq s₀ π₂) :=
      ⟨lam, 1 - lam, ha₀_pos, h1m_pos, add_sub_cancel _ _, hcombo.symm⟩
    have heq₁ : M.singleStateFreq s₀ π₁ = x :=
      hx.2 (M.singleStateFreq_mem_singleStateFreqSet s₀ π₁)
        (M.singleStateFreq_mem_singleStateFreqSet s₀ π₂) hmem_seg
    have heq₂ : M.singleStateFreq s₀ π₂ = x :=
      hx.2 (M.singleStateFreq_mem_singleStateFreqSet s₀ π₂)
        (M.singleStateFreq_mem_singleStateFreqSet s₀ π₁) (by rwa [openSegment_symm] at hmem_seg)
    have hdist₁ : M.stateDistGiven π₁ s₀ t₀.castSucc = M.stateDistGiven π s₀ t₀.castSucc := by
      suffices h : ∀ r : Fin (M.numDecisionEpochs + 1), r ≤ t₀.castSucc →
          M.stateDistGiven π₁ s₀ r = M.stateDistGiven π s₀ r from h t₀.castSucc le_rfl
      intro r; induction r using Fin.induction with
      | zero => intro _; simp
      | succ t ih =>
        intro hle
        have ht_ne : t ≠ t₀ := fun h ↦ (not_le.mpr Fin.castSucc_lt_succ) (h ▸ hle)
        rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih (le_trans Fin.castSucc_lt_succ.le hle)]
        congr 1; funext s; rw [(hother t ht_ne s).1]
    have hval₁ : 0 < M.singleStateFreq s₀ π₁ (.inl (t₀, ⟨s', a₀⟩)) := by
      rw [M.singleStateFreq_inl, hπ₁_at a₀, ite_eq_left_iff.mpr (by simp), mul_one, hdist₁]
      exact hstate_pos
    have hval₂ : M.singleStateFreq s₀ π₂ (.inl (t₀, ⟨s', a₀⟩)) = 0 := by
      rw [M.singleStateFreq_inl, hπ₂_at a₀, ite_eq_left_iff.mpr (by simp), mul_zero]
    have hcontr := congrFun (heq₁.trans heq₂.symm) (.inl (t₀, ⟨s', a₀⟩))
    linarith
  choose sel hsel using M.isDeterministic_iff.mp hdet
  have hpi_eq : M.detPolicy sel = π :=
    funext fun t ↦ funext fun s ↦ by rw [M.detPolicy_apply, ← hsel t s]
  have hx_eq : x = M.singleStateFreq s₀ (M.detPolicy sel) := by rw [hpi_eq, hπ_freq]
  refine ⟨sel, hx_eq, M.isRegularBasis_iff.mpr ⟨sel, rfl⟩, ?_⟩
  rw [hx_eq]
  exact M.isBasicFeasibleFor_regularBasis_singleState s₀ sel

/-- **Section 9 (`L1895–1896`)**: for any initial state `s₀`, the single-initial-state vMDP
`V-max v^π(s₀)` admits an efficient deterministic policy, and any two efficient vertices of
`singleStateFreqSet s₀` (all admitting regular BFS representations) are connected by a path along
edges of `singleStateFreqSet s₀` so Algorithm 1 applies verbatim. -/
theorem singleState_exists_deterministic_isEfficient (s₀ : Fin M.numStates) :
    ∃ π : M.Policy, M.IsDeterministic π ∧
      IsEfficientSol Set.univ (fun π' ↦ M.expectedRewardFrom π' s₀) π := by
  have hfreq_eq :
      lpFeasibleSet M.constraintMatrix (M.singleStateRhs s₀) = M.singleStateFreqSet s₀ := by
    ext x; rw [mem_lpFeasibleSet_iff, M.mem_singleStateFreqSet_iff_isPrimalFeasible,
      LinearProgramming.isPrimalFeasible_iff]
  have hne : (lpFeasibleSet M.constraintMatrix (M.singleStateRhs s₀)).Nonempty := by
    rw [hfreq_eq]
    exact ⟨M.singleStateFreq s₀ M.uniformPolicy, M.singleStateFreq_mem_singleStateFreqSet s₀ _⟩
  have hbdd : ∃ u : Fin M.numObjectives → ℝ,
      ∀ x ∈ lpFeasibleSet M.constraintMatrix (M.singleStateRhs s₀), M.rewardMatrix *ᵥ x ≤ u := by
    obtain ⟨K, hK⟩ := M.singleStateFreqSet_bounded s₀
    refine ⟨fun i ↦ ∑ j : M.VarIdx, |M.rewardMatrix i j| * max K 0, fun x hx i ↦ ?_⟩
    have hx0 : ∀ j, 0 ≤ x j := (mem_lpFeasibleSet_iff.mp hx).2
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc M.rewardMatrix i j * x j
        ≤ |M.rewardMatrix i j| * x j := mul_le_mul_of_nonneg_right (le_abs_self _) (hx0 j)
      _ ≤ |M.rewardMatrix i j| * max K 0 :=
          mul_le_mul_of_nonneg_left ((hK x hx j).trans (le_max_left K 0)) (abs_nonneg _)
  obtain ⟨x, hx_ext, heff⟩ := exists_efficient_extremePoint_vLP hne hbdd
  have hx_ext' : x ∈ Set.extremePoints ℝ (M.singleStateFreqSet s₀) := hfreq_eq ▸ hx_ext
  obtain ⟨sel, hx_eq, _, _⟩ :=
    M.exists_detSelector_and_regularBFS_of_mem_extremePoints_singleState s₀ hx_ext'
  refine ⟨M.detPolicy sel, M.isDeterministic_detPolicy sel, ?_⟩
  rw [M.singleState_isEfficient_iff s₀ (M.detPolicy sel), ← hx_eq, ← hfreq_eq]
  exact heff

/-- **Section 9 (`L1895–1896`)**: connectedness of efficient vertices of the single-initial-state
vLP `singleStateFreqSet s₀` along adjacent efficient vertices (Algorithm 1 completeness). -/
theorem singleState_reflTransGen_isAdjacentVertex_efficient (s₀ : Fin M.numStates)
    {u v : M.VarIdx → ℝ}
    (hu : IsEfficientVertex M.constraintMatrix (M.singleStateRhs s₀) M.rewardMatrix u)
    (hv : IsEfficientVertex M.constraintMatrix (M.singleStateRhs s₀) M.rewardMatrix v) :
    Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex M.constraintMatrix (M.singleStateRhs s₀) x y ∧
        IsEfficientVertex M.constraintMatrix (M.singleStateRhs s₀) M.rewardMatrix x ∧
        IsEfficientVertex M.constraintMatrix (M.singleStateRhs s₀) M.rewardMatrix y)
      u v :=
  reflTransGen_isAdjacentVertex_isEfficientVertex (M.singleStateFreqSet_bounded s₀)
    M.rewardMatrix hu hv

end SingleStateAlgorithm

end VMDP

end Papers.arxiv_2502_13697
